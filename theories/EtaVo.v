(** * η-expanding a definition of a .vo file

    An example of the edition of the terms of a .vo file: the definition [l] of the library of a .vo
    file is read, translated to MetaRocq (Translate.v, in the environment of the
    library and of its dependencies, which are read from a load path), η-expanded by
    MetaRocq's [EtaExpand.eta_expand], translated back to a kernel term
    (Untranslate.v), and written back in place of its body: its constant body points
    to a new [Def] block, added to the heap of the library segment (Patch.v), which is
    written back with the other segments (VoWrite.v), the digest of the library
    segment being its MD5 (MD5.v).

    The library keeps its name: the file written can be loaded in place of the
    original one (from another directory). The bytecode of the definition is not
    changed: it is that of the original body, which the η-expanded one is
    convertible to. *)

From Stdlib Require Import List Uint63 PrimString.
From MetaRocq.Utils Require Import bytestring ReflectEq.
From MetaRocq.Common Require Import Kernames EnvMap Environment.
From MetaRocq.Template Require Import Ast TemplateEnvMap EtaExpand.
From MetaRocq.VoChecker Require Import Cursor Marshal OValue VoFile Decode Patch VoWrite
  MarshalWrite.
From MetaRocq.VoChecker Require Kernel Library Libraries Translate Untranslate MD5.
Import ListNotations.

Module K := Kernel.

Local Notation string := PrimString.string.
Local Infix "^^" := PrimString.cat (at level 60, right associativity).

Local Open Scope pstring_scope.

(** ** The environment of η-expansion

    [eta_expand] looks up the constructors of the term: its environment is that of
    the inductive types of the term, which are distinct, as [GlobalEnvMap] needs. *)

Fixpoint minds (t : term) (acc : list kername) : list kername :=
  let fix all (l : list term) (acc : list kername) :=
    match l with [] => acc | t :: l => minds t (all l acc) end in
  let fix branches (l : list (branch term)) (acc : list kername) :=
    match l with [] => acc | b :: l => minds (bbody b) (branches l acc) end in
  let fix defs (l : list (def term)) (acc : list kername) :=
    match l with [] => acc | d :: l => minds (dtype d) (minds (dbody d) (defs l acc)) end in
  let add kn acc := if existsb (eqb kn) acc then acc else kn :: acc in
  match t with
  | tInd i _ | tConstruct i _ _ => add (inductive_mind i) acc
  | tCast a _ b | tProd _ a b | tLambda _ a b => minds a (minds b acc)
  | tLetIn _ a b c => minds a (minds b (minds c acc))
  | tApp f args => minds f (all args acc)
  | tCase ci p c brs =>
    add (inductive_mind (BasicAst.ci_ind ci))
      (all (pparams p) (minds (preturn p) (minds c (branches brs acc))))
  | tProj _ c => minds c acc
  | tFix mfix _ | tCoFix mfix _ => defs mfix acc
  | tEvar _ args => all args acc
  | tArray _ l d ty => all l (minds d (minds ty acc))
  | _ => acc
  end.

Lemma fresh_global_check (kn : kername) (g : Env.global_declarations) :
  forallb (fun d => negb (eqb (fst d) kn)) g = true -> EnvMap.fresh_global kn g.
Proof.
  unfold EnvMap.fresh_global. induction g as [|[kn' d] g IH]; simpl; intros E.
  - constructor.
  - apply andb_prop in E as [E1 E2]. constructor; [|apply IH, E2].
    simpl. intros ->. rewrite eqb_refl in E1. discriminate.
Qed.

Fixpoint fresh_check (g : Env.global_declarations) : option (EnvMap.fresh_globals g) :=
  match g as g return option (EnvMap.fresh_globals g) with
  | [] => Some EnvMap.fresh_globals_empty
  | (kn, d) :: g =>
    match fresh_check g with
    | None => None
    | Some H =>
      match forallb (fun d => negb (eqb (fst d) kn)) g as b
            return forallb (fun d => negb (eqb (fst d) kn)) g = b -> _ with
      | true => fun E => Some (EnvMap.fresh_globals_cons kn d g H (fresh_global_check kn g E))
      | false => fun _ => None
      end eq_refl
    end
  end.

Definition eta_env (e : Library.env) (t : term) : option GlobalEnvMap.t :=
  let decls :=
    flat_map (fun kn => match Library.lookup e kn with Some d => [(kn, d)] | None => [] end)
      (minds t []) in
  let g := Library.global_env e in
  let g := {| Env.ulvls := Env.ulvls g; Env.declarations := decls;
              Env.retroknowledge := Env.retroknowledge g |} in
  match fresh_check (Env.declarations g) with
  | Some H => Some (GlobalEnvMap.make g H)
  | None => None
  end.

(** ** The definition *)

Fixpoint find_field (s : list (K.id * K.structure_field_body)) (l : K.id) :
  option K.structure_field_body :=
  match s with
  | [] => None
  | (l', b) :: s => if Patch.string_eqb l' l then Some b else find_field s l
  end.

Definition kernel_constant (c : K.compiled_library) (l : K.id) : option K.constant_body :=
  match K.comp_mod c with
  | K.ModBody _ (K.NoFunctor s) _ _ _ =>
    match find_field s l with Some (K.SFBconst cb) => Some cb | _ => None end
  | _ => None
  end.

Definition dirpath_string (dp : K.dirpath) : string :=
  match rev dp with
  | [] => ""%pstring
  | x :: dp => fold_left (fun s x => s ^^ "."%pstring ^^ x) dp x
  end.

Section Eta.

  Variable read_file : string -> list string.
  Variable write_file : string -> list string -> list string.

  (** The environment of the dependencies of the library [c], then [c] *)
  Definition library_env (lp : Libraries.loadpath) (c : K.compiled_library)
    : Library.env + K.dirpath :=
    let r :=
      fold_left (fun acc '(dp, _) =>
                   match acc with
                   | inl st => Libraries.load_rec read_file false Libraries.load_fuel lp (dp, st)
                   | inr d => inr d
                   end) (K.comp_deps c) (inl ([], Library.empty_env)) in
    match r with
    | inl (_, e) => inl (Library.add_library c [] e)
    | inr d => inr d
    end.

  Definition error {A} (msg : string) : A + string := inr msg.

  Notation "'let!' x := c 'in' f" := (match c with inl x => f | inr e => inr e end)
    (at level 200, x name, c at level 100, f at level 200).
  Notation "'let!' ' p := c 'in' f" := (match c with inl p => f | inr e => inr e end)
    (at level 200, p pattern, c at level 100, f at level 200).

  Definition some {A} (o : option A) (msg : string) : A + string :=
    match o with Some x => inl x | None => inr msg end.

  (** The file [path] with its definition [l] η-expanded: its chunks *)
  Definition eta_vo (lp : Libraries.loadpath) (path l : string) : list string + string :=
    let file := of_chunks (read_file path) in
    let! '(version, segs) := some (read_vo file) "not a .vo file"%pstring in
    let! s := some (find_segment "library"%pstring segs) "no library segment"%pstring in
    let! '(root, h, n) := some (read_segment file s) "the library segment cannot be parsed"%pstring in
    let fuel := heap_fuel n in
    let! '(c, _) := some (dec_library h fuel root empty_memo) "the library cannot be decoded"%pstring in
    let! e := match library_env lp c with
              | inl e => inl e
              | inr dp => error ("the library "%pstring ^^ dirpath_string dp ^^ " cannot be read"%pstring)
              end in
    let! kcb := some (kernel_constant c l) (l ^^ " is not a constant of the library"%pstring) in
    let! kbody := match K.const_body kcb with
                  | K.Def b => inl b
                  | _ => error (l ^^ " is not a transparent definition"%pstring)
                  end in
    let kn := (MPfile (Translate.dirpath (K.comp_name c)), Translate.ident l) in
    let! body := match Library.lookup e kn with
                 | Some (Env.ConstantDecl {| Env.cst_body := Some b |}) => inl b
                 | _ => error (l ^^ " has no translation"%pstring)
                 end in
    let! Σ := some (eta_env e body) "the inductive types of the body are not distinct"%pstring in
    let body' := eta_expand Σ [] body in
    let tables := Untranslate.collect (K.const_type kcb) (Untranslate.collect kbody Untranslate.empty_tables) in
    let template kn := match Library.lookup_templ e kn with Some _ => true | None => false end in
    let! kbody' := some (Untranslate.untranslate tables template body')
                     "the eta-expanded body cannot be translated back"%pstring in
    let cbs := find_constant h fuel root l in
    let! '(d, h, n) := some (alloc (K.enc_constant_def (K.Def kbody')) h n)
                         "the eta-expanded body cannot be allocated"%pstring in
    let! h := some (match cbs with [] => None | _ => set_bodies h cbs d end)
                (l ^^ " is not found in the heap"%pstring) in
    let! '(root, h, n) := some (compact h root n) "the library segment cannot be renumbered"%pstring in
    let! chunks := some (write (segment_color file s) h root n) "the library segment cannot be written"%pstring in
    let lib := VoSegment "library"%pstring chunks (MD5.md5 chunks) in
    let! others := some (rewrite_segments file
                           (filter (fun s => negb (Patch.string_eqb (seg_name s) "library"%pstring))
                              (sort_by pos_le segs)))
                     "the other segments cannot be written"%pstring in
    (* The library segment in its place *)
    let vs := map (fun s => if Patch.string_eqb (seg_name s) "library"%pstring then lib else
                     match find (fun v => Patch.string_eqb (vs_name v) (seg_name s)) others with
                     | Some v => v
                     | None => lib
                     end) (sort_by pos_le segs) in
    inl (write_vo version vs).

  (** The lines of the report *)
  Definition report_eta (lp : Libraries.loadpath) (path l out : string) : list string :=
    [path ^^ ": "%pstring ^^
     match eta_vo lp path l with
     | inr msg => msg
     | inl chunks =>
       match write_file out chunks with
       | [] => l ^^ " eta-expanded, written to "%pstring ^^ out
       | e :: _ => "cannot write "%pstring ^^ out ^^ ": "%pstring ^^ e
       end
     end].

End Eta.
