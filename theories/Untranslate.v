(** * From MetaRocq's terms back to the kernel's

    The kernel term ([Kernel.constr]) of a MetaRocq Template term, for a term that
    comes from the translation of kernel terms (Translate.v) and was transformed in
    MetaRocq, to be written back to a .vo file.

    The translation forgets part of the kernel's terms: the user names of constants
    and inductive types (only canonical names are kept), sort qualities, the
    information of matches that MetaRocq does not keep (case_info), the instances of
    template polymorphic inductive types (which have none in the kernel), the
    unfolding flag of projections. The way back takes them from [tables] of the
    kernel terms that the term comes from (those of the original declaration), by
    their translations:
    - a kernel name not in the tables is its own canonical name ([KSame]);
    - the instances of template polymorphic inductive types are empty;
    - a sort, a non-empty instance, a match or a projection not in the tables has no
      kernel term: the way back fails, as on evars, floats and arrays. *)

From Stdlib Require Import Bool List Uint63 PrimString ZArith.
From MetaRocq.Utils Require Import bytestring ReflectEq.
From MetaRocq.Common Require Import BasicAst Kernames Universes.
From MetaRocq.Template Require Import Ast.
From CertiRocq.VoReader Require Kernel Translate.
Import ListNotations.
Local Open Scope bool_scope.

Module K := Kernel.

Local Notation "'let?' x := c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x name, c at level 100, f at level 200).
Local Notation "'let?' ' p := c 'in' f" := (match c with Some p => f | _ => None end)
  (at level 200, p pattern, c at level 100, f at level 200).

(** ** Strings, integers and names *)

Definition char_of_byte (b : Byte.byte) : int := Uint63.of_Z (Z.of_N (Byte.to_N b)).

Fixpoint pstring_of_ident (s : String.t) : PrimString.string :=
  match s with
  | String.EmptyString => ""%pstring
  | String.String b s => PrimString.cat (PrimString.make 1 (char_of_byte b)) (pstring_of_ident s)
  end.

Definition int_of_nat (n : nat) : int := Uint63.of_Z (Z.of_nat n).

Definition dirpath (dp : Kernames.dirpath) : K.dirpath := map pstring_of_ident dp.

Fixpoint modpath (mp : Kernames.modpath) : K.modpath :=
  match mp with
  | MPfile dp => K.MPfile (dirpath dp)
  | MPbound dp id i =>
    K.MPbound {| K.uid_int := int_of_nat i; K.uid_id := pstring_of_ident id; K.uid_dp := dirpath dp |}
  | MPdot mp l => K.MPdot (modpath mp) (pstring_of_ident l)
  end.

Definition kername (kn : Kernames.kername) : K.kername :=
  {| K.kn_modpath := modpath (fst kn); K.kn_label := pstring_of_ident (snd kn) |}.

Definition name (n : BasicAst.name) : K.name :=
  match n with nAnon => K.Anonymous | nNamed x => K.Name (pstring_of_ident x) end.

Definition relevance (r : BasicAst.relevance) : K.relevance :=
  match r with BasicAst.Relevant => K.Relevant | BasicAst.Irrelevant => K.Irrelevant end.

Definition aname (na : aname) : K.binder_annot K.name :=
  (name (binder_name na), relevance (binder_relevance na)).

Definition cast_kind (k : BasicAst.cast_kind) : K.cast_kind :=
  match k with VmCast => K.VMcast | NativeCast => K.NATIVEcast | _ => K.DEFAULTcast end.

(** ** The tables of the kernel terms *)

Record tables := {
  t_names : list (Kernames.kername * K.kerpair);
  t_sorts : list (Universe.t * K.sort);
  t_instances : list (Instance.t * K.instance);
  t_cases : list (Kernames.inductive * K.case_info);
  t_projs : list (Kernames.projection * (K.projection * K.relevance)) }.

Definition empty_tables : tables := Build_tables [] [] [] [] [].

Definition proj_key (p : K.projection_repr) : Kernames.projection :=
  {| proj_ind := Translate.inductive (K.proj_ind p);
     proj_npars := Translate.nat_of_int (K.proj_npars p);
     proj_arg := Translate.nat_of_int (K.proj_arg p) |}.

Definition add_name (c : K.kerpair) (t : tables) : tables :=
  {| t_names := (Translate.kername (Translate.canonical c), c) :: t_names t;
     t_sorts := t_sorts t; t_instances := t_instances t; t_cases := t_cases t;
     t_projs := t_projs t |}.

Definition add_instance (u : K.instance) (t : tables) : tables :=
  {| t_names := t_names t; t_sorts := t_sorts t;
     t_instances := (Translate.instance u, u) :: t_instances t; t_cases := t_cases t;
     t_projs := t_projs t |}.

Definition add_sort (s : K.sort) (t : tables) : tables :=
  {| t_names := t_names t; t_sorts := (Translate.sort s, s) :: t_sorts t;
     t_instances := t_instances t; t_cases := t_cases t; t_projs := t_projs t |}.

Definition add_case (ci : K.case_info) (t : tables) : tables :=
  {| t_names := t_names t; t_sorts := t_sorts t; t_instances := t_instances t;
     t_cases := (Translate.inductive (K.ci_ind ci), ci) :: t_cases t; t_projs := t_projs t |}.

Definition add_proj (p : K.projection) (r : K.relevance) (t : tables) : tables :=
  {| t_names := t_names t; t_sorts := t_sorts t; t_instances := t_instances t;
     t_cases := t_cases t; t_projs := (proj_key (fst p), (p, r)) :: t_projs t |}.

(** The tables of the kernel term [c], added to [t] *)
Fixpoint collect (c : K.constr) (t : tables) : tables :=
  let fix all (l : list K.constr) (t : tables) : tables :=
    match l with [] => t | c :: l => collect c (all l t) end in
  let fix branches (l : list (list (K.binder_annot K.name) * K.constr)) (t : tables) :=
    match l with [] => t | (_, c) :: l => collect c (branches l t) end in
  match c with
  | K.Rel _ | K.Var _ | K.Int _ | K.Float _ | K.String _ => t
  | K.Sort s => add_sort s t
  | K.Cast c _ ty => collect c (collect ty t)
  | K.Prod _ a b | K.Lambda _ a b => collect a (collect b t)
  | K.LetIn _ b ty c => collect b (collect ty (collect c t))
  | K.App f args => collect f (all args t)
  | K.Const c u => add_name c (add_instance u t)
  | K.Ind (m, _) u | K.Construct ((m, _), _) u => add_name m (add_instance u t)
  | K.Case ci u params (_, p) _ iv c brs =>
    add_name (fst (K.ci_ind ci))
      (add_case ci (add_instance u
        (all params (collect p (collect c (branches brs
           (match iv with Some l => all l t | None => t end)))))))
  | K.Fix _ _ _ tys bds | K.CoFix _ _ tys bds => all tys (all bds t)
  | K.Proj p r c => add_name (K.proj_name (fst p)) (add_proj p r (collect c t))
  | K.Array u elems def ty => add_instance u (all elems (collect def (collect ty t)))
  end.

Fixpoint assoc {A B} (eqb : A -> A -> bool) (k : A) (l : list (A * B)) : option B :=
  match l with
  | [] => None
  | (k', v) :: l => if eqb k k' then Some v else assoc eqb k l
  end.

(** ** The way back *)

Section Untranslate.

  Context (t : tables).

  (** Whether the inductive types of the block of this name are template polymorphic *)
  Context (template : Kernames.kername -> bool).

  Definition kerpair (kn : Kernames.kername) : K.kerpair :=
    match assoc eqb kn (t_names t) with
    | Some c => c
    | None => K.KSame (kername kn)
    end.

  Definition inductive (i : Kernames.inductive) : K.inductive :=
    (kerpair (inductive_mind i), int_of_nat (inductive_ind i)).

  Definition instance (u : Instance.t) : option K.instance :=
    match u with
    | [] => Some ([], [])
    | _ => assoc eqb u (t_instances t)
    end.

  Definition ind_instance (i : Kernames.inductive) (u : Instance.t) : option K.instance :=
    if template (inductive_mind i) then Some ([], []) else instance u.

  Definition sort (s : Universe.t) : option K.sort :=
    match assoc eqb s (t_sorts t) with
    | Some s => Some s
    | None =>
      if eqb s (Translate.sort K.SrtProp) then Some K.SrtProp
      else if eqb s (Translate.sort K.SrtSProp) then Some K.SrtSProp
      else if eqb s (Translate.sort K.SrtSet) then Some K.SrtSet
      else None
    end.

  Fixpoint untranslate (c : term) : option K.constr :=
    let fix terms (l : list term) : option (list K.constr) :=
      match l with
      | [] => Some []
      | x :: l => let? x := untranslate x in let? l := terms l in Some (x :: l)
      end in
    let fix branches (l : list (branch term))
      : option (list (list (K.binder_annot K.name) * K.constr)) :=
      match l with
      | [] => Some []
      | b :: l =>
        let? body := untranslate (bbody b) in let? l := branches l in
        Some ((rev (map aname (bcontext b)), body) :: l)
      end in
    let fix defs (l : list (def term)) : option (list K.constr * list K.constr) :=
      match l with
      | [] => Some ([], [])
      | d :: l =>
        let? ty := untranslate (dtype d) in let? bd := untranslate (dbody d) in
        let? '(tys, bds) := defs l in Some (ty :: tys, bd :: bds)
      end in
    match c with
    | tRel n => Some (K.Rel (int_of_nat (S n)))
    | tVar x => Some (K.Var (pstring_of_ident x))
    | tEvar _ _ | tFloat _ | tArray _ _ _ _ => None
    | tUniv s => let? s := sort s in Some (K.Sort s)
    | tCast c k ty =>
      let? c := untranslate c in let? ty := untranslate ty in Some (K.Cast c (cast_kind k) ty)
    | tProd na a b =>
      let? a := untranslate a in let? b := untranslate b in Some (K.Prod (aname na) a b)
    | tLambda na a b =>
      let? a := untranslate a in let? b := untranslate b in Some (K.Lambda (aname na) a b)
    | tLetIn na b ty c =>
      let? b := untranslate b in let? ty := untranslate ty in let? c := untranslate c in
      Some (K.LetIn (aname na) b ty c)
    | tApp f args =>
      let? f := untranslate f in let? args := terms args in Some (K.App f args)
    | tConst kn u => let? u := instance u in Some (K.Const (kerpair kn) u)
    | tInd i u => let? u := ind_instance i u in Some (K.Ind (inductive i) u)
    | tConstruct i k u =>
      let? u := ind_instance i u in Some (K.Construct (inductive i, int_of_nat (S k)) u)
    | tCase ci p c brs =>
      let? kci := assoc eqb (BasicAst.ci_ind ci) (t_cases t) in
      let? u := ind_instance (BasicAst.ci_ind ci) (puinst p) in
      let? params := terms (pparams p) in
      let? ret := untranslate (preturn p) in
      let? c := untranslate c in
      let? brs := branches brs in
      Some (K.Case kci u params (rev (map aname (pcontext p)), ret)
              (relevance (BasicAst.ci_relevance ci)) None c brs)
    | tProj p c =>
      let? '(kp, r) := assoc (fun p p' =>
                               eqb (Kernames.proj_ind p) (Kernames.proj_ind p') &&
                               Nat.eqb (Kernames.proj_npars p) (Kernames.proj_npars p') &&
                               Nat.eqb (Kernames.proj_arg p) (Kernames.proj_arg p'))
                             p (t_projs t) in
      let? c := untranslate c in Some (K.Proj kp r c)
    | tFix mfix i =>
      let? '(tys, bds) := defs mfix in
      Some (K.Fix (map (fun d => int_of_nat (rarg d)) mfix) (int_of_nat i)
              (map (fun d => aname (dname d)) mfix) tys bds)
    | tCoFix mfix i =>
      let? '(tys, bds) := defs mfix in
      Some (K.CoFix (int_of_nat i) (map (fun d => aname (dname d)) mfix) tys bds)
    | tInt i => Some (K.Int i)
    | tString s => Some (K.String s)
    end.

End Untranslate.
