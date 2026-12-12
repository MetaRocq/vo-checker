(** * Completeness of typed decoding

    The converse of DecodeCorrect.v: when the data [d] of a heap represents the
    encoding of a kernel value [x] ([rep (aget h) d (enc_X x)]), the decoder of Decode.v
    decodes [x] from [d], given enough fuel: more than the depth of the encoding
    ([odepth]). With soundness, the decoders are the inverses of the representation:
    a heap represents a value exactly when the decoder returns it.

    The decoders that thread the memo of terms and delta resolvers keep it sound
    ([minv], as in DecodeCorrect.v). A pointer already in the memo is decoded as the
    value the memo maps it to: that value is the one wanted, since the representation
    is deterministic, up to the positions that the encodings leave out ([VAny]), and
    the encodings are injective up to these positions ([ocompat], [oinj]).

    A few decoders check what the types do not say: the primitive constants and the
    registered primitive types and inductive types are numbered below the number of
    their kinds. Completeness holds for the values whose numbers are in range
    ([wf_*]).

    The objects and the information of a library (the last two fields of its segment)
    are left out: they are not decoded ([dec_library]). *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From MetaRocq.VoChecker Require Import IntMap Cursor Marshal OValue Kernel Decode DecodeCorrect.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** The depth of OCaml values

    The number of nested blocks of size at least 1: the decoders spend a unit of fuel
    on each of them at most (atoms, integers and strings take none). *)

Fixpoint odepth (v : oval) : nat :=
  match v with
  | VBlock _ ((_ :: _) as fs) => S (list_max (map odepth fs))
  | _ => O
  end.

Lemma odepth_field t fs v : In v fs -> (odepth v < odepth (VBlock t fs))%nat.
Proof.
  intros I. destruct fs as [|w fs]; [destruct I|].
  change (odepth (VBlock t (w :: fs))) with (S (list_max (map odepth (w :: fs)))).
  assert (odepth v <= list_max (map odepth (w :: fs)))%nat; [|lia].
  assert (F : Forall (fun k => k <= list_max (map odepth (w :: fs)))%nat (map odepth (w :: fs)))
    by (apply list_max_le; lia).
  rewrite Forall_forall in F. apply F, in_map, I.
Qed.

Lemma odepth_fields t fs n :
  (odepth (VBlock t fs) < n)%nat -> Forall (fun v => odepth v < n)%nat fs.
Proof.
  intros B. apply Forall_forall. intros v I. pose proof (odepth_field t fs v I). lia.
Qed.

Lemma odepth_pos t v vs : (0 < odepth (VBlock t (v :: vs)))%nat.
Proof. cbn. lia. Qed.

(** The depths of the encodings are compared, not computed *)
#[local] Arguments odepth : simpl never.

(** ** Compatible values: equal but where one of them is [VAny] *)

Inductive ocompat : oval -> oval -> Prop :=
| oc_any_l v : ocompat VAny v
| oc_any_r v : ocompat v VAny
| oc_int i : ocompat (VInt i) (VInt i)
| oc_block t vs ws : Forall2 ocompat vs ws -> ocompat (VBlock t vs) (VBlock t ws)
| oc_string s : ocompat (VString s) (VString s)
| oc_double z : ocompat (VDouble z) (VDouble z)
| oc_int64 z : ocompat (VInt64 z) (VInt64 z).

Section Rep.

  Context (M : int -> option obj).

  (** The induction on the representation, through the fields of blocks *)
  Lemma rep_ind' (P : data -> oval -> Prop) :
    (forall d, P d VAny) ->
    (forall i, P (DInt i) (VInt i)) ->
    (forall tag, P (DAtom tag) (VBlock tag [])) ->
    (forall p tag fs vs, M p = Some (OBlock tag fs) ->
       Forall2 (fun d v => rep M d v /\ P d v) fs vs -> P (DPtr p) (VBlock tag vs)) ->
    (forall p s, M p = Some (OString s) -> P (DPtr p) (VString s)) ->
    (forall p z, M p = Some (ODouble z) -> P (DPtr p) (VDouble z)) ->
    (forall p z, M p = Some (OInt64 z) -> P (DPtr p) (VInt64 z)) ->
    forall d v, rep M d v -> P d v.
  Proof.
    intros Ha Hi Hat Hb Hs Hd Hl. fix IH 3. intros d v R. destruct R as [| | |p tag fs vs G F| | |].
    - apply Ha.
    - apply Hi.
    - apply Hat.
    - apply (Hb p tag fs vs G).
      clear G. revert fs vs F.
      refine (fix F2 fs vs (F : Forall2 (rep M) fs vs) {struct F} := _).
      destruct F as [|d v fs vs R F]; constructor.
      + split; [exact R|exact (IH d v R)].
      + exact (F2 fs vs F).
    - apply Hs; assumption.
    - apply Hd; assumption.
    - apply Hl; assumption.
  Qed.

  (** The representation is deterministic up to [VAny] *)
  Lemma rep_compat d v w : rep M d v -> rep M d w -> ocompat v w.
  Proof.
    intros R. revert w. revert d v R.
    apply (rep_ind' (fun d v => forall w, rep M d w -> ocompat v w)).
    - intros d w _. constructor.
    - intros i w Rw. inversion Rw; constructor.
    - intros tag w Rw. inversion Rw; repeat constructor.
    - intros p tag fs vs G F w Rw.
      inversion Rw as [| | |p' tag' fs' ws G' F'|p' s G'|p' z G'|p' z G']; subst;
        try constructor; rewrite G in G'; try discriminate.
      injection G' as <- <-. constructor. clear G Rw. revert ws F'.
      induction F as [|d v fs vs [Rv IHv] F IH]; intros ws F'; inversion F'; subst;
        constructor; auto.
    - intros p s G w Rw. inversion Rw; subst; first
        [ constructor
        | match goal with G' : M p = Some _ |- _ =>
            rewrite G in G'; first [discriminate | injection G' as <-; constructor] end ].
    - intros p z G w Rw. inversion Rw; subst; first
        [ constructor
        | match goal with G' : M p = Some _ |- _ =>
            rewrite G in G'; first [discriminate | injection G' as <-; constructor] end ].
    - intros p z G w Rw. inversion Rw; subst; first
        [ constructor
        | match goal with G' : M p = Some _ |- _ =>
            rewrite G in G'; first [discriminate | injection G' as <-; constructor] end ].
  Qed.

End Rep.

(** ** Injectivity of the encodings, up to [VAny] *)

Definition oinj {A} (enc : A -> oval) : Prop := forall x y, ocompat (enc x) (enc y) -> x = y.

(** Equal primitive integers, or a contradiction between literals *)
Ltac int_eq :=
  repeat match goal with
  | H : ?a = ?b :> int |- _ =>
    first [ is_var a; subst a | is_var b; subst b
          | let v := eval vm_compute in (PrimInt63.eqb a b) in
            lazymatch v with
            | true => clear H
            | false =>
              exfalso; let E := fresh in
              assert (E := f_equal (fun z => PrimInt63.eqb z b) H); vm_compute in E;
              discriminate E
            end ]
  end.

(** Inverts the compatibility of encodings, field by field *)
Ltac oc_inv :=
  repeat match goal with
  | H : ocompat (VInt _) (VInt _) |- _ => inversion H; clear H; subst
  | H : ocompat (VInt _) (VBlock _ _) |- _ => inversion H
  | H : ocompat (VBlock _ _) (VInt _) |- _ => inversion H
  | H : ocompat (VBlock _ _) (VBlock _ _) |- _ => inversion H; clear H; subst
  | H : ocompat (VString _) (VString _) |- _ => inversion H; clear H; subst
  | H : ocompat (VDouble _) (VDouble _) |- _ => inversion H; clear H; subst
  | H : ocompat (VInt64 _) (VInt64 _) |- _ => inversion H; clear H; subst
  | H : Forall2 ocompat (_ :: _) _ |- _ => inversion H; clear H; subst
  | H : Forall2 ocompat [] _ |- _ => inversion H; clear H; subst
  end; int_eq.

Lemma enc_int_inj : oinj enc_int.
Proof. intros x y C. unfold enc_int in C. oc_inv. reflexivity. Qed.

Lemma enc_bool_inj : oinj enc_bool.
Proof. intros [] [] C; unfold enc_bool in C; oc_inv; reflexivity. Qed.

Lemma enc_string_inj : oinj enc_string.
Proof.
  intros x y C. unfold enc_string in C. inversion C.
  rewrite <- (of_to_list x), <- (of_to_list y). f_equal. congruence.
Qed.

Lemma enc_option_inj {A} (f : A -> oval) : oinj f -> oinj (enc_option f).
Proof. intros I [x|] [y|] C; cbn in C; oc_inv; unfold oinj in *; f_equal; eauto. Qed.

Lemma enc_pair_inj {A B} (f : A -> oval) (g : B -> oval) :
  oinj f -> oinj g -> oinj (enc_pair f g).
Proof. intros I J [a b] [c e] C; unfold enc_pair in C; cbn in C; oc_inv; unfold oinj in *; f_equal; eauto. Qed.

Lemma enc_list_inj {A} (f : A -> oval) : oinj f -> oinj (enc_list f).
Proof.
  intros I l. induction l as [|x l IH]; intros [|y l'] C; cbn in C; oc_inv; unfold oinj in *; f_equal; eauto.
Qed.

Lemma Forall2_map_inj {A} (f : A -> oval) (P : A -> Prop) l l' :
  (forall x, In x l -> forall y, ocompat (f x) (f y) -> x = y) ->
  Forall2 ocompat (map f l) (map f l') -> l = l'.
Proof.
  revert l'. induction l as [|x l IH]; intros [|y l'] I F; inversion F; subst; f_equal.
  - apply I; [left; reflexivity|assumption].
  - apply IH; [intros; apply I; [right|]; assumption|assumption].
Qed.

Lemma enc_array_inj {A} (f : A -> oval) : oinj f -> oinj (enc_array f).
Proof.
  intros I l l' C. unfold enc_array in C. inversion C; subst.
  apply (Forall2_map_inj f (fun _ => True)); [intros; apply I; assumption|assumption].
Qed.

Lemma enc_set_inj {A} (f : A -> oval) : oinj f -> oinj (enc_set f).
Proof.
  intros I s. induction s as [|l IHl v r IHr]; intros [|l' v' r'] C; cbn in C; oc_inv;
    unfold oinj in *; f_equal; eauto.
Qed.

Lemma enc_map_inj {K V} (f : K -> oval) (g : V -> oval) :
  oinj f -> oinj g -> oinj (enc_map f g).
Proof.
  intros I J m. induction m as [|l IHl k v r IHr]; intros [|l' k' v' r'] C; cbn in C; oc_inv;
    unfold oinj in *; f_equal; eauto.
Qed.

(** *** The kernel's values *)

(** The cached hashes are computed from the rest of the values, and are not unfolded *)
Local Arguments level_hash : simpl never.
Local Arguments kername_hash : simpl never.

Lemma enc_id_inj : oinj enc_id.
Proof. exact enc_string_inj. Qed.

Lemma enc_dirpath_inj : oinj enc_dirpath.
Proof. apply enc_list_inj, enc_id_inj. Qed.

Create HintDb inj discriminated.
#[local] Hint Resolve enc_int_inj enc_bool_inj enc_string_inj enc_option_inj enc_pair_inj
  enc_list_inj enc_array_inj enc_set_inj enc_map_inj enc_id_inj enc_dirpath_inj : inj.

(** Uses the injectivity of the encodings of the fields *)
Ltac inj_use :=
  repeat match goal with
  | H : ocompat (?f ?a) (?f ?b) |- _ =>
    let I := fresh "I" in
    assert (I : oinj f) by (eauto with inj); apply I in H; clear I; subst
  end.

Ltac inj_tac enc :=
  intros x y C; destruct x, y; unfold enc in C; cbn in C; oc_inv; inj_use; try reflexivity.

Lemma enc_name_inj : oinj enc_name.
Proof. inj_tac enc_name. Qed.
#[local] Hint Resolve enc_name_inj : inj.

Lemma enc_uid_inj : oinj enc_uid.
Proof. inj_tac enc_uid. Qed.
#[local] Hint Resolve enc_uid_inj : inj.

Lemma enc_modpath_inj : oinj enc_modpath.
Proof.
  intros x. induction x as [dp|u|mp IH l]; intros [dp'|u'|mp' l'] C; cbn in C; oc_inv; inj_use;
    try reflexivity.
  f_equal. apply IH. assumption.
Qed.
#[local] Hint Resolve enc_modpath_inj : inj.

Lemma enc_kername_inj : oinj enc_kername.
Proof. inj_tac enc_kername. Qed.
#[local] Hint Resolve enc_kername_inj : inj.

Lemma enc_kerpair_inj : oinj enc_kerpair.
Proof. inj_tac enc_kerpair. Qed.
#[local] Hint Resolve enc_kerpair_inj : inj.

Lemma enc_inductive_inj : oinj enc_inductive.
Proof. apply enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_inductive_inj : inj.

Lemma enc_constructor_inj : oinj enc_constructor.
Proof. apply enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_constructor_inj : inj.

Lemma enc_level_inj : oinj enc_level.
Proof. inj_tac enc_level. Qed.
#[local] Hint Resolve enc_level_inj : inj.

Lemma enc_universe_inj : oinj enc_universe.
Proof. apply enc_list_inj, enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_universe_inj : inj.

Lemma enc_qvar_inj : oinj enc_qvar.
Proof.
  intros x y C; destruct x, y; unfold enc_qvar, enc_pair in C; cbn in C; oc_inv; inj_use;
    reflexivity.
Qed.
#[local] Hint Resolve enc_qvar_inj : inj.

Lemma enc_constant_quality_inj : oinj enc_constant_quality.
Proof. inj_tac enc_constant_quality. Qed.
#[local] Hint Resolve enc_constant_quality_inj : inj.

Lemma enc_quality_inj : oinj enc_quality.
Proof. inj_tac enc_quality. Qed.
#[local] Hint Resolve enc_quality_inj : inj.

Lemma enc_instance_inj : oinj enc_instance.
Proof. apply enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_instance_inj : inj.

Lemma enc_constraint_type_inj : oinj enc_constraint_type.
Proof. inj_tac enc_constraint_type. Qed.
#[local] Hint Resolve enc_constraint_type_inj : inj.

Lemma enc_univ_constraint_inj : oinj enc_univ_constraint.
Proof.
  intros [[l k] r] [[l' k'] r'] C. unfold enc_univ_constraint in C. cbn in C. oc_inv. inj_use.
  reflexivity.
Qed.
#[local] Hint Resolve enc_univ_constraint_inj : inj.

Lemma enc_constraints_inj : oinj enc_constraints.
Proof. apply enc_set_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_constraints_inj : inj.

Lemma enc_abstract_context_inj : oinj enc_abstract_context.
Proof.
  intros [a b] [a' b'] C. unfold enc_abstract_context in C. cbn in C. oc_inv. inj_use.
  reflexivity.
Qed.
#[local] Hint Resolve enc_abstract_context_inj : inj.

Lemma enc_sort_inj : oinj enc_sort.
Proof. inj_tac enc_sort. Qed.
#[local] Hint Resolve enc_sort_inj : inj.

Lemma enc_relevance_inj : oinj enc_relevance.
Proof. inj_tac enc_relevance. Qed.
#[local] Hint Resolve enc_relevance_inj : inj.

Lemma enc_binder_annot_inj {A} (f : A -> oval) : oinj f -> oinj (enc_binder_annot f).
Proof. intros I. apply enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_binder_annot_inj : inj.

Lemma enc_annots_inj : oinj enc_annots.
Proof. apply enc_array_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_annots_inj : inj.

Lemma enc_cast_kind_inj : oinj enc_cast_kind.
Proof. inj_tac enc_cast_kind. Qed.
#[local] Hint Resolve enc_cast_kind_inj : inj.

Lemma enc_case_style_inj : oinj enc_case_style.
Proof. inj_tac enc_case_style. Qed.
#[local] Hint Resolve enc_case_style_inj : inj.

Lemma enc_case_info_inj : oinj enc_case_info.
Proof. inj_tac enc_case_info. Qed.
#[local] Hint Resolve enc_case_info_inj : inj.

Lemma enc_projection_repr_inj : oinj enc_projection_repr.
Proof. inj_tac enc_projection_repr. Qed.
#[local] Hint Resolve enc_projection_repr_inj : inj.

Lemma enc_projection_inj : oinj enc_projection.
Proof. apply enc_pair_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_projection_inj : inj.

(** **** Terms, by induction on the depth of their encoding *)

Lemma odepth_fields_le t fs n :
  (odepth (VBlock t fs) <= n)%nat -> Forall (fun v => odepth v < n)%nat fs.
Proof.
  intros B. apply Forall_forall. intros v I. pose proof (odepth_field t fs v I). lia.
Qed.

(** The bounds of the fields of the blocks in the hypotheses *)
Ltac bounds :=
  repeat match goal with
  | B : (odepth (VBlock _ _) < S ?n)%nat |- _ =>
    apply (fun H => odepth_fields_le _ _ n (proj1 (Nat.lt_succ_r _ _) H)) in B
  | B : (odepth (VBlock _ _) < ?n)%nat |- _ => apply odepth_fields in B
  | B : Forall _ (_ :: _) |- _ => inversion B; clear B; subst
  | B : Forall _ [] |- _ => clear B
  end.

Lemma odepth_map_elem {A} (f : A -> oval) l a t :
  In a l -> (odepth (f a) < odepth (VBlock t (map f l)))%nat.
Proof. intros I. apply odepth_field, in_map, I. Qed.

Lemma enc_constr_inj_aux n :
  forall x y, (odepth (enc_constr x) < n)%nat -> ocompat (enc_constr x) (enc_constr y) -> x = y.
Proof.
  induction n as [|n IH]; intros x y B C; [lia|].
  assert (IHl : forall l l', (odepth (enc_array enc_constr l) < n)%nat ->
            ocompat (enc_array enc_constr l) (enc_array enc_constr l') -> l = l').
  { intros l l' Bl Cl. unfold enc_array in Bl, Cl. inversion Cl; subst.
    apply (Forall2_map_inj enc_constr (fun _ => True)); [|assumption].
    intros a Ia b Cab. apply IH; [|exact Cab].
    pose proof (odepth_map_elem enc_constr l a 0 Ia). lia. }
  assert (IHb : forall l l',
            let g := fun br : list (binder_annot name) * constr =>
                       VBlock 0 [enc_annots (fst br); enc_constr (snd br)] in
            (odepth (enc_array g l) < n)%nat -> ocompat (enc_array g l) (enc_array g l') -> l = l').
  { intros l l' g Bl Cl. unfold enc_array in Bl, Cl. inversion Cl; subst.
    apply (Forall2_map_inj g (fun _ => True)); [|assumption].
    intros [nas c] Ia [nas' c'] Cab. pose proof (odepth_map_elem g l _ 0 Ia) as Be.
    assert (odepth (enc_constr c) < odepth (g (nas, c)))%nat
      by (unfold g; cbn [fst snd]; apply odepth_field; simpl; auto).
    unfold g in Cab. cbn in Cab. oc_inv. inj_use.
    f_equal. apply IH; [|assumption]. lia. }
  destruct x as [| | | | | | | | | | | ci u params [nas p] r iv c brs| | | | | | | ];
    destruct y as [| | | | | | | | | | | ci' u' params' [nas' p'] r' iv' c' brs'| | | | | | | ];
    cbn [enc_constr] in B, C; oc_inv; bounds;
    repeat match goal with
    | H : ocompat (enc_constr ?a) (enc_constr ?b) |- _ => apply IH in H; [subst|assumption]
    | H : ocompat (enc_array enc_constr ?a) (enc_array enc_constr ?b) |- _ =>
      apply IHl in H; [subst|assumption]
    | H : ocompat (enc_array _ ?a) (enc_array _ ?b) |- _ => apply IHb in H; [subst|assumption]
    | H : ocompat (enc_option (enc_array enc_constr) ?a) (enc_option _ ?b) |- _ =>
      destruct a, b; cbn [enc_option] in *; oc_inv; bounds
    | H : Forall2 ocompat (map enc_constr ?a) (map enc_constr ?b) |- _ =>
      apply (Forall2_map_inj enc_constr (fun _ => True)) in H;
        [subst|intros ? ? ? ?; apply IH; [|assumption];
               eapply Nat.lt_trans; [eapply (odepth_map_elem enc_constr _ _ 0); eassumption|];
               assumption]
    end;
    inj_use; try reflexivity.
Qed.

Lemma enc_constr_inj : oinj enc_constr.
Proof. intros x y C. exact (enc_constr_inj_aux (S (odepth (enc_constr x))) x y (Nat.lt_succ_diag_r _) C). Qed.
#[local] Hint Resolve enc_constr_inj : inj.

Lemma enc_univ_abstracted_inj {A} (f : A -> oval) : oinj f -> oinj (enc_univ_abstracted f).
Proof.
  intros I [a c] [a' c'] C. unfold enc_univ_abstracted in C. cbn in C. oc_inv. inj_use.
  reflexivity.
Qed.
#[local] Hint Resolve enc_univ_abstracted_inj : inj.

Lemma enc_delta_hint_inj : oinj enc_delta_hint.
Proof. inj_tac enc_delta_hint. Qed.
#[local] Hint Resolve enc_delta_hint_inj : inj.

Lemma enc_hmap_inj {K V} (f : K -> oval) (g : V -> oval) : oinj f -> oinj g -> oinj (enc_hmap f g).
Proof. intros I J. apply enc_map_inj; eauto with inj. Qed.
#[local] Hint Resolve enc_hmap_inj : inj.

Lemma enc_delta_resolver_inj : oinj enc_delta_resolver.
Proof. inj_tac enc_delta_resolver. Qed.
#[local] Hint Resolve enc_delta_resolver_inj : inj.

(** ** Completeness *)

Section Complete.

  Context (h : heap).

  Notation M := (aget h).

  (** *** The representation, as the decoders see the data *)

  Lemma rep_int_inv d i : rep M d (VInt i) -> d = DInt i.
  Proof. intros R. inversion R. reflexivity. Qed.

  Lemma rep_block_inv d tag vs :
    rep M d (VBlock tag vs) -> exists fs, block h d = Some (tag, fs) /\ Forall2 (rep M) fs vs.
  Proof.
    intros R. inversion R; subst.
    - exists []. split; [reflexivity|constructor].
    - match goal with G : aget h ?p = Some (OBlock _ _) |- _ =>
        unfold aget in G; destruct (get h p) as [[t' fs'|ss|z|z]|] eqn:E; cbn in G;
        try discriminate; injection G as <- <- end.
      eexists. split; [cbn; rewrite E; reflexivity|eassumption].
  Qed.

  Lemma fields_of_block d tag fs : block h d = Some (tag, fs) -> fields h tag d = Some fs.
  Proof. intros B. unfold fields. rewrite B, eqb_refl. reflexivity. Qed.

  Lemma rep_fields_inv d tag vs :
    rep M d (VBlock tag vs) -> exists fs, fields h tag d = Some fs /\ Forall2 (rep M) fs vs.
  Proof.
    intros R. destruct (rep_block_inv d tag vs R) as (fs & B & F).
    exists fs. split; [apply fields_of_block, B|exact F].
  Qed.

  Lemma rep_tuple_inv d vs :
    rep M d (VBlock 0 vs) ->
    exists fs, tuple h (List.length vs) d = Some fs /\ Forall2 (rep M) fs vs.
  Proof.
    intros R. destruct (rep_fields_inv d 0 vs R) as (fs & B & F).
    exists fs. split; [|exact F]. unfold tuple. rewrite B.
    rewrite (Forall2_length F), Nat.eqb_refl. reflexivity.
  Qed.

  (** A block of size at least 1 is not an integer *)
  Lemma rep_ptr_inv d tag v vs :
    rep M d (VBlock tag (v :: vs)) ->
    exists p fs, d = DPtr p /\ get h p = Some (OBlock tag fs) /\ Forall2 (rep M) fs (v :: vs).
  Proof.
    intros R. inversion R; subst.
    match goal with G : aget h ?p = Some (OBlock _ _) |- _ =>
      unfold aget in G; destruct (get h p) as [[t' fs'|ss|z|z]|] eqn:E; cbn in G;
      try discriminate; injection G as <- <- end.
    eexists _, _. split; [reflexivity|split; [eassumption|eassumption]].
  Qed.

  Lemma to_list_cat s t :
    (Z.of_nat (List.length (to_list s ++ to_list t)) <= to_Z max_length)%Z ->
    to_list (cat s t) = to_list s ++ to_list t.
  Proof.
    intros L. rewrite cat_spec, firstn_all2; [reflexivity|].
    rewrite length_app in *. apply Nat2Z.inj_le. rewrite Z2Nat.id by apply to_Z_bounded. exact L.
  Qed.

  Lemma cat_chunks_complete ss acc s :
    to_list acc ++ chunks_view ss = to_list s -> cat_chunks ss acc = Some s.
  Proof.
    revert acc. induction ss as [|s' ss IH]; intros acc E; cbn.
    - rewrite chunks_view_nil, app_nil_r in E. f_equal.
      rewrite <- (of_to_list acc), <- (of_to_list s), E. reflexivity.
    - rewrite chunks_view_cons in E.
      pose proof (to_list_length s) as Ls.
      assert (Lc : (Z.of_nat (List.length (to_list acc ++ to_list s')) <= to_Z max_length)%Z).
      { rewrite <- E, app_assoc, length_app in Ls.
        apply Nat2Z.inj_le in Ls. rewrite Z2Nat.id in Ls by apply to_Z_bounded. lia. }
      assert (Le : (length acc + length s' <=? max_length) = true).
      { apply leb_spec. rewrite length_app in Lc.
        rewrite <- (length_spec acc), <- (length_spec s'), Nat2Z.inj_add in Lc.
        rewrite <- !to_Z_nat in Lc.
        pose proof (length_bound acc). pose proof (length_bound s'). pose proof max_length_small.
        pose proof (to_Z_bounded (length acc)). pose proof (to_Z_bounded (length s')).
        rewrite add_spec, Z.mod_small; [lia|]. unfold wB, digits; simpl Z.of_nat; lia. }
      rewrite Le. apply IH. rewrite to_list_cat by exact Lc. rewrite <- app_assoc. exact E.
  Qed.

  Lemma rep_string_inv d s :
    rep M d (VString s) -> exists p ss, d = DPtr p /\ get h p = Some (OString ss) /\ chunks_view ss = s.
  Proof.
    intros R. inversion R; subst.
    match goal with G : aget h ?p = Some (OString _) |- _ =>
      unfold aget in G; destruct (get h p) as [[t' fs'|ss|z|z]|] eqn:E; cbn in G;
      try discriminate; injection G as <- end.
    eexists _, _. split; [reflexivity|split; [eassumption|reflexivity]].
  Qed.

  Section Fuel.

  Context (fuel : nat).

  (** A decoder is complete when it decodes every value whose encoding the data
      represents, and that is not deeper than the fuel *)
  Definition ocomplete {A} (enc : A -> oval) (dec : data -> option A) : Prop :=
    forall x d, rep M d (enc x) -> (odepth (enc x) < fuel)%nat -> dec d = Some x.

  Lemma dec_int_complete : ocomplete enc_int dec_int.
  Proof. intros x d R _. rewrite (rep_int_inv _ _ R). reflexivity. Qed.

  Lemma dec_bool_complete : ocomplete enc_bool dec_bool.
  Proof. intros [] d R _; rewrite (rep_int_inv _ _ R); reflexivity. Qed.

  Lemma dec_unit_complete : ocomplete (fun _ => enc_unit) dec_unit.
  Proof. intros [] d R _; rewrite (rep_int_inv _ _ R); reflexivity. Qed.

  Lemma dec_string_complete : ocomplete enc_string (dec_string h).
  Proof.
    intros s d R _. destruct (rep_string_inv d _ R) as (p & ss & -> & G & E).
    cbn. rewrite G. apply cat_chunks_complete. exact E.
  Qed.

  Lemma dec_option_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec -> ocomplete (enc_option enc) (dec_option h dec).
  Proof.
    intros C [x|] d R B; cbn in R.
    - destruct (rep_ptr_inv d _ _ _ R) as (p & fs & -> & G & F).
      inversion F as [|dx vx ? ? Rx F']; subst. inversion F'; subst.
      cbn. unfold fields, block. rewrite G, eqb_refl.
      rewrite (C x dx Rx); [reflexivity|].
      pose proof (odepth_field 0 [enc x] (enc x) ltac:(left; reflexivity)).
      cbn in *; lia.
    - rewrite (rep_int_inv _ _ R). reflexivity.
  Qed.

  (** *** The tactics *)

  (** Inverts the representation of the encodings in the hypotheses, as far as they are
      unfolded, and their bounds *)
  Ltac rinv :=
    repeat match goal with
    | R : rep _ ?d (VInt _) |- _ => apply rep_int_inv in R; subst d
    | R : rep _ ?d (VBlock _ (_ :: _)) |- _ =>
      let p := fresh "p" in let fs := fresh "fs" in let G := fresh "G" in
      let F := fresh "F" in
      destruct (rep_ptr_inv _ _ _ _ R) as (p & fs & -> & G & F); clear R
    | F : Forall2 (rep _) _ (_ :: _) |- _ => inversion F; clear F; subst
    | F : Forall2 (rep _) _ [] |- _ => inversion F; clear F; subst
    | B : (odepth (VBlock _ _) < _)%nat |- _ => apply odepth_fields in B
    | B : Forall _ (_ :: _) |- _ => inversion B; clear B; subst
    | B : Forall _ [] |- _ => clear B
    end.

  (** Rewrites the objects of the heap in the goal *)
  Ltac heap :=
    repeat (match goal with G : get h ?p = _ |- context [get h ?p] => rewrite G end; cbn).

  Create HintDb complete discriminated.

  Ltac use_ocomplete :=
    match goal with
    | R : rep _ ?d (?enc ?x), B : (odepth (?enc ?x) < fuel)%nat |- context [?dec ?d] =>
      let C := fresh "C" in
      assert (C : ocomplete enc dec) by (eauto with complete);
      rewrite (C x d R B); clear C; cbn
    end.

  Ltac ostart U :=
    intros x d R B; unfold U; rinv; unfold tuple, fields, block; cbn; heap;
    repeat use_ocomplete; try reflexivity.

  (** *** Pairs, arrays, lists, sets, maps *)

  Lemma dec_pair_complete {A B} (f : A -> oval) (g : B -> oval) da db :
    ocomplete f da -> ocomplete g db -> ocomplete (enc_pair f g) (dec_pair h da db).
  Proof.
    intros Ca Cb [a b] d R Bd. unfold enc_pair in R, Bd. cbn in R, Bd.
    unfold dec_pair. rinv. unfold fields, block. cbn. heap.
    repeat use_ocomplete. reflexivity.
  Qed.

  Lemma mapO_aux_complete {A B} (f : A -> option B) l acc r :
    Forall2 (fun a b => f a = Some b) l r -> mapO_aux f l acc = Some (rev acc ++ r).
  Proof.
    intros F. revert acc. induction F as [|a b l r E F IH]; intros acc; cbn.
    - rewrite app_nil_r. reflexivity.
    - rewrite E, IH. cbn. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma dec_array_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec -> ocomplete (enc_array enc) (dec_array h dec).
  Proof.
    intros C l d R B. unfold enc_array in R, B. unfold dec_array.
    destruct (rep_fields_inv d 0 _ R) as (fs & Fd & F). rewrite Fd. cbn.
    unfold mapO. rewrite (mapO_aux_complete dec fs [] l); [reflexivity|].
    apply odepth_fields in B. clear R Fd.
    revert l F B. induction fs as [|d' fs IH]; intros [|x l] F B; inversion F; subst;
      constructor; inversion B; subst.
    - apply C; assumption.
    - apply IH; assumption.
  Qed.

  Lemma dec_list_aux_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec ->
    forall l n d acc, rep M d (enc_list enc l) -> (odepth (enc_list enc l) < fuel)%nat ->
      (odepth (enc_list enc l) <= n)%nat ->
      dec_list_aux h dec n d acc = Some (rev acc ++ l).
  Proof.
    intros C l. induction l as [|x l IH]; intros n d acc R B N; cbn in R, B, N.
    - rewrite (rep_int_inv _ _ R). destruct n; cbn; rewrite app_nil_r; reflexivity.
    - destruct n as [|n].
      { pose proof (odepth_field 0 [enc x; enc_list enc l] (enc x) ltac:(simpl; auto)). lia. }
      pose proof (odepth_field 0 [enc x; enc_list enc l] (enc_list enc l) ltac:(simpl; auto)).
      rinv. cbn. unfold fields, block. heap.
      rewrite (C x); try assumption. rewrite (IH n); [|assumption|assumption|lia].
      cbn. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma dec_list_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec -> ocomplete (enc_list enc) (dec_list h dec fuel).
  Proof.
    intros C l d R B. unfold dec_list. rewrite (dec_list_aux_complete enc dec C l fuel d []);
      [reflexivity|assumption|assumption|lia].
  Qed.

  Lemma dec_set_aux_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec ->
    forall s n d, rep M d (enc_set enc s) -> (odepth (enc_set enc s) < fuel)%nat ->
      (odepth (enc_set enc s) <= n)%nat -> dec_set h dec n d = Some s.
  Proof.
    intros C s. induction s as [|l IHl v r IHr]; intros n d R B N; cbn in R, B, N.
    - rewrite (rep_int_inv _ _ R). destruct n; reflexivity.
    - destruct n as [|n];
        [match type of N with (odepth (VBlock ?t (?v :: ?vs)) <= _)%nat =>
           pose proof (odepth_pos t v vs); lia end|].
      assert (Nf := odepth_fields_le _ _ (S n) N).
      rinv. cbn. unfold fields, block. heap.
      rewrite (IHl n), (C v), (IHr n); try reflexivity; try assumption; lia.
  Qed.

  Lemma dec_set_complete {A} (enc : A -> oval) dec :
    ocomplete enc dec -> ocomplete (enc_set enc) (dec_set h dec fuel).
  Proof. intros C s d R B. apply (dec_set_aux_complete enc); try assumption; lia. Qed.

  Lemma dec_map_aux_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ocomplete g dg ->
    forall m n d, rep M d (enc_map f g m) -> (odepth (enc_map f g m) < fuel)%nat ->
      (odepth (enc_map f g m) <= n)%nat -> dec_map h df dg n d = Some m.
  Proof.
    intros Cf Cg m. induction m as [|l IHl k v r IHr]; intros n d R B N; cbn in R, B, N.
    - rewrite (rep_int_inv _ _ R). destruct n; reflexivity.
    - destruct n as [|n];
        [match type of N with (odepth (VBlock ?t (?v :: ?vs)) <= _)%nat =>
           pose proof (odepth_pos t v vs); lia end|].
      assert (Nf := odepth_fields_le _ _ (S n) N).
      rinv. cbn. unfold fields, block. heap.
      rewrite (IHl n), (Cf k), (Cg v), (IHr n); try reflexivity; try assumption; lia.
  Qed.

  Lemma dec_map_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ocomplete g dg -> ocomplete (enc_map f g) (dec_map h df dg fuel).
  Proof. intros Cf Cg m d R B. apply (dec_map_aux_complete f g); try assumption; lia. Qed.

  #[local] Hint Resolve dec_int_complete dec_bool_complete dec_unit_complete dec_string_complete
    dec_option_complete dec_pair_complete dec_array_complete dec_list_complete
    dec_set_complete dec_map_complete : complete.

  (** *** Names *)

  Ltac ofinish :=
    unfold enc_unit in *; rinv; unfold tuple, fields, block; cbn; heap; repeat use_ocomplete;
    try rewrite eqb_refl; try reflexivity.

  Ltac ocase enc dec := intros x d R B; destruct x; unfold enc in R, B; cbn in R, B;
    unfold dec; ofinish.

  Lemma dec_id_complete : ocomplete enc_id (dec_id h).
  Proof. exact dec_string_complete. Qed.
  #[local] Hint Resolve dec_id_complete : complete.

  Lemma dec_dirpath_complete : ocomplete enc_dirpath (dec_dirpath h fuel).
  Proof. apply dec_list_complete, dec_id_complete. Qed.
  #[local] Hint Resolve dec_dirpath_complete : complete.

  Lemma dec_name_complete : ocomplete enc_name (dec_name h).
  Proof. ocase enc_name dec_name. Qed.
  #[local] Hint Resolve dec_name_complete : complete.

  Lemma dec_uid_complete : ocomplete enc_uid (dec_uid h fuel).
  Proof. ocase enc_uid dec_uid. Qed.
  #[local] Hint Resolve dec_uid_complete : complete.

  Lemma dec_modpath_aux_complete mp : forall n d,
    rep M d (enc_modpath mp) -> (odepth (enc_modpath mp) < fuel)%nat ->
    (odepth (enc_modpath mp) < n)%nat -> dec_modpath_aux h fuel n d = Some mp.
  Proof.
    induction mp as [dp|u|mp IH l]; intros [|n] d R B N; cbn in R, B, N;
      try (match type of N with (odepth (VBlock ?t (?v :: ?vs)) < 0)%nat => lia end).
    all: cbn [dec_modpath_aux]; assert (Nf := odepth_fields_le _ _ n (proj1 (Nat.lt_succ_r _ _) N)).
    all: ofinish.
    rewrite (IH n); [reflexivity|assumption|assumption|assumption].
  Qed.

  Lemma dec_modpath_complete : ocomplete enc_modpath (dec_modpath h fuel).
  Proof. intros mp d R B. apply dec_modpath_aux_complete; assumption. Qed.
  #[local] Hint Resolve dec_modpath_complete : complete.

  Lemma dec_kername_complete : ocomplete enc_kername (dec_kername h fuel).
  Proof. ocase enc_kername dec_kername. Qed.
  #[local] Hint Resolve dec_kername_complete : complete.

  Lemma dec_kerpair_complete : ocomplete enc_kerpair (dec_kerpair h fuel).
  Proof. ocase enc_kerpair dec_kerpair. Qed.
  #[local] Hint Resolve dec_kerpair_complete : complete.

  Lemma dec_inductive_complete : ocomplete enc_inductive (dec_inductive h fuel).
  Proof. apply dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_inductive_complete : complete.

  Lemma dec_constructor_complete : ocomplete enc_constructor (dec_constructor h fuel).
  Proof. apply dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_constructor_complete : complete.

  (** *** Universes and sorts *)

  Lemma dec_level_complete : ocomplete enc_level (dec_level h fuel).
  Proof. intros x d R B; destruct x; unfold enc_level in R, B; cbn in R, B;
    unfold dec_level, dec_raw_level; ofinish. Qed.
  #[local] Hint Resolve dec_level_complete : complete.

  Lemma dec_universe_complete : ocomplete enc_universe (dec_universe h fuel).
  Proof. apply dec_list_complete, dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_universe_complete : complete.

  Lemma dec_qvar_complete : ocomplete enc_qvar (dec_qvar h fuel).
  Proof. ocase enc_qvar dec_qvar. Qed.
  #[local] Hint Resolve dec_qvar_complete : complete.

  Lemma dec_constant_quality_complete : ocomplete enc_constant_quality dec_constant_quality.
  Proof. ocase enc_constant_quality dec_constant_quality. Qed.
  #[local] Hint Resolve dec_constant_quality_complete : complete.

  Lemma dec_quality_complete : ocomplete enc_quality (dec_quality h fuel).
  Proof. ocase enc_quality dec_quality. Qed.
  #[local] Hint Resolve dec_quality_complete : complete.

  Lemma dec_instance_complete : ocomplete enc_instance (dec_instance h fuel).
  Proof. apply dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_instance_complete : complete.

  Lemma dec_constraint_type_complete : ocomplete enc_constraint_type dec_constraint_type.
  Proof. ocase enc_constraint_type dec_constraint_type. Qed.
  #[local] Hint Resolve dec_constraint_type_complete : complete.

  Lemma dec_univ_constraint_complete : ocomplete enc_univ_constraint (dec_univ_constraint h fuel).
  Proof.
    intros [[l k] r] d R B. unfold enc_univ_constraint in R, B. cbn in R, B.
    unfold dec_univ_constraint. ofinish.
  Qed.
  #[local] Hint Resolve dec_univ_constraint_complete : complete.

  Lemma dec_constraints_complete : ocomplete enc_constraints (dec_constraints h fuel).
  Proof. apply dec_set_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_constraints_complete : complete.

  Lemma dec_abstract_context_complete :
    ocomplete enc_abstract_context (dec_abstract_context h fuel).
  Proof.
    intros [a c] d R B. unfold enc_abstract_context in R, B. cbn in R, B.
    unfold dec_abstract_context. ofinish.
  Qed.
  #[local] Hint Resolve dec_abstract_context_complete : complete.

  Lemma dec_context_set_complete : ocomplete enc_context_set (dec_context_set h fuel).
  Proof.
    intros [a c] d R B. unfold enc_context_set in R, B. cbn in R, B.
    unfold dec_context_set. ofinish.
  Qed.
  #[local] Hint Resolve dec_context_set_complete : complete.

  Lemma dec_sort_complete : ocomplete enc_sort (dec_sort h fuel).
  Proof. ocase enc_sort dec_sort. Qed.
  #[local] Hint Resolve dec_sort_complete : complete.

  Lemma dec_relevance_complete : ocomplete enc_relevance (dec_relevance h fuel).
  Proof. ocase enc_relevance dec_relevance. Qed.
  #[local] Hint Resolve dec_relevance_complete : complete.

  Lemma dec_binder_annot_complete {A} (f : A -> oval) dec :
    ocomplete f dec -> ocomplete (enc_binder_annot f) (dec_binder_annot h fuel dec).
  Proof. intros C. apply dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_binder_annot_complete : complete.

  Lemma dec_annots_complete : ocomplete enc_annots (dec_annots h fuel).
  Proof. apply dec_array_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_annots_complete : complete.

  (** *** The other parts of terms *)

  Lemma dec_cast_kind_complete : ocomplete enc_cast_kind dec_cast_kind.
  Proof. ocase enc_cast_kind dec_cast_kind. Qed.
  #[local] Hint Resolve dec_cast_kind_complete : complete.

  Lemma dec_case_style_complete : ocomplete enc_case_style dec_case_style.
  Proof. ocase enc_case_style dec_case_style. Qed.
  #[local] Hint Resolve dec_case_style_complete : complete.

  Lemma dec_case_info_complete : ocomplete enc_case_info (dec_case_info h fuel).
  Proof. ocase enc_case_info dec_case_info. Qed.
  #[local] Hint Resolve dec_case_info_complete : complete.

  Lemma dec_projection_repr_complete : ocomplete enc_projection_repr (dec_projection_repr h fuel).
  Proof. ocase enc_projection_repr dec_projection_repr. Qed.
  #[local] Hint Resolve dec_projection_repr_complete : complete.

  Lemma dec_projection_complete : ocomplete enc_projection (dec_projection h fuel).
  Proof. apply dec_pair_complete; eauto with complete. Qed.
  #[local] Hint Resolve dec_projection_complete : complete.

  (** *** The other option-valued parts *)

  Lemma dec_hmap_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ocomplete g dg -> ocomplete (enc_hmap f g) (dec_hmap h fuel df dg).
  Proof. intros Cf Cg. unfold enc_hmap, dec_hmap. eauto with complete. Qed.
  #[local] Hint Resolve dec_hmap_complete : complete.

  Lemma dec_delayed_universes_complete :
    ocomplete enc_delayed_universes (dec_delayed_universes h fuel).
  Proof. ocase enc_delayed_universes dec_delayed_universes. Qed.
  #[local] Hint Resolve dec_delayed_universes_complete : complete.

  Lemma dec_abstr_inst_info_complete : ocomplete enc_abstr_inst_info (dec_abstr_inst_info h fuel).
  Proof.
    intros [l i] d R B. unfold enc_abstr_inst_info in R, B. cbn in R, B.
    unfold dec_abstr_inst_info, dec_pair. ofinish.
  Qed.
  #[local] Hint Resolve dec_abstr_inst_info_complete : complete.

  Lemma dec_expand_info_complete : ocomplete enc_expand_info (dec_expand_info h fuel).
  Proof.
    intros [a b] d R B. unfold enc_expand_info in R, B. cbn in R, B.
    unfold dec_expand_info, dec_pair. ofinish.
  Qed.
  #[local] Hint Resolve dec_expand_info_complete : complete.

  Lemma dec_universes_complete : ocomplete enc_universes (dec_universes h fuel).
  Proof. ocase enc_universes dec_universes. Qed.
  #[local] Hint Resolve dec_universes_complete : complete.

  Lemma dec_conv_level_complete : ocomplete enc_conv_level (dec_conv_level h).
  Proof. ocase enc_conv_level dec_conv_level. Qed.
  #[local] Hint Resolve dec_conv_level_complete : complete.

  Lemma dec_pred_complete {A} (f : A -> oval) dec :
    ocomplete f dec -> ocomplete (enc_pred f) (dec_pred h fuel dec).
  Proof. intros C. unfold enc_pred, dec_pred. eauto with complete. Qed.
  #[local] Hint Resolve dec_pred_complete : complete.

  Lemma dec_oracle_complete : ocomplete enc_oracle (dec_oracle h fuel).
  Proof. ocase enc_oracle dec_oracle. Qed.
  #[local] Hint Resolve dec_oracle_complete : complete.

  Lemma dec_typing_flags_complete : ocomplete enc_typing_flags (dec_typing_flags h fuel).
  Proof. ocase enc_typing_flags dec_typing_flags. Qed.
  #[local] Hint Resolve dec_typing_flags_complete : complete.

  Lemma dec_squash_info_complete : ocomplete enc_squash_info (dec_squash_info h fuel).
  Proof. ocase enc_squash_info dec_squash_info. Qed.
  #[local] Hint Resolve dec_squash_info_complete : complete.

  Lemma dec_recursivity_kind_complete : ocomplete enc_recursivity_kind dec_recursivity_kind.
  Proof. ocase enc_recursivity_kind dec_recursivity_kind. Qed.
  #[local] Hint Resolve dec_recursivity_kind_complete : complete.

  Lemma dec_variance_complete : ocomplete enc_variance dec_variance.
  Proof. ocase enc_variance dec_variance. Qed.
  #[local] Hint Resolve dec_variance_complete : complete.

  Lemma dec_template_universes_complete :
    ocomplete enc_template_universes (dec_template_universes h fuel).
  Proof. ocase enc_template_universes dec_template_universes. Qed.
  #[local] Hint Resolve dec_template_universes_complete : complete.

  Lemma dec_vodigest_complete : ocomplete enc_vodigest (dec_vodigest h).
  Proof. intros x d R B. unfold enc_vodigest in R, B. unfold dec_vodigest. ofinish. Qed.
  #[local] Hint Resolve dec_vodigest_complete : complete.

  Lemma dec_deps_complete : ocomplete enc_deps (dec_deps h fuel).
  Proof. unfold enc_deps, dec_deps. eauto with complete. Qed.
  #[local] Hint Resolve dec_deps_complete : complete.

  (** The numbers of the registered primitives are in range *)
  Definition wf_retro_action (a : retro_action) : Prop :=
    match a with
    | Register_ind p _ => (p <? 6)%uint63 = true
    | Register_type p _ => (p <? 4)%uint63 = true
    end.

  Lemma dec_retro_action_complete a d :
    wf_retro_action a -> rep M d (enc_retro_action a) -> (odepth (enc_retro_action a) < fuel)%nat ->
    dec_retro_action h fuel d = Some a.
  Proof.
    intros W R B. destruct a; cbn in W, R, B; unfold dec_retro_action, dec_enum; ofinish;
      rewrite W; reflexivity.
  Qed.

  Lemma dec_double_complete : ocomplete VDouble (dec_double h).
  Proof.
    intros z d R _. inversion R; subst. unfold dec_double.
    match goal with G : aget h ?p = Some (ODouble _) |- _ =>
      unfold aget in G; destruct (get h p) as [[t' fs'|ss|z'|z']|] eqn:E; cbn in G;
      try discriminate; injection G as <- end.
    reflexivity.
  Qed.
  #[local] Hint Resolve dec_double_complete : complete.

  (** *** The decoders that thread the memo *)

  (** A decoder that threads the memo is complete below the depth [n] when it decodes
      every value represented, from any sound memo, and keeps it sound *)
  Definition ccomplete {A} (n : nat) (enc : A -> oval) (dec : data -> D A) : Prop :=
    forall x d m, rep M d (enc x) -> (odepth (enc x) < n)%nat -> minv h m ->
      exists m', dec d m = Some (x, m') /\ minv h m'.

  Create HintDb ccomplete discriminated.

  Lemma mapM_aux_complete {A B} (P : A -> B -> Prop) (f : A -> D B) l r acc m :
    Forall2 P l r ->
    (forall a x m, P a x -> minv h m -> exists m', f a m = Some (x, m') /\ minv h m') ->
    minv h m -> exists m', mapM_aux f l acc m = Some (rev acc ++ r, m') /\ minv h m'.
  Proof.
    intros F C. revert acc m. induction F as [|a x l r Pa F IH]; intros acc m I; cbn.
    - exists m. rewrite app_nil_r. split; [reflexivity|exact I].
    - unfold bind. destruct (C a x m Pa I) as (m1 & E & I1). rewrite E.
      destruct (IH (x :: acc) m1 I1) as (m2 & E2 & I2). exists m2. rewrite E2.
      cbn. rewrite <- app_assoc. split; [reflexivity|exact I2].
  Qed.

  Lemma mapM_complete {A} n (enc : A -> oval) (f : data -> D A) :
    ccomplete n enc f -> forall fs l m,
    Forall2 (fun a x => rep M a (enc x) /\ (odepth (enc x) < n)%nat) fs l -> minv h m ->
    exists m', mapM f fs m = Some (l, m') /\ minv h m'.
  Proof.
    intros C fs l m F I. unfold mapM.
    apply (mapM_aux_complete _ f fs l [] m F); [|exact I].
    intros a x m1 [R B] I1. exact (C x a m1 R B I1).
  Qed.

  Lemma rep_array_inv {A} (enc : A -> oval) d l n :
    rep M d (enc_array enc l) -> (odepth (enc_array enc l) <= n)%nat ->
    exists fs, fields h 0 d = Some fs /\
      Forall2 (fun a x => rep M a (enc x) /\ (odepth (enc x) < n)%nat) fs l.
  Proof.
    intros R B. unfold enc_array in R, B. destruct (rep_fields_inv d 0 _ R) as (fs & E & F).
    exists fs. split; [exact E|]. apply odepth_fields_le in B. clear R E.
    revert fs F B. induction l as [|x l IH]; intros fs F B; inversion F; subst; constructor.
    - inversion B; split; assumption.
    - inversion B; apply IH; assumption.
  Qed.

  Lemma dec_arrayM_complete {A} n (enc : A -> oval) f :
    ccomplete n enc f -> ccomplete n (enc_array enc) (dec_arrayM h f).
  Proof.
    intros C l d m R B I. destruct (rep_array_inv enc d l n R ltac:(lia)) as (fs & E & F).
    unfold dec_arrayM, bind, lift. rewrite E. exact (mapM_complete n enc f C fs l m F I).
  Qed.

  (** Uses the completeness of an option-valued decoder below a bound of the fuel *)
  Ltac use_oc :=
    match goal with
    | R : rep _ ?d (?enc ?x) |- context [?dec ?d] =>
      let C := fresh "C" in
      assert (C : ocomplete enc dec) by (eauto with complete);
      rewrite (C x d R) by lia; clear C; cbn
    end.

  (** Uses the completeness of a decoder that threads the memo *)
  Ltac use_cc :=
    match goal with
    | I : minv h ?m |- context [?dec ?d ?m] =>
      match goal with
      | R : rep _ d (?enc ?x), B : (odepth (?enc ?x) < ?n)%nat |- _ =>
        let C := fresh "C" in
        assert (C : ccomplete n enc dec) by (first [assumption|eauto with ccomplete complete]);
        let m' := fresh "m" in let E := fresh "E" in let I' := fresh "I" in
        destruct (C x d m R B I) as (m' & E & I'); clear C; rewrite E; cbn
      end
    end.

  (** Uses the completeness of a decoder on the fields of an array *)
  Ltac use_arr :=
    match goal with
    | R : rep _ ?d (enc_array ?enc ?l), B : (odepth (enc_array ?enc ?l) < ?n)%nat
      |- context [fields h 0 ?d] =>
      let fs := fresh "fs" in let Fe := fresh "Fe" in let Fa := fresh "Fa" in
      destruct (rep_array_inv enc d l n R (Nat.lt_le_incl _ _ B)) as (fs & Fe & Fa);
      rewrite Fe; cbn;
      match goal with
      | I : minv h ?m |- context [mapM ?f fs ?m] =>
        let C := fresh "C" in
        assert (C : ccomplete n enc f) by (first [assumption|eauto with ccomplete complete]);
        let m' := fresh "m" in let E := fresh "E" in let I' := fresh "I" in
        destruct (mapM_complete n enc f C fs l m Fa I) as (m' & E & I'); clear C; rewrite E;
        cbn
      end
    end.

  Ltac mfinish := eexists; split; [reflexivity|assumption].

  Lemma fields_ptr p t fs : get h p = Some (OBlock t fs) -> fields h t (DPtr p) = Some fs.
  Proof. intros G. unfold fields, block. rewrite G, eqb_refl. reflexivity. Qed.

  (** Rewrites the fields of the blocks of the heap in the goal *)
  Ltac hfields :=
    repeat (match goal with G : get h ?p = Some (OBlock ?t _) |- context [fields h ?t (DPtr ?p)] =>
      rewrite (fields_ptr _ _ _ G) end; cbn).

  #[local] Arguments fields : simpl never.

  (** **** Terms *)

  #[local] Arguments dec_constrs : simpl never.
  #[local] Arguments dec_ctx_body : simpl never.

  Section Node.

    Context (k : nat) (Hk : (k <= fuel)%nat) (dc : data -> D constr)
      (DC : ccomplete k enc_constr dc).

    Lemma ccomplete_lt {A} n (enc : A -> oval) dec :
      ccomplete k enc dec -> (n <= k)%nat -> ccomplete n enc dec.
    Proof. intros C N x d m R B I. apply C; [assumption|lia|assumption]. Qed.

    Lemma dec_constrs_complete : ccomplete k (enc_array enc_constr) (dec_constrs h dc).
    Proof.
      intros l d m R B I. destruct (rep_array_inv enc_constr d l k R ltac:(lia)) as (fs & E & F).
      unfold dec_constrs, bind, lift. rewrite E. exact (mapM_complete k enc_constr dc DC fs l m F I).
    Qed.

    Lemma dec_ctx_body_complete :
      ccomplete k (fun br => VBlock 0 [enc_annots (fst br); enc_constr (snd br)])
        (dec_ctx_body h fuel dc).
    Proof.
      intros [nas c] d m R B I. cbn [fst snd] in R, B.
      unfold dec_ctx_body, bind, lift, ret. rinv. unfold tuple, fields, block. cbn. heap.
      repeat (first [use_oc|use_cc]). mfinish.
    Qed.

    Lemma dec_constr_node_complete x d m :
      rep M d (enc_constr x) -> (odepth (enc_constr x) <= k)%nat -> minv h m ->
      exists p tag fs, d = DPtr p /\ get h p = Some (OBlock tag fs) /\
        exists m', dec_constr_node h fuel dc tag fs m = Some (x, m') /\ minv h m'.
    Proof.
      intros R B I. pose proof dec_constrs_complete as CS. pose proof dec_ctx_body_complete as CB.
      destruct x as [| | | | | | | | | | | ci u params [nas p] r [iv|] c brs| | | | | | | ];
        cbn [enc_constr enc_option] in R, B; apply odepth_fields_le in B; rinv.
      all: eexists _, _, _; split; [reflexivity|split; [eassumption|]].
      all: unfold dec_constr_node, dec_puniverses, dec_prec, dec_pair.
      all: try unfold dec_ctx_body at 1.
      all: unfold bind, lift, ret, fail, tuple; cbn; hfields; try rewrite eqb_refl; cbn.
      all: repeat (first [use_oc|use_cc|use_arr]).
      all: mfinish.
    Qed.

  End Node.

  (** A pointer in the memo is decoded as the term the memo maps it to: by the soundness
      of the memo, it represents that term, so that term is the one wanted *)
  Lemma dec_constr_aux_complete n : (n <= fuel)%nat -> ccomplete n enc_constr (dec_constr_aux h fuel n).
  Proof.
    induction n as [|n IH]; intros N x d m R B I; [lia|].
    destruct (dec_constr_node_complete n ltac:(lia) _ (IH ltac:(lia)) x d m R ltac:(lia) I)
      as (p & tag & fs & -> & G & m' & E & I').
    change (exists m'', match get (m_constr m) p with
            | Some c => Some (c, m)
            | None =>
              match get h p with
              | Some (OBlock tag fs) =>
                match dec_constr_node h fuel (dec_constr_aux h fuel n) tag fs m with
                | Some (c, m) => Some (c, mkMemo (set (m_constr m) p c) (m_delta m))
                | None => None
                end
              | _ => None
              end
            end = Some (x, m'') /\ minv h m'').
    destruct (get (m_constr m) p) as [c|] eqn:Gc.
    - exists m. split; [|exact I]. do 2 f_equal. apply enc_constr_inj.
      exact (rep_compat _ _ _ _ (proj1 I p c Gc) R).
    - rewrite G, E. eexists. split; [reflexivity|]. apply minv_set; assumption.
  Qed.

  Lemma dec_constr_complete : ccomplete fuel enc_constr (dec_constr h fuel).
  Proof. apply dec_constr_aux_complete. lia. Qed.

  (** Below the fuel, the decoders that thread the memo are complete *)
  Lemma ccomplete_fuel {A} (enc : A -> oval) dec n :
    ccomplete fuel enc dec -> (n <= fuel)%nat -> ccomplete n enc dec.
  Proof. intros C N x d m R B I. apply C; [assumption|lia|assumption]. Qed.

  #[local] Hint Resolve dec_constr_complete : ccomplete.
  #[local] Hint Resolve dec_arrayM_complete : ccomplete.

  (** **** Combinators *)

  #[local] Arguments enc_array : simpl never.
  #[local] Arguments enc_pair : simpl never.

  Ltac mrun :=
    unfold enc_unit in *; rinv; unfold bind, lift, ret, fail, tuple, block; cbn; heap; hfields;
    try rewrite eqb_refl; cbn; repeat (first [use_oc|use_cc|use_arr]); try mfinish.

  Ltac mcase enc dec := intros x d m R B I; destruct x; unfold enc in R, B; cbn in R, B;
    unfold dec; mrun.

  Lemma lift_complete {A} n (enc : A -> oval) dec :
    ocomplete enc dec -> (n <= fuel)%nat -> ccomplete n enc (fun d => lift (dec d)).
  Proof.
    intros C N x d m R B I. exists m. unfold lift. rewrite (C x d R) by lia. split; [reflexivity|exact I].
  Qed.

  Lemma lift_complete_fuel {A} (enc : A -> oval) dec :
    ocomplete enc dec -> ccomplete fuel enc (fun d => lift (dec d)).
  Proof. intros C. apply lift_complete; [exact C|lia]. Qed.
  #[local] Hint Resolve lift_complete_fuel : ccomplete.

  Lemma dec_optionM_complete {A} n (enc : A -> oval) f :
    ccomplete n enc f -> ccomplete n (enc_option enc) (dec_optionM h f).
  Proof.
    intros C [x|] d m R B I; cbn [enc_option] in R, B; unfold dec_optionM; mrun.
  Qed.
  #[local] Hint Resolve dec_optionM_complete : ccomplete.

  Lemma dec_pairM_complete {A B} n (f : A -> oval) (g : B -> oval) df dg :
    ccomplete n f df -> ccomplete n g dg -> ccomplete n (enc_pair f g) (dec_pairM h df dg).
  Proof.
    intros Cf Cg [a b] d m R Bd I. unfold enc_pair in R, Bd. cbn [fst snd] in R, Bd.
    unfold dec_pairM. mrun.
  Qed.
  #[local] Hint Resolve dec_pairM_complete : ccomplete.

  Lemma dec_listM_aux_complete {A} (enc : A -> oval) f n (P : A -> Prop) :
    (forall x d m, P x -> rep M d (enc x) -> (odepth (enc x) < n)%nat -> minv h m ->
       exists m', f d m = Some (x, m') /\ minv h m') ->
    forall l k d acc m, Forall P l -> rep M d (enc_list enc l) ->
      (odepth (enc_list enc l) <= n)%nat -> (odepth (enc_list enc l) <= k)%nat -> minv h m ->
      exists m', dec_listM_aux h f k d acc m = Some (rev acc ++ l, m') /\ minv h m'.
  Proof.
    intros C l. induction l as [|x l IH]; intros k d acc m Fa R N K I; cbn in R, N, K.
    - rewrite (rep_int_inv _ _ R). exists m. destruct k; cbn; rewrite app_nil_r;
        split; [reflexivity|exact I|reflexivity|exact I].
    - destruct k as [|k];
        [match type of K with (odepth (VBlock ?t (?v :: ?vs)) <= _)%nat =>
           pose proof (odepth_pos t v vs); lia end|].
      inversion Fa as [|? ? Px Fl]; subst.
      apply odepth_fields_le in N. apply odepth_fields_le in K. rinv.
      cbn [dec_listM_aux]. unfold tuple. hfields. unfold bind.
      destruct (C x _ m Px ltac:(eassumption) ltac:(assumption) I) as (m1 & E & I1). rewrite E.
      destruct (IH k _ (x :: acc) m1 Fl ltac:(eassumption) ltac:(lia) ltac:(lia) I1)
        as (m2 & E2 & I2).
      exists m2. rewrite E2. cbn. rewrite <- app_assoc. split; [reflexivity|exact I2].
  Qed.

  Lemma dec_listM_complete {A} n (enc : A -> oval) f :
    (n <= fuel)%nat -> ccomplete n enc f -> ccomplete n (enc_list enc) (dec_listM h fuel f).
  Proof.
    intros N C l d m R B I. unfold dec_listM.
    destruct (dec_listM_aux_complete enc f n (fun _ => True)
                (fun x d m _ R B I => C x d m R B I) l fuel d [] m) as (m' & E & I');
      [apply Forall_forall; auto|exact R|lia|lia|exact I|].
    exists m'. split; [exact E|exact I'].
  Qed.

  Lemma dec_listM_complete_fuel {A} (enc : A -> oval) f :
    ccomplete fuel enc f -> ccomplete fuel (enc_list enc) (dec_listM h fuel f).
  Proof. apply dec_listM_complete. lia. Qed.
  #[local] Hint Resolve dec_listM_complete_fuel : ccomplete.

  Lemma dec_mapM_aux_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ccomplete fuel g dg ->
    forall t n d m, rep M d (enc_map f g t) -> (odepth (enc_map f g t) < fuel)%nat ->
      (odepth (enc_map f g t) <= n)%nat -> minv h m ->
      exists m', dec_mapM_aux h df dg n d m = Some (t, m') /\ minv h m'.
  Proof.
    intros Cf Cg t. induction t as [|l IHl k v r IHr]; intros n d m R B N I; cbn in R, B, N.
    - rewrite (rep_int_inv _ _ R). exists m. destruct n; split; reflexivity || exact I.
    - destruct n as [|n];
        [match type of N with (odepth (VBlock ?t (?v :: ?vs)) <= _)%nat =>
           pose proof (odepth_pos t v vs); lia end|].
      assert (Nf := odepth_fields_le _ _ (S n) N). clear N.
      rinv. cbn. unfold tuple, fields, block. heap. unfold bind, lift, ret.
      destruct (IHl n _ m ltac:(eassumption) ltac:(assumption) ltac:(lia) I) as (m1 & E1 & I1).
      rewrite E1. rewrite (Cf k) by assumption.
      destruct (Cg v _ m1 ltac:(eassumption) ltac:(assumption) I1) as (m2 & E2 & I2). rewrite E2.
      destruct (IHr n _ m2 ltac:(eassumption) ltac:(assumption) ltac:(lia) I2) as (m3 & E3 & I3).
      rewrite E3. exists m3. split; [reflexivity|exact I3].
  Qed.

  Lemma dec_mapM_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ccomplete fuel g dg -> ccomplete fuel (enc_map f g) (dec_mapM h fuel df dg).
  Proof. intros Cf Cg t d m R B I. apply (dec_mapM_aux_complete f g); try assumption; lia. Qed.
  #[local] Hint Resolve dec_mapM_complete : ccomplete.

  Lemma dec_hmapM_complete {K V} (f : K -> oval) (g : V -> oval) df dg :
    ocomplete f df -> ccomplete fuel g dg -> ccomplete fuel (enc_hmap f g) (dec_hmapM h fuel df dg).
  Proof. intros Cf Cg. unfold enc_hmap, dec_hmapM. eauto with complete ccomplete. Qed.
  #[local] Hint Resolve dec_hmapM_complete : ccomplete.

  (** **** Contexts *)

  Lemma dec_rel_declaration_complete :
    ccomplete fuel enc_rel_declaration (dec_rel_declaration h fuel).
  Proof. mcase enc_rel_declaration dec_rel_declaration. Qed.
  #[local] Hint Resolve dec_rel_declaration_complete : ccomplete.

  Lemma dec_rel_context_complete : ccomplete fuel enc_rel_context (dec_rel_context h fuel).
  Proof. unfold enc_rel_context, dec_rel_context. eauto with ccomplete. Qed.
  #[local] Hint Resolve dec_rel_context_complete : ccomplete.

  Lemma dec_named_declaration_complete :
    ccomplete fuel enc_named_declaration (dec_named_declaration h fuel).
  Proof. mcase enc_named_declaration dec_named_declaration. Qed.
  #[local] Hint Resolve dec_named_declaration_complete : ccomplete.

  Lemma dec_named_context_complete : ccomplete fuel enc_named_context (dec_named_context h fuel).
  Proof. unfold enc_named_context, dec_named_context. eauto with ccomplete. Qed.
  #[local] Hint Resolve dec_named_context_complete : ccomplete.

  (** **** Opaque proofs *)

  Lemma dec_opaque_entry_complete :
    ccomplete fuel (enc_option (enc_pair enc_constr enc_delayed_universes))
      (dec_opaque_entry h fuel).
  Proof.
    intros [[c u]|] d m R B I; cbn [enc_option] in R, B; unfold enc_pair in R, B;
      cbn [fst snd] in R, B; unfold dec_opaque_entry; mrun.
  Qed.
  #[local] Hint Resolve dec_opaque_entry_complete : ccomplete.

  Lemma dec_opaque_table_complete : ccomplete fuel enc_opaque_table (dec_opaque_table h fuel).
  Proof.
    intros t d m R B I. unfold enc_opaque_table in R, B. unfold dec_opaque_table. mrun.
  Qed.

  (** **** Delta resolvers and substitutions *)

  Lemma dec_univ_abstracted_complete {A} (enc : A -> oval) f :
    ccomplete fuel enc f -> ccomplete fuel (enc_univ_abstracted enc) (dec_univ_abstracted h fuel f).
  Proof.
    intros C [a c] d m R B I. unfold enc_univ_abstracted in R, B. cbn [fst snd] in R, B.
    unfold dec_univ_abstracted. mrun.
  Qed.
  #[local] Hint Resolve dec_univ_abstracted_complete : ccomplete.

  Lemma dec_delta_hint_complete : ccomplete fuel enc_delta_hint (dec_delta_hint h fuel).
  Proof. mcase enc_delta_hint dec_delta_hint. Qed.
  #[local] Hint Resolve dec_delta_hint_complete : ccomplete.

  Lemma dec_delta_resolver_node_complete r d m :
    rep M d (enc_delta_resolver r) -> (odepth (enc_delta_resolver r) < fuel)%nat -> minv h m ->
    exists p, d = DPtr p /\ exists m', dec_delta_resolver_node h fuel d m = Some (r, m') /\ minv h m'.
  Proof.
    intros R B I. destruct r as [root mps kns]. unfold enc_delta_resolver in R, B. cbn in R, B.
    rinv. eexists. split; [reflexivity|]. unfold dec_delta_resolver_node. mrun.
  Qed.

  Lemma dec_delta_resolver_complete : ccomplete fuel enc_delta_resolver (dec_delta_resolver h fuel).
  Proof.
    intros r d m R B I.
    destruct (dec_delta_resolver_node_complete r d m R B I) as (p & -> & m' & E & I').
    unfold dec_delta_resolver. destruct (get (m_delta m) p) as [r'|] eqn:Gr.
    - exists m. split; [|exact I]. do 2 f_equal. apply enc_delta_resolver_inj.
      exact (rep_compat _ _ _ _ (proj2 I p r' Gr) R).
    - rewrite E. eexists. split; [reflexivity|]. apply minv_set_delta; assumption.
  Qed.
  #[local] Hint Resolve dec_delta_resolver_complete : ccomplete.

  Lemma dec_substitution_complete : ccomplete fuel enc_substitution (dec_substitution h fuel).
  Proof. unfold enc_substitution, dec_substitution. eauto with complete ccomplete. Qed.
  #[local] Hint Resolve dec_substitution_complete : ccomplete.

  Lemma dec_abstr_info_complete : ccomplete fuel enc_abstr_info (dec_abstr_info h fuel).
  Proof. mcase enc_abstr_info dec_abstr_info. Qed.
  #[local] Hint Resolve dec_abstr_info_complete : ccomplete.

  Lemma dec_cooking_info_complete : ccomplete fuel enc_cooking_info (dec_cooking_info h fuel).
  Proof.
    intros [e a] d m R B I. unfold enc_cooking_info in R, B. cbn [fst snd] in R, B.
    unfold dec_cooking_info, dec_pairM. mrun.
  Qed.
  #[local] Hint Resolve dec_cooking_info_complete : ccomplete.

  (** **** Constants *)

  Lemma dec_opaque_complete : ccomplete fuel enc_opaque (dec_opaque h fuel).
  Proof. mcase enc_opaque dec_opaque. Qed.
  #[local] Hint Resolve dec_opaque_complete : ccomplete.

  (** The primitive constants are numbered below the number of primitives *)
  Definition wf_constant_def (c : constant_def) : Prop :=
    match c with Primitive p => (p <? 63) = true | _ => True end.

  Definition wf_constant_body (cb : constant_body) : Prop := wf_constant_def (const_body cb).

  Lemma dec_constant_def_complete x d m :
    wf_constant_def x -> rep M d (enc_constant_def x) ->
    (odepth (enc_constant_def x) < fuel)%nat -> minv h m ->
    exists m', dec_constant_def h fuel d m = Some (x, m') /\ minv h m'.
  Proof.
    intros W R B I. destruct x; cbn in W, R, B; unfold dec_constant_def; mrun.
    unfold enc_int in *; rinv; cbn; unfold dec_enum; cbn; rewrite W; mfinish.
  Qed.

  (** Uses the completeness of a decoder under a well-formedness condition *)
  Ltac use_wf L W :=
    match goal with
    | I : minv h ?m |- context [?dec ?d ?m] =>
      match goal with
      | R : rep _ d _ |- _ =>
        let m' := fresh "m" in let E := fresh "E" in let I' := fresh "I" in
        destruct (L _ d m W R ltac:(first [eassumption|lia]) I) as (m' & E & I'); rewrite E; cbn
      end
    end.

  Lemma dec_constant_body_complete x d m :
    wf_constant_body x -> rep M d (enc_constant_body x) ->
    (odepth (enc_constant_body x) < fuel)%nat -> minv h m ->
    exists m', dec_constant_body h fuel d m = Some (x, m') /\ minv h m'.
  Proof.
    intros W R B I. destruct x; unfold wf_constant_body, enc_constant_body in *; cbn in W, R, B.
    unfold dec_constant_body. mrun. use_wf dec_constant_def_complete W. mrun.
  Qed.

  (** **** Inductive types *)

  Lemma dec_one_inductive_body_complete :
    ccomplete fuel enc_one_inductive_body (dec_one_inductive_body h fuel).
  Proof. mcase enc_one_inductive_body dec_one_inductive_body. Qed.
  #[local] Hint Resolve dec_one_inductive_body_complete : ccomplete.

  Lemma dec_prim_record_info_complete :
    ccomplete fuel enc_prim_record_info (dec_prim_record_info h fuel).
  Proof.
    intros [[[x ls] rs] ts] d m R B I. unfold enc_prim_record_info in R, B. cbn in R, B.
    unfold dec_prim_record_info. mrun.
  Qed.
  #[local] Hint Resolve dec_prim_record_info_complete : ccomplete.

  Lemma dec_record_info_complete : ccomplete fuel enc_record_info (dec_record_info h fuel).
  Proof. mcase enc_record_info dec_record_info. Qed.
  #[local] Hint Resolve dec_record_info_complete : ccomplete.

  Lemma dec_mutual_inductive_body_complete :
    ccomplete fuel enc_mutual_inductive_body (dec_mutual_inductive_body h fuel).
  Proof. mcase enc_mutual_inductive_body dec_mutual_inductive_body. Qed.
  #[local] Hint Resolve dec_mutual_inductive_body_complete : ccomplete.

  (** **** Module expressions *)

  Lemma dec_with_declaration_complete :
    ccomplete fuel enc_with_declaration (dec_with_declaration h fuel).
  Proof. mcase enc_with_declaration dec_with_declaration. Qed.
  #[local] Hint Resolve dec_with_declaration_complete : ccomplete.

  Lemma dec_module_alg_expr_aux_complete e : forall n d m,
    rep M d (enc_module_alg_expr e) -> (odepth (enc_module_alg_expr e) < n)%nat ->
    (odepth (enc_module_alg_expr e) < fuel)%nat -> minv h m ->
    exists m', dec_module_alg_expr_aux h fuel n d m = Some (e, m') /\ minv h m'.
  Proof.
    induction e as [mp|e IH mp|e IH w]; intros [|n] d m R B Bf I;
      cbn [enc_module_alg_expr] in R, B, Bf; try lia.
    all: apply (fun H => odepth_fields_le _ _ n (proj1 (Nat.lt_succ_r _ _) H)) in B.
    all: cbn [dec_module_alg_expr_aux]; mrun.
    all: destruct (IH n _ m ltac:(eassumption) ltac:(assumption) ltac:(assumption) I)
      as (m1 & E & I1); rewrite E; cbn; mrun.
  Qed.

  Lemma dec_module_expression_aux_complete e : forall n d m,
    rep M d (enc_module_expression e) -> (odepth (enc_module_expression e) < n)%nat ->
    (odepth (enc_module_expression e) < fuel)%nat -> minv h m ->
    exists m', dec_module_expression_aux h fuel n d m = Some (e, m') /\ minv h m'.
  Proof.
    induction e as [e|e IH]; intros [|n] d m R B Bf I;
      cbn [enc_module_expression] in R, B, Bf; try lia.
    all: apply (fun H => odepth_fields_le _ _ n (proj1 (Nat.lt_succ_r _ _) H)) in B.
    all: cbn [dec_module_expression_aux]; mrun.
    - destruct (dec_module_alg_expr_aux_complete e fuel _ m ltac:(eassumption)
        ltac:(assumption) ltac:(assumption) I) as (m1 & E & I1); rewrite E; cbn; mrun.
    - destruct (IH n _ m ltac:(eassumption) ltac:(assumption) ltac:(assumption) I)
        as (m1 & E & I1); rewrite E; cbn; mrun.
  Qed.

  Lemma dec_module_expression_complete :
    ccomplete fuel enc_module_expression (dec_module_expression h fuel).
  Proof. intros e d m R B I. apply dec_module_expression_aux_complete; assumption. Qed.
  #[local] Hint Resolve dec_module_expression_complete : ccomplete.

  (** **** Modules *)

  Fixpoint all_list {A} (P : A -> Prop) (l : list A) : Prop :=
    match l with [] => True | x :: l => P x /\ all_list P l end.

  Lemma all_list_Forall {A} (P : A -> Prop) l : all_list P l -> Forall P l.
  Proof. induction l as [|x l IH]; cbn; [constructor|intros [Px Pl]; constructor; auto]. Qed.

  (** The primitives are numbered in range in the constants and the registrations of
      a module *)
  Fixpoint wf_structure_field_body (b : structure_field_body) : Prop :=
    match b with
    | SFBconst cb => wf_constant_body cb
    | SFBmind _ | SFBrules => True
    | SFBmodule mb => wf_module_body mb
    | SFBmodtype mtb => wf_module_type_body mtb
    end
  with wf_module_signature (s : module_signature) : Prop :=
    match s with
    | NoFunctor s => all_list (fun p => wf_structure_field_body (snd p)) s
    | MoreFunctor _ mtb s => wf_module_type_body mtb /\ wf_module_signature s
    end
  with wf_module_implementation (i : module_implementation) : Prop :=
    match i with
    | Struct s => all_list (fun p => wf_structure_field_body (snd p)) s
    | _ => True
    end
  with wf_module_body (mb : module_body) : Prop :=
    match mb with
    | ModBody impl ty _ _ retro =>
      wf_module_implementation impl /\ wf_module_signature ty /\ Forall wf_retro_action retro
    end
  with wf_module_type_body (mtb : module_type_body) : Prop :=
    match mtb with ModType ty _ _ => wf_module_signature ty end.

  Definition wf_structure_body (s : structure_body) : Prop :=
    all_list (fun p => wf_structure_field_body (snd p)) s.

  Lemma dec_list_aux_complete_wf {A} (P : A -> Prop) (enc : A -> oval) dec :
    (forall x d, P x -> rep M d (enc x) -> (odepth (enc x) < fuel)%nat -> dec d = Some x) ->
    forall l n d acc, Forall P l -> rep M d (enc_list enc l) ->
      (odepth (enc_list enc l) < fuel)%nat -> (odepth (enc_list enc l) <= n)%nat ->
      dec_list_aux h dec n d acc = Some (rev acc ++ l).
  Proof.
    intros C l. induction l as [|x l IH]; intros n d acc Fa R B N; cbn in R, B, N.
    - rewrite (rep_int_inv _ _ R). destruct n; cbn; rewrite app_nil_r; reflexivity.
    - destruct n as [|n].
      { pose proof (odepth_field 0 [enc x; enc_list enc l] (enc x) ltac:(simpl; auto)). lia. }
      pose proof (odepth_field 0 [enc x; enc_list enc l] (enc_list enc l) ltac:(simpl; auto)).
      inversion Fa; subst.
      rinv. cbn. unfold fields, block. heap.
      rewrite (C x); try assumption. rewrite (IH n); [|assumption|assumption|assumption|lia].
      cbn. rewrite <- app_assoc. reflexivity.
  Qed.

  (** The bounds below the fuel *)
  Ltac fuelize :=
    repeat match goal with
    | B : (odepth ?v < ?n)%nat |- _ =>
      lazymatch n with fuel => fail | _ => idtac end;
      lazymatch goal with
      | _ : (odepth v < fuel)%nat |- _ => fail
      | _ => assert ((odepth v < fuel)%nat) by lia
      end
    end.

  (** Uses an induction hypothesis on the modules *)
  Ltac use_ih H :=
    match goal with
    | I : minv h ?m |- context [?dec ?d ?m] =>
      match goal with
      | R : rep _ d _ |- _ =>
        let H' := fresh in pose proof (fun W => H _ d m W R) as H';
        let m' := fresh "m" in let E := fresh "E" in let I' := fresh "I" in
        destruct (H' ltac:(assumption) ltac:(assumption) I) as (m' & E & I'); clear H';
        rewrite E; cbn
      end
    end.

  Ltac mrun' := unfold enc_unit in *; rinv; fuelize; mrun.

  Lemma dec_modules_complete n : (n <= fuel)%nat ->
    (forall b d m, wf_structure_field_body b -> rep M d (enc_structure_field_body b) ->
       (odepth (enc_structure_field_body b) < n)%nat -> minv h m ->
       exists m', dec_structure_field_body_aux h fuel n d m = Some (b, m') /\ minv h m') /\
    (forall s d m, wf_structure_body s ->
       rep M d (enc_list (enc_pair enc_id enc_structure_field_body) s) ->
       (odepth (enc_list (enc_pair enc_id enc_structure_field_body) s) < n)%nat -> minv h m ->
       exists m', dec_structure_body_aux h fuel n d m = Some (s, m') /\ minv h m') /\
    (forall s d m, wf_module_signature s -> rep M d (enc_module_signature s) ->
       (odepth (enc_module_signature s) < n)%nat -> minv h m ->
       exists m', dec_module_signature_aux h fuel n d m = Some (s, m') /\ minv h m') /\
    (forall i d m, wf_module_implementation i -> rep M d (enc_module_implementation i) ->
       (odepth (enc_module_implementation i) < n)%nat -> minv h m ->
       exists m', dec_module_implementation_aux h fuel n d m = Some (i, m') /\ minv h m') /\
    (forall mb d m, wf_module_body mb -> rep M d (enc_module_body mb) ->
       (odepth (enc_module_body mb) < n)%nat -> minv h m ->
       exists m', dec_module_body_aux h fuel n d m = Some (mb, m') /\ minv h m') /\
    (forall mtb d m, wf_module_type_body mtb -> rep M d (enc_module_type_body mtb) ->
       (odepth (enc_module_type_body mtb) < n)%nat -> minv h m ->
       exists m', dec_module_type_body_aux h fuel n d m = Some (mtb, m') /\ minv h m').
  Proof.
    induction n as [|n IH]; intros N.
    { repeat split; intros; lia. }
    destruct (IH ltac:(lia)) as (Hsfb & Hsb & Hsig & Himpl & Hmb & Hmtb). clear IH.
    Ltac step Hsfb Hsb Hsig Himpl Hmb Hmtb :=
      repeat (first [use_oc|use_cc|use_arr|use_ih Hsfb|use_ih Hsb|use_ih Hsig|use_ih Himpl
                    |use_ih Hmb|use_ih Hmtb]).
    Ltac lower n B := apply (fun H => odepth_fields_le _ _ n (proj1 (Nat.lt_succ_r _ _) H)) in B.
    repeat split.
    - intros b d m W R B I.
      destruct b; cbn [enc_structure_field_body wf_structure_field_body] in W, R, B; lower n B;
        simpl; mrun'.
      all: try use_wf dec_constant_body_complete W.
      all: step Hsfb Hsb Hsig Himpl Hmb Hmtb; mfinish.
    - intros s d m W R B I. simpl. unfold dec_listM.
      edestruct (dec_listM_aux_complete (enc_pair enc_id enc_structure_field_body)
                   (dec_pairM h (fun d0 : data => lift (dec_id h d0))
                      (dec_structure_field_body_aux h fuel n)) n
                   (fun p => wf_structure_field_body (snd p))) with (l := s) (k := fuel) (d := d)
        (acc := @nil (id * structure_field_body)) (m := m) as (m' & E & I').
      + intros [i b] d' m1 Wb R' B' I1. cbn [snd] in Wb. unfold enc_pair in R', B'.
        cbn [fst snd] in R', B'. unfold dec_pairM. mrun'. step Hsfb Hsb Hsig Himpl Hmb Hmtb.
        mfinish.
      + apply all_list_Forall, W.
      + exact R.
      + lia.
      + lia.
      + exact I.
      + exists m'. split; [exact E|exact I'].
    - intros s d m W R B I.
      destruct s as [s|u mtb s]; cbn [enc_module_signature wf_module_signature] in W, R, B;
        lower n B; simpl; mrun'.
      + step Hsfb Hsb Hsig Himpl Hmb Hmtb. mfinish.
      + destruct W as [W1 W2]. step Hsfb Hsb Hsig Himpl Hmb Hmtb. mfinish.
    - intros i d m W R B I.
      destruct i as [|e|s|]; cbn [enc_module_implementation wf_module_implementation] in W, R, B;
        try lower n B; simpl; mrun'.
      all: step Hsfb Hsb Hsig Himpl Hmb Hmtb; mfinish.
    - intros mb d m W R B I. destruct mb as [impl ty alg delta retro].
      cbn [enc_module_body wf_module_body] in W, R, B. destruct W as (W1 & W2 & W3).
      lower n B. simpl. mrun'. step Hsfb Hsb Hsig Himpl Hmb Hmtb.
      unfold dec_list.
      rewrite (dec_list_aux_complete_wf wf_retro_action enc_retro_action (dec_retro_action h fuel)
                 dec_retro_action_complete retro fuel _ [] W3 ltac:(eassumption)
                 ltac:(lia) ltac:(lia)).
      cbn. mfinish.
    - intros mtb d m W R B I. destruct mtb as [ty alg delta].
      cbn [enc_module_type_body wf_module_type_body] in W, R, B.
      lower n B. simpl. mrun'. step Hsfb Hsb Hsig Himpl Hmb Hmtb. mfinish.
  Qed.

  Lemma dec_module_body_complete mb d m :
    wf_module_body mb -> rep M d (enc_module_body mb) -> (odepth (enc_module_body mb) < fuel)%nat ->
    minv h m -> exists m', dec_module_body_aux h fuel fuel d m = Some (mb, m') /\ minv h m'.
  Proof. apply (dec_modules_complete fuel (le_n _)). Qed.

  (** **** Libraries *)

  Definition wf_compiled_library (c : compiled_library) : Prop := wf_module_body (comp_mod c).

  Lemma dec_compiled_library_complete c d m :
    wf_compiled_library c -> rep M d (enc_compiled_library c) ->
    (odepth (enc_compiled_library c) < fuel)%nat -> minv h m ->
    exists m', dec_compiled_library h fuel d m = Some (c, m') /\ minv h m'.
  Proof.
    intros W R B I. destruct c as [dp mb univs deps rr].
    unfold wf_compiled_library, enc_compiled_library in *. cbn in W, R, B.
    unfold dec_compiled_library. mrun'. use_wf dec_module_body_complete W. mrun'.
  Qed.

  (** **** The libraries and the tables of opaque proofs

      Decoded from the empty memo, as the checker does *)

  Theorem dec_library_complete c d :
    wf_compiled_library c -> rep M d (enc_library c) -> (odepth (enc_library c) < fuel)%nat ->
    exists m, dec_library h fuel d empty_memo = Some (c, m) /\ minv h m.
  Proof.
    intros W R B. unfold enc_library in R, B. unfold dec_library.
    pose proof (minv_empty h) as I. rinv. unfold tuple. cbn. hfields.
    exact (dec_compiled_library_complete c _ empty_memo W ltac:(eassumption) ltac:(assumption) I).
  Qed.

  Theorem dec_opaque_table_complete_empty t d :
    rep M d (enc_opaque_table t) -> (odepth (enc_opaque_table t) < fuel)%nat ->
    exists m, dec_opaque_table h fuel d empty_memo = Some (t, m) /\ minv h m.
  Proof. intros R B. exact (dec_opaque_table_complete t d empty_memo R B (minv_empty h)). Qed.

End Fuel.

End Complete.
