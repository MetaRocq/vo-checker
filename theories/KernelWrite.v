(** * The writer of kernel values

    The converse of decoding (Decode.v): a kernel value is encoded as an OCaml value
    (Kernel.v), whose objects are allocated in a heap ([palloc]), which is marshalled
    (MarshalWrite.v). The objects are numbered in preorder, as the writer numbers them,
    and not shared. The positions that the encodings leave out ([VAny]) are written
    as [0].

    The marshalling format bounds the tags of the blocks, their sizes, the bytes of
    the strings and the length of the whole: the writer checks these bounds on the
    OCaml value ([oval_ok], [obytes]) and fails when they do not hold, which they do
    for the values of Rocq's libraries.

    The round trip ([write_library_dec]): the parser reads back what the writer
    writes, and the decoder decodes the library from it, with the fuel that the
    checker gives it ([heap_fuel]). The objects and the information of a library are
    left out: the writer writes [0] for them ([enc_library]). *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From MetaRocq.VoChecker Require Import Run IntMap Cursor Marshal MarshalCorrect MarshalComplete
  MarshalWrite MarshalWriteCorrect OValue Kernel Decode DecodeCorrect DecodeComplete.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** Allocation *)

(** The objects of [v] added to [h], numbered from [n] on in preorder: the data of [v],
    the heap and the next free number *)
Fixpoint palloc (v : oval) (h : heap) (n : int) : data * heap * int :=
  let fix pallocs (l : list oval) (h : heap) (n : int) : list data * heap * int :=
    match l with
    | [] => ([], h, n)
    | v :: l =>
      let '(d, h, n) := palloc v h n in
      let '(ds, h, n) := pallocs l h n in
      (d :: ds, h, n)
    end in
  match v with
  | VAny => (DInt 0, h, n)
  | VInt i => (DInt i, h, n)
  | VBlock tag [] => (DAtom tag, h, n)
  | VBlock tag fs =>
    let '(ds, h, n') := pallocs fs h (n + 1) in (DPtr n, set h n (OBlock tag ds), n')
  | VString s => (DPtr n, set h n (OString [of_list s]), n + 1)
  | VDouble z => (DPtr n, set h n (ODouble z), n + 1)
  | VInt64 z => (DPtr n, set h n (OInt64 z), n + 1)
  end.

(** The fields of a block, as [palloc] allocates them *)
Fixpoint pallocs (l : list oval) (h : heap) (n : int) : list data * heap * int :=
  match l with
  | [] => ([], h, n)
  | v :: l =>
    let '(d, h, n) := palloc v h n in
    let '(ds, h, n) := pallocs l h n in
    (d :: ds, h, n)
  end.

Lemma palloc_block tag v vs h n :
  palloc (VBlock tag (v :: vs)) h n =
  let '(ds, h, n') := pallocs (v :: vs) h (n + 1) in (DPtr n, set h n (OBlock tag ds), n').
Proof.
  cbn [palloc pallocs]. destruct (palloc v h (n + 1)) as [[d h0] n0].
  match goal with |- context [?F vs h0 n0] =>
    lazymatch F with pallocs => fail | _ => idtac end;
    assert (E : forall l h m, F l h m = pallocs l h m); [|rewrite E; reflexivity] end.
  induction l as [|w ws IH]; intros h' m; [reflexivity|].
  cbn [pallocs]. destruct (palloc w h' m) as [[d' h1] n1]. rewrite IH. reflexivity.
Qed.

(** ** The bounds of the format *)

Definition word_okb (w : word64) : bool :=
  ((0 <=? hi32 w) && (hi32 w <? 4294967296) && (0 <=? lo32 w) && (lo32 w <? 4294967296))%Z.

Lemma word_okb_spec w : word_okb w = true -> word_ok w.
Proof.
  unfold word_okb, word_ok. intros H. repeat rewrite andb_true_iff in H.
  rewrite !Z.leb_le, !Z.ltb_lt in H. lia.
Qed.

(** The tags of the blocks are bytes and their sizes fit in 53 bits, the strings are
    of bytes and are short enough to be one primitive string, the floats are words of
    64 bits *)
Fixpoint oval_ok (v : oval) : bool :=
  match v with
  | VAny | VInt _ => true
  | VBlock tag fs =>
    (tag <? 256)%uint63 && (Z.of_nat (List.length fs) <? 2 ^ 53)%Z && forallb oval_ok fs
  | VString s =>
    forallb (fun b => (b <? 256)%uint63) s && (Z.of_nat (List.length s) <=? 16777211)%Z
  | VDouble z | VInt64 z => word_okb z
  end.

Local Open Scope Z_scope.

Fixpoint zsum (l : list Z) : Z := match l with [] => 0 | x :: l => x + zsum l end.

(** The number of objects of [v] *)
Fixpoint ocount (v : oval) : Z :=
  match v with
  | VBlock _ ((_ :: _) as fs) => 1 + zsum (map ocount fs)
  | VString _ | VDouble _ | VInt64 _ => 1
  | _ => 0
  end.

(** A bound of the length of the marshalling of [v], without its header *)
Fixpoint obytes (v : oval) : Z :=
  match v with
  | VBlock _ fs => 9 + zsum (map obytes fs)
  | VString s => 9 + Z.of_nat (List.length s)
  | VInt64 _ => 12
  | _ => 9
  end.

(** ** The writer *)

(** The marshalling of the OCaml value [v], with the color [col] *)
Definition write_oval (col : int) (v : oval) : option (list string) :=
  if oval_ok v && (obytes v + 32 <? wB) then
    let '(d, h, n) := palloc v Leaf 0%uint63 in write col h d n
  else None.

(** The marshalling of the "library" segment of the library [c], without its objects and
    its information *)
Definition write_library (col : int) (c : compiled_library) : option (list string) :=
  write_oval col (enc_library c).

(** ** The tokens *)

Lemma tok_block (t n : int) :
  to_Z t < 256 -> to_Z n < 2 ^ 53 ->
  exists bs, token_enc (TBlock t n) bs /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  intros Ht Hn. pose proof (to_Z_bounded t). pose proof (to_Z_bounded n).
  set (w := (n * 1024 + t)%uint63).
  assert (Hw : to_Z w = to_Z n * 1024 + to_Z t).
  { unfold w. rewrite add_spec, mul_spec. change (to_Z 1024) with 1024.
    rewrite (Z.mod_small (to_Z n * 1024)); rewrite wB_value in *; [|lia].
    rewrite Z.mod_small; lia. }
  exists (19%uint63 :: be_bytes 8 w). split; [|split].
  - apply enc_block64.
    + reflexivity.
    + apply be_bytes_length.
    + rewrite be_bytes_small by (pows; lia). lia.
    + rewrite be_bytes_small by (pows; lia). rewrite Hw.
      rewrite Z.add_comm, (Z.mul_comm _ 1024).
      change 1024 with (256 * 4). rewrite <- Z.mul_assoc, Z.mul_comm.
      rewrite Z.mod_add by lia. rewrite Z.mod_small; lia.
    + rewrite be_bytes_small by (pows; lia). rewrite Hw.
      rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia.
  - constructor; [cbn; lia|apply be_bytes_valid].
  - cbn [List.length]. rewrite be_bytes_length. lia.
Qed.

Lemma tok_string s :
  valid_bytes s -> Z.of_nat (List.length s) <= 16777211 ->
  exists bs, token_enc (TString s) (bs ++ s) /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  intros V L. set (w := of_Z (Z.of_nat (List.length s))).
  assert (Hw : to_Z w = Z.of_nat (List.length s)).
  { unfold w. rewrite of_Z_spec, wB_value. apply Z.mod_small. lia. }
  exists (21%uint63 :: be_bytes 8 w). split; [|split].
  - cbn [app]. apply enc_string64.
    + reflexivity.
    + apply be_bytes_length.
    + rewrite be_bytes_small by (pows; lia). lia.
    + rewrite be_bytes_small by (pows; lia). lia.
  - constructor; [cbn; lia|apply be_bytes_valid].
  - cbn [List.length]. rewrite be_bytes_length. lia.
Qed.

Lemma tok_double w :
  word_ok w -> exists bs, token_enc (TDouble w) bs /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  intros W. exists (11%uint63 :: word_bytes w). split; [|split].
  - rewrite <- (word_bytes_inv w W) at 1. apply enc_double_big; [reflexivity|apply word_bytes_length].
  - constructor; [cbn; lia|apply word_bytes_valid].
  - cbn [List.length]. rewrite word_bytes_length. lia.
Qed.

Lemma tok_int64 w :
  word_ok w -> exists bs, token_enc (TInt64 w) bs /\ valid_bytes bs /\ (List.length bs <= 12)%nat.
Proof.
  intros W. exists ([25; 95; 106; 0]%uint63 ++ word_bytes w). split; [|split].
  - rewrite <- (word_bytes_inv w W) at 1. cbn [app].
    apply enc_custom_int64;
      [right; reflexivity|reflexivity|reflexivity|reflexivity|apply word_bytes_length].
  - apply valid_bytes_app. split; [|apply word_bytes_valid].
    repeat (constructor; [cbn; lia|]); constructor.
  - rewrite length_app, word_bytes_length. cbn. lia.
Qed.

Lemma tok_int i :
  exists bs, token_enc (TInt i) bs /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  destruct (int_bytes_enc i) as [E V]. exists (int_bytes i).
  split; [exact E|split; [exact V|apply int_bytes_short]].
Qed.

(** ** Allocation, specified *)

Lemma oval_ind' (P : oval -> Prop) :
  P VAny -> (forall i, P (VInt i)) -> (forall t fs, Forall P fs -> P (VBlock t fs)) ->
  (forall s, P (VString s)) -> (forall z, P (VDouble z)) -> (forall z, P (VInt64 z)) ->
  forall v, P v.
Proof.
  intros Ha Hi Hb Hs Hd Hl. fix IH 1. intros [|i|t fs|s|z|z].
  - exact Ha.
  - apply Hi.
  - apply Hb. induction fs as [|v fs IHfs]; constructor; [apply IH|exact IHfs].
  - apply Hs.
  - apply Hd.
  - apply Hl.
Qed.

Lemma zsum_nonneg {A} (f : A -> Z) l : Forall (fun x => 0 <= f x) l -> 0 <= zsum (map f l).
Proof. induction 1; cbn [map zsum]; lia. Qed.

Lemma ocount_nonneg v : 0 <= ocount v.
Proof.
  induction v using oval_ind'; cbn [ocount obytes]; try lia.
  destruct fs; [lia|]. pose proof (zsum_nonneg ocount (o :: fs) H). lia.
Qed.

Lemma ocount_le_obytes v : ocount v <= obytes v.
Proof.
  induction v using oval_ind'; cbn [ocount obytes]; try lia.
  destruct fs as [|w fs]; [cbn [map zsum]; lia|].
  assert (zsum (map ocount (w :: fs)) <= zsum (map obytes (w :: fs))); [|lia].
  clear t. induction H; cbn [map zsum]; lia.
Qed.

(** [M] agrees with the heap [h] on the objects from [a] to [b] *)
Definition agree (M : int -> option obj) (h : heap) (a b : int) : Prop :=
  forall k, to_Z a <= to_Z k < to_Z b -> M k = aget h k.

Definition alloc_ok (v : oval) : Prop :=
  oval_ok v = true -> forall h n d h' n',
  to_Z n + ocount v < wB -> palloc v h n = (d, h', n') ->
  to_Z n' = to_Z n + ocount v /\
  (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) /\
  (forall k, to_Z n <= to_Z k < to_Z n' -> get h' k <> None) /\
  (forall M, agree M h' n n' -> rep M d v /\
     exists bs, enc_data M n d bs n' /\ valid_bytes bs /\ Z.of_nat (List.length bs) <= obytes v).

Lemma pallocs_ok l :
  Forall alloc_ok l -> forallb oval_ok l = true -> forall h n ds h' n',
  to_Z n + zsum (map ocount l) < wB -> pallocs l h n = (ds, h', n') ->
  to_Z n' = to_Z n + zsum (map ocount l) /\
  (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) /\
  (forall k, to_Z n <= to_Z k < to_Z n' -> get h' k <> None) /\
  (forall M, agree M h' n n' -> Forall2 (rep M) ds l /\
     exists bs, enc_fields M n ds bs n' /\ valid_bytes bs /\
       Z.of_nat (List.length bs) <= zsum (map obytes l)) /\
  List.length ds = List.length l.
Proof.
  induction l as [|v l IH]; intros A O h n ds h' n' B P; cbn in P.
  - injection P as <- <- <-. cbn. split; [lia|]. split; [auto|]. split; [intros; lia|].
    split; [|reflexivity]. intros M _. split; [constructor|].
    exists []. split; [constructor|]. split; [constructor|cbn; lia].
  - inversion A as [|? ? Av Al]; subst. cbn [forallb] in O. apply andb_true_iff in O as [Ov Ol].
    destruct (palloc v h n) as [[d h1] n1] eqn:Pv.
    destruct (pallocs l h1 n1) as [[ds1 h2] n2] eqn:Pl.
    injection P as <- <- <-. cbn [map zsum] in *.
    pose proof (ocount_nonneg v).
    assert (Zl : 0 <= zsum (map ocount l))
      by (apply zsum_nonneg, Forall_forall; intros; apply ocount_nonneg).
    destruct (Av Ov h n d h1 n1 ltac:(lia) Pv) as (E1 & F1 & D1 & R1).
    destruct (IH Al Ol h1 n1 ds1 h2 n2 ltac:(lia) Pl) as (E2 & F2 & D2 & R2 & L2).
    split; [lia|]. split; [|split; [|split]].
    + intros k K. rewrite F2 by lia. apply F1. lia.
    + intros k K. destruct (Z.lt_ge_cases (to_Z k) (to_Z n1)).
      * rewrite F2 by lia. apply D1. lia.
      * apply D2. lia.
    + intros M A'.
      assert (A1 : agree M h1 n n1).
      { intros k K. rewrite A' by lia. unfold aget. rewrite F2 by lia. reflexivity. }
      assert (A2 : agree M h2 n1 n2) by (intros k K; apply A'; lia).
      destruct (R1 M A1) as (Rv & bs1 & Ed1 & V1 & L1).
      destruct (R2 M A2) as (Rl & bs2 & Ed2 & V2 & L2').
      split; [constructor; assumption|].
      exists (bs1 ++ bs2). split; [econstructor; eassumption|].
      split; [apply valid_bytes_app; split; assumption|]. rewrite length_app. lia.
    + cbn. f_equal. exact L2.
Qed.

Lemma int_neq (k n : int) : to_Z k <> to_Z n -> k <> n.
Proof. intros H ->. apply H. reflexivity. Qed.

Lemma valid_of_forallb s :
  forallb (fun b => (b <? 256)%uint63) s = true -> valid_bytes s.
Proof.
  intros F. apply Forall_forall. intros b I. rewrite forallb_forall in F.
  specialize (F b I). apply ltb_spec in F. pose proof (to_Z_bounded b).
  change (to_Z 256) with 256 in F. lia.
Qed.

(** The objects of [v], allocated: [v] is represented, and has a marshalling *)
Lemma palloc_ok v : alloc_ok v.
Proof.
  induction v as [|i|t fs IH|s|z|z] using oval_ind'; intros O h n d h' n' B P.
  - cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
    split; [lia|]. split; [auto|]. split; [intros; lia|].
    intros M _. split; [constructor|]. destruct (tok_int 0) as (bs & E & V & L).
    exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes]; lia].
  - cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
    split; [lia|]. split; [auto|]. split; [intros; lia|].
    intros M _. split; [constructor|]. destruct (tok_int i) as (bs & E & V & L).
    exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes]; lia].
  - cbn [oval_ok] in O. apply andb_true_iff in O as [O Of]. apply andb_true_iff in O as [Ot Ol].
    apply ltb_spec in Ot. apply Z.ltb_lt in Ol. change (to_Z 256) with 256 in Ot.
    destruct fs as [|w ws].
    + cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
      split; [lia|]. split; [auto|]. split; [intros; lia|].
      intros M _. split; [constructor|].
      destruct (tok_block t 0 Ot ltac:(cbn; lia)) as (bs & E & V & L).
      exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes map zsum]; lia].
    + rewrite palloc_block in P.
      destruct (pallocs (w :: ws) h (n + 1)) as [[ds h1] n1] eqn:Ps. injection P as <- <- <-.
      cbn [ocount] in B |- *.
      assert (S0 : 0 <= zsum (map ocount (w :: ws)))
        by (apply zsum_nonneg, Forall_forall; intros; apply ocount_nonneg).
      assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
      destruct (pallocs_ok (w :: ws) IH Of h (n + 1) ds h1 n1 ltac:(lia) Ps)
        as (E & F & D & R & L).
      split; [lia|]. split; [|split].
      * intros k K. rewrite gso by (apply int_neq; lia). apply F. lia.
      * intros k K. destruct (Z.eq_dec (to_Z k) (to_Z n)) as [Ek|Ek].
        -- apply to_Z_inj in Ek. subst k. rewrite gss. discriminate.
        -- rewrite gso by (apply int_neq; lia). apply D. lia.
      * intros M A.
        assert (Mn : M n = Some (OBlock t ds))
          by (rewrite A by lia; unfold aget; rewrite gss; reflexivity).
        assert (A1 : agree M h1 (n + 1) n1).
        { intros k K. rewrite A by lia. unfold aget. rewrite gso by (apply int_neq; lia).
          reflexivity. }
        destruct (R M A1) as (Rf & fbs & Ef & Vf & Lf).
        split; [econstructor; eassumption|].
        set (size := of_Z (Z.of_nat (List.length (w :: ws)))).
        assert (Hs : to_Z size = Z.of_nat (List.length (w :: ws))).
        { unfold size. rewrite of_Z_spec, Z.mod_small; [reflexivity|].
          rewrite wB_value. change (2 ^ 53) with 9007199254740992 in Ol. lia. }
        destruct (tok_block t size Ot ltac:(lia)) as (hbs & Eh & Vh & Lh).
        exists (hbs ++ fbs). split; [|split].
        -- eapply enc_d_block; [exact Eh| |exact Mn| |lia|exact Ef].
           ++ rewrite Hs. cbn [List.length]. lia.
           ++ rewrite L. apply Nat2Z.inj. rewrite <- to_Z_nat, Hs. reflexivity.
        -- apply valid_bytes_app. split; assumption.
        -- rewrite length_app. cbn [obytes]. lia.
  - cbn [oval_ok] in O. apply andb_true_iff in O as [Os Ol]. apply Z.leb_le in Ol.
    pose proof (valid_of_forallb s Os) as V.
    cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
    assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
    split; [lia|]. split; [|split].
    + intros k K. rewrite gso by (apply int_neq; lia). reflexivity.
    + intros k K. assert (k = n) as -> by (apply to_Z_inj; lia). rewrite gss. discriminate.
    + intros M A.
      assert (Mn : M n = Some (OString s)).
      { rewrite A by lia. unfold aget. rewrite gss. cbn [option_map abs_obj].
        rewrite chunks_view_cons, chunks_view_nil, app_nil_r, to_list_of_list by assumption.
        reflexivity. }
      split; [constructor; exact Mn|].
      destruct (tok_string s V Ol) as (pre & Et & Vp & Lp).
      exists (pre ++ s). split; [|split].
      * eapply enc_d_string; [exact Et|exact Mn|lia].
      * apply valid_bytes_app. split; assumption.
      * rewrite length_app. cbn [obytes]. lia.
  - cbn [oval_ok] in O. apply word_okb_spec in O.
    cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
    assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
    split; [lia|]. split; [|split].
    + intros k K. rewrite gso by (apply int_neq; lia). reflexivity.
    + intros k K. assert (k = n) as -> by (apply to_Z_inj; lia). rewrite gss. discriminate.
    + intros M A.
      assert (Mn : M n = Some (ODouble z)) by (rewrite A by lia; unfold aget; rewrite gss; reflexivity).
      split; [constructor; exact Mn|].
      destruct (tok_double z O) as (bs & Et & Vb & Lb).
      exists bs. split; [eapply enc_d_double; [exact Et|exact Mn|lia]|].
      split; [exact Vb|cbn [obytes]; lia].
  - cbn [oval_ok] in O. apply word_okb_spec in O.
    cbn [palloc] in P. injection P as <- <- <-. cbn [ocount] in *.
    assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
    split; [lia|]. split; [|split].
    + intros k K. rewrite gso by (apply int_neq; lia). reflexivity.
    + intros k K. assert (k = n) as -> by (apply to_Z_inj; lia). rewrite gss. discriminate.
    + intros M A.
      assert (Mn : M n = Some (OInt64 z)) by (rewrite A by lia; unfold aget; rewrite gss; reflexivity).
      split; [constructor; exact Mn|].
      destruct (tok_int64 z O) as (bs & Et & Vb & Lb).
      exists bs. split; [eapply enc_d_int64; [exact Et|exact Mn|lia]|].
      split; [exact Vb|cbn [obytes]; lia].
Qed.

(** ** The header *)

Definition big_header (len nobj : int) : list char63 :=
  be_bytes 4 2224400063 ++ [0; 0; 0; 0]%uint63 ++ be_bytes 8 len ++ be_bytes 8 nobj ++
  be_bytes 8 0.

Lemma big_header_enc len nobj :
  header_enc (to_Z len) (to_Z nobj) (big_header len nobj) /\ valid_bytes (big_header len nobj) /\
  List.length (big_header len nobj) = 32%nat.
Proof.
  pose proof (to_Z_bounded len). pose proof (to_Z_bounded nobj). rewrite wB_value in *.
  unfold big_header. split; [|split].
  - right. exists (be_bytes 4 2224400063), [0; 0; 0; 0]%uint63, (be_bytes 8 len),
      (be_bytes 8 nobj), (be_bytes 8 0). rewrite !be_bytes_length.
    repeat split. all: rewrite be_bytes_small by (pows; lia); reflexivity.
  - repeat (apply valid_bytes_app; split); try apply be_bytes_valid.
    repeat (constructor; [cbn; lia|]); constructor.
  - rewrite !length_app, !be_bytes_length. reflexivity.
Qed.

(** ** The marshalling of an OCaml value *)

Lemma palloc_encodes v d h n :
  oval_ok v = true -> obytes v + 32 < wB -> palloc v Leaf 0%uint63 = (d, h, n) ->
  to_Z n = ocount v /\ rep (aget h) d v /\
  (forall k, aget h k <> None <-> to_Z k < to_Z n) /\
  exists bs, encodes (aget h) d bs /\ valid_bytes bs /\ Z.of_nat (List.length bs) < wB.
Proof.
  intros O B P. pose proof (ocount_le_obytes v). pose proof (ocount_nonneg v).
  destruct (palloc_ok v O Leaf 0%uint63 d h n ltac:(change (to_Z 0) with 0; lia) P)
    as (E & F & D & R).
  change (to_Z 0%uint63) with 0 in *.
  destruct (R (aget h) (fun k _ => eq_refl)) as (Rv & body & Ed & Vb & Lb).
  assert (Dom : forall k, aget h k <> None <-> to_Z k < to_Z n).
  { intros k. pose proof (to_Z_bounded k). unfold aget. split.
    - intros Hk. destruct (Z.lt_ge_cases (to_Z k) (to_Z n)) as [|G]; [assumption|].
      exfalso. apply Hk. rewrite F by lia. rewrite gempty. reflexivity.
    - intros Hk. specialize (D k ltac:(lia)). destruct (get h k); [discriminate|contradiction]. }
  split; [lia|]. split; [exact Rv|]. split; [exact Dom|].
  set (len := of_Z (Z.of_nat (List.length body))).
  assert (Hl : to_Z len = Z.of_nat (List.length body)).
  { unfold len. rewrite of_Z_spec, Z.mod_small; [reflexivity|]. rewrite wB_value in *. lia. }
  destruct (big_header_enc len n) as (He & Vh & Lh).
  exists (big_header len n ++ body). split; [|split].
  - exists (big_header len n), body, n. split; [reflexivity|].
    split; [rewrite <- Hl; exact He|]. split; [exact Ed|exact Dom].
  - apply valid_bytes_app. split; assumption.
  - rewrite length_app, Lh. lia.
Qed.

Lemma rep_ext M M' d v : (forall k, M k = M' k) -> rep M d v -> rep M' d v.
Proof.
  intros E. revert d v. apply (rep_ind' M (fun d v => rep M' d v)).
  - intros; constructor.
  - intros; constructor.
  - intros; constructor.
  - intros p tag fs vs G F. apply rep_block with fs; [rewrite <- E; exact G|].
    eapply Forall2_impl; [|exact F]. intros a b [_ Hb]. exact Hb.
  - intros p s G. apply rep_string. rewrite <- E. exact G.
  - intros p z G. apply rep_double. rewrite <- E. exact G.
  - intros p z G. apply rep_int64. rewrite <- E. exact G.
Qed.

(** The writer writes an OCaml value whose bounds hold *)
Theorem write_oval_some col v :
  oval_ok v = true -> obytes v + 32 < wB -> exists out, write_oval col v = Some out.
Proof.
  intros O B. unfold write_oval. rewrite O. apply Z.ltb_lt in B. rewrite B. cbn [andb].
  destruct (palloc v Leaf 0%uint63) as [[d h] n] eqn:P.
  apply Z.ltb_lt in B.
  destruct (palloc_encodes v d h n O B P) as (En & Rv & Dom & bs & Enc & V & L).
  destruct (write_encodes col h d n bs Enc V L Dom) as (out & W & _). exists out. exact W.
Qed.

(** The parser reads back what the writer writes: a heap that represents the value *)
Theorem write_oval_parse col v out :
  write_oval col v = Some out ->
  exists root h n, parse (of_chunks out) = Some (root, h, n) /\ rep (aget h) root v /\
    to_Z n = ocount v.
Proof.
  unfold write_oval. destruct (oval_ok v && (obytes v + 32 <? wB)) eqn:C; [|discriminate].
  apply andb_true_iff in C as [O B]. apply Z.ltb_lt in B.
  destruct (palloc v Leaf 0%uint63) as [[d h] n] eqn:P. intros W.
  destruct (palloc_encodes v d h n O B P) as (En & Rv & Dom & bs & Enc & V & L).
  destruct (write_encodes col h d n bs Enc V L Dom) as (out' & W' & Enc' & Lo).
  rewrite W in W'. injection W' as <-.
  destruct (parse_complete (aget h) d (of_chunks out)) as (h' & n' & P' & Eh).
  { rewrite view_of_chunks. exact Enc'. }
  { rewrite view_of_chunks. lia. }
  assert (n' = n) as ->.
  { apply (domain_unique (fun k => aget h k <> None)); [|exact Dom].
    intros k. rewrite <- Eh. apply (parse_domain _ _ _ _ P'). }
  exists d, h', n. split; [exact P'|]. split; [|exact En].
  apply (rep_ext (aget h)); [intros k; symmetry; apply Eh|exact Rv].
Qed.

(** ** The round trip of libraries *)

Lemma odepth_ocount v : Z.of_nat (odepth v) <= ocount v.
Proof.
  induction v as [|i|t fs IH|s|z|z] using oval_ind'; cbn [odepth ocount]; try lia.
  destruct fs as [|w ws]; [cbn; lia|].
  assert (Z.of_nat (list_max (map odepth (w :: ws))) <= zsum (map ocount (w :: ws))); [|lia].
  clear t. induction IH as [|x l Hx Hl IHl]; [cbn; lia|].
  cbn [map list_max fold_right zsum]. pose proof (ocount_nonneg x).
  change (fold_right Init.Nat.max 0%nat (map odepth l)) with (list_max (map odepth l)).
  assert (0 <= zsum (map ocount l)) by (apply zsum_nonneg, Forall_forall; intros; apply ocount_nonneg).
  lia.
Qed.

Lemma heap_fuel_spec n : heap_fuel n = S (Z.to_nat (to_Z n)).
Proof.
  unfold heap_fuel.
  enough (H : forall s, run fuel_step fuel_measure fuel_step_decreases s =
                        (snd s + Z.to_nat (to_Z (fst s)))%nat) by (rewrite H; cbn [fst snd]; lia).
  apply (run_ind fuel_step fuel_measure fuel_step_decreases
           (fun s r => r = (snd s + Z.to_nat (to_Z (fst s)))%nat)).
  - intros [i acc] r E. unfold fuel_step in E. destruct (i =? 0)%uint63 eqn:Z; [|discriminate].
    injection E as <-. apply eqb_correct in Z. subst i. cbn. lia.
  - intros [i acc] s' E IH. unfold fuel_step in E. destruct (i =? 0)%uint63 eqn:Z; [discriminate|].
    injection E as <-. rewrite IH. cbn [fst snd].
    assert (to_Z i <> 0) by (intros H; apply eqb_false_spec in Z; apply Z, to_Z_inj, H).
    pose proof (to_Z_bounded i).
    rewrite Uint63.sub_spec, to_Z_1, Z.mod_small by lia. lia.
Qed.

(** The writer writes a library whose bounds hold *)
Theorem write_library_some col c :
  oval_ok (enc_library c) = true -> obytes (enc_library c) + 32 < wB ->
  exists out, write_library col c = Some out.
Proof. apply write_oval_some. Qed.

(** The round trip: the parser reads back what the writer writes, and the decoder
    decodes the library from it, with the fuel that the checker gives it *)
Theorem write_library_dec col c out :
  wf_compiled_library c -> write_library col c = Some out ->
  exists root h n, parse (of_chunks out) = Some (root, h, n) /\
    exists m, dec_library h (heap_fuel n) root empty_memo = Some (c, m).
Proof.
  intros W Wr. destruct (write_oval_parse col _ out Wr) as (root & h & n & P & R & En).
  exists root, h, n. split; [exact P|].
  destruct (dec_library_complete h (heap_fuel n) c root W R) as (m & D & _).
  - rewrite heap_fuel_spec. pose proof (odepth_ocount (enc_library c)).
    pose proof (to_Z_bounded n). lia.
  - exists m. exact D.
Qed.
