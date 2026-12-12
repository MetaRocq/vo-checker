(** * The writer of kernel values

    The converse of decoding (Decode.v): a kernel value is encoded as an OCaml value
    (Kernel.v), whose objects are allocated in a heap ([salloc]), which is marshalled
    (MarshalWrite.v). The objects are numbered in preorder, as the writer numbers them,
    and shared: an object equal to one already allocated is not allocated again, but
    the writer refers to the first one. The positions that the encodings leave out
    ([VAny]) are written as [0].

    The objects allocated are found by their contents, in a hash table ([table]): the
    tag of a block and the data of its fields, so that comparing two blocks compares
    their fields, not the values that they represent. A block is numbered before its
    fields, which are allocated first; when they are all found in the table, so is
    the block, if it was allocated before, and its number is given back. Equal values
    are shared: OCaml's [Marshal] shares the objects that are physically equal, which
    are equal, so that the writer shares at least as much as Rocq's, and does not write
    Rocq's marshalling byte for byte.

    The marshalling format bounds the tags of the blocks, their sizes, the bytes of
    the strings and the length of the whole: the writer checks these bounds on the
    OCaml value ([oval_ok], [obytes]) and fails when they do not hold, which they do
    for the values of Rocq's libraries.

    The round trip ([write_library_dec]): the parser reads back what the writer
    writes, and the decoder decodes the library from it, with the fuel that the
    checker gives it ([heap_fuel]): the depth of the value is at most the number of
    objects of the heap ([bounded]). The objects and the information of a library
    are left out: the writer writes [0] for them ([enc_library]). *)

From Stdlib Require Import Bool ZArith Lia List Uint63 PrimString PrimStringAxioms.
From MetaRocq.VoChecker Require Import Run IntMap Cursor Marshal MarshalCorrect MarshalComplete
  MarshalWrite MarshalWriteCorrect OValue Kernel Decode DecodeCorrect DecodeComplete.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** The table of the objects allocated *)

Definition data_eqb (a b : data) : bool :=
  match a, b with
  | DInt i, DInt j => i =? j
  | DPtr i, DPtr j => i =? j
  | DAtom i, DAtom j => i =? j
  | _, _ => false
  end.

Fixpoint list_eqb {A} (f : A -> A -> bool) (l l' : list A) : bool :=
  match l, l' with
  | [], [] => true
  | x :: l, y :: l' => f x y && list_eqb f l l'
  | _, _ => false
  end.

Definition word_eqb (w w' : word64) : bool :=
  Z.eqb (hi32 w) (hi32 w') && Z.eqb (lo32 w) (lo32 w').

Definition obj_eqb (o o' : obj) : bool :=
  match o, o' with
  | OBlock t fs, OBlock t' fs' => (t =? t') && list_eqb data_eqb fs fs'
  | OString s, OString s' => list_eqb Uint63.eqb s s'
  | ODouble w, ODouble w' => word_eqb w w'
  | OInt64 w, OInt64 w' => word_eqb w w'
  | _, _ => false
  end.

Definition mix (h x : int) : int := h * 31 + x.

Definition data_hash (d : data) : int :=
  match d with DInt i => i * 3 | DPtr p => p * 3 + 1 | DAtom t => t * 3 + 2 end.

Definition word_hash (w : word64) : int := mix (of_Z (hi32 w)) (of_Z (lo32 w)).

(** The hash of an object, on 24 bits: the depth of the map of the buckets *)
Definition obj_hash (o : obj) : int :=
  (match o with
   | OBlock t fs => fold_left (fun h d => mix h (data_hash d)) fs (mix 1 t)
   | OString s => fold_left mix s 2
   | ODouble w => mix 3 (word_hash w)
   | OInt64 w => mix 4 (word_hash w)
   end) land 16777215.

(** The objects allocated and their numbers, in buckets by their hashes *)
Definition table := tree (list (obj * int)).

Definition bucket (T : table) (k : int) : list (obj * int) :=
  match get T k with Some l => l | None => [] end.

Fixpoint assoc (o : obj) (l : list (obj * int)) : option int :=
  match l with
  | [] => None
  | (o', p) :: l => if obj_eqb o o' then Some p else assoc o l
  end.

Definition tfind (T : table) (o : obj) : option int := assoc o (bucket T (obj_hash o)).

Definition tadd (T : table) (o : obj) (p : int) : table :=
  let k := obj_hash o in set T k ((o, p) :: bucket T k).

(** ** Allocation *)

(** An object without fields: found in the table, or allocated *)
Definition sleaf (o : obj) (ho : hobj) (h : heap) (n : int) (T : table)
  : data * heap * int * table :=
  match tfind T o with
  | Some p => (DPtr p, h, n, T)
  | None => (DPtr n, set h n ho, n + 1, tadd T o n)
  end.

(** The objects of [v] added to [h], numbered from [n] on in preorder, with the objects
    allocated [T]: the data of [v], the heap, the next free number and the table *)
Fixpoint salloc (v : oval) (h : heap) (n : int) (T : table) : data * heap * int * table :=
  let fix sallocs (l : list oval) (h : heap) (n : int) (T : table)
    : list data * heap * int * table :=
    match l with
    | [] => ([], h, n, T)
    | v :: l =>
      let '(d, h, n, T) := salloc v h n T in
      let '(ds, h, n, T) := sallocs l h n T in
      (d :: ds, h, n, T)
    end in
  match v with
  | VAny => (DInt 0, h, n, T)
  | VInt i => (DInt i, h, n, T)
  | VBlock tag [] => (DAtom tag, h, n, T)
  | VBlock tag fs =>
    let '(ds, h1, n1, T1) := sallocs fs h (n + 1) T in
    match if n1 =? n + 1 then tfind T1 (OBlock tag ds) else None with
    | Some p => (DPtr p, h1, n, T1)
    | None => (DPtr n, set h1 n (OBlock tag ds), n1, tadd T1 (OBlock tag ds) n)
    end
  | VString s => sleaf (OString s) (OString [of_list s]) h n T
  | VDouble z => sleaf (ODouble z) (ODouble z) h n T
  | VInt64 z => sleaf (OInt64 z) (OInt64 z) h n T
  end.

(** The fields of a block, as [salloc] allocates them *)
Fixpoint sallocs (l : list oval) (h : heap) (n : int) (T : table)
  : list data * heap * int * table :=
  match l with
  | [] => ([], h, n, T)
  | v :: l =>
    let '(d, h, n, T) := salloc v h n T in
    let '(ds, h, n, T) := sallocs l h n T in
    (d :: ds, h, n, T)
  end.

Lemma salloc_block tag v vs h n T :
  salloc (VBlock tag (v :: vs)) h n T =
  let '(ds, h1, n1, T1) := sallocs (v :: vs) h (n + 1) T in
  match if n1 =? n + 1 then tfind T1 (OBlock tag ds) else None with
  | Some p => (DPtr p, h1, n, T1)
  | None => (DPtr n, set h1 n (OBlock tag ds), n1, tadd T1 (OBlock tag ds) n)
  end.
Proof.
  cbn [salloc sallocs]. destruct (salloc v h (n + 1) T) as [[[d h0] n0] T0].
  match goal with |- context [?F vs h0 n0 T0] =>
    lazymatch F with sallocs => fail | _ => idtac end;
    assert (E : forall l h m T, F l h m T = sallocs l h m T); [|rewrite E; reflexivity] end.
  induction l as [|w ws IH]; intros h' m T'; [reflexivity|].
  cbn [sallocs]. destruct (salloc w h' m T') as [[[d' h1] n1] T1]. rewrite IH. reflexivity.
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
    let '(d, h, n, _) := salloc v Leaf 0%uint63 Leaf in write col h d n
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

Lemma tok_shared (o : int) :
  exists bs, token_enc (TShared o) bs /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  pose proof (to_Z_bound o). exists (20%uint63 :: be_bytes 8 o). split; [|split].
  - apply enc_shared64; [reflexivity|apply be_bytes_length|].
    rewrite be_bytes_small by (pows; lia). reflexivity.
  - constructor; [cbn; lia|apply be_bytes_valid].
  - cbn [List.length]. rewrite be_bytes_length. lia.
Qed.

(** A reference to the object [p], allocated before [n] *)
Lemma shared_ok M (n p : int) :
  to_Z p < to_Z n ->
  exists bs, enc_data M n (DPtr p) bs n /\ valid_bytes bs /\ (List.length bs <= 9)%nat.
Proof.
  intros L. pose proof (to_Z_bounded p). pose proof (to_Z_bounded n).
  destruct (tok_shared (n - p)) as (bs & E & V & Lb).
  assert (S1 : to_Z (n - p)%uint63 = to_Z n - to_Z p)
    by (rewrite Uint63.sub_spec, Z.mod_small; lia).
  assert (S2 : (n - (n - p))%uint63 = p)
    by (apply to_Z_inj; rewrite Uint63.sub_spec, S1, Z.mod_small; lia).
  exists bs. split; [|split; assumption]. rewrite <- S2. apply enc_d_shared; [exact E|lia].
Qed.

(** ** The table, specified *)

Lemma list_eqb_spec {A} (f : A -> A -> bool) :
  (forall x y, f x y = true -> x = y) -> forall l l', list_eqb f l l' = true -> l = l'.
Proof.
  intros F. induction l as [|x l IH]; intros [|y l'] E; cbn in E; try discriminate;
    [reflexivity|].
  apply andb_true_iff in E as [E1 E2]. f_equal; auto.
Qed.

Lemma data_eqb_spec a b : data_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; intros E; try discriminate; apply eqb_spec in E; subst; reflexivity. Qed.

Lemma word_eqb_spec w w' : word_eqb w w' = true -> w = w'.
Proof.
  destruct w, w'. unfold word_eqb. cbn. rewrite andb_true_iff, !Z.eqb_eq. intros [-> ->].
  reflexivity.
Qed.

Lemma obj_eqb_spec o o' : obj_eqb o o' = true -> o = o'.
Proof.
  destruct o, o'; cbn; intros E; try discriminate.
  - apply andb_true_iff in E as [E1 E2]. apply eqb_spec in E1.
    apply (list_eqb_spec _ data_eqb_spec) in E2. subst. reflexivity.
  - apply (list_eqb_spec _ (fun x y H => proj1 (eqb_spec x y) H)) in E. subst. reflexivity.
  - apply word_eqb_spec in E. subst. reflexivity.
  - apply word_eqb_spec in E. subst. reflexivity.
Qed.

(** [o] is numbered [p] in the table [T] *)
Definition tin (T : table) (o : obj) (p : int) : Prop := exists k, In (o, p) (bucket T k).

Lemma tin_empty o p : ~ tin Leaf o p.
Proof. intros [k I]. unfold bucket in I. rewrite gempty in I. destruct I. Qed.

Lemma tfind_tin T o p : tfind T o = Some p -> tin T o p.
Proof.
  unfold tfind. intros H. exists (obj_hash o). revert H.
  induction (bucket T (obj_hash o)) as [|[o' p'] l IH]; cbn; [discriminate|].
  destruct (obj_eqb o o') eqn:E.
  - intros H. injection H as <-. apply obj_eqb_spec in E. subst. left. reflexivity.
  - intros H. right. auto.
Qed.

Lemma tin_tadd T o p o' p' : tin (tadd T o p) o' p' -> (o' = o /\ p' = p) \/ tin T o' p'.
Proof.
  unfold tin, tadd, bucket. intros [k I].
  destruct (k =? obj_hash o)%uint63 eqn:E.
  - apply eqb_spec in E. subst k. rewrite gss in I. destruct I as [I|I].
    + injection I as -> ->. left. split; reflexivity.
    + right. exists (obj_hash o). exact I.
  - apply eqb_false_spec in E. rewrite gso in I by congruence. right. exists k. exact I.
Qed.

(** ** The depth of the objects *)

(** The paths from [d] in [M] go through at most [k] blocks that have fields *)
Inductive bounded (M : int -> option obj) : Z -> data -> Prop :=
| bnd_int k i : 0 <= k -> bounded M k (DInt i)
| bnd_atom k t : 0 <= k -> bounded M k (DAtom t)
| bnd_block k k' p t ds :
    M p = Some (OBlock t ds) -> Forall (bounded M k) ds -> 0 <= k < k' -> bounded M k' (DPtr p)
| bnd_leaf k p o :
    M p = Some o -> (forall t ds, o <> OBlock t ds) -> 0 <= k -> bounded M k (DPtr p).

Lemma bounded_nonneg M k d : bounded M k d -> 0 <= k.
Proof. destruct 1; lia. Qed.

Lemma bounded_mono M k k' d : bounded M k d -> k <= k' -> bounded M k' d.
Proof.
  intros B L. destruct B.
  - constructor. lia.
  - constructor. lia.
  - eapply bnd_block; [eassumption|eassumption|lia].
  - eapply bnd_leaf; [eassumption|assumption|lia].
Qed.

Lemma list_max_Z (l : list nat) k :
  0 <= k -> Forall (fun x => Z.of_nat x <= k) l -> Z.of_nat (list_max l) <= k.
Proof.
  intros K F. induction F as [|x l Hx F IH]; cbn [list_max fold_right]; [lia|].
  change (fold_right Init.Nat.max 0%nat l) with (list_max l). lia.
Qed.

(** The depth of a value is at most the number of blocks on the paths of the heap
    that represents it *)
Lemma rep_bounded M d v : rep M d v -> forall k, bounded M k d -> Z.of_nat (odepth v) <= k.
Proof.
  revert d v.
  apply (rep_ind' M (fun d v => forall k, bounded M k d -> Z.of_nat (odepth v) <= k)).
  - intros d k B. apply bounded_nonneg in B. cbn. lia.
  - intros i k B. apply bounded_nonneg in B. cbn. lia.
  - intros t k B. apply bounded_nonneg in B. cbn. lia.
  - intros p t fs vs G F k B. inversion B as [| |k0 k1 p1 t1 ds G' Fd K| k1 p1 o G' NB K];
      subst; rewrite G in G'.
    + injection G' as <- <-.
      assert (Fv : Forall (fun v => Z.of_nat (odepth v) <= k0) vs).
      { clear G B. induction F as [|d v fs vs [_ Hd] _ IH]; constructor;
          inversion Fd; subst; auto. }
      destruct vs as [|w ws]; [cbn; lia|].
      cbn [odepth]. assert (Z.of_nat (list_max (map odepth (w :: ws))) <= k0); [|lia].
      apply list_max_Z; [lia|]. apply Forall_map. exact Fv.
    + injection G' as <-. exfalso. eapply NB. reflexivity.
  - intros p s G k B. apply bounded_nonneg in B. cbn. lia.
  - intros p z G k B. apply bounded_nonneg in B. cbn. lia.
  - intros p z G k B. apply bounded_nonneg in B. cbn. lia.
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

Lemma obytes_ge9 v : 9 <= obytes v.
Proof.
  induction v using oval_ind'; cbn [obytes]; try lia.
  assert (0 <= zsum (map obytes fs)); [|lia].
  apply zsum_nonneg. eapply Forall_impl; [|exact H]. cbn. intros. lia.
Qed.

Lemma ocount_le_obytes v : ocount v <= obytes v.
Proof.
  induction v using oval_ind'; cbn [ocount obytes]; try lia.
  destruct fs as [|w fs]; [cbn [map zsum]; lia|].
  assert (zsum (map ocount (w :: fs)) <= zsum (map obytes (w :: fs))); [|lia].
  clear t. induction H; cbn [map zsum]; lia.
Qed.

(** [M] extends the heap [h] *)
Definition ext (M : int -> option obj) (h : heap) : Prop :=
  forall k o, aget h k = Some o -> M k = Some o.

(** [h'] extends [h] *)
Definition sub (h h' : heap) : Prop := forall k o, get h k = Some o -> get h' k = Some o.

(** The objects of [h] are numbered below [n] *)
Definition fresh (h : heap) (n : int) : Prop := forall k, to_Z n <= to_Z k -> get h k = None.

(** The objects of the table [T] are in the heap [h], numbered below [n], and the paths
    from them go through at most [D] blocks *)
Definition tinv (h : heap) (n : int) (T : table) (D : Z) : Prop :=
  forall o p, tin T o p ->
    to_Z p < to_Z n /\ aget h p = Some o /\ forall M, ext M h -> bounded M D (DPtr p).

Lemma ext_sub M h h' : sub h h' -> ext M h' -> ext M h.
Proof.
  intros S E k o A. apply E. unfold aget in *. destruct (get h k) eqn:G; [|discriminate].
  rewrite (S _ _ G). exact A.
Qed.

Lemma aget_sub h h' k o : sub h h' -> aget h k = Some o -> aget h' k = Some o.
Proof.
  intros S A. unfold aget in *. destruct (get h k) eqn:G; [|discriminate].
  rewrite (S _ _ G). exact A.
Qed.

Lemma sub_refl h : sub h h.
Proof. intros k o G. exact G. Qed.

Lemma sub_frame h h' (n n' : int) :
  fresh h n -> (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) -> sub h h'.
Proof.
  intros F E k o G. rewrite E; [exact G|]. intros [K _]. rewrite (F k K) in G. discriminate.
Qed.

Lemma sub_set h n o : get h n = None -> sub h (set h n o).
Proof. intros N k o' G. rewrite gso; [exact G|]. intros E. subst k. congruence. Qed.

Lemma fresh_frame h h' (n n' : int) :
  fresh h n -> to_Z n <= to_Z n' ->
  (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) -> fresh h' n'.
Proof. intros F L E k K. rewrite E by lia. apply F. lia. Qed.

Lemma tinv_mono h h' n n' T D D' :
  tinv h n T D -> sub h h' -> to_Z n <= to_Z n' -> D <= D' -> tinv h' n' T D'.
Proof.
  intros I S L L' o p Tn. destruct (I o p Tn) as (P & A & B). split; [lia|].
  split; [eapply aget_sub; eassumption|].
  intros M E. eapply bounded_mono; [apply B; eapply ext_sub; eassumption|lia].
Qed.

Lemma tinv_empty : tinv Leaf 0 Leaf 0.
Proof. intros o p Tn. destruct (tin_empty o p Tn). Qed.

Lemma int_neq (k n : int) : to_Z k <> to_Z n -> k <> n.
Proof. intros H ->. apply H. reflexivity. Qed.

Lemma valid_of_forallb s :
  forallb (fun b => (b <? 256)%uint63) s = true -> valid_bytes s.
Proof.
  intros F. apply Forall_forall. intros b I. rewrite forallb_forall in F.
  specialize (F b I). apply ltb_spec in F. pose proof (to_Z_bounded b).
  change (to_Z 256) with 256 in F. lia.
Qed.

(** What the allocation of [v] in [h] from [n] on, with a table whose objects are
    bounded by [D], gives: the objects numbered from [n] to [n'], the table of the
    objects of [h'], bounded by [D] and the number of objects allocated, and, in every
    extension of [h'], the representation of [v], bounded likewise, and its marshalling *)
Definition alloc_post (v : oval) (h : heap) (n : int) (D : Z)
  (d : data) (h' : heap) (n' : int) (T' : table) : Prop :=
  to_Z n <= to_Z n' <= to_Z n + ocount v /\
  (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) /\
  (forall k, to_Z n <= to_Z k < to_Z n' -> get h' k <> None) /\
  tinv h' n' T' (D + (to_Z n' - to_Z n)) /\
  (forall M, ext M h' -> rep M d v /\ bounded M (D + (to_Z n' - to_Z n)) d /\
     exists bs, enc_data M n d bs n' /\ valid_bytes bs /\ Z.of_nat (List.length bs) <= obytes v).

Definition alloc_ok (v : oval) : Prop :=
  oval_ok v = true -> forall h n T D d h' n' T',
  0 <= D -> to_Z n + ocount v < wB -> fresh h n -> tinv h n T D ->
  salloc v h n T = (d, h', n', T') -> alloc_post v h n D d h' n' T'.

Lemma sleaf_ok v o ho h n T D d h' n' T' :
  abs_obj ho = o -> (forall t ds, o <> OBlock t ds) ->
  (forall M p, M p = Some o -> rep M (DPtr p) v) ->
  (exists bs, (forall M, M n = Some o -> enc_data M n (DPtr n) bs (n + 1)) /\
     valid_bytes bs /\ Z.of_nat (List.length bs) <= obytes v) ->
  ocount v = 1 -> 0 <= D -> to_Z n + 1 < wB -> fresh h n -> tinv h n T D ->
  sleaf o ho h n T = (d, h', n', T') -> alloc_post v h n D d h' n' T'.
Proof.
  intros Ho NB R Enc C1 D0 B F I P. pose proof (obytes_ge9 v).
  unfold sleaf in P. unfold alloc_post. rewrite C1.
  destruct (tfind T o) as [p|] eqn:Fd.
  - injection P as <- <- <- <-. destruct (I o p (tfind_tin _ _ _ Fd)) as (Lp & Ap & Bp).
    split; [lia|]. split; [auto|]. split; [intros; lia|].
    split; [eapply tinv_mono; [exact I|apply sub_refl|lia|lia]|].
    intros M E. split; [apply R, E, Ap|].
    split; [eapply bounded_mono; [apply Bp, E|lia]|].
    destruct (shared_ok M n p Lp) as (bs & Ed & V & L).
    exists bs. split; [exact Ed|]. split; [exact V|lia].
  - injection P as <- <- <- <-.
    assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
    assert (Hn : get h n = None) by (apply F; lia).
    assert (An : aget (set h n ho) n = Some o)
      by (unfold aget; rewrite gss; cbn [option_map]; rewrite Ho; reflexivity).
    split; [lia|]. split; [|split; [|split]].
    + intros k K. rewrite gso by (apply int_neq; lia). reflexivity.
    + intros k K. assert (k = n) as -> by (apply to_Z_inj; lia). rewrite gss. discriminate.
    + intros o' p' Tn. apply tin_tadd in Tn as [[-> ->]|Tn].
      * split; [lia|]. split; [exact An|]. intros M E.
        apply bnd_leaf with o; [apply E, An|exact NB|lia].
      * eapply tinv_mono; [exact I|apply sub_set, Hn|lia|lia|exact Tn].
    + intros M E. assert (Mn : M n = Some o) by (apply E, An).
      split; [apply R, Mn|]. split; [apply bnd_leaf with o; [exact Mn|exact NB|lia]|].
      destruct Enc as (bs & Ed & V & L). exists bs. split; [apply Ed, Mn|].
      split; [exact V|exact L].
Qed.

Lemma sallocs_ok l :
  Forall alloc_ok l -> forallb oval_ok l = true -> forall h n T D ds h' n' T',
  0 <= D -> to_Z n + zsum (map ocount l) < wB -> fresh h n -> tinv h n T D ->
  sallocs l h n T = (ds, h', n', T') ->
  to_Z n <= to_Z n' <= to_Z n + zsum (map ocount l) /\
  (forall k, ~ (to_Z n <= to_Z k < to_Z n') -> get h' k = get h k) /\
  (forall k, to_Z n <= to_Z k < to_Z n' -> get h' k <> None) /\
  tinv h' n' T' (D + (to_Z n' - to_Z n)) /\
  (forall M, ext M h' -> Forall2 (rep M) ds l /\
     Forall (bounded M (D + (to_Z n' - to_Z n))) ds /\
     exists bs, enc_fields M n ds bs n' /\ valid_bytes bs /\
       Z.of_nat (List.length bs) <= zsum (map obytes l)) /\
  List.length ds = List.length l.
Proof.
  induction l as [|v l IH]; intros A O h n T D ds h' n' T' D0 B F I P; cbn in P.
  - injection P as <- <- <- <-. cbn. split; [lia|]. split; [auto|]. split; [intros; lia|].
    split; [eapply tinv_mono; [exact I|apply sub_refl|lia|lia]|]. split; [|reflexivity].
    intros M _. split; [constructor|]. split; [constructor|].
    exists []. split; [constructor|]. split; [constructor|cbn; lia].
  - inversion A as [|? ? Av Al]; subst. cbn [forallb] in O. apply andb_true_iff in O as [Ov Ol].
    destruct (salloc v h n T) as [[[d h1] n1] T1] eqn:Pv.
    destruct (sallocs l h1 n1 T1) as [[[ds1 h2] n2] T2] eqn:Pl.
    injection P as <- <- <- <-. cbn [map zsum] in *.
    pose proof (ocount_nonneg v).
    assert (Zl : 0 <= zsum (map ocount l))
      by (apply zsum_nonneg, Forall_forall; intros; apply ocount_nonneg).
    destruct (Av Ov h n T D d h1 n1 T1 D0 ltac:(lia) F I Pv) as (E1 & F1 & Dm1 & I1 & R1).
    assert (Fh1 : fresh h1 n1) by (eapply fresh_frame; [exact F|lia|exact F1]).
    destruct (IH Al Ol h1 n1 T1 (D + (to_Z n1 - to_Z n)) ds1 h2 n2 T2 ltac:(lia) ltac:(lia)
                Fh1 I1 Pl) as (E2 & F2 & Dm2 & I2 & R2 & L2).
    assert (S12 : sub h1 h2) by (eapply sub_frame; [exact Fh1|exact F2]).
    split; [lia|]. split; [|split; [|split; [|split]]].
    + intros k K. rewrite F2 by lia. apply F1. lia.
    + intros k K. destruct (Z.lt_ge_cases (to_Z k) (to_Z n1)).
      * rewrite F2 by lia. apply Dm1. lia.
      * apply Dm2. lia.
    + replace (D + (to_Z n2 - to_Z n)) with (D + (to_Z n1 - to_Z n) + (to_Z n2 - to_Z n1))
        by lia. exact I2.
    + intros M Ex. destruct (R1 M (ext_sub _ _ _ S12 Ex)) as (Rv & Bv & bs1 & Ed1 & V1 & L1).
      destruct (R2 M Ex) as (Rl & Bl & bs2 & Ed2 & V2 & L2').
      split; [constructor; assumption|]. split.
      * constructor; [eapply bounded_mono; [exact Bv|lia]|].
        eapply Forall_impl; [|exact Bl]. intros x Bx. eapply bounded_mono; [exact Bx|lia].
      * exists (bs1 ++ bs2). split; [econstructor; eassumption|].
        split; [apply valid_bytes_app; split; assumption|]. rewrite length_app. lia.
    + cbn. f_equal. exact L2.
Qed.

(** The objects of [v], allocated: [v] is represented, and has a marshalling *)
Lemma salloc_ok v : alloc_ok v.
Proof.
  induction v as [|i|t fs IH|s|z|z] using oval_ind'; intros O h n T D d h' n' T' D0 B F I P;
    unfold alloc_post.
  - cbn [salloc] in P. injection P as <- <- <- <-. cbn [ocount] in *.
    split; [lia|]. split; [auto|]. split; [intros; lia|].
    split; [eapply tinv_mono; [exact I|apply sub_refl|lia|lia]|].
    intros M _. split; [constructor|]. split; [constructor; lia|].
    destruct (tok_int 0) as (bs & E & V & L).
    exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes]; lia].
  - cbn [salloc] in P. injection P as <- <- <- <-. cbn [ocount] in *.
    split; [lia|]. split; [auto|]. split; [intros; lia|].
    split; [eapply tinv_mono; [exact I|apply sub_refl|lia|lia]|].
    intros M _. split; [constructor|]. split; [constructor; lia|].
    destruct (tok_int i) as (bs & E & V & L).
    exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes]; lia].
  - cbn [oval_ok] in O. apply andb_true_iff in O as [O Of]. apply andb_true_iff in O as [Ot Ol].
    apply ltb_spec in Ot. apply Z.ltb_lt in Ol. change (to_Z 256) with 256 in Ot.
    destruct fs as [|w ws].
    + cbn [salloc] in P. injection P as <- <- <- <-. cbn [ocount] in *.
      split; [lia|]. split; [auto|]. split; [intros; lia|].
      split; [eapply tinv_mono; [exact I|apply sub_refl|lia|lia]|].
      intros M _. split; [constructor|]. split; [constructor; lia|].
      destruct (tok_block t 0 Ot ltac:(cbn; lia)) as (bs & E & V & L).
      exists bs. split; [constructor; exact E|]. split; [exact V|cbn [obytes map zsum]; lia].
    + rewrite salloc_block in P.
      destruct (sallocs (w :: ws) h (n + 1) T) as [[[ds h1] n1] T1] eqn:Ps.
      cbn [ocount] in B |- *.
      assert (S0 : 0 <= zsum (map ocount (w :: ws)))
        by (apply zsum_nonneg, Forall_forall; intros; apply ocount_nonneg).
      assert (Sn : to_Z (n + 1)%uint63 = to_Z n + 1) by (apply succ_spec; lia).
      pose proof (obytes_ge9 (VBlock t (w :: ws))) as O9.
      destruct (sallocs_ok (w :: ws) IH Of h (n + 1) T D ds h1 n1 T1 D0 ltac:(lia)
                  ltac:(intros k K; apply F; lia)
                  ltac:(eapply tinv_mono; [exact I|apply sub_refl|lia|lia]) Ps)
        as (E & Fr & Dm & I1 & R & L).
      assert (Hn1 : get h1 n = None) by (rewrite Fr by lia; apply F; lia).
      destruct (if (n1 =? n + 1)%uint63 then tfind T1 (OBlock t ds) else None)
        as [p|] eqn:Fd.
      * destruct (n1 =? n + 1)%uint63 eqn:En; [|discriminate].
        apply eqb_spec in En. subst n1. injection P as <- <- <- <-.
        destruct (I1 _ _ (tfind_tin _ _ _ Fd)) as (Lp & Ap & Bp).
        assert (Ne : forall q o, aget h1 q = Some o -> to_Z q <> to_Z n).
        { intros q o Aq Eq. apply to_Z_inj in Eq. subst q. unfold aget in Aq.
          rewrite Hn1 in Aq. discriminate. }
        pose proof (Ne _ _ Ap).
        split; [lia|]. split; [|split; [intros; lia|split]].
        -- intros k _. apply Fr. lia.
        -- intros o' p' Tn. destruct (I1 o' p' Tn) as (Lq & Aq & Bq).
           pose proof (Ne _ _ Aq). split; [lia|]. split; [exact Aq|].
           intros M Ex. eapply bounded_mono; [apply Bq, Ex|lia].
        -- intros M Ex. destruct (R M Ex) as (Rf & _).
           split; [eapply rep_block; [apply Ex, Ap|exact Rf]|].
           split; [eapply bounded_mono; [apply Bp, Ex|lia]|].
           destruct (shared_ok M n p ltac:(lia)) as (bs & Ed & V & Lb).
           exists bs. split; [exact Ed|]. split; [exact V|lia].
      * injection P as <- <- <- <-.
        assert (An : aget (set h1 n (OBlock t ds)) n = Some (OBlock t ds))
          by (unfold aget; rewrite gss; reflexivity).
        assert (S1 : sub h1 (set h1 n (OBlock t ds))) by (apply sub_set, Hn1).
        split; [lia|]. split; [|split; [|split]].
        -- intros k K. rewrite gso by (apply int_neq; lia). apply Fr. lia.
        -- intros k K. destruct (Z.eq_dec (to_Z k) (to_Z n)) as [Ek|Ek].
           ++ apply to_Z_inj in Ek. subst k. rewrite gss. discriminate.
           ++ rewrite gso by (apply int_neq; lia). apply Dm. lia.
        -- intros o' p' Tn. apply tin_tadd in Tn as [[-> ->]|Tn].
           ++ split; [lia|]. split; [exact An|]. intros M Ex.
              destruct (R M (ext_sub _ _ _ S1 Ex)) as (_ & Bf & _).
              eapply bnd_block; [apply Ex, An|exact Bf|lia].
           ++ eapply tinv_mono; [exact I1|exact S1|lia|lia|exact Tn].
        -- intros M Ex. assert (Mn : M n = Some (OBlock t ds)) by (apply Ex, An).
           destruct (R M (ext_sub _ _ _ S1 Ex)) as (Rf & Bf & fbs & Ef & Vf & Lf).
           split; [econstructor; eassumption|].
           split; [eapply bnd_block; [exact Mn|exact Bf|lia]|].
           set (size := of_Z (Z.of_nat (List.length (w :: ws)))).
           assert (Hs : to_Z size = Z.of_nat (List.length (w :: ws))).
           { unfold size. rewrite of_Z_spec, Z.mod_small; [reflexivity|].
             rewrite wB_value. change (2 ^ 53) with 9007199254740992 in Ol. lia. }
           destruct (tok_block t size Ot ltac:(lia)) as (hbs & Eh & Vh & Lh).
           exists (hbs ++ fbs). split; [|split].
           ++ eapply enc_d_block; [exact Eh| |exact Mn| |lia|exact Ef].
              ** rewrite Hs. cbn [List.length]. lia.
              ** rewrite L. apply Nat2Z.inj. rewrite <- to_Z_nat, Hs. reflexivity.
           ++ apply valid_bytes_app. split; assumption.
           ++ rewrite length_app. cbn [obytes]. lia.
  - cbn [oval_ok] in O. apply andb_true_iff in O as [Os Ol]. apply Z.leb_le in Ol.
    pose proof (valid_of_forallb s Os) as V. cbn [salloc] in P. cbn [ocount] in B.
    apply (sleaf_ok _ (OString s) (OString [of_list s]) h n T D d h' n' T'); try assumption.
    + cbn [abs_obj]. rewrite chunks_view_cons, chunks_view_nil, app_nil_r, to_list_of_list
        by assumption. reflexivity.
    + discriminate.
    + intros M p G. apply rep_string. exact G.
    + destruct (tok_string s V Ol) as (pre & Et & Vp & Lp). exists (pre ++ s). split; [|split].
      * intros M Mn. eapply enc_d_string; [exact Et|exact Mn|lia].
      * apply valid_bytes_app. split; assumption.
      * rewrite length_app. cbn [obytes]. lia.
    + reflexivity.
  - cbn [oval_ok] in O. apply word_okb_spec in O. cbn [salloc] in P. cbn [ocount] in B.
    apply (sleaf_ok _ (ODouble z) (ODouble z) h n T D d h' n' T'); try assumption.
    + reflexivity.
    + discriminate.
    + intros M p G. apply rep_double. exact G.
    + destruct (tok_double z O) as (bs & Et & Vb & Lb). exists bs. split; [|split].
      * intros M Mn. eapply enc_d_double; [exact Et|exact Mn|lia].
      * exact Vb.
      * cbn [obytes]. lia.
    + reflexivity.
  - cbn [oval_ok] in O. apply word_okb_spec in O. cbn [salloc] in P. cbn [ocount] in B.
    apply (sleaf_ok _ (OInt64 z) (OInt64 z) h n T D d h' n' T'); try assumption.
    + reflexivity.
    + discriminate.
    + intros M p G. apply rep_int64. exact G.
    + destruct (tok_int64 z O) as (bs & Et & Vb & Lb). exists bs. split; [|split].
      * intros M Mn. eapply enc_d_int64; [exact Et|exact Mn|lia].
      * exact Vb.
      * cbn [obytes]. lia.
    + reflexivity.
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

Lemma salloc_encodes v d h n T :
  oval_ok v = true -> obytes v + 32 < wB -> salloc v Leaf 0%uint63 Leaf = (d, h, n, T) ->
  to_Z n <= ocount v /\ Z.of_nat (odepth v) <= to_Z n /\ rep (aget h) d v /\
  (forall k, aget h k <> None <-> to_Z k < to_Z n) /\
  exists bs, encodes (aget h) d bs /\ valid_bytes bs /\ Z.of_nat (List.length bs) < wB.
Proof.
  intros O B P. pose proof (ocount_le_obytes v). pose proof (ocount_nonneg v).
  destruct (salloc_ok v O Leaf 0%uint63 Leaf 0 d h n T ltac:(lia)
              ltac:(change (to_Z 0) with 0; lia) ltac:(intros k _; apply gempty) tinv_empty P)
    as (E & F & D & _ & R).
  change (to_Z 0%uint63) with 0 in *.
  destruct (R (aget h) (fun k o A => A)) as (Rv & Bv & body & Ed & Vb & Lb).
  pose proof (rep_bounded _ _ _ Rv _ Bv).
  assert (Dom : forall k, aget h k <> None <-> to_Z k < to_Z n).
  { intros k. pose proof (to_Z_bounded k). unfold aget. split.
    - intros Hk. destruct (Z.lt_ge_cases (to_Z k) (to_Z n)) as [|G]; [assumption|].
      exfalso. apply Hk. rewrite F by lia. rewrite gempty. reflexivity.
    - intros Hk. specialize (D k ltac:(lia)). destruct (get h k); [discriminate|contradiction]. }
  split; [lia|]. split; [lia|]. split; [exact Rv|]. split; [exact Dom|].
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
  destruct (salloc v Leaf 0%uint63 Leaf) as [[[d h] n] T] eqn:P.
  apply Z.ltb_lt in B.
  destruct (salloc_encodes v d h n T O B P) as (En & Dn & Rv & Dom & bs & Enc & V & L).
  destruct (write_encodes col h d n bs Enc V L Dom) as (out & W & _). exists out. exact W.
Qed.

(** The parser reads back what the writer writes: a heap that represents the value, with
    at most as many objects as the value, and at least as many as its depth *)
Theorem write_oval_parse col v out :
  write_oval col v = Some out ->
  exists root h n, parse (of_chunks out) = Some (root, h, n) /\ rep (aget h) root v /\
    to_Z n <= ocount v /\ Z.of_nat (odepth v) <= to_Z n.
Proof.
  unfold write_oval. destruct (oval_ok v && (obytes v + 32 <? wB)) eqn:C; [|discriminate].
  apply andb_true_iff in C as [O B]. apply Z.ltb_lt in B.
  destruct (salloc v Leaf 0%uint63 Leaf) as [[[d h] n] T] eqn:P. intros W.
  destruct (salloc_encodes v d h n T O B P) as (En & Dn & Rv & Dom & bs & Enc & V & L).
  destruct (write_encodes col h d n bs Enc V L Dom) as (out' & W' & Enc' & Lo).
  rewrite W in W'. injection W' as <-.
  destruct (parse_complete (aget h) d (of_chunks out)) as (h' & n' & P' & Eh).
  { rewrite view_of_chunks. exact Enc'. }
  { rewrite view_of_chunks. lia. }
  assert (n' = n) as ->.
  { apply (domain_unique (fun k => aget h k <> None)); [|exact Dom].
    intros k. rewrite <- Eh. apply (parse_domain _ _ _ _ P'). }
  exists d, h', n. split; [exact P'|]. split; [|split; [exact En|exact Dn]].
  apply (rep_ext (aget h)); [intros k; symmetry; apply Eh|exact Rv].
Qed.

(** ** The round trip of libraries *)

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
  intros W Wr. destruct (write_oval_parse col _ out Wr) as (root & h & n & P & R & En & Dn).
  exists root, h, n. split; [exact P|].
  destruct (dec_library_complete h (heap_fuel n) c root W R) as (m & D & _).
  - rewrite heap_fuel_spec. pose proof (to_Z_bounded n). lia.
  - exists m. exact D.
Qed.
