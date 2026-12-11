(** * MD5 (RFC 1321)

    The digest of a sequence of bytes given as a list of chunks, as OCaml's [Digest]
    computes it, and Rocq with it for each segment of a .vo file (lib/objFile.ml).

    The bytes go one by one into words of 32 bits, little-endian, and the words into
    blocks of 16, which [compress] adds to the state of 4 words; then [finish] pads
    the bytes (a byte 0x80, zeros, and the number of bits on 64 bits, little-endian)
    and gives the state as 16 bytes. The arithmetic on words is that of [int] modulo
    2^32 ([land mask32]).

    It is not proved: it is checked against the examples of the RFC (MD5Test.v) and
    against the digests of the segments of .vo files, which OCaml computed. *)

From Stdlib Require Import List ZArith Lia Uint63 PrimString PrimStringAxioms.
From CertiRocq.VoReader Require Import Run.
Import ListNotations.

Local Open Scope uint63_scope.

(** ** Words of 32 bits *)

Definition mask32 : int := 4294967295.

Definition add32 (x y : int) : int := PrimInt63.land (PrimInt63.add x y) mask32.

Definition not32 (x : int) : int := PrimInt63.lxor x mask32.

(** For [x < 2^32] and [0 < s < 32] *)
Definition rotl32 (x s : int) : int :=
  PrimInt63.land (PrimInt63.lor (PrimInt63.lsl x s) (PrimInt63.lsr x (32 - s))) mask32.

(** The [i]th element of [l], or 0 *)
Fixpoint nth_int (l : list int) (i : int) : int :=
  match l with
  | [] => 0
  | x :: l => if i =? 0 then x else nth_int l (i - 1)
  end.

(** ** The compression of a block *)

(** [floor (abs (sin (i + 1)) * 2^32)] for each step [i] *)
Definition steps_k : list int :=
  [3614090360; 3905402710; 606105819; 3250441966;
   4118548399; 1200080426; 2821735955; 4249261313;
   1770035416; 2336552879; 4294925233; 2304563134;
   1804603682; 4254626195; 2792965006; 1236535329;
   4129170786; 3225465664; 643717713; 3921069994;
   3593408605; 38016083; 3634488961; 3889429448;
   568446438; 3275163606; 4107603335; 1163531501;
   2850285829; 4243563512; 1735328473; 2368359562;
   4294588738; 2272392833; 1839030562; 4259657740;
   2763975236; 1272893353; 4139469664; 3200236656;
   681279174; 3936430074; 3572445317; 76029189;
   3654602809; 3873151461; 530742520; 3299628645;
   4096336452; 1126891415; 2878612391; 4237533241;
   1700485571; 2399980690; 4293915773; 2240044497;
   1873313359; 4264355552; 2734768916; 1309151649;
   4149444226; 3174756917; 718787259; 3951481745].

(** The rotations of each of the 4 rounds of 16 steps, which repeat every 4 steps *)
Definition shifts : list int := [7; 12; 17; 22; 5; 9; 14; 20; 4; 11; 16; 23; 6; 10; 15; 21].

Definition shift (i : int) : int :=
  nth_int shifts (PrimInt63.add (PrimInt63.lsl (PrimInt63.lsr i 4) 2) (PrimInt63.land i 3)).

(** The function and the word of the block of step [i] *)
Definition step_fg (i b c d : int) : int * int :=
  if i <? 16 then (PrimInt63.lor (PrimInt63.land b c) (PrimInt63.land (not32 b) d), i)
  else if i <? 32 then
    (PrimInt63.lor (PrimInt63.land d b) (PrimInt63.land (not32 d) c),
     PrimInt63.land (5 * i + 1) 15)
  else if i <? 48 then (PrimInt63.lxor b (PrimInt63.lxor c d), PrimInt63.land (3 * i + 5) 15)
  else (PrimInt63.lxor c (PrimInt63.lor b (not32 d)), PrimInt63.land (7 * i) 15).

(** The steps from [i] on, whose constants are [ks], on the block [m] *)
Fixpoint steps (i : int) (ks : list int) (m : list int) (a b c d : int) :
  int * int * int * int :=
  match ks with
  | [] => (a, b, c, d)
  | k :: ks =>
    let '(f, g) := step_fg i b c d in
    let f := add32 (add32 (add32 f a) k) (nth_int m g) in
    steps (i + 1) ks m d (add32 b (rotl32 f (shift i))) b c
  end.

Record state := mkState {
  h0 : int; h1 : int; h2 : int; h3 : int;
  (** The words of the current block, the last one first, and their number *)
  words : list int; nwords : int;
  (** The bytes of the current word, and their number *)
  cur : int; nbytes : int;
  (** The number of bytes so far *)
  total : int }.

Definition init : state :=
  mkState 1732584193 4023233417 2562383102 271733878 [] 0 0 0 0.

(** Adds the block [m] (16 words, in order) to the state *)
Definition compress (s : state) (m : list int) : state :=
  let '(a, b, c, d) := steps 0 steps_k m (h0 s) (h1 s) (h2 s) (h3 s) in
  mkState (add32 (h0 s) a) (add32 (h1 s) b) (add32 (h2 s) c) (add32 (h3 s) d)
    [] 0 0 0 (total s).

(** ** The bytes *)

Definition add_byte (s : state) (byte : int) : state :=
  let w := PrimInt63.lor (cur s) (PrimInt63.lsl byte (8 * nbytes s)) in
  let t := total s + 1 in
  if nbytes s =? 3 then
    if nwords s =? 15 then
      let s := compress s (List.rev (w :: words s)) in
      mkState (h0 s) (h1 s) (h2 s) (h3 s) [] 0 0 0 t
    else mkState (h0 s) (h1 s) (h2 s) (h3 s) (w :: words s) (nwords s + 1) 0 0 t
  else mkState (h0 s) (h1 s) (h2 s) (h3 s) (words s) (nwords s) w (nbytes s + 1) t.

(** The bytes of a string, from [i] on *)
Definition chunk_step (x : string * int * state) : (string * int * state) + state :=
  let '(str, i, s) := x in
  if i <? PrimString.length str then inl (str, i + 1, add_byte s (PrimString.get str i))
  else inr s.

Definition chunk_measure (x : string * int * state) : nat :=
  let '(str, i, _) := x in Z.to_nat (to_Z (PrimString.length str) - to_Z i).

Lemma chunk_step_decreases x x' : chunk_step x = inl x' -> chunk_measure x' < chunk_measure x.
Proof.
  destruct x as [[str i] s]. unfold chunk_step, chunk_measure.
  destruct (i <? PrimString.length str) eqn:L; [|discriminate]. intros [= <-].
  apply ltb_spec in L. generalize (to_Z_bounded i), (to_Z_bounded (PrimString.length str)).
  intros Bi Bl. rewrite add_spec, to_Z_1, Z.mod_small by lia. lia.
Qed.

Definition add_chunk (s : state) (str : string) : state :=
  run chunk_step chunk_measure chunk_step_decreases (str, 0, s).

(** ** The end *)

(** [n] bytes 0 *)
Fixpoint add_zeros (n : nat) (s : state) : state :=
  match n with O => s | S n => add_zeros n (add_byte s 0) end.

(** The bytes of [w], little-endian *)
Definition word_bytes (w : int) : list int :=
  [PrimInt63.land w 255; PrimInt63.land (PrimInt63.lsr w 8) 255;
   PrimInt63.land (PrimInt63.lsr w 16) 255; PrimInt63.lsr w 24].

Definition finish (s : state) : string :=
  let bits := PrimInt63.lsl (total s) 3 in
  let s := add_byte s 128 in
  (* Zeros up to 56 bytes modulo 64 *)
  let n := PrimInt63.land (56 - PrimInt63.land (total s) 63) 63 in
  let s := add_zeros (Z.to_nat (to_Z n)) s in
  let s := fold_left add_byte
             (word_bytes (PrimInt63.land bits mask32) ++ word_bytes (PrimInt63.lsr bits 32)) s in
  let bytes := flat_map word_bytes [h0 s; h1 s; h2 s; h3 s] in
  fold_left (fun acc b => cat acc (make 1 b)) bytes ""%pstring.

(** The digest of the bytes of [chunks], 16 bytes *)
Definition md5 (chunks : list string) : string := finish (fold_left add_chunk chunks init).
