(** The examples of RFC 1321 (A.5), for MD5.v: [md5] gives their digests, also when the
    bytes come in several chunks. *)

From Stdlib Require Import List ZArith Uint63 PrimString.
From MetaRocq.VoChecker Require Import MD5.
Import ListNotations.

Local Open Scope uint63_scope.

(** The bytes of a digest *)
Definition bytes (s : string) : list int :=
  map (fun i => PrimString.get s (of_Z (Z.of_nat i))) (seq 0 16).

(** MD5 ("") = d41d8cd98f00b204e9800998ecf8427e *)
Example rfc1 : bytes (md5 [""%pstring]) = [212; 29; 140; 217; 143; 0; 178; 4; 233; 128; 9; 152; 236; 248; 66; 126].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("a") = 0cc175b9c0f1b6a831c399e269772661 *)
Example rfc2 : bytes (md5 ["a"%pstring]) = [12; 193; 117; 185; 192; 241; 182; 168; 49; 195; 153; 226; 105; 119; 38; 97].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("abc") = 900150983cd24fb0d6963f7d28e17f72 *)
Example rfc3 : bytes (md5 ["abc"%pstring]) = [144; 1; 80; 152; 60; 210; 79; 176; 214; 150; 63; 125; 40; 225; 127; 114].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("message digest") = f96b697d7cb7938d525a2f31aaf161d0 *)
Example rfc4 : bytes (md5 ["message digest"%pstring]) = [249; 107; 105; 125; 124; 183; 147; 141; 82; 90; 47; 49; 170; 241; 97; 208].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("abcdefghijklmnopqrstuvwxyz") = c3fcd3d76192e4007dfb496cca67e13b *)
Example rfc5 : bytes (md5 ["abcdefghijklmnopqrstuvwxyz"%pstring]) = [195; 252; 211; 215; 97; 146; 228; 0; 125; 251; 73; 108; 202; 103; 225; 59].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789") = d174ab98d277d9f5a5611c2c9f419d9f *)
Example rfc6 : bytes (md5 ["ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"%pstring]) = [209; 116; 171; 152; 210; 119; 217; 245; 165; 97; 28; 44; 159; 65; 157; 159].
Proof. vm_compute. reflexivity. Qed.

(** MD5 ("12345678901234567890123456789012345678901234567890123456789012345678901234567890") = 57edf4a22be3c955ac49da2e2107b67a *)
Example rfc7 : bytes (md5 ["12345678901234567890123456789012345678901234567890123456789012345678901234567890"%pstring]) = [87; 237; 244; 162; 43; 227; 201; 85; 172; 73; 218; 46; 33; 7; 182; 122].
Proof. vm_compute. reflexivity. Qed.

(** In chunks, which the blocks of 64 bytes straddle *)
Example chunks : bytes (md5 ["1234567890123456789012345678901234567890"%pstring;
                             "1234567890123456789012345678901234567890"%pstring])
                 = bytes (md5 ["12345678901234567890123456789012345678901234567890123456789012345678901234567890"%pstring]).
Proof. vm_compute. reflexivity. Qed.
