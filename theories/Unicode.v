(** * Unicode notations

    Those of Stdlib's [Utf8] ([∀], [∃], [λ], [→], [↔], [∧], [∨], [¬], [≠], and [≤],
    [≥] on [nat]), and [≤], [≥] on [Z] and their chains, as [<=] and [>=]. *)

From Stdlib Require Export Utf8.
From Stdlib Require Import ZArith.

Notation "x ≤ y" := (le x y) : nat_scope.
Notation "x ≥ y" := (ge x y) : nat_scope.
Notation "x ≤ y ≤ z" := (le x y ∧ le y z) (at level 70, y at next level) : nat_scope.
Notation "x ≤ y < z" := (le x y ∧ lt y z) (at level 70, y at next level) : nat_scope.
Notation "x < y ≤ z" := (lt x y ∧ le y z) (at level 70, y at next level) : nat_scope.

Notation "x ≤ y" := (Z.le x y) : Z_scope.
Notation "x ≥ y" := (Z.ge x y) : Z_scope.
Notation "x ≤ y ≤ z" := (Z.le x y ∧ Z.le y z) (at level 70, y at next level) : Z_scope.
Notation "x ≤ y < z" := (Z.le x y ∧ Z.lt y z) (at level 70, y at next level) : Z_scope.
Notation "x < y ≤ z" := (Z.lt x y ∧ Z.le y z) (at level 70, y at next level) : Z_scope.
