(** * Changing the heap of a marshalled value

    The values of a heap (Marshal.v) can be changed in place before it is written back
    (MarshalWrite.v): [alloc] adds the objects of an OCaml value ([oval], with no
    [VAny]) to the heap, and [set_field] replaces a field of a block. The writer needs
    the objects numbered in the order of their first occurrence (MarshalWrite.write):
    [compact] numbers them so after a change, and leaves out those that the change
    makes unreachable.

    [find_constant] finds the constant body of a label in the library segment of a
    .vo file (Kernel.enc_library_disk): in the signature of the module of the library,
    and in its implementation when it is a structure of its own. *)

From Stdlib Require Import List Uint63 PrimString.
From CertiRocq.VoReader Require Import IntMap Cursor Marshal OValue Decode.
Import ListNotations.

Local Open Scope uint63_scope.

Local Notation "'let?' x := c 'in' f" := (match c with Some x => f | None => None end)
  (at level 200, x name, c at level 100, f at level 200).
Local Notation "'let?' ' p := c 'in' f" := (match c with Some p => f | _ => None end)
  (at level 200, p pattern, c at level 100, f at level 200).

(** The string of the bytes [s], as one chunk (short strings: names) *)
Definition string_of_chars (s : list char63) : string :=
  fold_left (fun acc c => cat acc (make 1 c)) s ""%pstring.

(** The objects of [v] added to [h] from the index [n] on: the data of [v], the heap,
    and the next free index *)
Fixpoint alloc (v : oval) (h : heap) (n : int) : option (data * heap * int) :=
  let fix allocs (l : list oval) (h : heap) (n : int) : option (list data * heap * int) :=
    match l with
    | [] => Some ([], h, n)
    | v :: l =>
      let? '(d, h, n) := alloc v h n in
      let? '(ds, h, n) := allocs l h n in
      Some (d :: ds, h, n)
    end in
  match v with
  | VAny => None
  | VInt i => Some (DInt i, h, n)
  | VBlock tag [] => Some (DAtom tag, h, n)
  | VBlock tag fs =>
    let? '(ds, h, n) := allocs fs h n in
    Some (DPtr n, set h n (OBlock tag ds), n + 1)
  | VString s => Some (DPtr n, set h n (OString [string_of_chars s]), n + 1)
  | VDouble z => Some (DPtr n, set h n (ODouble z), n + 1)
  | VInt64 z => Some (DPtr n, set h n (OInt64 z), n + 1)
  end.

(** The objects that [d] reaches in [h], numbered in the order of their first
    occurrence in preorder, as the writer (MarshalWrite.wdata) and OCaml's [Marshal]
    number them: [m] maps the old indices to the new ones, [h'] is the new heap and [n]
    its next free index. Each object is numbered once, so [fuel] bounds the number of
    objects. *)
Fixpoint renumber (fuel : nat) (h : heap) (m : tree int) (h' : heap) (n : int)
  (d : data) : option (data * tree int * heap * int) :=
  match d with
  | DInt _ | DAtom _ => Some (d, m, h', n)
  | DPtr p =>
    match get m p with
    | Some q => Some (DPtr q, m, h', n)
    | None =>
      match fuel with
      | O => None
      | S fuel =>
        let m := set m p n in
        match get h p with
        | None => None
        | Some (OBlock tag fs) =>
          let? '(fs, m, h', n') :=
            (fix fields (fs : list data) m h' n :=
               match fs with
               | [] => Some ([], m, h', n)
               | d :: fs =>
                 let? '(d, m, h', n) := renumber fuel h m h' n d in
                 let? '(fs, m, h', n) := fields fs m h' n in
                 Some (d :: fs, m, h', n)
               end) fs m h' (n + 1) in
          Some (DPtr n, m, set h' n (OBlock tag fs), n')
        | Some o => Some (DPtr n, m, set h' n o, n + 1)
        end
      end
    end
  end.

(** The heap [h] of objects below [n], cut down to what [root] reaches and numbered
    for the writer: the new root, heap and number of objects *)
Definition compact (h : heap) (root : data) (n : int) : option (data * heap * int) :=
  let? '(root, _, h', n') := renumber (S (to_nat n)) h Leaf Leaf 0 root in
  Some (root, h', n').

Fixpoint replace_nth {A} (l : list A) (i : nat) (x : A) : list A :=
  match l, i with
  | [], _ => []
  | _ :: l, O => x :: l
  | y :: l, S i => y :: replace_nth l i x
  end.

(** The block [p] whose field [i] is [d] *)
Definition set_field (h : heap) (p : int) (i : nat) (d : data) : option heap :=
  match get h p with
  | Some (OBlock tag fs) =>
    if Nat.ltb i (List.length fs) then Some (set h p (OBlock tag (replace_nth fs i d)))
    else None
  | _ => None
  end.

Definition field (h : heap) (d : data) (i : nat) : option data :=
  let? '(_, fs) := block h d in nth_error fs i.

Definition string_eqb (s t : string) : bool :=
  match PrimString.compare s t with Eq => true | _ => false end.

(** The constant body of the label [l] in the list of the fields of a structure *)
Fixpoint find_in_structure (h : heap) (fuel : nat) (s : data) (l : string) : option data :=
  match fuel, s with
  | O, _ | _, DInt _ => None
  | S fuel, _ =>
    let? pair := field h s 0 in
    let? tl := field h s 1 in
    let? lbl := field h pair 0 in
    let? sfb := field h pair 1 in
    let? name := dec_string h lbl in
    if string_eqb name l then
      let? '(tag, fs) := block h sfb in
      match fs with [cb] => if tag =? 0 then Some cb else None | _ => None end
    else find_in_structure h fuel tl l
  end.

(** The constant bodies of the label [l] in the library segment [root]: in the
    signature of the module of the library, then in its implementation if it is a
    structure (they may be the same block) *)
Definition find_constant (h : heap) (fuel : nat) (root : data) (l : string) : list data :=
  match field h root 0 with
  | None => []
  | Some compiled =>
    match field h compiled 1 with
    | None => []
    | Some mb =>
      let in_sig :=
        match field h mb 1 with
        | Some sg =>
          match block h sg with
          | Some (tag, [s]) => if tag =? 0 then find_in_structure h fuel s l else None
          | _ => None
          end
        | None => None
        end in
      let in_impl :=
        match field h mb 0 with
        | Some w =>
          match field h w 0 with
          | Some impl =>
            match block h impl with
            | Some (tag, [s]) => if tag =? 1 then find_in_structure h fuel s l else None
            | _ => None
            end
          | None => None
          end
        | None => None
        end in
      match in_sig, in_impl with
      | Some a, Some b => if match a, b with DPtr p, DPtr q => p =? q | _, _ => false end
                          then [a] else [a; b]
      | Some a, None | None, Some a => [a]
      | None, None => []
      end
    end
  end.

(** The constant bodies [cbs] (pointers) whose body (field 2) is [d] *)
Fixpoint set_bodies (h : heap) (cbs : list data) (d : data) : option heap :=
  match cbs with
  | [] => Some h
  | DPtr p :: cbs => let? h := set_field h p 2 d in set_bodies h cbs d
  | _ :: _ => None
  end.
