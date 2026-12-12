# Rocq .vo object files checker

A verified reader and writer of Rocq's .vo files, their translation to
MetaRocq, and vochk, which checks the translated libraries with MetaRocq's
safe checker. It depends on MetaRocq only. The repository holds:

- `theories/`: the theory `MetaRocq.VoChecker` (package
  `rocq-metarocq-vo-checker`), with the correctness proofs;
- `src/`: the programs `voreader` and `vochk`, extracted to OCaml
  (`src/extraction/`), with OCaml's input and output;
- `ref/`, `schema/`, `run.sh`: the comparisons with Rocq and MetaRocq, and the
  generation of the schemas of .vo files.

The reader reads the .vo files of Rocq 9.1.

## Building

With MetaRocq (its packages up to `rocq-metarocq-safechecker`) installed:

```sh
dune build                    # the theories, with their proofs, and the programs
dune build src/voreader.exe src/vochk.exe
dune install                  # the theory, and voreader and vochk in bin/
```

The decoding of terms recurses as deep as the terms go (up to 33000 in Rocq,
Stdlib, MetaRocq, CompCert, ...). The programs need a large stack:
`ulimit -s 65520`.

## The reader

`voreader` prints the lines of the report of its arguments
(`theories/Reports.v`):

- `voreader FILE.vo [-h | -v]` reads the file through every layer of
  `theories/` and prints:
  - for each segment, its number of objects, a digest of its heap, and the
    schemas it is valid for (parsing, `Marshal.v`, and validation,
    `Schema.v`);
  - the failures to decode the opaque proofs and the library (`Decode.v`);
  - with `-h`, a hash of the decoded opaque proofs and a hash of the decoded
    library, to compare with Rocq's kernel (`ref/refterms.ml`); with `-v`, also
    the hash of each proof and of each field of the library (`Hashes.v`).
- `voreader -t A.vo ... Z.vo` translates the libraries to MetaRocq in this
  order, each one in the environment of the ones before it (`Library.v`). It
  prints a line for each declaration of the last one: its name and three hashes
  (`AstHash.v`): of the declaration, of the declaration without the universe
  instances of inductive types, and of the declaration without the names of
  binders.
- `voreader -d FILE.vo` prints the logical names of the direct dependencies of
  the library.
- `voreader -w FILE.vo` writes the file back from the values that the reader
  parses (`VoWrite.v`), and prints, for each segment and then for the whole
  file, whether the bytes written are identical to the file's, or the first
  byte where they differ, and whether the MD5 digest of each segment (`MD5.v`)
  matches. With `-o OUT`, it writes them to the file `OUT` instead, to compare
  with `cmp FILE.vo OUT`: the comparison then does not rely on the reader's own
  (`VoWrite.first_diff`).

`theories/Libraries.v` finds the file of a library in a load path, and reads
the environment of a library and of its dependencies, given the function that
reads files.

### The writer

The writer of marshalled values (`MarshalWrite.v`) writes each object at its
first occurrence, in preorder, with the shortest encoding of each token, as
OCaml's `Marshal` does, and with the color of the header words of the blocks
given: OCaml 4 writes 0, OCaml 5 writes 3, and a segment is written back with
the color it has (`MarshalWrite.header_color`), so the .vo files of a Rocq
built with either are written back identical. It is proved to write a marshalling of every value
that has one (`MarshalWriteCorrect.write_encodes`). With the soundness and the
completeness of the parser, the round trip: what the parser reads, the writer
writes back, no longer, and the parser reads it back
(`MarshalWriteCorrect.parse_write`). The writer of .vo files (`VoWrite.v`) lays
out the segments and their summary as Rocq's `lib/objFile.ml`, with the digests
given: `read_vo` reads back the summary and the bytes of each segment
(`VoWriteCorrect.read_write_vo`).

### Editing terms

The terms of a .vo file can be edited and the file written out: a kernel term
is translated to MetaRocq (`Translate.v`), changed there, and translated back
(`Untranslate.v`, with the names, universes and case information of the
original); its encoding replaces the old one in the heap of the library
segment, whose objects are then renumbered for the writer (`Patch.v`); the
segment is written with its MD5 digest (`MD5.v`), the other segments as they
are (`VoWrite.v`). The file written keeps the name of the library, in another
directory. `EtaVo.eta_vo` does so with the body of a definition, eta-expanded
by MetaRocq (`EtaExpand.eta_expand`): Rocq loads the file written and
`rocqchk` accepts it.

### The round trip of kernel values

The decoder of kernel values (`Decode.v`) is proved sound (`DecodeCorrect.v`)
and complete (`DecodeComplete.v`): it decodes every value from a heap that
represents its encoding (`Kernel.v`), with fuel at least the depth of the
encoding, and the decoding of the constructions and of the delta resolvers,
memoized on their objects, keeps the memo consistent with the heap
(`DecodeComplete.dec_library_complete`). The libraries decoded are those
whose primitives and registered retroknowledge, encoded by their numbers, have
numbers in range (`wf_compiled_library`).

The writer of kernel values (`KernelWrite.v`) encodes a library, allocates the
objects of its encoding in a heap, numbered in preorder, and marshals the heap
(`MarshalWrite.v`). Equal objects are allocated once and shared: they are found
in a hash table by their contents, the tag and the data of the fields of a
block, so that sharing a block compares its fields and not the values they
represent. Rocq's marshalling shares the objects that are physically equal: the
writer shares at least as much, and does not write it byte for byte. The bounds
of the format (tags, sizes, strings, length) are checked on the encoding, and
hold for Rocq's libraries (`KernelWrite.write_library_some`). The round trip:
the parser reads back what the writer writes, and the decoder decodes the
library from it, with the fuel that the checker gives it
(`KernelWrite.write_library_dec`), which the depth of the value does not
exceed, shared as it is. The objects and the information of a library are left
out of its encoding, and written as `0`: the segment written is not that of a
.vo file that Rocq loads.

## vochk

`vochk` checks the libraries of .vo files with MetaRocq's safe checker
(`theories/Check.v`):

```sh
vochk [-j N] [--assume] [FLAGS] A.vo ... Z.vo
```

It reads the libraries in this order (dependencies first) and checks their
environment. With `--assume`, only the declarations of the last library are
checked, those of its dependencies are assumed (as rocqchk's `-norec`). With
`-j N`, `N` workers check them in parallel, each in a process of its own.

The flags of the checker (`config.checker_flags`) are Rocq's by default, and these
options change them:
- `--eta`: the eta rules for functions and primitive records, as `MetaRocq
  UnsafeCheck`. They are not verified, but Rocq's libraries need them: without
  them, the check fails on `Corelib.Init.Logic.ex_rect`.
- `--no-check-univs`: the universe constraints are not checked.
- `--no-prop-sub-type`: `Prop` is not a subtype of `Type`.
- `--indices-matter`: the sorts of the indices count in those of the inductive
  types.

The checker assumes the normalization of the calculus and the guard condition,
as MetaRocq's plugins do (`Check.v`).

## CertiRocq

CertiRocq compiles the same programs to C with its verified compiler, in place
of the extraction, and uses the reader as the verified quoter of its `certirocq`
command (`--quoting verified`, `certirocq check vo`): see its
`bootstrap/voreader`.

## Comparison with Rocq, on the .vo files given

```sh
./run.sh $(find "$(rocq c -where)" -name '*.vo')
```

`run.sh` builds `voreader` (or uses `$VOREADER`) and runs two comparisons. It
fails if either one finds a difference. For each file given, the output of
`voreader FILE.vo` must be the same as:

- `ref/refdigest.ml`: the same digests and validity, computed with Rocq's
  own parser and validator (`checker/analyze.ml`, `validate.ml`,
  `values.ml`). They are taken from the git checkout `$ROCQ_SRC` (default
  `../rocq`, next to this repository), at revision `$ROCQ_REV` (default
  `V9.1.1`, the version whose .vo files the reader reads).
- `ref/refterms.ml`: the same hashes of the opaque proofs and of the
  library, computed on the values that Rocq's kernel reads. It must be
  built against the kernel of that version of Rocq, so its OCaml libraries
  generally belong to another environment. Set `$REF_ENV` to a script that
  sets `PATH` and `OCAMLPATH` for an `ocamlfind` that has
  `rocq-runtime.kernel`. Without `$REF_ENV`, the hashes of the decoded
  values are not compared.

All 1667 .vo files of Rocq, Stdlib, MetaRocq, CompCert, Flocq, ... agree.

## Comparison with MetaRocq, on the libraries `$METAROCQ_LIBS`

For each library in `$METAROCQ_LIBS` (logical names; default
`Corelib.Init.Logic Corelib.Init.Specif Corelib.Classes.CMorphisms`; empty
to skip):

1. `ref/quoteref.sh LIB` requires the library in Rocq and quotes each of
   its declarations with MetaRocq: `tmQuoteConstant` and
   `tmQuoteInductive`. It prints the same lines as `voreader -t`.
2. `run.sh` finds the library's dependencies with `voreader -d` and their
   files with `Locate Library`. It sorts them so that dependencies come
   first, then runs `voreader -t` on them.
3. Each declaration must have the same hash on both sides. Declarations
   that differ only in the names of binders are reported but are not
   failures. Any other difference fails: a declaration missing on one side,
   or one that differs beyond the names of binders.

Files go to `build/quoteref/`: `LIB.ref` (MetaRocq), `LIB.out` (the reader)
and `LIB.diff` (the differences).

What is compared, and why:

- Only declarations whose name is canonical are compared. Rocq's
  environment also holds copies under other names: declarations copied by
  `Include`, and aliases. MetaRocq's terms refer to canonical names only,
  so the translation leaves those copies out, and so does
  `quoteref.sh` (by `tmLocate`).
- The names of binders can differ for the eta-expansions of partial
  applications of template polymorphic inductive types, such as `cons`.
  MetaRocq's quoter takes those names from the type that Rocq's retyping
  infers. Rocq renames that type with `Arguments`, which is not part of the
  kernel's values. The terms are the same up to the names of binders.
- `tmQuoteConstant` fails on primitive constants (`PrimInt63`,
  `PrimFloat`, ...), so libraries that declare them cannot be compared.

Quoting and translating a large library takes minutes. For
`Stdlib.Arith.PeanoNat`, about 2 minutes to quote and 4 to translate (with
its dependencies). To also check some Stdlib libraries:

```sh
METAROCQ_LIBS="Stdlib.Arith.PeanoNat Stdlib.Lists.List" ./run.sh
```

Results:

- Corelib.Init.Logic, Corelib.Init.Datatypes, Corelib.Classes.CMorphisms,
  Corelib.Classes.RelationClasses and Stdlib.Arith.PeanoNat agree fully.
- Corelib.Init.Specif and Stdlib.Lists.List agree up to the names of
  binders: 1 and 29 declarations differ in them.

## Schemas

`schema/genschema.sh` regenerates `theories/Schemas.v` from Rocq's
`checker/values.ml`, at `$ROCQ_REV`.

## License

MIT (`LICENSE`).
