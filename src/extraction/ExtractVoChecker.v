(** * Extraction of the programs voreader and vochk to OCaml

    The reports of the reader ([Reports.run]) and the input and the checker of vochk
    ([Check.input], [Check.check]), with MetaRocq's extraction directives for its safe
    checker. The OCaml programs (voreader.ml, vochk.ml) read and write the files, print
    the lines, and run the workers of vochk. This file only performs the extraction, as
    a dune [rocq.extraction] prelude. *)

From Stdlib Require Import ExtrOcamlBasic ExtrOCamlInt63 ExtrOCamlFloats ExtrOCamlPString.
From MetaRocq.SafeCheckerPlugin Require Import Extraction.
From MetaRocq.VoChecker Require Reports Check.

Set Warnings "-extraction-opaque-accessed".
Set Warnings "-extraction-reserved-identifier".
(* dune expects the extracted files in the current directory *)
Set Warnings "-extraction-default-directory".

Separate Extraction Reports.run Check.input Check.check.
