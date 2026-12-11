(* The .vo reader: [voreader FILE.vo [-h | -v]], [voreader -t FILE.vo ...],
   [voreader -d FILE.vo] or [voreader -w FILE.vo [-o OUT]] prints the lines of the report
   of its arguments (theories/Reports.v), extracted to OCaml. *)

let () =
  let start = Sys.time () in
  Io.print_lines (Vochecker.Reports.run Io.read_file Io.write_file (Io.args ()));
  let sec = Sys.time () -. start in
  (* As the programs that CertiRocq compiles: run.sh leaves the line out *)
  Printf.printf "Time taken %f seconds %f milliseconds\n" sec (1000. *. sec)
