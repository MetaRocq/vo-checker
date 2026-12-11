(* The checker of .vo files: [vochk [-j N] [--assume] [FLAGS] A.vo ... Z.vo] reads and
   translates the libraries of the files, then checks their environment with MetaRocq's
   safe checker (theories/Check.v), extracted to OCaml. With [-j N], N workers check it
   in parallel, each in a process of its own (forked once the input is read), each one
   declaration out of N. It exits with 0 when the environment is well-formed. *)

module Check = Vochecker.Check

(* The number of workers of [-j N], 1 by default *)
let rec workers = function
  | "-j" :: n :: _ -> (match int_of_string_opt n with Some k when k > 0 -> k | _ -> 1)
  | _ :: l -> workers l
  | [] -> 1

let report = function
  | None -> true
  | Some msg -> print_endline (Pstring.to_string msg); false

(* The worker [j] of [n], in a child process: its exit status is 0 when the declarations
   it checks are well-formed *)
let fork_worker input j n =
  flush_all ();
  match Unix.fork () with
  | 0 ->
    let ok = report (Check.check input (Uint63.of_int j) (Uint63.of_int n)) in
    flush_all ();
    Unix._exit (if ok then 0 else 1)
  | pid -> pid

let () =
  let n = workers (List.tl (Array.to_list Sys.argv)) in
  let t0 = Unix.gettimeofday () in
  let lines, input = Check.input Io.read_file (Io.args ()) in
  Io.print_lines lines;
  let t1 = Unix.gettimeofday () in
  let ok =
    if n = 1 then report (Check.check input (Uint63.of_int 0) (Uint63.of_int 1))
    else
      let pids = List.init n (fun j -> fork_worker input j n) in
      List.fold_left (fun ok pid ->
          match Unix.waitpid [] pid with
          | _, Unix.WEXITED 0 -> ok
          | _ -> false) true pids
  in
  let t2 = Unix.gettimeofday () in
  print_endline (if ok then "vochk: the environment is well-formed"
                 else "vochk: the environment is not well-formed");
  Printf.eprintf "vochk: read in %.2fs, checked in %.2fs with %d workers\n" (t1 -. t0) (t2 -. t1) n;
  exit (if ok then 0 else 1)
