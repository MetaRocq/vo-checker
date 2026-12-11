(* The input and output of the extracted programs, as the reports of the reader and the
   input of vochk take them (theories/Reports.v, theories/Check.v): files are read as
   lists of chunks of bytes, primitive strings. *)

(* The size of the chunks: below the maximal length of primitive strings *)
let chunk_size = 1 lsl 18

let pstring s =
  match Pstring.of_string s with
  | Some p -> p
  | None -> invalid_arg "pstring: string too long"

(* The chunks of the file [path], or [] when it cannot be read *)
let read_file path =
  match open_in_bin (Pstring.to_string path) with
  | exception Sys_error _ -> []
  | ic ->
    let s = Fun.protect ~finally:(fun () -> close_in_noerr ic)
        (fun () -> really_input_string ic (in_channel_length ic)) in
    let n = String.length s in
    List.init ((n + chunk_size - 1) / chunk_size)
      (fun i -> pstring (String.sub s (i * chunk_size) (min chunk_size (n - i * chunk_size))))

(* The message of a [Sys_error] about [path], without the path that it starts with *)
let error path msg =
  let prefix = path ^ ": " in
  let p = String.length prefix in
  if String.length msg >= p && String.sub msg 0 p = prefix
  then String.sub msg p (String.length msg - p) else msg

(* Writes the [chunks] to the file [path]: [] if it is written, the error otherwise *)
let write_file path chunks =
  let path = Pstring.to_string path in
  match open_out_bin path with
  | exception Sys_error msg -> [pstring (error path msg)]
  | oc ->
    match List.iter (fun c -> output_string oc (Pstring.to_string c)) chunks; close_out oc with
    | () -> []
    | exception Sys_error msg -> close_out_noerr oc; [pstring (error path msg)]

(* The arguments of the command line, without the name of the program *)
let args () = List.map pstring (List.tl (Array.to_list Sys.argv))

let print_lines = List.iter (fun l -> print_endline (Pstring.to_string l))
