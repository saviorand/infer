(*
 * Copyright (c) Facebook, Inc. and its affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 *)

(** Go build integration: runs `go build` to find Go source files, then captures
    them via the tree-sitter Go frontend. *)

open! IStd
module L = Logging

(** Collect Go source files from a `go build` invocation.
    We run `go list -json ./...` (or the given args) to enumerate the packages
    and extract [GoFiles] from the JSON output. Falls back to scanning for
    *.go files in the current directory if `go list` is unavailable. *)
let collect_go_files ~prog ~args =
  (* Try `go list -json <args>` to enumerate packages *)
  let list_args = ["list"; "-json"] @ args in
  let {IUnix.Process_info.stdin; stdout; stderr; pid} =
    IUnix.create_process ~prog ~args:list_args
  in
  Unix.close stdin ;
  Unix.close stderr ;
  let output = In_channel.input_all (Unix.in_channel_of_descr stdout) in
  Unix.close stdout ;
  match IUnix.waitpid pid with
  | Error _ ->
      (* go list failed — fall back to glob *)
      L.debug Capture Quiet "go list failed, falling back to .go file glob@\n" ;
      let cwd = Sys.getcwd () in
      Utils.find_files ~path:cwd ~extension:".go"
  | Ok () ->
      (* Parse JSON output: each package is a JSON object with "GoFiles" and "Dir" *)
      let files = ref [] in
      (* go list -json outputs concatenated JSON objects *)
      let buf = Buffer.create (String.length output) in
      let depth = ref 0 in
      String.iter output ~f:(fun c ->
          Buffer.add_char buf c ;
          ( match c with
          | '{' ->
              incr depth
          | '}' ->
              decr depth ;
              if !depth = 0 then (
                let json_str = Buffer.contents buf in
                Buffer.clear buf ;
                ( try
                    let json = Yojson.Basic.from_string json_str in
                    let open Yojson.Basic.Util in
                    let dir = json |> member "Dir" |> to_string in
                    let go_files =
                      json |> member "GoFiles" |> to_list |> List.map ~f:to_string
                    in
                    List.iter go_files ~f:(fun f ->
                        files := Filename.concat dir f :: !files )
                  with _ -> () ) )
          | _ ->
              () ) ) ;
      List.rev !files


let capture ~prog ~args =
  let go_files = collect_go_files ~prog ~args in
  if List.is_empty go_files then
    L.user_warning "No Go source files found for analysis.@\n"
  else (
    L.progress "Found %d Go source file(s) to capture@\n" (List.length go_files) ;
    TreeSitter.capture ~files:go_files )
