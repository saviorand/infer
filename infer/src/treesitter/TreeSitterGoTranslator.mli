(*
 * Copyright (c) Facebook, Inc. and its affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 *)

(** Translate a Go tree-sitter CST (from [TreeSitterFFI.parse_go_file]) to a
    [Textual.Module.t] for Infer analysis. *)

val translate_cst : TreeSitterFFI.cst_node -> file_name:string -> Textual.Module.t
(** Translate the root CST node of a Go source file into a Textual module. *)
