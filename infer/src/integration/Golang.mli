(*
 * Copyright (c) Facebook, Inc. and its affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 *)

val capture : prog:string -> args:string list -> unit
(** Run Go capture: enumerate Go source files via [go list] and analyze them with
    the tree-sitter Go frontend. *)
