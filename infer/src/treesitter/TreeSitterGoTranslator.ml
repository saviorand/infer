(*
 * Copyright (c) Facebook, Inc. and its affiliates.
 *
 * This source code is licensed under the MIT license found in the
 * LICENSE file in the root directory of this source tree.
 *)

(** Translate a Go tree-sitter CST to a Textual.Module.t for Infer analysis. *)

open! IStd
module F = Format

let extra_decls : Textual.Module.decl list ref = ref []
let goroutine_counter : int ref = ref 0

type cst_node = TreeSitterFFI.cst_node =
  { tag: string
  ; field: string option
  ; srow: int
  ; scol: int
  ; erow: int
  ; ecol: int
  ; text: string
  ; children: cst_node list }

(* ---------- CST helpers ---------- *)

let find_field children field_name =
  List.find children ~f:(fun (n : cst_node) -> Option.exists n.field ~f:(String.equal field_name))


let find_all_field children field_name =
  List.filter children ~f:(fun (n : cst_node) ->
      Option.exists n.field ~f:(String.equal field_name) )


let find_by_tag children tag =
  List.filter children ~f:(fun (n : cst_node) -> String.equal n.tag tag)


let find_first_by_tag children tag =
  List.find children ~f:(fun (n : cst_node) -> String.equal n.tag tag)


let rec get_text (node : cst_node) : string =
  if not (String.is_empty node.text) then node.text
  else List.map node.children ~f:get_text |> String.concat |> String.strip


let loc (node : cst_node) : Textual.Location.t =
  Textual.Location.known ~line:(node.srow + 1) ~col:(node.scol + 1)


(* ---------- Type mapping ---------- *)

let rec go_type_to_textual (node : cst_node) : Textual.Typ.t =
  match node.tag with
  | "type_identifier" -> (
      let text = get_text node in
      match text with
      | "int" | "int8" | "int16" | "int32" | "int64" | "uint" | "uint8" | "uint16" | "uint32"
      | "uint64" | "uintptr" | "byte" | "rune" | "bool" ->
          Int
      | "float32" | "float64" | "complex64" | "complex128" ->
          Float
      | "string" ->
          Ptr (Struct (Textual.TypeName.of_string "string"))
      | _ ->
          Struct (Textual.TypeName.of_string text) )
  | "pointer_type" -> (
      let inner = find_field node.children "type" in
      match inner with
      | Some t ->
          Ptr (go_type_to_textual t)
      | None ->
          Ptr Int )
  | "slice_type" | "array_type" -> (
      let elem = find_field node.children "element" in
      match elem with
      | Some t ->
          Ptr (go_type_to_textual t)
      | None ->
          Ptr Int )
  | "map_type" ->
      Ptr (Struct (Textual.TypeName.of_string "map"))
  | "channel_type" ->
      Ptr (Struct (Textual.TypeName.of_string "chan"))
  | "interface_type" ->
      Ptr (Struct (Textual.TypeName.of_string "interface"))
  | "struct_type" ->
      Struct (Textual.TypeName.of_string "struct")
  | "function_type" ->
      Ptr (Struct (Textual.TypeName.of_string "func"))
  | "qualified_type" ->
      let text = get_text node in
      Struct (Textual.TypeName.of_string text)
  | _ ->
      Int


(* ---------- Binop / Unop mapping ---------- *)

let mk_binop_call binop args = Textual.Exp.call_non_virtual (Textual.ProcDecl.of_binop binop) args

let mk_unop_call unop args = Textual.Exp.call_non_virtual (Textual.ProcDecl.of_unop unop) args

let binop_of_string op =
  match op with
  | "+" ->
      Some (Binop.PlusA (Some IInt))
  | "-" ->
      Some (Binop.MinusA (Some IInt))
  | "*" ->
      Some (Binop.Mult (Some IInt))
  | "/" ->
      Some Binop.DivI
  | "%" ->
      Some Binop.Mod
  | ">" ->
      Some Binop.Gt
  | "<" ->
      Some Binop.Lt
  | ">=" ->
      Some Binop.Ge
  | "<=" ->
      Some Binop.Le
  | "==" ->
      Some Binop.Eq
  | "!=" ->
      Some Binop.Ne
  | "&&" ->
      Some Binop.LAnd
  | "||" ->
      Some Binop.LOr
  | "&" ->
      Some Binop.BAnd
  | "|" ->
      Some Binop.BOr
  | "^" ->
      Some Binop.BXor
  | "<<" ->
      Some Binop.Shiftlt
  | ">>" ->
      Some Binop.Shiftrt
  | _ ->
      None


(* ---------- Translation context ---------- *)

type block_acc =
  { label: Textual.NodeName.t
  ; mutable instrs: Textual.Instr.t list
  ; mutable last: Textual.Terminator.t option
  ; mutable last_loc: Textual.Location.t }

type func_ctx =
  { mutable blocks: block_acc list
  ; mutable block_counter: int
  ; mutable temp_counter: int
  ; mutable locals: (Textual.VarName.t * Textual.Typ.annotated) list
  ; mutable loop_break: Textual.NodeName.t option
  ; mutable loop_continue: Textual.NodeName.t option
  ; var_types: (string, Textual.Typ.t) Stdlib.Hashtbl.t
  ; mutable deferred: (Textual.QualifiedProcName.t * Textual.Exp.t list) list }

let mk_func_ctx () =
  { blocks= []
  ; block_counter= 0
  ; temp_counter= 0
  ; locals= []
  ; loop_break= None
  ; loop_continue= None
  ; var_types= Stdlib.Hashtbl.create 16
  ; deferred= [] }


let new_block_label ctx =
  let label = Textual.NodeName.of_string (F.sprintf "bb%d" ctx.block_counter) in
  ctx.block_counter <- ctx.block_counter + 1 ;
  label


let new_block ctx =
  let label = new_block_label ctx in
  let b = {label; instrs= []; last= None; last_loc= Textual.Location.Unknown} in
  ctx.blocks <- b :: ctx.blocks ;
  b


let new_temp ctx =
  let id = Textual.Ident.of_int ctx.temp_counter in
  ctx.temp_counter <- ctx.temp_counter + 1 ;
  id


let add_instr block instr = block.instrs <- instr :: block.instrs

let set_term block term l =
  block.last <- Some term ;
  block.last_loc <- l


let mk_jump labels =
  Textual.Terminator.Jump
    (List.map labels ~f:(fun label -> {Textual.Terminator.label; ssa_args= []}))


let add_local ctx name typ =
  ctx.locals <- (name, Textual.Typ.mk_without_attributes typ) :: ctx.locals ;
  Stdlib.Hashtbl.replace ctx.var_types (Textual.VarName.to_string name) typ


let lookup_var_type ctx name = Stdlib.Hashtbl.find_opt ctx.var_types name

let emit_deferred ctx block l =
  (* Deferred calls are queued LIFO (head = last-deferred); emit in that order at function exit. *)
  List.iter ctx.deferred ~f:(fun (proc_name, args) ->
      let id = new_temp ctx in
      add_instr block
        (Textual.Instr.Let {id= Some id; exp= Textual.Exp.call_non_virtual proc_name args; loc= l}) )


let build_nodes ctx =
  List.filter_map (List.rev ctx.blocks) ~f:(fun b ->
      match b.last with
      | None ->
          None
      | Some last ->
          let instrs = List.rev b.instrs in
          Some
            { Textual.Node.label= b.label
            ; ssa_parameters= []
            ; exn_succs= []
            ; last
            ; instrs
            ; last_loc= b.last_loc
            ; label_loc= Textual.Location.Unknown } )


(* ---------- Operator text extraction ---------- *)

let get_binary_op (node : cst_node) : string =
  (* For binary_expression, the operator is the non-named child between left and right *)
  let full_text = get_text node in
  let left_text =
    find_field node.children "left" |> Option.value_map ~default:"" ~f:get_text
  in
  let right_text =
    find_field node.children "right" |> Option.value_map ~default:"" ~f:get_text
  in
  if String.is_empty left_text || String.is_empty right_text then "+"
  else
    match String.substr_index full_text ~pattern:left_text with
    | None ->
        "+"
    | Some idx_l ->
        let after_left = idx_l + String.length left_text in
        ( match String.substr_index full_text ~pattern:right_text ~pos:after_left with
        | None ->
            "+"
        | Some idx_r ->
            String.sub full_text ~pos:after_left ~len:(idx_r - after_left) |> String.strip )


(* ---------- Expression translation ---------- *)

let rec translate_expr ctx (block : block_acc) (node : cst_node) : Textual.Exp.t =
  match node.tag with
  | "identifier" | "field_identifier" ->
      let name = get_text node in
      let id = new_temp ctx in
      let l = loc node in
      let typ = Option.value (lookup_var_type ctx name) ~default:Textual.Typ.Int in
      add_instr block
        (Textual.Instr.Load {id; exp= Lvar (Textual.VarName.of_string name); typ= Some typ; loc= l}) ;
      Var id
  | "int_literal" -> (
      let text = get_text node in
      let text =
        (* Remove underscores (Go allows 1_000_000) *)
        String.filter text ~f:(fun c -> not (Char.equal c '_'))
      in
      let text =
        (* Remove hex/octal/binary prefix for conversion *)
        if String.is_prefix text ~prefix:"0x" || String.is_prefix text ~prefix:"0X" then
          match Int.of_string_opt text with Some n -> string_of_int n | None -> "0"
        else text
      in
      match Int.of_string_opt text with
      | Some n ->
          Const (Int (Z.of_int n))
      | None ->
          Const (Int Z.zero) )
  | "float_literal" -> (
      let text = String.filter (get_text node) ~f:(fun c -> not (Char.equal c '_')) in
      match Float.of_string_opt text with Some f -> Const (Float f) | None -> Const (Float 0.0) )
  | "nil" ->
      Const Null
  | "true" ->
      Const (Int Z.one)
  | "false" ->
      Const (Int Z.zero)
  | "interpreted_string_literal" | "raw_string_literal" ->
      let text = get_text node in
      let stripped =
        if String.length text >= 2 then String.sub text ~pos:1 ~len:(String.length text - 2)
        else text
      in
      Const (Str stripped)
  | "parenthesized_expression" -> (
      match node.children with
      | [inner] ->
          translate_expr ctx block inner
      | inner :: _ ->
          translate_expr ctx block inner
      | [] ->
          Const (Int Z.zero) )
  | "binary_expression" ->
      translate_binary ctx block node
  | "unary_expression" ->
      translate_unary ctx block node
  | "call_expression" ->
      translate_call ctx block node
  | "selector_expression" ->
      translate_selector ctx block node
  | "index_expression" ->
      translate_index ctx block node
  | "slice_expression" ->
      (* Treat slice as pointer to element 0 *)
      let operand = find_field node.children "operand" in
      Option.value_map operand ~default:(Const Null) ~f:(translate_expr ctx block)
  | "type_assertion_expression" ->
      (* x.(T) — just return x *)
      let operand = find_field node.children "operand" in
      Option.value_map operand ~default:(Const Null) ~f:(translate_expr ctx block)
  | "composite_literal" ->
      translate_composite_literal ctx block node
  | "func_literal" ->
      (* Anonymous function — emit as opaque pointer *)
      Const Null
  | _ ->
      (* Try to evaluate as identifier or return zero *)
      let text = get_text node in
      if String.is_empty text then Const (Int Z.zero)
      else
        let id = new_temp ctx in
        add_instr block
          (Textual.Instr.Load
             { id
             ; exp= Lvar (Textual.VarName.of_string text)
             ; typ= Some Int
             ; loc= loc node }) ;
        Var id


and translate_binary ctx block (node : cst_node) : Textual.Exp.t =
  let left = find_field node.children "left" in
  let right = find_field node.children "right" in
  let op = get_binary_op node in
  let l_exp =
    Option.value_map left ~default:(Textual.Exp.Const (Int Z.zero)) ~f:(translate_expr ctx block)
  in
  let r_exp =
    Option.value_map right ~default:(Textual.Exp.Const (Int Z.zero)) ~f:(translate_expr ctx block)
  in
  match op with
  | "&&" ->
      let cond = Textual.BoolExp.Exp (mk_binop_call Ne [l_exp; Const (Int Z.zero)]) in
      let id = new_temp ctx in
      add_instr block
        (Textual.Instr.Let
           { id= Some id
           ; exp= If {cond; then_= r_exp; else_= Const (Int Z.zero)}
           ; loc= loc node }) ;
      Textual.Exp.Var id
  | "||" ->
      let cond = Textual.BoolExp.Exp (mk_binop_call Ne [l_exp; Const (Int Z.zero)]) in
      let id = new_temp ctx in
      add_instr block
        (Textual.Instr.Let {id= Some id; exp= If {cond; then_= l_exp; else_= r_exp}; loc= loc node}) ;
      Textual.Exp.Var id
  | _ -> (
    match binop_of_string op with
    | Some binop ->
        mk_binop_call binop [l_exp; r_exp]
    | None ->
        mk_binop_call (PlusA (Some IInt)) [l_exp; r_exp] )


and translate_unary ctx block (node : cst_node) : Textual.Exp.t =
  let operand = find_field node.children "operand" in
  (* operator is the text before the operand *)
  let full = get_text node in
  let op_text =
    match operand with
    | Some op_node ->
        let op_text = get_text op_node in
        ( match String.substr_index full ~pattern:op_text with
        | Some idx ->
            String.sub full ~pos:0 ~len:idx |> String.strip
        | None ->
            String.strip full )
    | None ->
        String.strip full
  in
  let a =
    Option.value_map operand ~default:(Textual.Exp.Const (Int Z.zero))
      ~f:(translate_expr ctx block)
  in
  match op_text with
  | "-" ->
      mk_unop_call Neg [a]
  | "!" ->
      mk_unop_call LNot [a]
  | "^" ->
      mk_unop_call BNot [a]
  | "&" -> (
    match operand with
    | Some op_node when String.equal op_node.tag "identifier" ->
        Lvar (Textual.VarName.of_string (get_text op_node))
    | _ ->
        a )
  | "*" -> (
      (* pointer dereference *)
      match operand with
      | Some op_node ->
          let ptr = translate_expr ctx block op_node in
          let id = new_temp ctx in
          add_instr block (Textual.Instr.Load {id; exp= ptr; typ= Some Int; loc= loc node}) ;
          Var id
      | None ->
          a )
  | "<-" ->
      (* Channel receive — treat as unknown *)
      Const (Int Z.zero)
  | _ ->
      a


and translate_call ctx block (node : cst_node) : Textual.Exp.t =
  let func = find_field node.children "function" in
  let arguments = find_field node.children "arguments" in
  let l = loc node in
  let args =
    match arguments with
    | None ->
        []
    | Some args_node ->
        List.filter_map args_node.children ~f:(fun c ->
            match c.tag with
            | "," | "(" | ")" | "..." ->
                None
            | _ ->
                Some (translate_expr ctx block c) )
  in
  match func with
  | None ->
      Const (Int Z.zero)
  | Some func_node -> (
      let proc_name =
        match func_node.tag with
        | "identifier" ->
            let name = get_text func_node in
            Textual.ProcDecl.make_toplevel_name name Textual.Location.Unknown
        | "selector_expression" ->
            (* method call: receiver.Method(...) *)
            let method_name =
              find_field func_node.children "field"
              |> Option.value_map ~default:"unknown" ~f:get_text
            in
            let receiver_node = find_field func_node.children "operand" in
            let receiver_typ =
              Option.bind receiver_node ~f:(fun n ->
                  lookup_var_type ctx (get_text n)
                  |> Option.bind ~f:(fun t ->
                         match t with
                         | Textual.Typ.Struct tn ->
                             Some (Textual.TypeName.to_string tn)
                         | Textual.Typ.Ptr (Textual.Typ.Struct tn) ->
                             Some (Textual.TypeName.to_string tn)
                         | _ ->
                             None ) )
            in
            let qname =
              match receiver_typ with
              | Some recv_typ ->
                  F.sprintf "%s.%s" recv_typ method_name
              | None ->
                  method_name
            in
            Textual.ProcDecl.make_toplevel_name qname Textual.Location.Unknown
        | _ ->
            Textual.ProcDecl.make_toplevel_name (get_text func_node) Textual.Location.Unknown
      in
      (* Add receiver as first argument for method calls *)
      let full_args =
        match func_node.tag with
        | "selector_expression" ->
            let receiver = find_field func_node.children "operand" in
            let recv_exp =
              Option.value_map receiver ~default:(Textual.Exp.Const Null)
                ~f:(translate_expr ctx block)
            in
            recv_exp :: args
        | _ ->
            args
      in
      let id = new_temp ctx in
      add_instr block
        (Textual.Instr.Let
           { id= Some id
           ; exp= call_non_virtual_proc proc_name full_args
           ; loc= l }) ;
      Var id )


and call_non_virtual_proc proc_name args = Textual.Exp.call_non_virtual proc_name args


and translate_selector ctx block (node : cst_node) : Textual.Exp.t =
  let operand = find_field node.children "operand" in
  let field = find_field node.children "field" in
  let l = loc node in
  match (operand, field) with
  | Some op_node, Some field_node ->
      let field_name = get_text field_node in
      let op_name = get_text op_node in
      let struct_typ_name =
        lookup_var_type ctx op_name
        |> Option.bind ~f:(fun t ->
               match t with
               | Textual.Typ.Struct tn ->
                   Some (Textual.TypeName.to_string tn)
               | Textual.Typ.Ptr (Textual.Typ.Struct tn) ->
                   Some (Textual.TypeName.to_string tn)
               | _ ->
                   None )
      in
      let ptr_exp = translate_expr ctx block op_node in
      ( match struct_typ_name with
      | Some type_name ->
          let field_exp =
            Textual.Exp.Field
              { exp= ptr_exp
              ; field=
                  { enclosing_class= Textual.TypeName.of_string type_name
                  ; name= Textual.FieldName.of_string field_name } }
          in
          let id = new_temp ctx in
          add_instr block (Textual.Instr.Load {id; exp= field_exp; typ= Some Int; loc= l}) ;
          Var id
      | None ->
          (* Fall back to pointer load *)
          let id = new_temp ctx in
          add_instr block (Textual.Instr.Load {id; exp= ptr_exp; typ= Some Int; loc= l}) ;
          Var id )
  | _ ->
      Const (Int Z.zero)


and translate_index ctx block (node : cst_node) : Textual.Exp.t =
  let operand = find_field node.children "operand" in
  let index = find_field node.children "index" in
  let l = loc node in
  let base =
    Option.value_map operand ~default:(Textual.Exp.Const Null) ~f:(translate_expr ctx block)
  in
  let idx =
    Option.value_map index ~default:(Textual.Exp.Const (Int Z.zero)) ~f:(translate_expr ctx block)
  in
  let ptr = mk_binop_call (PlusA (Some IInt)) [base; idx] in
  let id = new_temp ctx in
  add_instr block (Textual.Instr.Load {id; exp= ptr; typ= Some Int; loc= l}) ;
  Var id


and translate_composite_literal ctx block (node : cst_node) : Textual.Exp.t =
  (* struct/slice/map literal — allocate and store fields *)
  let typ_node = find_field node.children "type" in
  let struct_name =
    Option.bind typ_node ~f:(fun t ->
        match t.tag with
        | "type_identifier" ->
            Some (get_text t)
        | _ ->
            None )
  in
  match struct_name with
  | Some name ->
      let var = Textual.VarName.of_string (F.sprintf "__composite_%d" ctx.temp_counter) in
      let typ = Textual.Typ.Struct (Textual.TypeName.of_string name) in
      add_local ctx var typ ;
      let l = loc node in
      (* Initialize fields *)
      let body = find_field node.children "body" in
      Option.iter body ~f:(fun body_node ->
          List.iter (find_by_tag body_node.children "keyed_element") ~f:(fun kv ->
              let key = find_first_by_tag kv.children "identifier" in
              let value = List.nth kv.children 1 in
              match (key, value) with
              | Some k_node, Some v_node ->
                  let field_name = get_text k_node in
                  let val_exp = translate_expr ctx block v_node in
                  let field_exp =
                    Textual.Exp.Field
                      { exp= Lvar var
                      ; field=
                          { enclosing_class= Textual.TypeName.of_string name
                          ; name= Textual.FieldName.of_string field_name } }
                  in
                  add_instr block
                    (Textual.Instr.Store {exp1= field_exp; typ= Some Int; exp2= val_exp; loc= l})
              | _ ->
                  () ) ) ;
      Lvar var
  | None ->
      Const Null


(* ---------- Function/method parameters ---------- *)

let translate_param_list (params_node : cst_node) :
    (Textual.VarName.t * Textual.Typ.t) list =
  List.concat_map params_node.children ~f:(fun param ->
      if not (String.equal param.tag "parameter_declaration") then []
      else
        let type_node = find_field param.children "type" in
        let typ =
          Option.value_map type_node ~default:Textual.Typ.Int ~f:go_type_to_textual
        in
        let names =
          find_all_field param.children "name"
          @ find_by_tag param.children "identifier"
        in
        if List.is_empty names then
          (* unnamed parameter: just the type *)
          [(Textual.VarName.of_string (F.sprintf "p%d" (List.length params_node.children)), typ)]
        else
          List.map names ~f:(fun name_node ->
              (Textual.VarName.of_string (get_text name_node), typ) ) )


(* ---------- Statement translation ---------- *)

let rec translate_stmt ctx (block : block_acc) (node : cst_node) : block_acc =
  match node.tag with
  | "expression_statement" -> (
    match node.children with
    | [expr] ->
        ignore (translate_expr ctx block expr) ;
        block
    | _ ->
        block )
  | "var_declaration" ->
      translate_var_decl ctx block node
  | "short_var_declaration" ->
      translate_short_var_decl ctx block node
  | "assignment_statement" ->
      translate_assignment ctx block node
  | "inc_dec_statement" ->
      translate_inc_dec ctx block node
  | "return_statement" ->
      translate_return ctx block node
  | "if_statement" ->
      translate_if ctx block node
  | "for_statement" ->
      translate_for ctx block node
  | "block" ->
      translate_block ctx block node
  | "go_statement" ->
      let l = loc node in
      ( match find_first_by_tag node.children "call_expression" with
      | None ->
          ()
      | Some call_node -> (
          let func_node = find_field call_node.children "function" in
          match func_node with
          | Some f when String.equal f.tag "func_literal" ->
              let name = F.sprintf "__goroutine_%d" !goroutine_counter in
              incr goroutine_counter ;
              ignore (translate_goroutine_literal name f ctx block l)
          | _ ->
              ignore (translate_call ctx block call_node) ) ) ;
      block
  | "defer_statement" ->
      ( match find_first_by_tag node.children "call_expression" with
      | None ->
          ()
      | Some call_node ->
          let l = loc call_node in
          let func_node = find_field call_node.children "function" in
          let arguments = find_field call_node.children "arguments" in
          let args =
            match arguments with
            | None ->
                []
            | Some args_node ->
                List.filter_map args_node.children ~f:(fun c ->
                    match c.tag with
                    | "," | "(" | ")" | "..." ->
                        None
                    | _ ->
                        let e = translate_expr ctx block c in
                        let id = new_temp ctx in
                        add_instr block (Textual.Instr.Let {id= Some id; exp= e; loc= l}) ;
                        Some (Textual.Exp.Var id) )
          in
          let proc_name =
            match func_node with
            | Some f -> (
                match f.tag with
                | "selector_expression" ->
                    let method_ =
                      find_field f.children "field"
                      |> Option.value_map ~default:"unknown" ~f:get_text
                    in
                    let recv =
                      find_field f.children "operand"
                      |> Option.value_map ~default:"" ~f:get_text
                    in
                    let qname =
                      if String.is_empty recv then method_
                      else F.sprintf "%s.%s" recv method_
                    in
                    Textual.ProcDecl.make_toplevel_name qname Textual.Location.Unknown
                | _ ->
                    Textual.ProcDecl.make_toplevel_name (get_text f) Textual.Location.Unknown )
            | None ->
                Textual.ProcDecl.make_toplevel_name "__deferred_unknown" Textual.Location.Unknown
          in
          ctx.deferred <- (proc_name, args) :: ctx.deferred ) ;
      block
  | "send_statement" ->
      let l = loc node in
      let channel = find_field node.children "channel" in
      let value = find_field node.children "value" in
      let ch_exp =
        Option.value_map channel ~default:(Textual.Exp.Const Null)
          ~f:(translate_expr ctx block)
      in
      let val_exp =
        Option.value_map value ~default:(Textual.Exp.Const (Int Z.zero))
          ~f:(translate_expr ctx block)
      in
      let send_name =
        Textual.ProcDecl.make_toplevel_name "__infer_channel_send" Textual.Location.Unknown
      in
      let id = new_temp ctx in
      add_instr block
        (Textual.Instr.Let
           {id= Some id; exp= Textual.Exp.call_non_virtual send_name [ch_exp; val_exp]; loc= l}) ;
      block
  | "labeled_statement" ->
      let body = find_field node.children "statement" in
      Option.value_map body ~default:block ~f:(translate_stmt ctx block)
  | "break_statement" ->
      ( match ctx.loop_break with
      | Some label ->
          if Option.is_none block.last then set_term block (mk_jump [label]) (loc node)
      | None ->
          () ) ;
      new_block ctx
  | "continue_statement" ->
      ( match ctx.loop_continue with
      | Some label ->
          if Option.is_none block.last then set_term block (mk_jump [label]) (loc node)
      | None ->
          () ) ;
      new_block ctx
  | "select_statement" ->
      (* Go select over channels — model as no-op for now *)
      block
  | "switch_statement" ->
      translate_switch ctx block node
  | "type_switch_statement" ->
      (* Type switch — approximate as regular switch on the subject *)
      block
  | _ ->
      block


and translate_block ctx block (node : cst_node) : block_acc =
  List.fold node.children ~init:block ~f:(fun b child ->
      if Option.is_some b.last then b else translate_stmt ctx b child )


and translate_var_decl ctx block (node : cst_node) : block_acc =
  (* var x Type = expr  /  var ( x Type = expr ) *)
  let l = loc node in
  List.iter (find_by_tag node.children "var_spec") ~f:(fun spec ->
      let names = find_all_field spec.children "name" in
      let type_node = find_field spec.children "type" in
      let value_node = find_field spec.children "value" in
      let typ =
        Option.value_map type_node ~default:Textual.Typ.Int ~f:go_type_to_textual
      in
      let rhs_exprs =
        match value_node with
        | None ->
            List.map names ~f:(fun _ -> Textual.Exp.Const (Int Z.zero))
        | Some v ->
            ( match v.tag with
            | "expression_list" ->
                List.map v.children ~f:(fun e ->
                    if String.equal e.tag "," then Textual.Exp.Const (Int Z.zero)
                    else translate_expr ctx block e )
                |> List.filter ~f:(fun _ -> true)
            | _ ->
                [translate_expr ctx block v] )
      in
      List.iteri names ~f:(fun i name_node ->
          let var_name = Textual.VarName.of_string (get_text name_node) in
          add_local ctx var_name typ ;
          let rhs = List.nth rhs_exprs i |> Option.value ~default:(Const (Int Z.zero)) in
          add_instr block (Textual.Instr.Store {exp1= Lvar var_name; typ= Some typ; exp2= rhs; loc= l}) ) ) ;
  block


and translate_short_var_decl ctx block (node : cst_node) : block_acc =
  (* x, y := expr1, expr2 *)
  let l = loc node in
  let left = find_field node.children "left" in
  let right = find_field node.children "right" in
  let names =
    match left with
    | None ->
        []
    | Some lhs ->
        if String.equal lhs.tag "expression_list" then
          List.filter_map lhs.children ~f:(fun c ->
              if String.equal c.tag "identifier" then Some (get_text c) else None )
        else if String.equal lhs.tag "identifier" then [get_text lhs]
        else []
  in
  let rhs_list =
    match right with
    | None ->
        List.map names ~f:(fun _ -> Textual.Exp.Const (Int Z.zero))
    | Some rhs_node ->
        if String.equal rhs_node.tag "expression_list" then
          List.filter_map rhs_node.children ~f:(fun c ->
              if String.equal c.tag "," then None else Some (translate_expr ctx block c) )
        else [translate_expr ctx block rhs_node]
  in
  List.iteri names ~f:(fun i name ->
      if not (String.equal name "_") then (
        let var_name = Textual.VarName.of_string name in
        add_local ctx var_name Textual.Typ.Int ;
        let rhs = List.nth rhs_list i |> Option.value ~default:(Const (Int Z.zero)) in
        add_instr block
          (Textual.Instr.Store {exp1= Lvar var_name; typ= Some Int; exp2= rhs; loc= l}) ) ) ;
  block


and translate_assignment ctx block (node : cst_node) : block_acc =
  let l = loc node in
  let left = find_field node.children "left" in
  let right = find_field node.children "right" in
  let full_text = get_text node in
  (* Detect compound assignment: +=, -=, etc. *)
  let op =
    let left_text = Option.value_map left ~default:"" ~f:get_text in
    let right_text = Option.value_map right ~default:"" ~f:get_text in
    match String.substr_index full_text ~pattern:left_text with
    | None ->
        "="
    | Some idx ->
        let after = idx + String.length left_text in
        ( match String.substr_index full_text ~pattern:right_text ~pos:after with
        | None ->
            "="
        | Some idx_r ->
            String.sub full_text ~pos:after ~len:(idx_r - after) |> String.strip )
  in
  let lhs_list =
    match left with
    | None ->
        []
    | Some lhs ->
        if String.equal lhs.tag "expression_list" then
          List.filter lhs.children ~f:(fun c -> not (String.equal c.tag ","))
        else [lhs]
  in
  let rhs_list =
    match right with
    | None ->
        List.map lhs_list ~f:(fun _ -> Textual.Exp.Const (Int Z.zero))
    | Some rhs ->
        if String.equal rhs.tag "expression_list" then
          List.filter_map rhs.children ~f:(fun c ->
              if String.equal c.tag "," then None else Some (translate_expr ctx block c) )
        else [translate_expr ctx block rhs]
  in
  List.iteri lhs_list ~f:(fun i lhs_node ->
      let rhs = List.nth rhs_list i |> Option.value ~default:(Const (Int Z.zero)) in
      let rhs =
        if String.equal op "=" then rhs
        else
          match lhs_node.tag with
          | "identifier" ->
              let name = get_text lhs_node in
              let old_id = new_temp ctx in
              let typ = Option.value (lookup_var_type ctx name) ~default:Textual.Typ.Int in
              add_instr block
                (Textual.Instr.Load
                   {id= old_id; exp= Lvar (Textual.VarName.of_string name); typ= Some typ; loc= l}) ;
              let binop =
                match op with
                | "+=" ->
                    Some (Binop.PlusA (Some IInt))
                | "-=" ->
                    Some (Binop.MinusA (Some IInt))
                | "*=" ->
                    Some (Binop.Mult (Some IInt))
                | "/=" ->
                    Some Binop.DivI
                | "%=" ->
                    Some Binop.Mod
                | "&=" ->
                    Some Binop.BAnd
                | "|=" ->
                    Some Binop.BOr
                | "^=" ->
                    Some Binop.BXor
                | "<<=" ->
                    Some Binop.Shiftlt
                | ">>=" ->
                    Some Binop.Shiftrt
                | _ ->
                    None
              in
              ( match binop with
              | Some b ->
                  mk_binop_call b [Var old_id; rhs]
              | None ->
                  rhs )
          | _ ->
              rhs
      in
      match lhs_node.tag with
      | "identifier" ->
          let var = Textual.VarName.of_string (get_text lhs_node) in
          let typ = Option.value (lookup_var_type ctx (get_text lhs_node)) ~default:Textual.Typ.Int in
          add_instr block (Textual.Instr.Store {exp1= Lvar var; typ= Some typ; exp2= rhs; loc= l})
      | "selector_expression" ->
          let op_node = find_field lhs_node.children "operand" in
          let field_node = find_field lhs_node.children "field" in
          ( match (op_node, field_node) with
          | Some op, Some fld ->
              let op_name = get_text op in
              let field_name = get_text fld in
              let struct_name =
                lookup_var_type ctx op_name
                |> Option.bind ~f:(fun t ->
                       match t with
                       | Textual.Typ.Struct tn ->
                           Some (Textual.TypeName.to_string tn)
                       | Textual.Typ.Ptr (Textual.Typ.Struct tn) ->
                           Some (Textual.TypeName.to_string tn)
                       | _ ->
                           None )
              in
              let lhs_exp =
                match struct_name with
                | Some type_name ->
                    let ptr = translate_expr ctx block op in
                    Textual.Exp.Field
                      { exp= ptr
                      ; field=
                          { enclosing_class= Textual.TypeName.of_string type_name
                          ; name= Textual.FieldName.of_string field_name } }
                | None ->
                    let ptr = translate_expr ctx block op in
                    ptr
              in
              add_instr block
                (Textual.Instr.Store {exp1= lhs_exp; typ= Some Int; exp2= rhs; loc= l})
          | _ ->
              () )
      | "index_expression" ->
          let op_node = find_field lhs_node.children "operand" in
          let idx_node = find_field lhs_node.children "index" in
          let base =
            Option.value_map op_node ~default:(Textual.Exp.Const Null)
              ~f:(translate_expr ctx block)
          in
          let idx =
            Option.value_map idx_node ~default:(Textual.Exp.Const (Int Z.zero))
              ~f:(translate_expr ctx block)
          in
          let ptr = mk_binop_call (PlusA (Some IInt)) [base; idx] in
          add_instr block (Textual.Instr.Store {exp1= ptr; typ= Some Int; exp2= rhs; loc= l})
      | "unary_expression" ->
          (* *ptr = rhs *)
          let deref_target = find_field lhs_node.children "operand" in
          let target =
            Option.value_map deref_target ~default:(Textual.Exp.Const Null)
              ~f:(translate_expr ctx block)
          in
          add_instr block (Textual.Instr.Store {exp1= target; typ= Some Int; exp2= rhs; loc= l})
      | _ ->
          () ) ;
  block


and translate_inc_dec ctx block (node : cst_node) : block_acc =
  let l = loc node in
  let operand = find_field node.children "operand" in
  match operand with
  | None ->
      block
  | Some op_node ->
      let name = get_text op_node in
      let var = Textual.VarName.of_string name in
      let id = new_temp ctx in
      add_instr block (Textual.Instr.Load {id; exp= Lvar var; typ= Some Int; loc= l}) ;
      let full = get_text node in
      let one = Textual.Exp.Const (Int Z.one) in
      let new_val =
        if String.is_substring full ~substring:"++" then
          mk_binop_call (PlusA (Some IInt)) [Var id; one]
        else mk_binop_call (MinusA (Some IInt)) [Var id; one]
      in
      let store_id = new_temp ctx in
      add_instr block (Textual.Instr.Let {id= Some store_id; exp= new_val; loc= l}) ;
      add_instr block (Textual.Instr.Store {exp1= Lvar var; typ= Some Int; exp2= Var store_id; loc= l}) ;
      block


and translate_return ctx block (node : cst_node) : block_acc =
  let l = loc node in
  let exprs =
    List.filter_map node.children ~f:(fun c ->
        match c.tag with
        | "expression_list" ->
            Some
              (List.filter_map c.children ~f:(fun e ->
                   if String.equal e.tag "," then None
                   else Some (translate_expr ctx block e) ))
        | "," | "return" ->
            None
        | _ ->
            Some [translate_expr ctx block c] )
    |> List.concat
  in
  let ret_exp = match exprs with [e] -> e | _ -> Const (Int Z.zero) in
  emit_deferred ctx block l ;
  set_term block (Textual.Terminator.Ret ret_exp) l ;
  new_block ctx


and translate_if ctx block (node : cst_node) : block_acc =
  let l = loc node in
  let cond_node = find_field node.children "condition" in
  let cons_node = find_field node.children "consequence" in
  let alt_node = find_field node.children "alternative" in
  (* Optional initializer: if x := f(); cond { ... } *)
  let init_node = find_field node.children "initializer" in
  let block =
    match init_node with
    | Some init ->
        translate_stmt ctx block init
    | None ->
        block
  in
  let cond_exp =
    Option.value_map cond_node ~default:(Textual.Exp.Const (Int Z.zero))
      ~f:(translate_expr ctx block)
  in
  let bool_exp = Textual.BoolExp.Exp (mk_binop_call Ne [cond_exp; Const (Int Z.zero)]) in
  let then_label = new_block_label ctx in
  let else_label = new_block_label ctx in
  let merge_label = new_block_label ctx in
  set_term block
    (Textual.Terminator.If {bexp= bool_exp; then_= mk_jump [then_label]; else_= mk_jump [else_label]})
    l ;
  (* then branch *)
  let then_block = {label= then_label; instrs= []; last= None; last_loc= Textual.Location.Unknown} in
  ctx.blocks <- then_block :: ctx.blocks ;
  let then_exit =
    match cons_node with
    | Some body ->
        translate_block ctx then_block body
    | None ->
        then_block
  in
  if Option.is_none then_exit.last then set_term then_exit (mk_jump [merge_label]) l ;
  (* else branch *)
  let else_block = {label= else_label; instrs= []; last= None; last_loc= Textual.Location.Unknown} in
  ctx.blocks <- else_block :: ctx.blocks ;
  let else_exit =
    match alt_node with
    | Some alt ->
        translate_stmt ctx else_block alt
    | None ->
        else_block
  in
  if Option.is_none else_exit.last then set_term else_exit (mk_jump [merge_label]) l ;
  (* merge *)
  let merge_block =
    {label= merge_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- merge_block :: ctx.blocks ;
  merge_block


and translate_for ctx block (node : cst_node) : block_acc =
  let l = loc node in
  (* Go has: for { ... } / for cond { ... } / for init; cond; post { ... } / for k, v := range x { ... } *)
  let init_node = find_field node.children "initializer" in
  let cond_node = find_field node.children "condition" in
  let post_node = find_field node.children "update" in
  let body_node = find_field node.children "body" in
  let range_clause = find_first_by_tag node.children "range_clause" in
  (* init *)
  let block =
    match init_node with
    | Some init ->
        translate_stmt ctx block init
    | None ->
        block
  in
  (* For range clauses, bind variables *)
  let block =
    match range_clause with
    | Some rc ->
        (* for k, v := range collection { ... } *)
        let left = find_field rc.children "left" in
        Option.iter left ~f:(fun lhs ->
            let names =
              if String.equal lhs.tag "expression_list" then
                List.filter_map lhs.children ~f:(fun c ->
                    if String.equal c.tag "identifier" then Some (get_text c) else None )
              else if String.equal lhs.tag "identifier" then [get_text lhs]
              else []
            in
            List.iter names ~f:(fun name ->
                if not (String.equal name "_") then (
                  let var = Textual.VarName.of_string name in
                  add_local ctx var Textual.Typ.Int ) ) ) ;
        block
    | None ->
        block
  in
  let cond_label = new_block_label ctx in
  let body_label = new_block_label ctx in
  let break_label = new_block_label ctx in
  let post_label = new_block_label ctx in
  (* Jump to condition *)
  if Option.is_none block.last then set_term block (mk_jump [cond_label]) l ;
  (* Condition block *)
  let cond_block =
    {label= cond_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- cond_block :: ctx.blocks ;
  ( match (cond_node, range_clause) with
  | None, None ->
      (* Infinite loop: for { ... } *)
      set_term cond_block (mk_jump [body_label]) l
  | Some cond, _ ->
      let cond_exp = translate_expr ctx cond_block cond in
      let bool_exp = Textual.BoolExp.Exp (mk_binop_call Ne [cond_exp; Const (Int Z.zero)]) in
      set_term cond_block
        (Textual.Terminator.If
           {bexp= bool_exp; then_= mk_jump [body_label]; else_= mk_jump [break_label]} )
        l
  | None, Some _ ->
      (* range loop — run body once per element, model as single iteration *)
      set_term cond_block (mk_jump [body_label]) l ) ;
  (* Body *)
  let body_block =
    {label= body_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- body_block :: ctx.blocks ;
  let saved_break = ctx.loop_break in
  let saved_continue = ctx.loop_continue in
  ctx.loop_break <- Some break_label ;
  ctx.loop_continue <- Some post_label ;
  let body_exit =
    match body_node with
    | Some body ->
        translate_block ctx body_block body
    | None ->
        body_block
  in
  ctx.loop_break <- saved_break ;
  ctx.loop_continue <- saved_continue ;
  if Option.is_none body_exit.last then set_term body_exit (mk_jump [post_label]) l ;
  (* Post block *)
  let post_block =
    {label= post_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- post_block :: ctx.blocks ;
  ( match post_node with
  | Some post ->
      ignore (translate_stmt ctx post_block post)
  | None ->
      () ) ;
  if Option.is_none post_block.last then set_term post_block (mk_jump [cond_label]) l ;
  (* Break block *)
  let break_block =
    {label= break_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- break_block :: ctx.blocks ;
  break_block


and translate_switch ctx block (node : cst_node) : block_acc =
  let l = loc node in
  let subject = find_field node.children "value" in
  let init = find_field node.children "initializer" in
  let block =
    match init with Some i -> translate_stmt ctx block i | None -> block
  in
  let subj_exp =
    Option.value_map subject ~default:(Textual.Exp.Const (Int Z.zero))
      ~f:(translate_expr ctx block)
  in
  let body = find_field node.children "body" in
  let cases =
    match body with
    | None ->
        []
    | Some body_node ->
        find_by_tag body_node.children "expression_case_clause"
        @ find_by_tag body_node.children "default_case_clause"
  in
  let merge_label = new_block_label ctx in
  let saved_break = ctx.loop_break in
  ctx.loop_break <- Some merge_label ;
  List.iter cases ~f:(fun case ->
      let case_value = find_field case.children "value" in
      let case_block =
        {label= new_block_label ctx; instrs= []; last= None; last_loc= Textual.Location.Unknown}
      in
      ctx.blocks <- case_block :: ctx.blocks ;
      ( match case_value with
      | Some v ->
          let val_exp = translate_expr ctx block v in
          let cond = Textual.BoolExp.Exp (mk_binop_call Eq [subj_exp; val_exp]) in
          let skip_label = new_block_label ctx in
          if Option.is_none block.last then
            set_term block
              (Textual.Terminator.If
                 {bexp= cond; then_= mk_jump [case_block.label]; else_= mk_jump [skip_label]} )
              l ;
          let skip_block =
            {label= skip_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
          in
          ctx.blocks <- skip_block :: ctx.blocks
      | None ->
          if Option.is_none block.last then set_term block (mk_jump [case_block.label]) l ) ;
      let stmts =
        List.filter case.children ~f:(fun c ->
            not (List.mem ["case"; "default"; ":"; ","] c.tag ~equal:String.equal) )
      in
      let exit_block = List.fold stmts ~init:case_block ~f:(translate_stmt ctx) in
      if Option.is_none exit_block.last then set_term exit_block (mk_jump [merge_label]) l ) ;
  ctx.loop_break <- saved_break ;
  let merge_block =
    {label= merge_label; instrs= []; last= None; last_loc= Textual.Location.Unknown}
  in
  ctx.blocks <- merge_block :: ctx.blocks ;
  merge_block


and translate_goroutine_literal name (func_literal_node : cst_node) parent_ctx parent_block l =
  let params_node = find_field func_literal_node.children "parameters" in
  let body_node = find_field func_literal_node.children "body" in
  let params = match params_node with Some p -> translate_param_list p | None -> [] in
  let qname =
    Textual.QualifiedProcName.make_qualified_proc_name Textual.QualifiedProcName.TopLevel
      (Textual.ProcName.of_string name)
  in
  let proc_decl =
    { Textual.ProcDecl.qualified_name= qname
    ; formals_types=
        Some (List.map params ~f:(fun (_, t) -> Textual.Typ.mk_without_attributes t))
    ; result_type= Textual.Typ.mk_without_attributes Textual.Typ.Void
    ; attributes= [] }
  in
  let decls =
    match body_node with
    | None ->
        [Textual.Module.Procdecl proc_decl]
    | Some body ->
        let ctx = mk_func_ctx () in
        List.iter params ~f:(fun (vn, typ) -> add_local ctx vn typ) ;
        let entry = new_block ctx in
        let _ = translate_block ctx entry body in
        List.iter ctx.blocks ~f:(fun b ->
            if Option.is_none b.last then (
              emit_deferred ctx b Textual.Location.Unknown ;
              set_term b (Textual.Terminator.Ret (Const (Int Z.zero))) Textual.Location.Unknown ) ) ;
        let nodes = build_nodes ctx in
        let pdesc =
          { Textual.ProcDesc.procdecl= proc_decl
          ; fresh_ident= None
          ; nodes
          ; start=
              ( match nodes with
              | n :: _ ->
                  n.label
              | [] ->
                  Textual.NodeName.of_string "bb0" )
          ; params= List.map params ~f:fst
          ; locals= ctx.locals
          ; exit_loc= Textual.Location.Unknown }
        in
        [Textual.Module.Proc pdesc]
  in
  extra_decls := decls @ !extra_decls ;
  let id = new_temp parent_ctx in
  add_instr parent_block
    (Textual.Instr.Let {id= Some id; exp= Textual.Exp.call_non_virtual qname []; loc= l}) ;
  Textual.Exp.Var id


(* translate_param_list is defined above, before the translate_stmt let-rec group *)


(* ---------- Auto-declaration of undeclared functions ---------- *)

let collect_called_functions (node : cst_node) : String.Set.t =
  let acc = ref String.Set.empty in
  let rec walk n =
    ( match n.tag with
    | "call_expression" -> (
        let func = find_field n.children "function" in
        match func with
        | Some f when String.equal f.tag "identifier" ->
            acc := String.Set.add !acc (get_text f)
        | _ ->
            () )
    | _ ->
        () ) ;
    List.iter n.children ~f:walk
  in
  walk node ;
  !acc


(* ---------- Top-level declarations ---------- *)

let translate_function_decl ~file_name ~declared_names (node : cst_node) :
    Textual.Module.decl list =
  let name_node = find_field node.children "name" in
  let params_node = find_field node.children "parameters" in
  let result_node = find_field node.children "result" in
  let body_node = find_field node.children "body" in
  let func_name =
    Option.value_map name_node ~default:"__unknown" ~f:get_text
  in
  let l = Option.value_map name_node ~default:(loc node) ~f:loc in
  let formals =
    match params_node with
    | None ->
        []
    | Some p ->
        translate_param_list p
  in
  let result_typ =
    match result_node with
    | None ->
        Textual.Typ.Void
    | Some r ->
        if String.equal r.tag "parameter_list" then
          (* named return values — return first type *)
          ( match r.children with
          | first :: _ ->
              let t = find_field first.children "type" in
              Option.value_map t ~default:Textual.Typ.Int ~f:go_type_to_textual
          | [] ->
              Textual.Typ.Void )
        else go_type_to_textual r
  in
  let qualified_name =
    let base = Filename.basename file_name in
    let pkg = Filename.chop_extension base in
    F.sprintf "%s.%s" pkg func_name
  in
  let qname =
    Textual.QualifiedProcName.make_qualified_proc_name Textual.QualifiedProcName.TopLevel
      (Textual.ProcName.of_string qualified_name)
  in
  let formals_types =
    Some (List.map formals ~f:(fun (_, typ) -> Textual.Typ.mk_without_attributes typ))
  in
  let result_annotated = Textual.Typ.mk_without_attributes result_typ in
  let proc_decl =
    {Textual.ProcDecl.qualified_name= qname; formals_types; result_type= result_annotated; attributes= []}
  in
  match body_node with
  | None ->
      [Textual.Module.Procdecl proc_decl]
  | Some body ->
      let ctx = mk_func_ctx () in
      List.iter formals ~f:(fun (name, typ) -> add_local ctx name typ) ;
      let entry = new_block ctx in
      let _ = translate_block ctx entry body in
      List.iter ctx.blocks ~f:(fun b ->
          if Option.is_none b.last then (
            emit_deferred ctx b Textual.Location.Unknown ;
            set_term b (Textual.Terminator.Ret (Const (Int Z.zero))) Textual.Location.Unknown ) ) ;
      let nodes = build_nodes ctx in
      let locals = ctx.locals in
      let pdesc =
        { Textual.ProcDesc.procdecl= proc_decl
        ; fresh_ident= None
        ; nodes
        ; start= (match nodes with n :: _ -> n.label | [] -> Textual.NodeName.of_string "bb0")
        ; params= List.map formals ~f:fst
        ; locals
        ; exit_loc= l }
      in
      let called = collect_called_functions body in
      let auto_decls =
        String.Set.fold called ~init:[] ~f:(fun acc name ->
            if String.Set.mem declared_names name then acc
            else
              let auto_qname =
                Textual.QualifiedProcName.make_qualified_proc_name
                  Textual.QualifiedProcName.TopLevel
                  (Textual.ProcName.of_string name)
              in
              let auto_decl =
                { Textual.ProcDecl.qualified_name= auto_qname
                ; formals_types= None
                ; result_type= Textual.Typ.mk_without_attributes (Ptr Void)
                ; attributes= [] }
              in
              Textual.Module.Procdecl auto_decl :: acc )
      in
      auto_decls @ [Textual.Module.Proc pdesc]


let translate_method_decl ~file_name ~declared_names (node : cst_node) :
    Textual.Module.decl list =
  (* Method has receiver: func (r T) Name(params) result { body } *)
  let receiver_node = find_field node.children "receiver" in
  let name_node = find_field node.children "name" in
  let params_node = find_field node.children "parameters" in
  let result_node = find_field node.children "result" in
  let body_node = find_field node.children "body" in
  let method_name =
    Option.value_map name_node ~default:"__unknown" ~f:get_text
  in
  let l = Option.value_map name_node ~default:(loc node) ~f:loc in
  let receiver_params =
    match receiver_node with
    | None ->
        []
    | Some r ->
        translate_param_list r
  in
  let regular_params =
    match params_node with
    | None ->
        []
    | Some p ->
        translate_param_list p
  in
  let all_params = receiver_params @ regular_params in
  let result_typ =
    match result_node with
    | None ->
        Textual.Typ.Void
    | Some r ->
        if String.equal r.tag "parameter_list" then
          ( match r.children with
          | first :: _ ->
              let t = find_field first.children "type" in
              Option.value_map t ~default:Textual.Typ.Int ~f:go_type_to_textual
          | [] ->
              Textual.Typ.Void )
        else go_type_to_textual r
  in
  let receiver_type_name =
    match receiver_params with
    | [(_, Textual.Typ.Struct tn)] ->
        Some (Textual.TypeName.to_string tn)
    | [(_, Textual.Typ.Ptr (Textual.Typ.Struct tn))] ->
        Some (Textual.TypeName.to_string tn)
    | _ ->
        None
  in
  let qualified_name =
    match receiver_type_name with
    | Some recv ->
        F.sprintf "%s.%s" recv method_name
    | None ->
        let base = Filename.basename file_name in
        let pkg = Filename.chop_extension base in
        F.sprintf "%s.%s" pkg method_name
  in
  let qname =
    Textual.QualifiedProcName.make_qualified_proc_name Textual.QualifiedProcName.TopLevel
      (Textual.ProcName.of_string qualified_name)
  in
  let result_annotated = Textual.Typ.mk_without_attributes result_typ in
  let proc_decl =
    { Textual.ProcDecl.qualified_name= qname
    ; formals_types=
        Some (List.map all_params ~f:(fun (_, typ) -> Textual.Typ.mk_without_attributes typ))
    ; result_type= result_annotated
    ; attributes= [] }
  in
  match body_node with
  | None ->
      [Textual.Module.Procdecl proc_decl]
  | Some body ->
      let ctx = mk_func_ctx () in
      List.iter all_params ~f:(fun (name, typ) -> add_local ctx name typ) ;
      let entry = new_block ctx in
      let _ = translate_block ctx entry body in
      List.iter ctx.blocks ~f:(fun b ->
          if Option.is_none b.last then (
            emit_deferred ctx b Textual.Location.Unknown ;
            set_term b (Textual.Terminator.Ret (Const (Int Z.zero))) Textual.Location.Unknown ) ) ;
      let nodes = build_nodes ctx in
      let pdesc =
        { Textual.ProcDesc.procdecl= proc_decl
        ; fresh_ident= None
        ; nodes
        ; start= (match nodes with n :: _ -> n.label | [] -> Textual.NodeName.of_string "bb0")
        ; params= List.map all_params ~f:fst
        ; locals= ctx.locals
        ; exit_loc= l }
      in
      let called = collect_called_functions body in
      let auto_decls =
        String.Set.fold called ~init:[] ~f:(fun acc name ->
            if String.Set.mem declared_names name then acc
            else
              let auto_qname =
                Textual.QualifiedProcName.make_qualified_proc_name
                  Textual.QualifiedProcName.TopLevel
                  (Textual.ProcName.of_string name)
              in
              let auto_decl =
                { Textual.ProcDecl.qualified_name= auto_qname
                ; formals_types= None
                ; result_type= Textual.Typ.mk_without_attributes (Ptr Void)
                ; attributes= [] }
              in
              Textual.Module.Procdecl auto_decl :: acc )
      in
      auto_decls @ [Textual.Module.Proc pdesc]


let translate_type_decl (node : cst_node) : Textual.Module.decl list =
  (* type Foo struct { ... } *)
  List.concat_map (find_by_tag node.children "type_spec") ~f:(fun spec ->
      let name_node = find_field spec.children "name" in
      let type_node = find_field spec.children "type" in
      match (name_node, type_node) with
      | Some name_nd, Some type_nd when String.equal type_nd.tag "struct_type" ->
          let struct_name = get_text name_nd in
          let field_list = find_first_by_tag type_nd.children "field_declaration_list" in
          let fields =
            match field_list with
            | None ->
                []
            | Some fdl ->
                List.concat_map (find_by_tag fdl.children "field_declaration") ~f:(fun fd ->
                    let field_names = find_by_tag fd.children "field_identifier" in
                    let type_node2 = find_field fd.children "type" in
                    let typ =
                      Option.value_map type_node2 ~default:Textual.Typ.Int
                        ~f:go_type_to_textual
                    in
                    List.map field_names ~f:(fun fn ->
                        { Textual.FieldDecl.name= Textual.FieldName.of_string (get_text fn)
                        ; typ= Textual.Typ.mk_without_attributes typ
                        ; attributes= [] } ) )
          in
          let struct_decl =
            { Textual.Struct.name= Textual.TypeName.of_string struct_name
            ; supers= []
            ; fields
            ; attributes= [] }
          in
          [Textual.Module.Struct struct_decl]
      | _ ->
          [] )


(* ---------- Top-level translation ---------- *)

let translate_cst (root : cst_node) ~file_name : Textual.Module.t =
  extra_decls := [] ;
  goroutine_counter := 0 ;
  let source_file = Textual.SourceFile.create file_name in
  let attrs = [Textual.Attr.mk_source_language Textual.Lang.C] in
  (* Collect declared function names *)
  let declared_names =
    List.fold root.children ~init:String.Set.empty ~f:(fun acc decl ->
        match decl.tag with
        | "function_declaration" | "method_declaration" ->
            let name_node = find_field decl.children "name" in
            let name = Option.value_map name_node ~default:"" ~f:get_text in
            if String.is_empty name then acc else String.Set.add acc name
        | _ ->
            acc )
  in
  let decls =
    List.concat_map root.children ~f:(fun decl ->
        match decl.tag with
        | "function_declaration" ->
            translate_function_decl ~file_name ~declared_names decl
        | "method_declaration" ->
            translate_method_decl ~file_name ~declared_names decl
        | "type_declaration" ->
            translate_type_decl decl
        | _ ->
            [] )
  in
  {Textual.Module.attrs; decls= decls @ !extra_decls; sourcefile= source_file}
