///|
fn is_updating_assignment(head : String) -> Bool {
  if !head.has_suffix("=") || head == "=" || head == ".=" {
    return false
  }
  let op = head[:head.length() - 1].to_owned()
  op.length() > 0 && op != ":" && op != "."
}

///|
fn updating_operator(head : String) -> String {
  let op = head[:head.length() - 1].to_owned()
  if op.has_prefix(".") {
    op[1:].to_owned()
  } else {
    op
  }
}

///|
fn compile_updating_assignment(
  head : String,
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  typed_global~ : String? = None,
  global_tmp~ : SyntaxTree? = None,
) -> SyntaxTree? {
  let op_name = updating_operator(head)
  let dotted = head.has_prefix(".")
  let top_level_global_update = !dotted &&
    typed_global.is_none() &&
    ir.is_toplevel_thunk &&
    (match lhs {
      @expr.Value::Sym(name) =>
        ctx.lookup_slot(name) is None && !ctx.captured_indices.contains(name)
      _ => false
    })
  let mut reserved_global_tmp : SyntaxTree? = None
  if top_level_global_update {
    match lhs {
      @expr.Value::Sym(name) => {
        emit_global_declaration(name, true, ctx, ir)
        reserved_global_tmp = Some(
          new_conversion_tmp(ctx, "tmp", global_binding=true),
        )
      }
      _ => ()
    }
  }
  let mut update_base = lhs
  let mut assert_type : @expr.Value? = None
  match lhs {
    @expr.Value::Expr(head="::", args=[inner, ty]) if !dotted => {
      assert_type = Some(ty)
      update_base = inner
    }
    _ => ()
  }
  // JuliaLowering: expand_update_operator 先展开 ref 组件与 begin/end，
  // 再对可产生副作用的左值参数做 SSA 冻结。
  let mut ref_components : Array[RefComponent] = []
  match update_base {
    @expr.Value::Expr(head="ref", args=ref_args) if !dotted =>
      ref_components = prepare_ref_components(ref_args, ctx, ir)
    _ => ()
  }
  let op_value = if dotted {
    None
  } else {
    compile_value(@expr.Value::Sym(op_name), ctx, ir, true, false)
  }
  let op_node = match op_value {
    Some(node) =>
      if node.head == "globalref" || node.head == "slot" {
        emit_tmp(ctx, ir, node)
      } else {
        node
      }
    None if dotted => SyntaxTree::leaf("nothing")
    None => emit_tmp(ctx, ir, global_node(ctx, op_name))
  }
  let lhs_node = match update_base {
    @expr.Value::Expr(head="ref", ..) if !dotted =>
      emit_prepared_ref_getindex(ref_components, ctx, ir)
    _ => compile_update_lvalue(update_base, ctx, ir)
  }
  let op_node = if dotted {
    let value = compile_value(@expr.Value::Sym(op_name), ctx, ir, true, false)
    match value {
      Some(node) =>
        if node.head == "globalref" || node.head == "slot" {
          emit_tmp(ctx, ir, node)
        } else {
          node
        }
      None => emit_tmp(ctx, ir, global_node(ctx, op_name))
    }
  } else {
    op_node
  }
  let lhs_node = match assert_type {
    Some(ty) => {
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      emit_tmp(ctx, ir, core_call("typeassert", [lhs_node, type_arg]))
    }
    None => lhs_node
  }
  let mut update_arg_node = lhs_node
  let mut direct_slot_call = false
  if !dotted && !needs_value && !in_tail_pos {
    match update_base {
      @expr.Value::Sym(name) if ctx.captured_indices.get(name) is None &&
        !ctx.outer_has_slot(name) &&
        ctx.lookup_slot(name) is Some(_) =>
        if !call_arg_is_const_read(ctx, lhs_node, all_simple=false) {
          update_arg_node = emit_tmp(ctx, ir, lhs_node)
          direct_slot_call = true
        }
      _ => ()
    }
  }
  let combined = if dotted {
    match rhs {
      @expr.Value::Expr(head="call", args=rhs_args) if call_is_broadcast(
          rhs_args,
        ) => {
        let rhs_node = compile_broadcast_term(rhs, ctx, ir)
        emit_tmp(
          ctx,
          ir,
          top_call("broadcasted", [op_node, lhs_node, rhs_node]),
        )
      }
      @expr.Value::Expr(head=h, ..) if h == ".&&" || h == ".||" => {
        let rhs_node = compile_broadcast_term(rhs, ctx, ir)
        emit_tmp(
          ctx,
          ir,
          top_call("broadcasted", [op_node, lhs_node, rhs_node]),
        )
      }
      _ => {
        let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let rhs_node = if is_valid_body_argument(ctx, rhs_value) {
          rhs_value
        } else {
          emit_tmp(ctx, ir, rhs_value)
        }
        emit_tmp(
          ctx,
          ir,
          top_call("broadcasted", [op_node, lhs_node, rhs_node]),
        )
      }
    }
  } else {
    let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    let rhs_node = if is_valid_body_argument(ctx, rhs_value) &&
      call_arg_is_const_read(ctx, rhs_value, all_simple=false) {
      rhs_value
    } else if rhs_value.head == "ssavalue" {
      rhs_value
    } else {
      emit_tmp(ctx, ir, rhs_value)
    }
    let call = SyntaxTree::node("call", [op_node, update_arg_node, rhs_node])
    if direct_slot_call {
      call
    } else {
      emit_tmp(ctx, ir, call)
    }
  }
  if !dotted {
    match update_base {
      @expr.Value::Sym(name) =>
        if ctx.captured_indices.get(name) is Some(_) || ctx.outer_has_slot(name) {
          ignore(
            compile_captured_assignment(
              name,
              rhs,
              ctx,
              ir,
              false,
              false,
              preserved_value=Some(combined),
            ),
          )
        } else {
          match ctx.lookup_slot(name) {
            Some(id) => {
              ctx.note_codeinfo_source_assignment(id)
              ir.statements.push(
                SyntaxTree::node("=", [ctx.slot_ref(name, id), combined]),
              )
              ctx.mark_slot_defined(id)
            }
            None =>
              match typed_global {
                Some(_) =>
                  emit_global_store_typed(
                    name,
                    combined,
                    ctx,
                    ir,
                    preserved_tmp=global_tmp,
                  )
                None if top_level_global_update =>
                  emit_global_store_typed(
                    name,
                    combined,
                    ctx,
                    ir,
                    preserved_tmp=reserved_global_tmp,
                  )
                None => emit_global_set(name, combined, ctx, ir)
              }
          }
        }
      @expr.Value::Expr(head="ref", ..) =>
        emit_prepared_ref_setindex(ref_components, combined, ctx, ir)
      @expr.Value::Expr(head=".", args=[base, field]) => {
        let base_value = compile_value(base, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let base_node = if is_valid_body_argument(ctx, base_value) {
          base_value
        } else {
          emit_tmp(ctx, ir, base_value)
        }
        ir.statements.push(
          top_call("setproperty!", [
            base_node,
            property_name_node(field),
            combined,
          ]),
        )
      }
      _ => ()
    }
  }
  if dotted {
    ir.statements.push(top_call("materialize!", [lhs_node, combined]))
    if in_tail_pos {
      emit_return_value(ctx, ir, lhs_node)
      None
    } else if needs_value {
      Some(lhs_node)
    } else {
      None
    }
  } else if in_tail_pos {
    emit_return_value(ctx, ir, combined)
    None
  } else if needs_value {
    Some(combined)
  } else {
    None
  }
}

///|
fn compile_broadcast_assignment(
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let dest = match lhs {
    @expr.Value::Expr(head="ref", args=ref_args) => {
      let components = prepare_ref_components(
        ref_args,
        ctx,
        ir,
        defer_beginend=true,
      )
      emit_prepared_dotview(components, ctx, ir)
    }
    @expr.Value::Expr(head=".", args=[base, field]) => {
      let base_value = compile_value(base, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let base_node = if is_valid_body_argument(ctx, base_value) {
        base_value
      } else {
        emit_tmp(ctx, ir, base_value)
      }
      emit_tmp(
        ctx,
        ir,
        top_call("dotgetproperty", [base_node, property_name_node(field)]),
      )
    }
    _ => compile_update_lvalue(lhs, ctx, ir)
  }
  let broadcasted = match rhs {
    @expr.Value::Expr(head="call", args~) if call_is_broadcast(args) =>
      compile_broadcast_term(rhs, ctx, ir)
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Expr(head="tuple", ..)]) =>
      compile_broadcast_term(rhs, ctx, ir)
    @expr.Value::Expr(head=h, args~) if h == ".&&" || h == ".||" =>
      compile_broadcast_term(rhs, ctx, ir)
    _ => {
      let rhs_value = compile_value(rhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let rhs_node = if is_valid_body_argument(ctx, rhs_value) {
        rhs_value
      } else {
        emit_tmp(ctx, ir, rhs_value)
      }
      emit_tmp(
        ctx,
        ir,
        top_call("broadcasted", [
          SyntaxTree::leaf("top", value="identity"),
          rhs_node,
        ]),
      )
    }
  }
  ir.statements.push(top_call("materialize!", [dest, broadcasted]))
  if in_tail_pos {
    emit_return_value(ctx, ir, dest)
    None
  } else if needs_value {
    Some(dest)
  } else {
    None
  }
}

///|
fn compile_update_lvalue(
  lhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match lhs {
    @expr.Value::Sym(_) => {
      let value = compile_value(lhs, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      if is_valid_body_argument(ctx, value) {
        value
      } else {
        emit_tmp(ctx, ir, value)
      }
    }
    @expr.Value::Expr(head="::", args=[inner, ty]) => {
      let value = compile_update_lvalue(inner, ctx, ir)
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      emit_tmp(ctx, ir, core_call("typeassert", [value, type_arg]))
    }
    _ =>
      match compile_value(lhs, ctx, ir, true, false) {
        Some(node) =>
          if is_valid_body_argument(ctx, node) {
            node
          } else {
            emit_tmp(ctx, ir, node)
          }
        None => SyntaxTree::leaf("nothing")
      }
  }
}
