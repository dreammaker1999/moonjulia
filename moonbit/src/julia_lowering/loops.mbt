///|
fn compile_break(ctx : LoweringContext, ir : LinearIR) -> SyntaxTree? {
  match ctx.finally_frames.last() {
    Some(frame) => {
      let target = ctx.break_labels.last()
      let needs_finally = match target {
        Some(label) =>
          frame.end_label != label && ctx.finally_frames.length() > 0
        None => true
      }
      if needs_finally {
        frame.actions.push(FinallyAction::{ on_exit: "break", value: None, })
        let tag = frame.actions.length()
        ir.statements.push(
          SyntaxTree::node("=", [
            frame.tagvar,
            SyntaxTree::leaf("value", value=tag.to_string()),
          ]),
        )
        emit_pop_exceptions_to(ctx, ir, frame.catch_depth)
        if frame.handler_depth > 0 {
          emit_leave_handlers(ctx, ir, frame.handler_depth - 1)
        }
        ir.statements.push(
          SyntaxTree::labeled_node("goto", frame.end_label.to_string(), []),
        )
        return None
      }
    }
    None => ()
  }
  match ctx.break_labels.last() {
    Some(label) => {
      emit_pop_exceptions_to(ctx, ir, 0)
      emit_leave_handlers(ctx, ir, 0)
      ir.statements.push(
        SyntaxTree::labeled_node("goto", label.to_string(), []),
      )
    }
    None => ()
  }
  None
}

///|
fn compile_continue(ctx : LoweringContext, ir : LinearIR) -> SyntaxTree? {
  match ctx.continue_labels.last() {
    Some(label) =>
      ir.statements.push(
        SyntaxTree::labeled_node("goto", label.to_string(), []),
      )
    None => ()
  }
  None
}

///|
fn compile_while(
  cond : @expr.Value,
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let top_label = ctx.fresh_label()
  let cond_exit_label = ctx.fresh_label()
  let break_label = ctx.fresh_label()
  let continue_label = ctx.fresh_label()
  // 只有需要循环值时才建立 result slot；语句位置的循环直接在出口继续。
  let needs_result = needs_value || in_tail_pos
  let result = if needs_result {
    Some(ctx.new_named_internal_slot(""))
  } else {
    None
  }
  let result_id = match result {
    Some(slot) => slot_id_of(slot)
    None => 0
  }
  let top_marker = SyntaxTree::labeled_node("label", top_label.to_string(), [])
  ir.statements.push(top_marker)
  compile_condition_branches(cond, cond_exit_label, ctx, ir)
  ctx.break_labels.push(break_label)
  ctx.continue_labels.push(continue_label)
  ctx.enter_loop_group(ir)
  let stmts = without_line_values(body)
  for stmt in stmts {
    ignore(compile_value(stmt, ctx, ir, false, false))
  }
  ctx.leave_loop_group()
  ignore(ctx.continue_labels.pop())
  ignore(ctx.break_labels.pop())
  ir.statements.push(
    SyntaxTree::labeled_node("label", continue_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", top_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", cond_exit_label.to_string(), []),
  )
  let result = match result {
    Some(slot) =>
      finalize_loop_result_setup(
        ctx,
        ir,
        slot,
        result_id,
        true,
        Some(break_label),
        ctx.finally_frames.is_empty(),
      )
    None => {
      if ctx.finally_frames.is_empty() {
        ir.statements.push(
          SyntaxTree::labeled_node("label", break_label.to_string(), []),
        )
      }
      SyntaxTree::leaf("nothing")
    }
  }
  if in_tail_pos {
    emit_return_value(ctx, ir, result)
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}

///|
fn finalize_loop_result_setup(
  ctx : LoweringContext,
  ir : LinearIR,
  result : SyntaxTree,
  id : Int32,
  initialize : Bool,
  break_label : Int32?,
  emit_break_label : Bool,
) -> SyntaxTree {
  let defined_label = ctx.fresh_label()
  let undefined_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  if initialize {
    ir.statements.push(
      SyntaxTree::node("=", [result, SyntaxTree::leaf("nothing")]),
    )
    ctx.mark_slot_defined(id)
  }
  match break_label {
    Some(label) if emit_break_label =>
      ir.statements.push(
        SyntaxTree::labeled_node("label", label.to_string(), []),
      )
    _ => ()
  }
  let defined = emit_tmp(ctx, ir, SyntaxTree::node("isdefined", [result]))
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", undefined_label.to_string(), [defined]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", done_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", undefined_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::node("=", [result, SyntaxTree::leaf("nothing")]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", defined_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", done_label.to_string(), []),
  )
  result
}

///|
fn compile_for(
  iterspec : @expr.Value,
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  copied_vars~ : Array[@expr.Value] = [],
  emit_result~ : Bool = true,
  typed_comprehension_body~ : Bool = false,
) -> SyntaxTree? {
  match iterspec {
    @expr.Value::Expr(head="=" | "in", args=[lhs, iterable]) =>
      compile_for_one(
        lhs,
        iterable,
        body,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        copied_vars~,
        emit_result~,
        typed_comprehension_body~,
      )
    @expr.Value::Expr(head="iteration", args~) if !args.is_empty() =>
      compile_nested_for(
        args,
        body,
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        copied_vars~,
        emit_result~,
        typed_comprehension_body~,
      )
    @expr.Value::Expr(head="block", args~) => {
      let specs : Array[@expr.Value] = []
      for arg in args {
        match arg {
          @expr.Value::Line(..) => ()
          _ => specs.push(arg)
        }
      }
      compile_nested_for(specs, body, ctx, ir, needs_value, in_tail_pos)
    }
    _ => None
  }
}

///|
fn compile_nested_for(
  specs : Array[@expr.Value],
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  copied_vars~ : Array[@expr.Value] = [],
  emit_result~ : Bool = true,
  typed_comprehension_body~ : Bool = false,
) -> SyntaxTree? {
  if specs.length() == 1 {
    return compile_for(
      specs[0],
      body,
      ctx,
      ir,
      needs_value,
      in_tail_pos,
      copied_vars~,
      emit_result~,
      typed_comprehension_body~,
    )
  }
  let first = specs[0]
  let rest = @expr.Value::Expr(head="iteration", args=specs[1:].to_owned())
  let nested_head = if typed_comprehension_body {
    "typed_comprehension_for_copied"
  } else {
    "for_copied"
  }
  let copied_names : Array[String] = []
  let copied_end = specs.length() - 1
  for i in 0..<copied_end {
    match specs[i] {
      @expr.Value::Expr(head="=" | "in", args=[lhs, _]) =>
        collect_destructuring_leaf_names(lhs, copied_names)
      _ => ()
    }
  }
  let all_copied : Array[@expr.Value] = []
  for name in copied_vars {
    all_copied.push(name)
  }
  for name in copied_names {
    all_copied.push(@expr.Value::Sym(name))
  }
  let nested_body = @expr.Value::Expr(head="block", args=[
    @expr.Value::Expr(head=nested_head, args=[
      rest,
      body,
      @expr.Value::Vector(all_copied),
    ]),
  ])
  let first_lhs = match first {
    @expr.Value::Expr(head="=" | "in", args=[lhs, _]) => lhs
    _ => @expr.Value::Nothing
  }
  let first_iter = match first {
    @expr.Value::Expr(head="=" | "in", args=[_, iterable]) => iterable
    _ => @expr.Value::Nothing
  }
  compile_for_one(
    first_lhs,
    first_iter,
    nested_body,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    copied_vars=[],
    emit_result=needs_value || in_tail_pos,
    typed_comprehension_body~,
  )
}

///|
fn compile_for_one(
  lhs : @expr.Value,
  iterable : @expr.Value,
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  copied_vars~ : Array[@expr.Value] = [],
  emit_result~ : Bool = true,
  typed_comprehension_body~ : Bool = false,
) -> SyntaxTree? {
  let preevaluated_iter = match iterable {
    @expr.Value::Sym(name) if typed_comprehension_body =>
      ctx.typed_comprehension_iters.get(name)
    _ => None
  }
  let iterator_value = match preevaluated_iter {
    Some(node) => Some(node)
    None => compile_value(iterable, ctx, ir, true, false)
  }
  let iterable_raw = iterator_value.unwrap_or(SyntaxTree::leaf("nothing"))
  let iterable_node = if iterable_raw.head == "globalref" ||
    iterable_raw.head == "slot" ||
    !is_valid_body_argument(ctx, iterable_raw) {
    emit_tmp(ctx, ir, iterable_raw)
  } else {
    iterable_raw
  }
  let iter_state = ctx.new_named_internal_slot("")
  let iter_id = slot_id_of(iter_state)
  ctx.force_implicit_slot_sort(iter_id)
  ctx.emit_loop_state_newvar(ir, iter_state)
  let initial = top_call("iterate", [iterable_node])
  ir.statements.push(SyntaxTree::node("=", [iter_state, initial]))
  ctx.mark_slot_defined(iter_id)

  let top_label = ctx.fresh_label()
  let exit_label = ctx.fresh_label()
  let initial_exit_label = ctx.fresh_label()
  let body_label = ctx.fresh_label()
  // `loop-cont` symbolicblock 的 end label 位于循环体之后、下一次
  // `iterate` 之前；它是 `continue` 的目标，而不是 body 入口。
  let continue_label = ctx.fresh_label()
  let lift_start = ir.statements.length()
  let lifted_definitions = LinearIR::new()
  let previous_lift_ir = ctx.loop_definition_ir
  if !ctx.in_function_method && previous_lift_ir is None {
    ctx.loop_definition_ir = Some(lifted_definitions)
  }
  ir.statements.push(
    SyntaxTree::labeled_node("label", top_label.to_string(), []),
  )
  ctx.mark_slot_read(iter_id)
  let state_read = emit_tmp(ctx, ir, iter_state)
  let nothing_check = core_call("===", [state_read, SyntaxTree::leaf("nothing")])
  let nothing_ssa = emit_tmp(ctx, ir, nothing_check)
  let not_nothing = emit_tmp(ctx, ir, top_call("not_int", [nothing_ssa]))
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", initial_exit_label.to_string(), [
      not_nothing,
    ]),
  )

  ir.statements.push(
    SyntaxTree::labeled_node("label", body_label.to_string(), []),
  )
  if !copied_vars.is_empty() {
    for copied in copied_vars {
      match copied {
        @expr.Value::Sym(copied_name) => {
          let old = match ctx.lookup_slot(copied_name) {
            Some(id) => {
              // `for_copied` 在内层循环体入口读取外层迭代变量；这次
              // 编译器生成的复制也是 analyze_variables! 之外的真实
              // Slot read（CodeInfo flags 的 0x10 位）。
              ctx.mark_slot_read(id)
              ctx.mark_binding_read_for_slot(id)
              ctx.slot_ref(copied_name, id)
            }
            None => global_node(ctx, copied_name)
          }
          let old_arg = if old.head == "globalref" || old.head == "slot" {
            emit_tmp(ctx, ir, old)
          } else {
            old
          }
          let id = ctx.declare_slot(
            copied_name,
            always_defined=true,
            fresh=true,
          )
          ctx.mark_slot_ssa_binding(id)
          // 循环复制初始化是该局部的第一次赋值；循环体中的重新赋值
          // 会再计一次，因此 `x = 10` 后的副本不是 assigned-once。
          ctx.note_codeinfo_source_assignment(id)
          ir.statements.push(
            SyntaxTree::node("=", [ctx.slot_ref(copied_name, id), old_arg]),
          )
          ctx.mark_slot_defined(id)
        }
        _ => ()
      }
    }
  }
  ctx.enter_loop_group(ir)
  let tuple_read = emit_tmp(ctx, ir, iter_state)
  let value_field = SyntaxTree::node("call", [
    SyntaxTree::leaf("core", value="getfield"),
    tuple_read,
    SyntaxTree::leaf("value", value="1"),
  ])
  let iteration_names : Array[String] = []
  collect_destructuring_leaf_names(lhs, iteration_names)
  let restored_iteration_slots : Array[(String, Int32?)] = []
  for name in iteration_names {
    restored_iteration_slots.push((name, ctx.lookup_slot(name)))
  }
  match canonical_binding_name(lhs) {
    Some(name) => {
      // `for i = ...` 的 `local i` 是 loop body scope 中的新 binding，
      // 即使外层已有同名 slot，也不能在循环后继续解析到它。
      let id = ctx.declare_slot(name, always_defined=true, fresh=true)
      ctx.mark_slot_structural(id)
      ir.statements.push(
        SyntaxTree::node("=", [ctx.slot_ref(name, id), value_field]),
      )
      ctx.mark_slot_defined(id)
    }
    None => ()
  }
  let state_field = core_call("getfield", [
    tuple_read,
    SyntaxTree::leaf("value", value="2"),
  ])
  let next_state = emit_tmp(ctx, ir, state_field)
  let mut loop_result : SyntaxTree? = None
  let mut loop_value : SyntaxTree? = None

  ctx.break_labels.push(exit_label)
  ctx.continue_labels.push(continue_label)
  let stmts = without_line_values(body)
  let is_innermost_comprehension_body = typed_comprehension_body &&
    !body_is_generator(body) &&
    !typed_loop_body_is_nested(body)
  if is_innermost_comprehension_body &&
    ctx.typed_comprehension_stack.length() > 0 {
    let (result, idx, size_unknown) = ctx.typed_comprehension_stack[ctx.typed_comprehension_stack.length() -
      1]
    compile_typed_comprehension_body(body, result, idx, size_unknown, ctx, ir)
  } else {
    for stmt in stmts {
      ignore(compile_value(stmt, ctx, ir, false, false))
    }
  }
  ctx.leave_loop_group()
  ignore(ctx.continue_labels.pop())
  ignore(ctx.break_labels.pop())
  ir.statements.push(
    SyntaxTree::labeled_node("label", continue_label.to_string(), []),
  )
  for (name, old_id) in restored_iteration_slots {
    match old_id {
      Some(id) => ctx.slot_ids.set(name, id)
      None => ignore(ctx.slot_ids.remove(name))
    }
  }
  if previous_lift_ir is None {
    ctx.loop_definition_ir = previous_lift_ir
    if !lifted_definitions.statements.is_empty() {
      let mut index = 0
      for statement in lifted_definitions.statements {
        ir.statements.insert(lift_start + index, statement)
        index += 1
      }
    }
  }
  if emit_result {
    loop_result = Some(ctx.new_named_internal_slot(""))
    loop_value = Some(ctx.new_named_internal_slot(""))
    ctx.mark_slot_tail_temp(slot_id_of(loop_result.unwrap()))
    ctx.mark_slot_tail_temp(slot_id_of(loop_value.unwrap()))
  }

  let next = top_call("iterate", [iterable_node, next_state])
  ir.statements.push(SyntaxTree::node("=", [iter_state, next]))
  let next_read = emit_tmp(ctx, ir, iter_state)
  let next_nothing = emit_tmp(
    ctx,
    ir,
    core_call("===", [next_read, SyntaxTree::leaf("nothing")]),
  )
  let next_not = emit_tmp(ctx, ir, top_call("not_int", [next_nothing]))
  let after_loop_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", exit_label.to_string(), [next_not]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", body_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", exit_label.to_string(), []),
  )
  let result_slot = loop_result.unwrap_or(SyntaxTree::leaf("nothing"))
  let value_slot = loop_value.unwrap_or(SyntaxTree::leaf("nothing"))
  let value_id = slot_id_of(value_slot)
  let result_id = slot_id_of(result_slot)
  if emit_result {
    ir.statements.push(
      SyntaxTree::node("=", [value_slot, SyntaxTree::leaf("nothing")]),
    )
    ctx.mark_slot_defined(value_id)
    ir.statements.push(
      SyntaxTree::labeled_node("goto", after_loop_label.to_string(), []),
    )
  }
  ir.statements.push(
    SyntaxTree::labeled_node("label", initial_exit_label.to_string(), []),
  )
  if emit_result {
    ir.statements.push(
      SyntaxTree::node("=", [value_slot, SyntaxTree::leaf("nothing")]),
    )
    ir.statements.push(
      SyntaxTree::labeled_node("label", after_loop_label.to_string(), []),
    )
    let value_read = emit_tmp(ctx, ir, value_slot)
    ir.statements.push(SyntaxTree::node("=", [result_slot, value_read]))
    let final_result = finalize_loop_result_setup(
      ctx,
      ir,
      result_slot,
      result_id,
      false,
      None,
      true,
    )
    if in_tail_pos {
      emit_return_value(ctx, ir, final_result)
      None
    } else if needs_value {
      Some(final_result)
    } else {
      None
    }
  } else {
    None
  }
}

///|
/// 多层 for 时，外层循环体是 `block(for_copied(...))`，只有最内层
/// 循环体才是真正的 comprehension 表达式。
fn typed_loop_body_is_nested(body : @expr.Value) -> Bool {
  match body {
    @expr.Value::Expr(head="block", args~) =>
      for stmt in args {
        match stmt {
          @expr.Value::Expr(
            head="for_copied"
            | "typed_comprehension_for_copied",
            ..
          ) => return true
          _ => ()
        }
      }
    _ => ()
  }
  false
}

///|
fn slot_id_of(slot : SyntaxTree) -> Int32 {
  let text = match slot.value {
    Some(value) => value.split("/").next().unwrap_or("0")
    None => "0"
  }
  @string.parse_int(text) catch {
    _ => 0
  }
}
