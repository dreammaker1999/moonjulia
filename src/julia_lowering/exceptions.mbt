///|
/// JuliaLowering `compile_try`：规范化参数为
/// `[try_body, catch_var, catch_body, finally?, else?]`。
/// 有 finally 时，else 属于内层 try/catch，形成 tryfinally(trycatchelse)。
fn compile_try(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let try_body = args[0]
  let catch_var = args[1]
  let catch_body = args[2]
  let has_catch = !is_placeholder(catch_body)
  if has_catch && !is_placeholder(catch_var) {
    match canonical_binding_name(catch_var) {
      Some(name) if ctx.lookup_slot(name) is None =>
        ignore(ctx.declare_slot(name, always_defined=true, fresh=true))
      _ => ()
    }
  }
  let mut finally_body : @expr.Value? = None
  let mut else_body : @expr.Value? = None
  if args.length() >= 4 {
    match args[3] {
      @expr.Value::Bool(false) => ()
      value => finally_body = Some(value)
    }
  }
  if args.length() >= 5 {
    else_body = Some(args[4])
  }
  match finally_body {
    Some(finally_value) => {
      let inner_try = if else_body is Some(_) {
        let inner_args = [
          try_body,
          catch_var,
          catch_body,
          @expr.Value::Bool(false),
          else_body.unwrap(),
        ]
        @expr.Value::Expr(head="try", args=inner_args)
      } else if has_catch {
        @expr.Value::Expr(head="try", args=args[0:3].to_owned())
      } else {
        try_body
      }
      if finally_is_trivial(finally_value) && !has_catch && else_body is None {
        return compile_trivial_finally(
          try_body, ctx, ir, needs_value, in_tail_pos,
        )
      }
      if finally_is_trivial(finally_value) {
        return compile_value(inner_try, ctx, ir, needs_value, in_tail_pos)
      }
      compile_try_finally(
        inner_try, finally_value, ctx, ir, needs_value, in_tail_pos,
      )
    }
    None => {
      if !has_catch {
        return None
      }
      compile_try_catch(
        try_body, catch_var, catch_body, else_body, ctx, ir, needs_value, in_tail_pos,
      )
    }
  }
}

///|
fn compile_try_catch(
  try_body : @expr.Value,
  catch_var : @expr.Value,
  catch_body : @expr.Value,
  else_body : @expr.Value?,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let catch_label = ctx.fresh_label()
  let end_label = if !in_tail_pos { Some(ctx.fresh_label()) } else { None }
  let result_slot = if needs_value && !in_tail_pos {
    Some(ctx.new_late_internal_slot())
  } else {
    None
  }
  let handler = emit_tmp(
    ctx,
    ir,
    SyntaxTree::labeled_node("enter", catch_label.to_string(), []),
  )
  ctx.handler_tokens.push(handler)

  let try_value = compile_branch_body_value(
    try_body, ctx, ir, needs_value, false,
  )
  if else_body is None {
    if in_tail_pos {
      if try_value is Some(value) {
        emit_return_value(ctx, ir, value)
      }
    } else {
      if needs_value {
        store_try_result(try_value, result_slot, ctx, ir)
      }
      emit_leave_handlers(ctx, ir, ctx.handler_tokens.length() - 1)
    }
  } else {
    // else 存在时 try 的结果被丢弃；仍需保留全局读取/调用等副作用。
    if in_tail_pos || needs_value {
      match try_value {
        Some(value) => ir.statements.push(value)
        None => ()
      }
    }
    emit_leave_handlers(ctx, ir, ctx.handler_tokens.length() - 1)
    ignore(ctx.handler_tokens.pop())
    let else_value = compile_branch_body_value(
      else_body.unwrap(),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
    if !in_tail_pos && needs_value {
      store_try_result(else_value, result_slot, ctx, ir)
    }
  }
  // 编译期的 handler 栈沿正常路径到达 catch pad 时已经弹出。
  if else_body is None {
    ignore(ctx.handler_tokens.pop())
  }
  if !in_tail_pos {
    ir.statements.push(
      SyntaxTree::labeled_node("goto", end_label.unwrap_or(0).to_string(), []),
    )
  }

  ir.statements.push(
    SyntaxTree::labeled_node("label", catch_label.to_string(), []),
  )
  ctx.catch_tokens.push(handler)
  if !is_placeholder(catch_var) {
    let exc = emit_tmp(ctx, ir, SyntaxTree::node("the_exception", []))
    match canonical_binding_name(catch_var) {
      Some(name) => {
        let id = match ctx.lookup_slot(name) {
          Some(existing) => existing
          None => ctx.declare_slot(name, always_defined=true, fresh=true)
        }
        ir.statements.push(SyntaxTree::node("=", [ctx.slot_ref(name, id), exc]))
        ctx.mark_slot_defined(id)
      }
      None => ()
    }
  }
  let catch_value = compile_branch_body_value(
    catch_body, ctx, ir, needs_value, in_tail_pos,
  )
  if !in_tail_pos {
    if needs_value {
      store_try_result(catch_value, result_slot, ctx, ir)
    }
    emit_pop_exceptions_to(ctx, ir, ctx.catch_tokens.length() - 1)
    ir.statements.push(
      SyntaxTree::labeled_node("label", end_label.unwrap_or(0).to_string(), []),
    )
  }
  ignore(ctx.catch_tokens.pop())
  result_slot
}

///|
fn compile_try_finally(
  try_expr : @expr.Value,
  finally_body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let catch_label = ctx.fresh_label()
  let end_label = ctx.fresh_label()
  let result_slot = if needs_value && !in_tail_pos {
    Some(ctx.new_late_internal_slot())
  } else {
    None
  }
  let handler = emit_tmp(
    ctx,
    ir,
    SyntaxTree::labeled_node("enter", catch_label.to_string(), []),
  )
  ctx.handler_tokens.push(handler)
  let tagvar = ctx.new_late_internal_slot()
  let tag_id = slot_id_of(tagvar)
  ir.statements.push(
    SyntaxTree::node("=", [tagvar, SyntaxTree::leaf("value", value="-1")]),
  )
  ctx.mark_slot_defined(tag_id)
  let frame = FinallyFrame::{
    tagvar,
    end_label,
    handler_depth: ctx.handler_tokens.length(),
    catch_depth: ctx.catch_tokens.length(),
    actions: [],
  }
  ctx.finally_frames.push(frame)

  let try_value = compile_value(try_expr, ctx, ir, needs_value, false)
  if in_tail_pos {
    if try_value is Some(value) {
      emit_return_value(ctx, ir, value)
    }
  } else {
    if needs_value {
      store_try_result(try_value, result_slot, ctx, ir)
    }
    emit_leave_handlers(ctx, ir, ctx.handler_tokens.length() - 1)
  }
  ignore(ctx.handler_tokens.pop())
  if !in_tail_pos {
    ir.statements.push(
      SyntaxTree::labeled_node("goto", end_label.to_string(), []),
    )
  }

  // 异常路径：复制 finally，然后 rethrow；此路径不再进入 finally 分派。
  ir.statements.push(
    SyntaxTree::labeled_node("label", catch_label.to_string(), []),
  )
  ignore(ctx.finally_frames.pop())
  ctx.catch_tokens.push(handler)
  ignore(compile_value(finally_body, ctx, ir, false, false))
  ir.statements.push(
    SyntaxTree::node("call", [SyntaxTree::leaf("top", value="rethrow")]),
  )
  if ctx.finally_frames.is_empty() {
    emit_pop_exceptions_to(ctx, ir, 0)
    ir.statements.push(
      SyntaxTree::node("return", [SyntaxTree::leaf("nothing")]),
    )
  } else {
    // 内层 finally 的异常路径会经过外层 finally；return 动作负责 leave/goto。
    emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
  }
  ignore(ctx.catch_tokens.pop())
  ir.statements.push(
    SyntaxTree::labeled_node("label", end_label.to_string(), []),
  )
  ignore(compile_value(finally_body, ctx, ir, false, false))
  let actions = frame.actions
  let mut action_index = actions.length() - 1
  while action_index >= 0 {
    let action = actions[action_index]
    let tag = action_index + 1
    let omit_test = in_tail_pos && tag == 1 && action.on_exit == "return"
    let next_label = if omit_test { None } else { Some(ctx.fresh_label()) }
    match next_label {
      Some(label) => {
        let condition = emit_tmp(
          ctx,
          ir,
          core_call("===", [
            tagvar,
            SyntaxTree::leaf("value", value=tag.to_string()),
          ]),
        )
        ir.statements.push(
          SyntaxTree::labeled_node("gotoifnot", label.to_string(), [condition]),
        )
      }
      None => ()
    }
    match action.on_exit {
      "return" =>
        emit_return_value(
          ctx,
          ir,
          action.value.unwrap_or(SyntaxTree::leaf("nothing")),
        )
      "break" =>
        match ctx.break_labels.last() {
          Some(label) =>
            ir.statements.push(
              SyntaxTree::labeled_node("goto", label.to_string(), []),
            )
          None => ()
        }
      _ => ()
    }
    match next_label {
      Some(label) =>
        ir.statements.push(
          SyntaxTree::labeled_node("label", label.to_string(), []),
        )
      None => ()
    }
    action_index -= 1
  } nobreak {
    ()
  }
  result_slot
}

///|
/// 空 finally：保留 enter/rethrow/pop_exception，但正常路径不复制 finally。
fn compile_trivial_finally(
  try_body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let catch_label = ctx.fresh_label()
  let handler = emit_tmp(
    ctx,
    ir,
    SyntaxTree::labeled_node("enter", catch_label.to_string(), []),
  )
  ctx.handler_tokens.push(handler)
  let try_value = compile_branch_body_value(
    try_body, ctx, ir, needs_value, false,
  )
  if in_tail_pos {
    if try_value is Some(value) {
      emit_return_value(ctx, ir, value)
    }
  } else {
    if needs_value {
      store_try_result(try_value, None, ctx, ir)
    }
    emit_leave_handlers(ctx, ir, ctx.handler_tokens.length() - 1)
  }
  ignore(ctx.handler_tokens.pop())
  ir.statements.push(
    SyntaxTree::labeled_node("label", catch_label.to_string(), []),
  )
  ctx.catch_tokens.push(handler)
  // 与 JuliaLowering 一致：rethrow 后的 unreachable return 保留调用结果。
  let rethrow = SyntaxTree::node("call", [
    SyntaxTree::leaf("top", value="rethrow"),
  ])
  let rethrow_ssa = emit_tmp(ctx, ir, rethrow)
  emit_pop_exceptions_to(ctx, ir, 0)
  ir.statements.push(SyntaxTree::node("return", [rethrow_ssa]))
  ignore(ctx.catch_tokens.pop())
  None
}

///|
/// `code_trivially_effect_free` 的保守子集：空块、字面量和 nothing
/// 可以在正常路径省略 finally（异常路径仍执行 rethrow pad）。
fn finally_is_trivial(value : @expr.Value) -> Bool {
  let stmts = without_line_values(value)
  for stmt in stmts {
    match stmt {
      @expr.Value::Int64(_)
      | @expr.Value::Int32(_)
      | @expr.Value::Int16(_)
      | @expr.Value::Int8(_)
      | @expr.Value::UInt64(_)
      | @expr.Value::UInt32(_)
      | @expr.Value::UInt16(_)
      | @expr.Value::UInt8(_)
      | @expr.Value::Float64(_)
      | @expr.Value::Float32(_)
      | @expr.Value::Bool(_)
      | @expr.Value::Nothing => ()
      _ => return false
    }
  }
  true
}

///|
/// 当前 handler 栈保留 `depth` 层，其余从内到外 leave。
fn emit_leave_handlers(
  ctx : LoweringContext,
  ir : LinearIR,
  depth : Int32,
) -> Unit {
  let count = ctx.handler_tokens.length()
  if count <= depth {
    return
  }
  let tokens : Array[SyntaxTree] = []
  let mut i = count - 1
  while i >= depth {
    tokens.push(ctx.handler_tokens[i])
    i -= 1
  }
  ir.statements.push(SyntaxTree::node("leave", tokens))
}

///|
fn store_try_result(
  value : SyntaxTree?,
  result_slot : SyntaxTree?,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  match value {
    Some(node) => store_branch_result(node, result_slot, ctx, ir)
    None => ()
  }
}

///|
fn is_placeholder(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym("_") => true
    @expr.Value::Bool(false) => true
    _ => false
  }
}

///|
/// 编译 block 的最后一个表达式并返回其值；非 block 直接编译。
fn compile_branch_body_value(
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let stmts = without_line_values(body)
  if stmts.is_empty() {
    if in_tail_pos {
      emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
      return None
    }
    return Some(SyntaxTree::leaf("nothing"))
  }
  let mut last : SyntaxTree? = None
  for i in 0..<stmts.length() {
    let is_last = i == stmts.length() - 1
    last = compile_value(
      stmts[i],
      ctx,
      ir,
      needs_value && is_last,
      in_tail_pos && is_last,
    )
  }
  last
}
