///|
/// 比较链：`x < y(1) < z` 的参数布局为
/// `[x, "<", y(1), "<", z]`。每个中间操作数只求值一次，
/// 下一段复用上一段的中间值。
fn comparison_operands(args : Array[@expr.Value]) -> Array[@expr.Value] {
  let values : Array[@expr.Value] = []
  for i in 0..<args.length() {
    if i % 2 == 0 {
      values.push(args[i])
    }
  }
  values
}

///|
fn comparison_ops(args : Array[@expr.Value]) -> Array[String] {
  let ops : Array[String] = []
  for i in 0..<args.length() {
    if i % 2 == 1 {
      ops.push(comparison_operator(args[i]))
    }
  }
  ops
}

///|
/// 操作数只在首次需要时编译。`rhs_ident`/`dotchain_head` 缓存会让
/// 非纯中间操作数只求值一次；纯符号仍按 Julia 的原始 terms 重新编译。
fn compile_comparison_operand(
  operands : Array[@expr.Value],
  index : Int32,
  cached : Map[Int32, SyntaxTree],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match cached.get(index) {
    Some(node) => return node
    None => ()
  }
  let value = operands[index]
  let compiled = match compile_value(value, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let node = if compiled.head == "globalref" || compiled.head == "slot" {
    emit_tmp(ctx, ir, compiled)
  } else if is_valid_body_argument(ctx, compiled) {
    compiled
  } else {
    emit_tmp(ctx, ir, compiled)
  }
  node
}

///|
fn cache_comparison_operand_if_needed(
  operands : Array[@expr.Value],
  index : Int32,
  operand : SyntaxTree,
  has_following_op : Bool,
  cached : Map[Int32, SyntaxTree],
) -> Unit {
  if has_following_op &&
    !expression_is_simple_arg(operands[index]) &&
    !cached.contains(index) {
    cached.set(index, operand)
  }
}

///|
fn compile_comparison_operator(
  op_name : String,
  dotted : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let name = if dotted { undot_operator(op_name) } else { op_name }
  let op_value = compile_value(@expr.Value::Sym(name), ctx, ir, true, false)
  let op_raw = op_value.unwrap_or(global_node(ctx, name))
  if op_raw.head == "globalref" || op_raw.head == "slot" {
    emit_tmp(ctx, ir, op_raw)
  } else {
    op_raw
  }
}

///|
fn combine_comparison_broadcast(
  combined : SyntaxTree?,
  next : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match combined {
    None => next
    Some(previous) =>
      emit_tmp(
        ctx,
        ir,
        top_call("broadcasted", [
          SyntaxTree::leaf("top", value="&"),
          previous,
          next,
        ]),
      )
  }
}

///|
fn compile_comparison(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  materialize_result~ : Bool = true,
) -> SyntaxTree? {
  let operands = comparison_operands(args)
  let ops = comparison_ops(args)
  if ops.is_empty() || operands.length() < 2 {
    return None
  }
  let mut has_dot = false
  for op in ops {
    if is_dot_operator(op) {
      has_dot = true
    }
  }
  let cached : Map[Int32, SyntaxTree] = Map([])
  let mut combined : SyntaxTree? = None
  let mut i = 0
  while i < ops.length() {
    let dotted = is_dot_operator(ops[i])
    let mut run_end = i + 1
    while run_end < ops.length() && is_dot_operator(ops[run_end]) == dotted {
      run_end += 1
    }
    if !dotted &&
      run_end < ops.length() &&
      !expression_is_simple_arg(operands[run_end]) &&
      !cached.contains(run_end) {
      // expand_compare_chain 把后续点链的首个 LHS 提前求值，
      // 避免它被前面的标量 `&&` 短路跳过。
      let first = compile_comparison_operand(operands, run_end, cached, ctx, ir)
      cached.set(run_end, first)
    }
    let run_length = run_end - i
    let scalar_short_circuit = !dotted && run_length > 1
    let scalar_has_following_dot = !dotted && run_end < ops.length()
    let scalar_feeds_broadcast = scalar_has_following_dot || combined is Some(_)
    let tail_scalar_chain = scalar_short_circuit &&
      !scalar_feeds_broadcast &&
      in_tail_pos
    let value_slot = if scalar_short_circuit &&
      (scalar_feeds_broadcast || (!in_tail_pos && needs_value)) {
      Some(ctx.new_internal_slot())
    } else {
      None
    }
    let false_label = if scalar_short_circuit {
      Some(ctx.fresh_label().to_string())
    } else {
      None
    }
    let end_label = if value_slot is Some(_) {
      Some(ctx.fresh_label().to_string())
    } else {
      None
    }
    for op_index in i..<run_end {
      let op_node = compile_comparison_operator(ops[op_index], dotted, ctx, ir)
      let lhs = compile_comparison_operand(operands, op_index, cached, ctx, ir)
      let rhs = compile_comparison_operand(
        operands,
        op_index + 1,
        cached,
        ctx,
        ir,
      )
      cache_comparison_operand_if_needed(
        operands,
        op_index + 1,
        rhs,
        op_index + 1 < ops.length(),
        cached,
      )
      let call = if dotted {
        top_call("broadcasted", [op_node, lhs, rhs])
      } else {
        SyntaxTree::node("call", [op_node, lhs, rhs])
      }
      let is_last_in_run = op_index + 1 == run_end
      if !is_last_in_run {
        let result = emit_tmp(ctx, ir, call)
        if dotted {
          combined = Some(
            combine_comparison_broadcast(combined, result, ctx, ir),
          )
        }
        match false_label {
          Some(label) =>
            ir.statements.push(
              SyntaxTree::labeled_node("gotoifnot", label, [result]),
            )
          None => ()
        }
      } else if tail_scalar_chain {
        let result = emit_tmp(ctx, ir, call)
        emit_return_value(ctx, ir, result)
      } else {
        match value_slot {
          Some(slot) => {
            ir.statements.push(SyntaxTree::node("=", [slot, call]))
            ctx.mark_slot_defined(slot_id_of(slot))
          }
          None => {
            let result = emit_tmp(ctx, ir, call)
            if dotted || scalar_has_following_dot || combined is Some(_) {
              combined = Some(
                combine_comparison_broadcast(combined, result, ctx, ir),
              )
            } else if !in_tail_pos && needs_value {
              // 单段标量比较链的结果已经是 SSA。
              combined = Some(result)
            }
          }
        }
      }
    }
    match value_slot {
      Some(slot) => {
        match end_label {
          Some(label) =>
            ir.statements.push(SyntaxTree::labeled_node("goto", label, []))
          None => ()
        }
        match false_label {
          Some(label) =>
            ir.statements.push(SyntaxTree::labeled_node("label", label, []))
          None => ()
        }
        ir.statements.push(
          SyntaxTree::node("=", [slot, SyntaxTree::leaf("value", value="false")]),
        )
        match end_label {
          Some(label) =>
            ir.statements.push(SyntaxTree::labeled_node("label", label, []))
          None => ()
        }
        let result = emit_tmp(ctx, ir, slot)
        combined = Some(combine_comparison_broadcast(combined, result, ctx, ir))
      }
      None =>
        if tail_scalar_chain {
          match false_label {
            Some(label) => {
              ir.statements.push(SyntaxTree::labeled_node("label", label, []))
              ir.statements.push(
                SyntaxTree::node("return", [
                  SyntaxTree::leaf("value", value="false"),
                ]),
              )
            }
            None => ()
          }
        } else {
          match false_label {
            Some(label) =>
              ir.statements.push(SyntaxTree::labeled_node("label", label, []))
            None => ()
          }
        }
    }
    i = run_end
  }
  if in_tail_pos && !has_dot {
    return None
  }
  let result = combined.unwrap_or(SyntaxTree::leaf("nothing"))
  if has_dot {
    let broadcast = if materialize_result {
      top_call("materialize", [result])
    } else {
      result
    }
    finish_value_expression(broadcast, ctx, ir, needs_value, in_tail_pos)
  } else if in_tail_pos {
    emit_return_value(ctx, ir, result)
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}

///|
/// 将右嵌套的同 op 短路树展平为求值顺序一致的操作数序列。
fn collect_short_circuit_operands(
  value : @expr.Value,
  op : String,
  out : Array[@expr.Value],
) -> Unit {
  match value {
    @expr.Value::Expr(head=h, args=[left, right]) if h == op => {
      collect_short_circuit_operands(left, op, out)
      collect_short_circuit_operands(right, op, out)
    }
    _ => out.push(value)
  }
}

///|
fn compile_short_circuit(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let op = match value {
    @expr.Value::Expr(head=h, ..) => h
    _ => "&&"
  }
  let args = match value {
    @expr.Value::Expr(args=values, ..) => values
    _ => []
  }
  if args.length() < 2 {
    return None
  }
  let is_and = op == "&&"
  if in_tail_pos {
    let operands : Array[@expr.Value] = []
    collect_short_circuit_operands(value, op, operands)
    if !is_and {
      // `x || y || z`：每个左侧操作数为真时直接返回该值，否则继续。
      let mut i = 0
      while i < operands.length() - 1 {
        let cond = compile_condition(operands[i], ctx, ir)
        let false_label = ctx.fresh_label()
        ir.statements.push(
          SyntaxTree::labeled_node("gotoifnot", false_label.to_string(), [cond]),
        )
        emit_return_value(ctx, ir, cond)
        ir.statements.push(
          SyntaxTree::labeled_node("label", false_label.to_string(), []),
        )
        i += 1
      }
      ignore(
        compile_value(operands[operands.length() - 1], ctx, ir, true, true),
      )
      return None
    }
    // `x && y && z` 的所有左侧条件共享 false 出口，只有最后一个操作数
    // 在成功路径上返回。
    let false_label = ctx.fresh_label()
    let mut i = 0
    while i < operands.length() - 1 {
      let cond = compile_condition(operands[i], ctx, ir)
      ir.statements.push(
        SyntaxTree::labeled_node("gotoifnot", false_label.to_string(), [cond]),
      )
      i += 1
    }
    ignore(compile_value(operands[operands.length() - 1], ctx, ir, true, true))
    ir.statements.push(
      SyntaxTree::labeled_node("label", false_label.to_string(), []),
    )
    emit_return_value(ctx, ir, SyntaxTree::leaf("value", value="false"))
    return None
  }
  if !needs_value && !in_tail_pos {
    // linear_ir.jl 将非值位置的短路表达式继续脱糖为 `if`：
    // `a && b` => `if (a...) b false`
    // `a || b` => `if a true (|| b...)`
    if is_and {
      let left = if args.length() == 2 {
        args[0]
      } else {
        @expr.Value::Expr(head="&&", args=args[0:args.length() - 1].to_owned())
      }
      return compile_if(
        left,
        args[args.length() - 1],
        Some(@expr.Value::Bool(false)),
        ctx,
        ir,
        false,
        false,
      )
    }
    let rest = if args.length() == 2 {
      args[1]
    } else {
      @expr.Value::Expr(head="||", args=args[1:].to_owned())
    }
    return compile_if(
      args[0],
      @expr.Value::Bool(true),
      Some(rest),
      ctx,
      ir,
      false,
      false,
    )
  }
  let exit_label = ctx.fresh_label()
  let first = compile_condition(args[0], ctx, ir)
  if is_and {
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", exit_label.to_string(), [first]),
    )
  } else {
    let not = core_call("!", [first])
    let not_ssa = emit_tmp(ctx, ir, not)
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", exit_label.to_string(), [not_ssa]),
    )
  }
  let second = compile_value(args[1], ctx, ir, needs_value, in_tail_pos)
  if in_tail_pos {
    ir.statements.push(
      SyntaxTree::labeled_node("label", exit_label.to_string(), []),
    )
    let fallback = SyntaxTree::leaf(
      "value",
      value=if is_and { "false" } else { "true" },
    )
    emit_return_value(ctx, ir, fallback)
    return None
  }
  let result_slot = if needs_value {
    Some(ctx.new_late_internal_slot())
  } else {
    None
  }
  if needs_value {
    store_branch_result(
      second.unwrap_or(SyntaxTree::leaf("nothing")),
      result_slot,
      ctx,
      ir,
    )
    ir.statements.push(
      SyntaxTree::labeled_node("goto", exit_label.to_string(), []),
    )
    ir.statements.push(
      SyntaxTree::labeled_node("label", exit_label.to_string(), []),
    )
    store_branch_result(
      SyntaxTree::leaf("value", value=if is_and { "false" } else { "true" }),
      result_slot,
      ctx,
      ir,
    )
    result_slot
  } else {
    ir.statements.push(
      SyntaxTree::labeled_node("label", exit_label.to_string(), []),
    )
    None
  }
}
