///|
fn tuple_is_named(args : Array[@expr.Value]) -> Bool {
  if args.is_empty() {
    return false
  }
  match args[0] {
    @expr.Value::Expr(head="parameters", ..) => true
    _ => {
      let mut found = false
      for arg in args {
        match arg {
          @expr.Value::Expr(head="=", ..) => found = true
          _ => ()
        }
      }
      found
    }
  }
}

///|
fn tuple_named_fields(args : Array[@expr.Value]) -> Array[@expr.Value] {
  let fields : Array[@expr.Value] = []
  for arg in args {
    match arg {
      @expr.Value::Expr(head="parameters", args=params) =>
        for param in params {
          fields.push(param)
        }
      _ => fields.push(arg)
    }
  }
  fields
}

///|
/// 命名元组 lowering，对应 desugaring.jl `expand_named_tuple`。
/// 连续命名字段合并为一个 NamedTuple；splat/动态名字段通过 top.merge 连接。
fn compile_named_tuple(
  fields : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let mut current : SyntaxTree? = None
  let names : Array[String] = []
  let values : Array[@expr.Value] = []

  let flush = fn() -> Unit {
    if names.is_empty() && values.is_empty() {
      return
    }
    let nt = make_named_tuple(names, values, ctx, ir)
    current = Some(
      match current {
        Some(old) => emit_tmp(ctx, ir, top_call("merge", [old, nt]))
        None => nt
      },
    )
    names.clear()
    values.clear()
  }

  for field in fields {
    match field {
      @expr.Value::Expr(head="kw", args=[name, value])
      | @expr.Value::Expr(head="=", args=[name, value]) =>
        match named_field_name(name) {
          Some(text) => {
            names.push(text)
            values.push(value)
          }
          None => ()
        }
      @expr.Value::Sym(name) => {
        names.push(name)
        values.push(field)
      }
      @expr.Value::Expr(head=".", args=[_, property]) =>
        match property_name_text(property) {
          Some(text) => {
            names.push(text)
            values.push(field)
          }
          None => ()
        }
      @expr.Value::Expr(head="...", args=[value]) => {
        flush()
        if current.is_none() {
          current = Some(emit_tmp(ctx, ir, core_call("NamedTuple", [])))
        }
        let node = compile_value(value, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let arg = if is_valid_body_argument(ctx, node) {
          node
        } else {
          emit_tmp(ctx, ir, node)
        }
        current = Some(
          emit_tmp(ctx, ir, top_call("merge", [current.unwrap(), arg])),
        )
      }
      @expr.Value::Expr(head="call", args=[op, name, value]) if expression_is_symbol(
          op, "=>",
        ) => {
        flush()
        let name_node = compile_value(name, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let name_arg = if is_valid_body_argument(ctx, name_node) {
          name_node
        } else {
          emit_tmp(ctx, ir, name_node)
        }
        let names_tuple = emit_tmp(ctx, ir, core_call("tuple", [name_arg]))
        let named_type = emit_tmp(
          ctx,
          ir,
          core_call("apply_type", [
            SyntaxTree::leaf("core", value="NamedTuple"),
            names_tuple,
          ]),
        )
        let value_node = compile_value(value, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        let value_ssa = if is_valid_body_argument(ctx, value_node) {
          value_node
        } else {
          emit_tmp(ctx, ir, value_node)
        }
        let values_tuple = emit_tmp(ctx, ir, core_call("tuple", [value_ssa]))
        let nt = emit_tmp(
          ctx,
          ir,
          SyntaxTree::node("call", [named_type, values_tuple]),
        )
        current = Some(
          match current {
            Some(old) => emit_tmp(ctx, ir, top_call("merge", [old, nt]))
            None => nt
          },
        )
      }
      _ => ()
    }
  }
  flush()
  let result = match current {
    Some(node) => node
    None => emit_tmp(ctx, ir, core_call("NamedTuple", []))
  }
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn make_named_tuple(
  names : Array[String],
  values : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  if names.is_empty() {
    return emit_tmp(ctx, ir, core_call("NamedTuple", []))
  }
  let name_nodes : Array[SyntaxTree] = []
  for name in names {
    name_nodes.push(symbol_node(name))
  }
  let names_tuple = emit_tmp(ctx, ir, core_call("tuple", name_nodes))
  let named_type = emit_tmp(
    ctx,
    ir,
    core_call("apply_type", [
      SyntaxTree::leaf("core", value="NamedTuple"),
      names_tuple,
    ]),
  )
  let value_nodes : Array[SyntaxTree] = []
  for value in values {
    let node = compile_value(value, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if is_valid_body_argument(ctx, node) {
      value_nodes.push(node)
    } else {
      value_nodes.push(emit_tmp(ctx, ir, node))
    }
  }
  let values_tuple = emit_tmp(ctx, ir, core_call("tuple", value_nodes))
  emit_tmp(ctx, ir, SyntaxTree::node("call", [named_type, values_tuple]))
}

///|
/// 返回调用中的 `parameters` 容器；普通位置参数调用返回 None。
fn call_keyword_parameters(args : Array[@expr.Value]) -> Array[@expr.Value]? {
  let found : Array[@expr.Value] = []
  let mut has_keywords = false
  // parser 将分号后的 parameters 容器放在直接 kw 之前；Julia 调用的
  // 关键字求值顺序仍是源码顺序，即直接 kw 先于 parameters 内参数。
  for arg in args {
    match arg {
      @expr.Value::Expr(head="kw", ..) => {
        has_keywords = true
        found.push(arg)
      }
      _ => ()
    }
  }
  for arg in args {
    match arg {
      @expr.Value::Expr(head="parameters", args=params) =>
        for param in params {
          has_keywords = true
          found.push(param)
        }
      _ => ()
    }
  }
  if has_keywords {
    Some(found)
  } else {
    None
  }
}

///|
fn call_without_keyword_parameters(
  args : Array[@expr.Value],
) -> Array[@expr.Value] {
  let positional : Array[@expr.Value] = []
  for arg in args {
    match arg {
      @expr.Value::Expr(head="parameters" | "kw", ..) => ()
      _ => positional.push(arg)
    }
  }
  positional
}

///|
fn compile_keyword_call(
  args : Array[@expr.Value],
  keyword_args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  match args.get(0) {
    Some(@expr.Value::Sym(name)) if !ctx.closure_capture_fields.contains(name) =>
      ctx.mark_slot_called(name)
    _ => ()
  }
  let positional = call_without_keyword_parameters(args)
  // expand_kw_call 先对整个调用执行 remove_argument_side_effects：
  // 生成器、复杂调用等非 effect-free 参数在 NamedTuple 之前物化。
  let positional_overrides : Map[Int32, SyntaxTree] = Map([])
  if positional.length() > 1 {
    let callee_needs_temp = match positional[0] {
      @expr.Value::Sym(_) | @expr.Value::Global(..) => false
      _ => true
    }
    if callee_needs_temp {
      let callee = compile_value(positional[0], ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let callee = if callee.head == "ssavalue" {
        callee
      } else {
        emit_tmp(ctx, ir, callee)
      }
      positional_overrides.set(0, callee)
    }
  }
  for i in 1..<positional.length() {
    let needs_temp = match positional[i] {
      @expr.Value::Sym(_)
      | @expr.Value::Global(..)
      | @expr.Value::Int64(_)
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
      | @expr.Value::Char(_)
      | @expr.Value::Str(_)
      | @expr.Value::Nothing
      | @expr.Value::Quote(_) => false
      _ => true
    }
    if needs_temp {
      let value = compile_value(positional[i], ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      positional_overrides.set(i, emit_tmp(ctx, ir, value))
    }
  }
  let kw_container = match
    compile_named_tuple(keyword_args, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let all_splats = !keyword_args.is_empty() &&
    keyword_args.all(fn(arg) -> Bool {
      arg is @expr.Value::Expr(head="...", ..)
    })
  if !all_splats {
    let compiled = compile_args(
      positional,
      ctx,
      ir,
      argument_overrides=Some(positional_overrides),
    )
    let call = core_call("kwcall", [kw_container, ..compiled])
    return finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
  }
  // 只有 splat 关键字时，空 NamedTuple 必须走普通调用，避免改变
  // 无关键字方法的分派。对应 expand_kw_call 的运行时 isempty 分支。
  let isempty = emit_tmp(ctx, ir, top_call("isempty", [kw_container]))
  let else_label = ctx.fresh_label()
  let done_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", else_label.to_string(), [isempty]),
  )
  let result_slot = if needs_value && !in_tail_pos {
    Some(ctx.new_internal_slot())
  } else {
    None
  }
  let ordinary = compile_call(positional, ctx, ir, true, false)
  match ordinary {
    Some(call) if in_tail_pos => emit_return_value(ctx, ir, call)
    Some(call) => {
      store_branch_result(call, result_slot, ctx, ir)
      ir.statements.push(
        SyntaxTree::labeled_node("goto", done_label.to_string(), []),
      )
    }
    None => ()
  }
  ir.statements.push(
    SyntaxTree::labeled_node("label", else_label.to_string(), []),
  )
  let compiled = compile_args(positional, ctx, ir)
  let kwcall = core_call("kwcall", [kw_container, ..compiled])
  if in_tail_pos {
    emit_return_value(ctx, ir, kwcall)
  } else {
    store_branch_result(kwcall, result_slot, ctx, ir)
    ir.statements.push(
      SyntaxTree::labeled_node("label", done_label.to_string(), []),
    )
  }
  match result_slot {
    Some(slot) => Some(slot)
    None => None
  }
}

///|
fn named_field_name(value : @expr.Value) -> String? {
  match value {
    @expr.Value::Sym(name) => Some(name)
    _ => None
  }
}

///|
fn property_name_text(value : @expr.Value) -> String? {
  match value {
    @expr.Value::Quote(@expr.Value::Sym(name)) => Some(name)
    @expr.Value::Quote(@expr.Value::Str(name)) => Some(name)
    @expr.Value::Sym(name) => Some(name)
    _ => None
  }
}

///|
fn expression_is_symbol(value : @expr.Value, expected : String) -> Bool {
  match value {
    @expr.Value::Sym(name) => name == expected
    _ => false
  }
}
