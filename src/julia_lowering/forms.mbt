///|
/// JuliaLowering `compat.jl:_expand_literal_pow`：
/// `x^42` 的指数必须是整数字面量，并包装为 `Val(42)`。
fn literal_pow_exponent(value : @expr.Value) -> String? {
  match value {
    @expr.Value::Int64(i) => Some(i.to_string())
    @expr.Value::Int32(i) => Some(i.to_string())
    @expr.Value::Int16(i) => Some(i.to_string())
    @expr.Value::Int8(i) => Some(i.to_string())
    @expr.Value::UInt64(i) => Some(i.to_string())
    @expr.Value::UInt32(i) => Some(i.to_string())
    @expr.Value::UInt16(i) => Some(i.to_string())
    @expr.Value::UInt8(i) => Some(i.to_string())
    _ => None
  }
}

///|
fn is_dot_operator(name : String) -> Bool {
  // `..` 是区间运算符，不是 dot-broadcast 前缀。
  name.has_prefix(".") && name.length() > 1 && name != ".."
}

///|
fn call_operator(args : Array[@expr.Value]) -> String? {
  match args.get(0) {
    Some(@expr.Value::Sym(name)) => Some(name)
    _ => None
  }
}

///|
fn is_literal_pow_call(args : Array[@expr.Value]) -> Bool {
  args.length() == 3 &&
  call_operator(args) == Some("^") &&
  literal_pow_exponent(args[2]) is Some(_)
}

///|
fn call_has_splat(args : Array[@expr.Value]) -> Bool {
  for arg in args[1:] {
    match arg {
      @expr.Value::Expr(head="...", ..) => return true
      _ => ()
    }
  }
  false
}

///|
fn call_is_broadcast(args : Array[@expr.Value]) -> Bool {
  match call_operator(args) {
    Some(op) => is_dot_operator(op)
    None =>
      match args.get(0) {
        Some(@expr.Value::Expr(head=".", args=[@expr.Value::Sym(op)])) =>
          is_dot_operator("." + op)
        _ => false
      }
  }
}

///|
fn dot_is_broadcast_function(args : Array[@expr.Value]) -> Bool {
  if args.length() != 1 {
    return false
  }
  match args[0] {
    @expr.Value::Sym(name) => is_dot_operator("." + name)
    _ => false
  }
}

///|
fn undot_operator(name : String) -> String {
  name[1:].to_owned()
}

///|
fn symbol_node(name : String) -> SyntaxTree {
  SyntaxTree::leaf("symbol", value=":" + name)
}

///|
fn global_node(ctx : LoweringContext, name : String) -> SyntaxTree {
  ignore(ctx)
  SyntaxTree::leaf("globalref", value=name)
}

///|
fn core_call(name : String, args : Array[SyntaxTree]) -> SyntaxTree {
  let children = [SyntaxTree::leaf("core", value=name)]
  for arg in args {
    children.push(arg)
  }
  SyntaxTree::node("call", children)
}

///|
fn top_call(name : String, args : Array[SyntaxTree]) -> SyntaxTree {
  let children = [SyntaxTree::leaf("top", value=name)]
  for arg in args {
    children.push(arg)
  }
  SyntaxTree::node("call", children)
}

///|
priv enum SplatArg {
  Source(@expr.Value)
  Node(SyntaxTree)
  Splatted(SyntaxTree)
  Tuple(Array[SplatArg])
}

///|
fn compile_splat_call(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let f_node = match compile_value(args[0], ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  match args[0] {
    @expr.Value::Sym(name) => ctx.mark_slot_called(name)
    _ => ()
  }
  let call_args : Array[SplatArg] = []
  for arg in args[1:] {
    call_args.push(SplatArg::Source(arg))
  }
  let result = lower_splat_apply(f_node, call_args, ctx, ir)
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_tuple_splat(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let call_args : Array[SplatArg] = []
  for arg in args {
    call_args.push(SplatArg::Source(arg))
  }
  let result = lower_splat_apply(
    SyntaxTree::leaf("core", value="tuple"),
    call_args,
    ctx,
    ir,
  )
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn splat_arg_is_splat(arg : SplatArg) -> Bool {
  match arg {
    SplatArg::Splatted(_) => true
    SplatArg::Source(@expr.Value::Expr(head="...", args~)) => !args.is_empty()
    _ => false
  }
}

///|
/// 对应 `_wrap_unsplatted_args`：只剥一层 `...`，非 splat 连续段
/// 先形成 tuple 语法节点，等整棵调用递归展开时再编译。
fn wrap_unsplatted_args(args : Array[SplatArg]) -> Array[SplatArg] {
  let result : Array[SplatArg] = []
  let mut regular : Array[SplatArg] = []
  for arg in args {
    if splat_arg_is_splat(arg) {
      if !regular.is_empty() {
        result.push(SplatArg::Tuple(regular))
        regular = []
      }
      match arg {
        SplatArg::Source(@expr.Value::Expr(head="...", args=values)) =>
          result.push(SplatArg::Source(values[0]))
        SplatArg::Splatted(node) => result.push(SplatArg::Node(node))
        _ => ()
      }
    } else {
      regular.push(arg)
    }
  }
  if !regular.is_empty() {
    result.push(SplatArg::Tuple(regular))
  }
  result
}

///|
/// 把递归过程中保留的 tuple 语法节点展开为 `core.tuple` 调用。
fn lower_splat_arg(
  arg : SplatArg,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match arg {
    SplatArg::Source(value) =>
      match compile_value(value, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
    SplatArg::Node(node) | SplatArg::Splatted(node) => node
    SplatArg::Tuple(items) => {
      let children : Array[SyntaxTree] = []
      for item in items {
        let node = lower_splat_arg(item, ctx, ir)
        if is_valid_body_argument(ctx, node) {
          children.push(node)
        } else {
          children.push(emit_tmp(ctx, ir, node))
        }
      }
      core_call("tuple", children)
    }
  }
}

///|
/// 对应 `expand_splat` 的递归：只要本层仍有 `...`，就先打包并构造
/// 新的 `_apply_iterate` 调用，再对整个调用做下一轮展开。
fn lower_splat_apply(
  f_node : SyntaxTree,
  args : Array[SplatArg],
  ctx : LoweringContext,
  ir : LinearIR,
  emit_result~ : Bool = true,
) -> SyntaxTree {
  let mut has_splat = false
  for arg in args {
    if splat_arg_is_splat(arg) {
      has_splat = true
    }
  }
  if has_splat {
    let wrapped = wrap_unsplatted_args(args)
    let next_args : Array[SplatArg] = [
      SplatArg::Node(SyntaxTree::leaf("top", value="iterate")),
      SplatArg::Node(f_node),
    ]
    for arg in wrapped {
      next_args.push(arg)
    }
    return lower_splat_apply(
      SyntaxTree::leaf("core", value="_apply_iterate"),
      next_args,
      ctx,
      ir,
      emit_result~,
    )
  }
  let apply_args : Array[SyntaxTree] = []
  for arg in args {
    let node = lower_splat_arg(arg, ctx, ir)
    if is_valid_body_argument(ctx, node) {
      apply_args.push(node)
    } else {
      apply_args.push(emit_tmp(ctx, ir, node))
    }
  }
  let call = core_call("_apply_iterate", apply_args)
  if emit_result {
    emit_tmp(ctx, ir, call)
  } else {
    call
  }
}

///|
fn compile_literal_pow(
  op : @expr.Value,
  base : @expr.Value,
  exponent_text : String,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let op_value = compile_value(op, ctx, ir, true, false)
  let op_node = match op_value {
    Some(node) =>
      if node.head == "globalref" || node.head == "slot" {
        emit_tmp(ctx, ir, node)
      } else {
        node
      }
    None => global_node(ctx, "^")
  }
  let base_value = match compile_value(base, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let base_arg = if is_valid_body_argument(ctx, base_value) {
    base_value
  } else {
    emit_tmp(ctx, ir, base_value)
  }
  let val_type = core_call("apply_type", [
    SyntaxTree::leaf("top", value="Val"),
    SyntaxTree::leaf("value", value=exponent_text),
  ])
  let val_type_ssa = emit_tmp(ctx, ir, val_type)
  let val_instance = SyntaxTree::node("call", [val_type_ssa])
  let val_ssa = emit_tmp(ctx, ir, val_instance)
  let literal_pow = top_call("literal_pow", [op_node, base_arg, val_ssa])
  finish_value_expression(literal_pow, ctx, ir, needs_value, in_tail_pos)
}

///|
/// 广播调用在 desugaring 后是 `broadcasted(op, args...)`，
/// 最外层再由 `materialize` 收集结果。
fn compile_broadcast_expr(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let broadcasted = compile_broadcast_term(value, ctx, ir)
  let materialize = top_call("materialize", [broadcasted])
  finish_value_expression(materialize, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_broadcast_term(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Expr(head="call", args~) if call_is_broadcast(args) => {
      let op_name = match call_operator(args) {
        Some(name) => name
        None =>
          match args[0] {
            @expr.Value::Expr(head=".", args=[@expr.Value::Sym(name)]) =>
              "." + name
            _ => ""
          }
      }
      let op_value = if op_name == ".&&" || op_name == ".||" {
        None
      } else {
        compile_value(
          @expr.Value::Sym(undot_operator(op_name)),
          ctx,
          ir,
          true,
          false,
        )
      }
      let op_node = match op_name {
        ".&&" => SyntaxTree::leaf("top", value="andand")
        ".||" => SyntaxTree::leaf("top", value="oror")
        _ => op_value.unwrap_or(global_node(ctx, op_name))
      }
      let op_node = if op_node.head == "globalref" || op_node.head == "slot" {
        emit_tmp(ctx, ir, op_node)
      } else {
        op_node
      }
      let mut prepared_args : Array[SyntaxTree] = []
      let mut literal_pow = false
      if op_name == ".^" && args.length() == 3 {
        match literal_pow_exponent(args[2]) {
          Some(exponent_text) => {
            let base = compile_broadcast_operand(args[1], ctx, ir)
            let val_type = core_call("apply_type", [
              SyntaxTree::leaf("top", value="Val"),
              SyntaxTree::leaf("value", value=exponent_text),
            ])
            let val_type_ssa = emit_tmp(ctx, ir, val_type)
            let val_ssa = emit_tmp(
              ctx,
              ir,
              SyntaxTree::node("call", [val_type_ssa]),
            )
            prepared_args = [base, val_ssa]
            literal_pow = true
          }
          None => ()
        }
      }
      if !literal_pow {
        for arg in args[1:] {
          prepared_args.push(compile_broadcast_operand(arg, ctx, ir))
        }
      }
      let broadcast_op = if literal_pow {
        SyntaxTree::leaf("top", value="literal_pow")
      } else {
        op_node
      }
      let call_args = if literal_pow {
        [broadcast_op, op_node, ..prepared_args]
      } else {
        [broadcast_op, ..prepared_args]
      }
      emit_tmp(ctx, ir, top_call("broadcasted", call_args))
    }
    @expr.Value::Expr(
      head=".",
      args=[f, @expr.Value::Expr(head="tuple", args=tuple_args)],
    ) => {
      let kw_names : Array[String] = []
      let kw_values : Array[@expr.Value] = []
      let positional : Array[@expr.Value] = []
      let collect_kw = fn(field : @expr.Value) -> Unit {
        match field {
          @expr.Value::Expr(head="kw", args=[name, value]) =>
            match named_field_name(name) {
              Some(text) => {
                kw_names.push(text)
                kw_values.push(value)
              }
              None => ()
            }
          _ => ()
        }
      }
      for arg in tuple_args {
        match arg {
          @expr.Value::Expr(head="parameters", ..) => ()
          @expr.Value::Expr(head="kw", ..) => collect_kw(arg)
          _ => positional.push(arg)
        }
      }
      for arg in tuple_args {
        match arg {
          @expr.Value::Expr(head="parameters", args=params) =>
            for param in params {
              collect_kw(param)
            }
          _ => ()
        }
      }
      let keywords = if kw_names.is_empty() {
        None
      } else {
        Some(make_named_tuple(kw_names, kw_values, ctx, ir))
      }
      let f_value = match compile_value(f, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
      let f_node = if f_value.head == "globalref" || f_value.head == "slot" {
        emit_tmp(ctx, ir, f_value)
      } else if is_valid_body_argument(ctx, f_value) {
        f_value
      } else {
        emit_tmp(ctx, ir, f_value)
      }
      let call_args = [f_node]
      for arg in positional {
        call_args.push(compile_broadcast_operand(arg, ctx, ir))
      }
      match keywords {
        Some(nt) =>
          emit_tmp(
            ctx,
            ir,
            core_call(
              "kwcall",
              [
                nt,
                SyntaxTree::leaf("top", value="broadcasted_kwsyntax"),
                ..call_args,
              ],
            ),
          )
        None => emit_tmp(ctx, ir, top_call("broadcasted", call_args))
      }
    }
    @expr.Value::Expr(head=h, args~) if h == ".&&" || h == ".||" => {
      let op_node = if h == ".&&" {
        SyntaxTree::leaf("top", value="andand")
      } else {
        SyntaxTree::leaf("top", value="oror")
      }
      let call_args = [op_node]
      for arg in args {
        call_args.push(compile_broadcast_operand(arg, ctx, ir))
      }
      emit_tmp(ctx, ir, top_call("broadcasted", call_args))
    }
    _ =>
      match compile_value(value, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
  }
}

///|
fn compile_broadcast_operand(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Expr(head="comparison", args~) =>
      match
        compile_comparison(args, ctx, ir, true, false, materialize_result=false) {
        Some(node) =>
          if node.head == "ssavalue" {
            node
          } else {
            emit_tmp(ctx, ir, node)
          }
        None => SyntaxTree::leaf("nothing")
      }
    @expr.Value::Expr(head="call", args~) if call_is_broadcast(args) =>
      compile_broadcast_term(value, ctx, ir)
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Expr(head="tuple", ..)]) =>
      compile_broadcast_term(value, ctx, ir)
    @expr.Value::Expr(head=h, args=_) if h == ".&&" || h == ".||" =>
      compile_broadcast_term(value, ctx, ir)
    _ => {
      let compiled = match compile_value(value, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("nothing")
      }
      if compiled.head == "globalref" || compiled.head == "slot" {
        emit_tmp(ctx, ir, compiled)
      } else if is_valid_body_argument(ctx, compiled) {
        compiled
      } else {
        emit_tmp(ctx, ir, compiled)
      }
    }
  }
}

///|
fn compile_broadcast_function(
  op_name : String,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let op_value = compile_value(
    @expr.Value::Sym(undot_operator(op_name)),
    ctx,
    ir,
    true,
    false,
  )
  let mut op_arg = op_value.unwrap_or(global_node(ctx, op_name))
  if op_arg.head == "globalref" || op_arg.head == "slot" {
    op_arg = emit_tmp(ctx, ir, op_arg)
  }
  finish_value_expression(
    top_call("BroadcastFunction", [op_arg]),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
/// `a.b = rhs` 的固定求值顺序：先求基对象，再求 RHS，最后 setproperty!。
fn compile_property_assignment(
  base : @expr.Value,
  name : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let base_value = match compile_value(base, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let base_node = if is_valid_body_argument(ctx, base_value) {
    base_value
  } else {
    emit_tmp(ctx, ir, base_value)
  }
  let name_node = property_name_node(name)
  let rhs_value = match compile_value(rhs, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  let rhs_node = if is_valid_body_argument(ctx, rhs_value) &&
    call_arg_is_const_read(ctx, rhs_value, all_simple=false) {
    rhs_value
  } else if rhs_value.head == "ssavalue" {
    rhs_value
  } else {
    emit_tmp(ctx, ir, rhs_value)
  }
  ir.statements.push(top_call("setproperty!", [base_node, name_node, rhs_node]))
  let result = match rhs {
    @expr.Value::Sym(name) if ctx.lookup_slot(name) is None =>
      match compile_value(rhs, ctx, ir, true, false) {
        Some(node) => node
        None => rhs_node
      }
    _ => rhs_node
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
fn property_name_node(name : @expr.Value) -> SyntaxTree {
  match name {
    @expr.Value::Sym(s) => symbol_node(s)
    @expr.Value::Quote(@expr.Value::Sym(s)) => symbol_node(s)
    @expr.Value::Quote(@expr.Value::Str(s)) =>
      SyntaxTree::leaf("inert", value=@expr.quote_string(s))
    @expr.Value::Str(s) =>
      SyntaxTree::leaf("inert", value=@expr.quote_string(s))
    _ => SyntaxTree::leaf("value", value=@expr.serialize(name))
  }
}

///|
/// 类型转换对应 `closure_conversion.convert_for_type_decl`：
/// `isa` 成功时跳过转换；失败时先 `convert`，再 `typeassert`。
fn _convert_typed_rhs(
  value : SyntaxTree,
  ty : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let type_node = match compile_value(ty, ctx, ir, true, false) {
    Some(node) => node
    None => SyntaxTree::leaf("nothing")
  }
  convert_typed_rhs_with_type(value, type_node, ctx, ir)
}

///|
fn convert_typed_rhs_with_type(
  value : SyntaxTree,
  type_arg : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let tmp = ctx.new_named_internal_slot("tmp")
  let id_text = match tmp.value {
    Some(text) => text.split("/").next().unwrap_or("0")
    None => "0"
  }
  let id = @string.parse_int(id_text) catch { _ => 0 }
  // 仅用于排序：转换临时槽在 slot header 中排在普通局部之后。
  ctx.set_slot_type(id, @expr.Value::Sym("#convert_tmp"))
  ir.statements.push(SyntaxTree::node("=", [tmp, value]))
  ctx.mark_slot_defined(id)
  let isa = core_call("isa", [tmp, type_arg])
  let isa_ssa = emit_tmp(ctx, ir, isa)
  let false_label = ctx.fresh_label()
  let end_label = ctx.fresh_label()
  ir.statements.push(
    SyntaxTree::labeled_node("gotoifnot", false_label.to_string(), [isa_ssa]),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("goto", end_label.to_string(), []),
  )
  ir.statements.push(
    SyntaxTree::labeled_node("label", false_label.to_string(), []),
  )
  let converted = top_call("convert", [type_arg, tmp])
  let converted_ssa = emit_tmp(ctx, ir, converted)
  let asserted = core_call("typeassert", [converted_ssa, type_arg])
  ir.statements.push(SyntaxTree::node("=", [tmp, asserted]))
  ir.statements.push(
    SyntaxTree::labeled_node("label", end_label.to_string(), []),
  )
  let result = emit_tmp(ctx, ir, tmp)
  result
}

///|
fn compile_operator_call(
  value : @expr.Value,
  lhs : @expr.Value,
  rhs : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let op = match value {
    @expr.Value::Expr(head=h, ..) => h
    _ => "<:"
  }
  compile_call(
    [@expr.Value::Sym(op), lhs, rhs],
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
/// 运行时 `A where {X, Y<:X}`：逐层创建 TypeVar 并在类型外包 UnionAll。
/// 与方法签名不同，这里的 TypeVar 还会写入同名局部 slot 供后续界引用。
fn compile_where_expression(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let base = args[0]
  let specs : Array[@expr.Value] = []
  // 无括号的嵌套 where：`A where Y<:X where X` 的外层 X 先创建，
  // 与 `A where {X, Y<:X}` 相同；因此收集时保持外层到内层顺序。
  collect_where_specs(args, specs, recurse_first=false)
  let base_value = if specs.length() > 1 {
    where_innermost_base(base)
  } else {
    base
  }
  // 先按外层到内层的顺序创建所有 TypeVar，再求值基础类型。
  let tv_slots : Array[SyntaxTree] = []
  for spec in specs {
    let name = static_parameter_name(spec).unwrap_or("#T")
    let tv_slot = match ctx.lookup_slot(name) {
      Some(id) => {
        ctx.mark_binding_read_for_slot(id)
        ctx.slot_ref(name, id)
      }
      None => {
        let id = ctx.declare_slot(name, always_defined=true, fresh=true)
        let slot = ctx.slot_ref(name, id)
        ctx.mark_binding_read_for_slot(id)
        ctx.set_typevar_value(name, slot)
        slot
      }
    }
    let tv_args : Array[SyntaxTree] = [symbol_node(name)]
    match spec {
      @expr.Value::Expr(head="<:", args=[_, ub]) => {
        let bound = compile_type_expression(ub, ctx, ir)
        let arg = if bound.head == "ssavalue" ||
          is_valid_body_argument(ctx, bound) {
          bound
        } else {
          emit_tmp(ctx, ir, bound)
        }
        tv_args.push(arg)
      }
      @expr.Value::Expr(head=">:", args=[_, lb]) => {
        let bound = compile_type_expression(lb, ctx, ir)
        let arg = if bound.head == "ssavalue" ||
          is_valid_body_argument(ctx, bound) {
          bound
        } else {
          emit_tmp(ctx, ir, bound)
        }
        tv_args.push(arg)
        tv_args.push(SyntaxTree::leaf("core", value="Any"))
      }
      @expr.Value::Expr(head="comparison", args=comps) if comps.length() >= 5 => {
        let op = comparison_operator(comps[1])
        if op == "<:" {
          let lb = compile_type_expression(comps[0], ctx, ir)
          let ub = compile_type_expression(comps[4], ctx, ir)
          let lb_arg = if lb.head == "ssavalue" ||
            is_valid_body_argument(ctx, lb) {
            lb
          } else {
            emit_tmp(ctx, ir, lb)
          }
          let ub_arg = if ub.head == "ssavalue" ||
            is_valid_body_argument(ctx, ub) {
            ub
          } else {
            emit_tmp(ctx, ir, ub)
          }
          tv_args.push(lb_arg)
          tv_args.push(ub_arg)
        }
      }
      _ => ()
    }
    let tv = emit_tmp(ctx, ir, core_call("TypeVar", tv_args))
    // 黄金 IR 中 UnionAll 直接引用 slot；TypeVar 赋值本身是普通语句，
    // 不能使用编号后的 `%₁` 代替 slot。
    ir.statements.push(SyntaxTree::node("=", [tv_slot, tv]))
    let tv_id = slot_id_of(tv_slot)
    ctx.mark_slot_defined(tv_id)
    let tv_binding_id = ctx.binding_id_for_slot(tv_id)
    ctx.bindings.add_assign(tv_binding_id)
    tv_slots.push(tv_slot)
  }
  let base_node = compile_type_expression(base_value, ctx, ir)
  let base_arg = if base_node.head == "ssavalue" ||
    is_valid_body_argument(ctx, base_node) {
    base_node
  } else {
    emit_tmp(ctx, ir, base_node)
  }
  let mut result = base_arg
  for i in 0..<tv_slots.length() {
    let tv_slot = tv_slots[tv_slots.length() - 1 - i]
    result = emit_tmp(ctx, ir, core_call("UnionAll", [tv_slot, result]))
  }
  result
}

///|
fn where_innermost_base(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      where_innermost_base(inner)
    _ => value
  }
}

///|
fn collect_where_specs(
  args : Array[@expr.Value],
  out : Array[@expr.Value],
  recurse_first~ : Bool = true,
) -> Unit {
  if args.is_empty() {
    return
  }
  if !recurse_first {
    for i in 1..<args.length() {
      match args[i] {
        @expr.Value::Expr(head="block", args=inner) =>
          for spec in inner {
            out.push(spec)
          }
        other => out.push(other)
      }
    }
  }
  match args[0] {
    @expr.Value::Expr(head="where", args=inner) =>
      collect_where_specs(inner, out, recurse_first~)
    _ => ()
  }
  if recurse_first {
    for i in 1..<args.length() {
      match args[i] {
        @expr.Value::Expr(head="block", args=inner) =>
          for spec in inner {
            out.push(spec)
          }
        other => out.push(other)
      }
    }
  }
}

///|
/// 生成 `static_eval(...)` 内联的类型表达式，不向 IR 写临时 SSA。
fn compile_static_type_expression(
  value : @expr.Value,
  ctx : LoweringContext,
  any_as_core~ : Bool = false,
) -> SyntaxTree {
  match value {
    @expr.Value::Sym("Any") =>
      if any_as_core || !ctx.in_function_method {
        SyntaxTree::leaf("core", value="Any")
      } else {
        global_node(ctx, "Any")
      }
    @expr.Value::Global(mod=mod_name, name~) =>
      if mod_name == "Core" {
        SyntaxTree::leaf("core", value=name)
      } else if mod_name == "Base" && name == "MacroContext" {
        SyntaxTree::leaf("value", value="Base.MacroContext").with_runtime_value(
          "DataType", "Base.MacroContext",
        )
      } else {
        global_node(
          ctx,
          if mod_name == ctx.module_name || mod_name == "Base" {
            name
          } else {
            mod_name + "." + name
          },
        )
      }
    @expr.Value::Sym(name) =>
      match ctx.typevar_value(name) {
        Some(node) => node
        None => global_node(ctx, name)
      }
    @expr.Value::Expr(head="curly", args=[base, .. type_args]) => {
      let children = [compile_static_type_expression(base, ctx, any_as_core~)]
      for arg in type_args {
        children.push(compile_static_type_expression(arg, ctx, any_as_core~))
      }
      core_call("apply_type", children)
    }
    @expr.Value::Expr(head="...", args=[inner]) =>
      compile_static_type_expression(inner, ctx, any_as_core~)
    _ => SyntaxTree::leaf("value", value=@expr.serialize(value))
  }
}

///|
/// 方法签名中的类型表达式复用已创建的 TypeVar，而不是再次读取全局名。
fn compile_type_expression(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Sym(name) if name == "SyntaxContext" =>
      SyntaxTree::leaf("value", value="SyntaxContext").with_runtime_value(
        "DataType", "SyntaxContext",
      )
    @expr.Value::Global(mod=mod_name, name~) =>
      if mod_name == "Base" && name == "MacroContext" {
        SyntaxTree::leaf("value", value="Base.MacroContext").with_runtime_value(
          "DataType", "Base.MacroContext",
        )
      } else if mod_name == "Core" &&
        (name == "LineNumberNode" || name == "Module") {
        SyntaxTree::leaf("core", value=name)
      } else {
        global_node(
          ctx,
          if mod_name == ctx.module_name {
            name
          } else {
            mod_name + "." + name
          },
        )
      }
    @expr.Value::Sym(name) =>
      if ctx.closure_capture_fields.contains(name) &&
        ctx.closure_capture_fields.get(name).unwrap_or(1) == 1 {
        closure_capture_field_node(name, ctx)
      } else if ctx.slot_type_is_local_value(name) {
        match ctx.lookup_slot(name) {
          Some(id) => ctx.slot_ref(name, id)
          None => SyntaxTree::leaf("core", value="Any")
        }
      } else {
        match ctx.typevar_value(name) {
          Some(node) => node
          None =>
            match compile_value(value, ctx, ir, true, false) {
              Some(node) => node
              None => SyntaxTree::leaf("core", value="Any")
            }
        }
      }
    @expr.Value::Expr(head="ctor_type", args=[@expr.Value::Sym(name)]) => {
      let global = emit_tmp(ctx, ir, global_node(ctx, name))
      emit_tmp(
        ctx,
        ir,
        core_call("apply_type", [SyntaxTree::leaf("core", value="Type"), global]),
      )
    }
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@MIME_str",
      ) => {
      let mime = emit_tmp(
        ctx,
        ir,
        SyntaxTree::leaf("globalref", value="Base.Multimedia.MIME"),
      )
      let mime_type = match macro_payload(macro_args).get(0) {
        Some(@expr.Value::Str(text)) => symbol_node(text)
        _ => SyntaxTree::leaf("core", value="Any")
      }
      emit_tmp(ctx, ir, core_call("apply_type", [mime, mime_type]))
    }
    @expr.Value::Expr(head="where", args~) if args.length() >= 2 =>
      compile_where_expression(args, ctx, ir)
    @expr.Value::Expr(head="curly", args~) if args.length() >= 1 => {
      // `Foo{<:B}` 在 desugaring `expand_curly` 中生成隐式
      // `#T1` TypeVar，并在 apply_type 后包一层 UnionAll。
      let implicit_vars : Array[SyntaxTree] = []
      let implicit_at : Map[Int32, SyntaxTree] = Map([])
      for i in 1..<args.length() {
        match args[i] {
          @expr.Value::Expr(head="<:", args=[bound])
          | @expr.Value::Expr(head=">:", args=[bound]) => {
            let bound_node = compile_type_expression(bound, ctx, ir)
            let bound_arg = if bound_node.head == "ssavalue" ||
              is_valid_body_argument(ctx, bound_node) {
              bound_node
            } else {
              emit_tmp(ctx, ir, bound_node)
            }
            let name = "#T" + (implicit_vars.length() + 1).to_string()
            let tv_args = [symbol_node(name)]
            match args[i] {
              @expr.Value::Expr(head="<:", ..) => tv_args.push(bound_arg)
              _ => {
                tv_args.push(bound_arg)
                tv_args.push(SyntaxTree::leaf("core", value="Any"))
              }
            }
            let tv = emit_tmp(ctx, ir, core_call("TypeVar", tv_args))
            implicit_vars.push(tv)
            implicit_at.set(i, tv)
          }
          _ => ()
        }
      }
      let base_node = compile_type_expression(args[0], ctx, ir)
      let base_arg = if base_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, base_node) {
        base_node
      } else {
        emit_tmp(ctx, ir, base_node)
      }
      let all_type_args = [base_arg]
      for i in 1..<args.length() {
        let mut implicit = false
        match args[i] {
          @expr.Value::Expr(head="<:", args=[_])
          | @expr.Value::Expr(head=">:", args=[_]) => implicit = true
          _ => ()
        }
        if implicit {
          all_type_args.push(
            implicit_at.get(i).unwrap_or(SyntaxTree::leaf("nothing")),
          )
        } else {
          let arg = compile_type_expression(args[i], ctx, ir)
          if ctx.in_typegroup_def && arg.head == "slot" {
            all_type_args.push(emit_tmp(ctx, ir, arg))
          } else if arg.head == "ssavalue" || is_valid_body_argument(ctx, arg) {
            all_type_args.push(arg)
          } else {
            all_type_args.push(emit_tmp(ctx, ir, arg))
          }
        }
      }
      let apply_name = if ctx.in_struct_type_info {
        "apply_type_or_typeapp"
      } else {
        "apply_type"
      }
      let applied = emit_tmp(ctx, ir, core_call(apply_name, all_type_args))
      let mut result = applied
      for tv in implicit_vars.rev() {
        result = emit_tmp(ctx, ir, core_call("UnionAll", [tv, result]))
      }
      result
    }
    _ =>
      match compile_value(value, ctx, ir, true, false) {
        Some(node) => node
        None => SyntaxTree::leaf("core", value="Any")
      }
  }
}
