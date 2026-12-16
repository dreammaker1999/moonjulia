///|
/// ccall/cglobal 的 C 侧调用约定。对应 JuliaLowering `desugaring.jl`
/// 的 `expand_ccall`、`expand_cglobal` 与 `expand_csymbol`。

///|
fn ccall_is_convention(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Sym(name) =>
      name == "cdecl" ||
      name == "stdcall" ||
      name == "fastcall" ||
      name == "thiscall" ||
      name == "llvmcall"
    _ => false
  }
}

///|
fn compile_ccall_symbol(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Quote(name) =>
      match name {
        @expr.Value::Sym(text) => symbol_node(text)
        _ => SyntaxTree::leaf("inert", value=@expr.serialize(name))
      }
    @expr.Value::Expr(head="tuple", args=items) => {
      let tuple_items : Array[SyntaxTree] = []
      for item in items {
        match item {
          @expr.Value::Quote(@expr.Value::Sym(text)) =>
            tuple_items.push(SyntaxTree::leaf("inert", value=text))
          @expr.Value::Sym(name) =>
            match ctx.lookup_slot(name) {
              Some(id) => tuple_items.push(ctx.slot_ref(name, id))
              None => tuple_items.push(global_node(ctx, name))
            }
          _ =>
            tuple_items.push(
              compile_value(item, ctx, ir, true, false).unwrap_or(
                SyntaxTree::leaf("nothing"),
              ),
            )
        }
      }
      SyntaxTree::node("foreignsymbol", [SyntaxTree::node("tuple", tuple_items)])
    }
    _ =>
      compile_value(value, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
  }
}

///|
fn compile_ccall(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  at_ccall~ : Bool = false,
  gc_safe~ : Bool = false,
) -> SyntaxTree? {
  ignore(at_ccall)
  let mut return_index = 2
  let mut convention = SyntaxTree::leaf("symbol", value=":ccall")
  let mut arity = 0
  if at_ccall {
    let convention_text = "(:ccall, 0x0000, " +
      (if gc_safe { "true" } else { "false" }) +
      ")"
    convention = SyntaxTree::leaf("inert", value=convention_text).with_runtime_value(
      "Tuple{Symbol, UInt16, Bool}", convention_text,
    )
    if gc_safe {
      arity = 1
    }
  }
  if args.length() > 2 && ccall_is_convention(args[2]) {
    return_index = 3
    let name = match args[2] {
      @expr.Value::Sym(text) => text
      _ => "ccall"
    }
    convention = symbol_node(name)
  }
  if args.length() < return_index + 2 {
    return compile_call(args, ctx, ir, needs_value, in_tail_pos)
  }
  let return_type = args[return_index]
  let arg_types = match args[return_index + 1] {
    @expr.Value::Expr(head="tuple", args=types) => types
    _ => return compile_call(args, ctx, ir, needs_value, in_tail_pos)
  }
  let call_args = args[return_index + 2:]
  let fixed_types : Array[@expr.Value] = []
  let mut vararg_type : @expr.Value? = None
  for arg_type in arg_types {
    match arg_type {
      @expr.Value::Expr(head="...", args=[inner]) => vararg_type = Some(inner)
      _ => fixed_types.push(arg_type)
    }
  }
  if vararg_type.is_none() && call_args.length() > fixed_types.length() {
    return compile_call(args, ctx, ir, needs_value, in_tail_pos)
  }
  if call_args.length() < fixed_types.length() {
    return compile_call(args, ctx, ir, needs_value, in_tail_pos)
  }
  let expanded_types : Array[@expr.Value] = []
  for arg_type in fixed_types {
    expanded_types.push(arg_type)
  }
  for i in fixed_types.length()..<call_args.length() {
    match vararg_type {
      Some(ty) => expanded_types.push(ty)
      None => ()
    }
  }
  let type_nodes : Array[SyntaxTree] = []
  let raw_any : Array[Bool] = []
  for arg_type in expanded_types {
    let ty_node = match arg_type {
      @expr.Value::Sym("Any") =>
        emit_tmp(ctx, ir, SyntaxTree::leaf("core", value="Any"))
      _ => {
        let compiled = compile_type_expression(arg_type, ctx, ir)
        if compiled.head == "ssavalue" || is_valid_body_argument(ctx, compiled) {
          compiled
        } else {
          emit_tmp(ctx, ir, compiled)
        }
      }
    }
    type_nodes.push(ty_node)
    raw_any.push(
      match arg_type {
        @expr.Value::Sym("Any") => true
        _ => false
      },
    )
  }
  let cconverted : Array[SyntaxTree] = []
  for i in 0..<call_args.length() {
    let arg = call_args[i]
    let compiled = compile_value(arg, ctx, ir, true, false).unwrap_or(
      SyntaxTree::leaf("nothing"),
    )
    if i < raw_any.length() && raw_any[i] {
      // `Any` 参数无需转换；全局引用先物化，slot/字面量直接传递。
      if compiled.head == "globalref" {
        cconverted.push(emit_tmp(ctx, ir, compiled))
      } else {
        cconverted.push(compiled)
      }
    } else {
      let type_node = type_nodes[i]
      let arg_node = if is_valid_body_argument(ctx, compiled) &&
        call_arg_is_const_read(ctx, compiled, all_simple=false) {
        compiled
      } else {
        emit_tmp(ctx, ir, compiled)
      }
      cconverted.push(
        emit_tmp(ctx, ir, top_call("cconvert", [type_node, arg_node])),
      )
    }
  }
  let function_node = match args[1] {
    @expr.Value::Quote(_) | @expr.Value::Expr(head="tuple", ..) =>
      compile_ccall_symbol(args[1], ctx, ir)
    _ => {
      let node = compile_ccall_symbol(args[1], ctx, ir)
      if node.head == "globalref" || node.head == "slot" {
        emit_tmp(ctx, ir, node)
      } else {
        node
      }
    }
  }
  // desugaring 先把所有 cconvert 写入语句，再把 unsafe_convert 作为
  // foreigncall 参数线性化；不能在同一循环里交错发出两组调用。
  let unsafe_calls : Array[SyntaxTree?] = []
  for i in 0..<call_args.length() {
    if i < raw_any.length() && raw_any[i] {
      unsafe_calls.push(None)
    } else {
      unsafe_calls.push(
        Some(top_call("unsafe_convert", [type_nodes[i], cconverted[i]])),
      )
    }
  }
  let unsafe_args : Array[SyntaxTree] = []
  for i in 0..<unsafe_calls.length() {
    match unsafe_calls[i] {
      None => unsafe_args.push(cconverted[i])
      Some(call) => unsafe_args.push(emit_tmp(ctx, ir, call))
    }
  }
  let expanded_type_nodes : Array[SyntaxTree] = []
  for ty in expanded_types {
    expanded_type_nodes.push(
      compile_static_type_expression(ty, ctx, any_as_core=true),
    )
  }
  let foreign_args = [
    function_node,
    SyntaxTree::node("static_eval", [
      compile_static_type_expression(return_type, ctx),
    ]),
    SyntaxTree::node("static_eval", [core_call("svec", expanded_type_nodes)]),
    SyntaxTree::leaf(
      "value",
      value=if vararg_type.is_some() {
        fixed_types.length().to_string()
      } else {
        arity.to_string()
      },
    ),
    convention,
  ]
  for arg in unsafe_args {
    foreign_args.push(arg)
  }
  for i in 0..<cconverted.length() {
    if !(i < raw_any.length() && raw_any[i]) {
      foreign_args.push(cconverted[i])
    }
  }
  finish_value_expression(
    SyntaxTree::node("foreigncall", foreign_args),
    ctx,
    ir,
    needs_value,
    in_tail_pos,
  )
}

///|
fn compile_cfunction(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let callable = args[2]
  let closed_over = match callable {
    @expr.Value::Expr(head="$", ..) => true
    _ => false
  }
  let callable_node = match callable {
    @expr.Value::Expr(head="$", args=[inner]) =>
      compile_value(inner, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
    _ => compile_type_expression(callable, ctx, ir)
  }
  let callable_arg = if closed_over {
    if callable_node.head == "ssavalue" ||
      is_valid_body_argument(ctx, callable_node) {
      callable_node
    } else {
      emit_tmp(ctx, ir, callable_node)
    }
  } else {
    callable_node
  }
  let return_type = compile_type_expression(args[3], ctx, ir)
  let arg_types = match args[4] {
    @expr.Value::Expr(head="tuple", args=types) => types
    _ => []
  }
  let type_nodes : Array[SyntaxTree] = []
  for ty in arg_types {
    type_nodes.push(compile_type_expression(ty, ctx, ir))
  }
  let result = SyntaxTree::node("cfunction", [
    if closed_over {
      SyntaxTree::leaf("globalref", value="Base.CFunction").with_runtime_value(
        "DataType", "Base.CFunction",
      )
    } else {
      SyntaxTree::leaf("value", value="Ptr{Nothing}").with_runtime_value(
        "DataType", "Ptr{Nothing}",
      )
    },
    if closed_over {
      callable_arg
    } else {
      SyntaxTree::node("static_eval", [callable_arg])
    },
    SyntaxTree::node("static_eval", [return_type]),
    SyntaxTree::node("static_eval", [core_call("svec", type_nodes)]),
    SyntaxTree::leaf("symbol", value=":ccall"),
  ])
  finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_at_ccall(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let mut signature = args[2]
  let mut gc_safe = false
  // `gc_safe=true` 目前由 parser 作为独立 kw 参数放在签名前。
  if args.length() >= 4 {
    match args[2] {
      @expr.Value::Expr(head="=", args=[@expr.Value::Sym("gc_safe"), value]) => {
        gc_safe = match value {
          @expr.Value::Bool(true) => true
          _ => false
        }
        signature = args[3]
      }
      _ => ()
    }
  }
  let (call_sig, return_type) = match signature {
    @expr.Value::Expr(head="::", args=[inner, ty]) => (inner, ty)
    _ => (signature, @expr.Value::Sym("Any"))
  }
  let (name, params) = match call_sig {
    @expr.Value::Expr(head="call", args=call_args_all) if !call_args_all.is_empty() =>
      (call_args_all[0], call_args_all[1:].to_owned())
    _ => (@expr.Value::Sym("ccall"), [])
  }
  let arg_types : Array[@expr.Value] = []
  let call_args : Array[@expr.Value] = []
  for param in params {
    match param {
      @expr.Value::Expr(head="parameters", ..) => ()
      @expr.Value::Expr(head="::", args=[arg, ty]) => {
        arg_types.push(ty)
        call_args.push(arg)
      }
      _ => {
        arg_types.push(@expr.Value::Sym("Any"))
        call_args.push(param)
      }
    }
  }
  for param in params {
    match param {
      @expr.Value::Expr(head="parameters", args=kw_params) =>
        for kw_param in kw_params {
          match kw_param {
            @expr.Value::Expr(head="::", args=[arg, ty]) => {
              arg_types.push(ty)
              call_args.push(arg)
            }
            _ => {
              arg_types.push(@expr.Value::Sym("Any"))
              call_args.push(kw_param)
            }
          }
        }
      _ => ()
    }
  }
  let lowered_args = [
    @expr.Value::Sym("ccall"),
    @expr.Value::Expr(head="tuple", args=[@expr.Value::Quote(name)]),
    return_type,
    @expr.Value::Expr(head="tuple", args=arg_types),
  ]
  for arg in call_args {
    lowered_args.push(arg)
  }
  ignore(gc_safe)
  compile_ccall(
    lowered_args,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    at_ccall=true,
    gc_safe~,
  )
}

///|
fn compile_gc_preserve(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let preserved : Array[SyntaxTree] = []
  let mut body_index = args.length()
  for i in 2..<args.length() {
    match args[i] {
      @expr.Value::Expr(head="block", ..) => body_index = i
      _ => {
        let node = compile_value(args[i], ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
        if node.head == "globalref" || node.head == "slot" {
          preserved.push(emit_tmp(ctx, ir, node))
        } else {
          preserved.push(node)
        }
      }
    }
  }
  let token = emit_tmp(
    ctx,
    ir,
    SyntaxTree::node("gc_preserve_begin", preserved),
  )
  let body = if body_index < args.length() {
    args[body_index]
  } else {
    @expr.Value::Nothing
  }
  let result = compile_value(body, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let result_arg = if result.head == "ssavalue" ||
    is_valid_body_argument(ctx, result) {
    result
  } else {
    emit_tmp(ctx, ir, result)
  }
  ir.statements.push(SyntaxTree::node("gc_preserve_end", [token]))
  if in_tail_pos {
    emit_return_value(ctx, ir, result_arg)
    None
  } else if needs_value {
    Some(result_arg)
  } else {
    None
  }
}

///|
fn compile_cglobal(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let with_type = args.length() >= 3
  let ptr_type = if with_type {
    let type_node = compile_type_expression(args[2], ctx, ir)
    let type_arg = if type_node.head == "ssavalue" ||
      is_valid_body_argument(ctx, type_node) {
      type_node
    } else {
      emit_tmp(ctx, ir, type_node)
    }
    Some(
      emit_tmp(
        ctx,
        ir,
        core_call("apply_type", [SyntaxTree::leaf("top", value="Ptr"), type_arg]),
      ),
    )
  } else {
    None
  }
  let symbol = match args.get(1) {
    Some(value) => {
      let node = compile_ccall_symbol(value, ctx, ir)
      if node.head == "call" || node.head == "globalref" || node.head == "slot" {
        emit_tmp(ctx, ir, node)
      } else {
        node
      }
    }
    None => SyntaxTree::leaf("nothing")
  }
  let foreign = match ptr_type {
    Some(ptr) => {
      let global = emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("foreignglobal", [symbol]),
      )
      finish_value_expression(
        top_call("bitcast", [ptr, global]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
    }
    None =>
      finish_value_expression(
        SyntaxTree::node("foreignglobal", [symbol]),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
      )
  }
  foreign
}
