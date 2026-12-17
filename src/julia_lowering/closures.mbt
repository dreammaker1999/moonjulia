///|
/// 局部闭包创建。对应 JuliaLowering `closure_conversion.jl` 的
/// eval_closure_type + new + method 定义序列。当前先处理无捕获与
/// 可静态判定的捕获字段；捕获变量的 Box/remap 由上下文逐步补齐。

///|
let local_closure_counts : Map[String, Int32] = Map([])

///|
fn next_anonymous_closure_name(ctx : LoweringContext) -> String {
  ignore(ctx)
  let first = module_unique_counter()
  let second = module_unique_counter()
  "#" + first.to_string() + "#" + second.to_string()
}

///|
fn module_unique_counter() -> Int32 {
  let value = generator_closure_counter.val + 1
  generator_closure_counter.val = value
  value
}

///|
fn next_arrow_closure_type_name(ctx : LoweringContext) -> String {
  if !ctx.in_function_method {
    return next_anonymous_closure_name(ctx)
  }
  let parent = ctx.function_name
  let id = local_closure_counts.get(parent).unwrap_or(0)
  local_closure_counts.set(parent, id + 2)
  "#" +
  parent +
  "##" +
  id.to_string() +
  "#" +
  parent +
  "##" +
  (id + 1).to_string()
}

///|
fn next_named_closure_type_name(name : String, ctx : LoweringContext) -> String {
  let parent = closure_name_root(ctx, fallback=name)
  let id = local_closure_counts.get(parent).unwrap_or(0)
  local_closure_counts.set(parent, id + 1)
  "#" + name + "#" + parent + "##" + id.to_string()
}

///|
/// JuliaLowering 的闭包类型名使用整个嵌套栈最外层的函数名作为计数器键，
/// 例如 `f(g(h))` 中的 h 为 `#h#f##N`，而不是 `#h#g...`。
fn closure_name_root(ctx : LoweringContext, fallback~ : String) -> String {
  let mut result = if ctx.function_name.length() > 0 {
    ctx.function_name
  } else {
    fallback
  }
  let mut current = ctx
  let mut depth = 0
  while depth < 32 {
    match current.outer_ctx {
      Some(outer) => {
        if outer.function_name.length() > 0 {
          result = outer.function_name
        }
        current = outer
      }
      None => break
    }
    depth += 1
  }
  result
}

///|
fn compile_anonymous_function(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let sig = normalize_anonymous_signature(sig, "#anon#", ctx)
  let type_name = next_arrow_closure_type_name(ctx)
  if !keyword_parameters(sig).is_empty() {
    return compile_anonymous_keyword_function(
      type_name, sig, body, source, "#anon#", ctx, ir, needs_value, in_tail_pos,
    )
  }
  if !optional_parameters(sig).is_empty() {
    return compile_anonymous_optional_function(
      type_name, sig, body, source, ctx, ir, needs_value, in_tail_pos,
    )
  }
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  declare_anonymous_closure_slot("#anon#", ctx)
  compile_closure_instance(
    type_name,
    sig,
    body,
    source,
    "#anon#",
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    capture_names~,
  )
}

///|
fn compile_anonymous_keyword_function(
  type_name : String,
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  slot_name : String,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let kws = keyword_parameters(sig)
  let pos_sig = signature_without_keywords(sig)
  let optional = optional_parameters(pos_sig)
  let body_name = "#" + slot_name + "#kw_body#" + "1"
  // 与 keywords_method_def_expr 一致：kw_body 全局名先于闭包类型声明。
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("define_method", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(body_name),
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let shared_typevars = compile_method_typevars(
    pos_sig,
    ctx,
    ir,
    only_retained=true,
  )
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  declare_anonymous_closure_slot(slot_name, ctx)
  let closure_params = emit_tmp(ctx, ir, core_call("svec", []))
  let field_names = emit_tmp(ctx, ir, core_call("svec", []))
  let field_boxes = emit_tmp(ctx, ir, core_call("svec", []))
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("eval_closure_type", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(type_name),
        closure_params,
        field_names,
        field_boxes,
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let type_ref = SyntaxTree::leaf("globalref", value=type_name)
  let type_ssa = emit_tmp(ctx, ir, type_ref)
  let instance = emit_tmp(ctx, ir, SyntaxTree::node("new", [type_ssa]))
  let body_sig = keyword_body_signature(sig, body_name, kws)
  ignore(
    compile_single_method(
      body_sig,
      body,
      source,
      ctx,
      ir,
      false,
      false,
      true,
      None,
      false,
      closure_type=Some(type_name),
      outer_ctx=Some(ctx),
      closure_capture_names=capture_names,
      extra_meta=[keyword_nkw_meta(kws.length())],
      is_keyword_body=true,
      keyword_original_name=body_name,
      keyword_body_name=Some(body_name),
      keyword_body_self_type=Some(type_name),
      kwcall_closure_type=Some(type_name),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  compile_nokw_methods(
    pos_sig,
    body,
    source,
    kws,
    body_name,
    optional,
    shared_typevars,
    ctx,
    ir,
    closure_outer_type=type_name,
  )
  let id = ctx.lookup_slot(slot_name).unwrap_or(1)
  let slot = ctx.slot_ref(slot_name, id)
  ir.statements.push(SyntaxTree::node("=", [slot, instance]))
  ctx.mark_slot_defined(id)
  compile_kwcall_methods(
    pos_sig,
    body,
    source,
    kws,
    body_name,
    optional,
    shared_typevars,
    keyword_defaults_depend_on_names(kws),
    ctx,
    ir,
    closure_outer_type=type_name,
  )
  if in_tail_pos {
    emit_return_value(ctx, ir, slot)
    None
  } else if needs_value {
    Some(slot)
  } else {
    None
  }
}

///|
fn compile_anonymous_optional_function(
  type_name : String,
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let params = positional_parameters(sig)
  let optional = optional_parameters(sig)
  let full_params : Array[@expr.Value] = []
  for param in params {
    full_params.push(optional_family_parameter(param))
  }
  let full_sig = map_signature_parameters(sig, full_params)
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  declare_anonymous_closure_slot("#anon#", ctx)
  let full_method_ir = LinearIR::new()
  let instance = compile_closure_instance(
    type_name,
    full_sig,
    body,
    source,
    "#anon#",
    ctx,
    ir,
    false,
    false,
    capture_names~,
    defer_slot_assignment=true,
    defer_method_ir=Some(full_method_ir),
  )
  let callee = @expr.Value::Sym("#self#")
  for opt_index in 0..<optional.length() {
    let count = optional[opt_index]
    let wrapper_params : Array[@expr.Value] = []
    for i in 0..<count {
      wrapper_params.push(parameter_without_default(full_params[i]))
    }
    let default = parameter_default(full_params[count]).unwrap_or(
      @expr.Value::Nothing,
    )
    let call_args : Array[@expr.Value] = [callee]
    for param in wrapper_params {
      call_args.push(parameter_passthrough(param))
    }
    call_args.push(default)
    let wrapper_body = @expr.Value::Expr(head="block", args=[
      @expr.Value::Expr(head="call", args=call_args),
    ])
    let wrapper_sig = replace_call_parameters(
      sig,
      @expr.Value::Sym(type_name),
      wrapper_params,
    )
    ignore(
      compile_single_method(
        wrapper_sig,
        wrapper_body,
        source,
        ctx,
        ir,
        false,
        false,
        true,
        None,
        false,
        closure_type=Some(type_name),
        outer_ctx=Some(ctx),
        closure_capture_names=capture_names,
      ),
    )
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  append_linear_ir(ir, full_method_ir)
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let id = ctx.lookup_slot("#anon#").unwrap_or(1)
  let slot = ctx.slot_ref("#anon#", id)
  ir.statements.push(
    SyntaxTree::node("=", [
      slot,
      instance.unwrap_or(SyntaxTree::leaf("nothing")),
    ]),
  )
  ctx.mark_slot_defined(id)
  if in_tail_pos {
    emit_return_value(ctx, ir, slot)
    None
  } else if needs_value {
    Some(slot)
  } else {
    None
  }
}

///|
fn compile_arrow_function(
  param : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  source_location_override~ : Int32? = None,
) -> SyntaxTree? {
  let sig = match param {
    @expr.Value::Expr(head="block" | "tuple", ..) =>
      normalize_anonymous_signature(param, "#->#", ctx)
    _ => arrow_parameter_signature(param, "#->#")
  }
  let type_name = next_arrow_closure_type_name(ctx)
  if !keyword_parameters(sig).is_empty() {
    return compile_anonymous_keyword_function(
      type_name, sig, body, source, "#->#", ctx, ir, needs_value, in_tail_pos,
    )
  }
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  declare_anonymous_closure_slot("#->#", ctx)
  compile_closure_instance(
    type_name,
    sig,
    body,
    source,
    "#->#",
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    capture_names~,
    source_location_override~,
  )
}

///|
/// 箭头参数中的 `;` 被 parser 保留为 Line；同一行内位于参数之间的
/// 分号会形成额外的 Line 节点，据此把后续参数移入 `parameters`。
fn normalize_anonymous_signature(
  sig : @expr.Value,
  callee : String,
  ctx : LoweringContext,
) -> @expr.Value {
  let items : Array[@expr.Value] = []
  match sig {
    @expr.Value::Expr(head="tuple" | "block", args=children) =>
      for child in children {
        items.push(child)
      }
    _ => items.push(sig)
  }
  let keyword_start = anonymous_semicolon_parameter_index(ctx.source_text)
  let positional : Array[@expr.Value] = []
  let keywords : Array[@expr.Value] = []
  let mut value_index = 0
  for item in items {
    match item {
      @expr.Value::Line(..) => ()
      @expr.Value::Expr(head="parameters", args=kws) =>
        for kw in kws {
          keywords.push(kw)
        }
      _ => {
        if keyword_start >= 0 && value_index >= keyword_start {
          keywords.push(item)
        } else {
          positional.push(item)
        }
        value_index += 1
      }
    }
  }
  let params : Array[@expr.Value] = []
  for param in positional {
    params.push(param)
  }
  if !keywords.is_empty() {
    params.push(@expr.Value::Expr(head="parameters", args=keywords))
  }
  @expr.Value::Expr(head="call", args=[@expr.Value::Sym(callee), ..params])
}

///|
/// 返回箭头参数列表中第一个分号后的参数下标；没有分号时为 -1。
/// 只扫描最外层括号内的逗号，忽略嵌套括号、字符串与注释。
fn anonymous_semicolon_parameter_index(source : String) -> Int32 {
  // `do` 块的参数不是括号签名；源码前面的 `f(...)` 不能当作它的参数列表。
  if !source.contains("->") {
    return -1
  }
  let mut started = false
  let mut depth = 0
  let mut positional_count = 0
  let mut segment_has_content = false
  let mut quote : Char? = None
  let mut escaped = false
  let mut comment = false
  for c in source {
    if comment {
      if c == '\n' {
        comment = false
      }
      continue
    }
    if escaped {
      escaped = false
      continue
    }
    if c == '\\' && quote is Some('"') {
      escaped = true
      continue
    }
    match quote {
      Some(q) if c == q => quote = None
      Some(_) => ()
      None =>
        match c {
          '#' => comment = true
          '"' | '\'' | '`' => quote = Some(c)
          '(' => {
            if !started {
              started = true
              depth = 1
            } else {
              depth += 1
            }
            if depth > 1 {
              segment_has_content = true
            }
          }
          ')' if started => {
            depth -= 1
            if depth == 0 {
              return -1
            }
            segment_has_content = true
          }
          ',' if started && depth == 1 => {
            if segment_has_content {
              positional_count += 1
            }
            segment_has_content = false
          }
          ';' if started && depth == 1 => {
            if segment_has_content {
              positional_count += 1
            }
            return positional_count
          }
          _ if started && depth == 1 && !c.is_whitespace() =>
            segment_has_content = true
          _ => ()
        }
    }
  }
  -1
}

///|
fn arrow_parameter_signature(param : @expr.Value, name : String) -> @expr.Value {
  match param {
    @expr.Value::Expr(head="where", args=[inner, .. specs]) =>
      @expr.Value::Expr(
        head="where",
        args=[arrow_parameter_signature(inner, name), ..specs],
      )
    _ => @expr.Value::Expr(head="call", args=[@expr.Value::Sym(name), param])
  }
}

///|
/// 创建闭包类型和实例，并定义调用方法。`slot_name` 为空时不建立
/// 具名局部（匿名函数仍用 #->#/#anon# 保存实例）。
fn compile_closure_instance(
  type_name : String,
  raw_sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  slot_name : String,
  ctx : LoweringContext,
  ir : LinearIR,
  _needs_value : Bool,
  in_tail_pos : Bool,
  capture_names~ : Array[String],
  define_method~ : Bool = true,
  is_keyword_body_closure~ : Bool = false,
  keyword_outer_type_name~ : String = "",
  defer_slot_assignment~ : Bool = false,
  defer_method_ir~ : LinearIR? = None,
  method_extra_meta~ : Array[SyntaxTree] = [],
  source_location_override~ : Int32? = None,
) -> SyntaxTree? {
  let captured_sparams = closure_captured_sparams(body, ctx)
  capture_names.sort_by(fn(a, b) { a.compare(b) })
  let field_syms : Array[SyntaxTree] = []
  let field_is_boxed : Array[SyntaxTree] = []
  let mut has_boxed_capture = false
  for name in capture_names {
    field_syms.push(symbol_node(name))
    let boxed = closure_capture_needs_box(name, body, ctx)
    if boxed {
      has_boxed_capture = true
    }
    field_is_boxed.push(
      SyntaxTree::leaf("value", value=if boxed { "true" } else { "false" }),
    )
  }
  let definition_ctx = match ctx.generator_lift_ctx {
    Some(outer) if ctx.in_function_method => outer
    _ => ctx
  }
  let definition_ir = if ctx.in_function_method {
    match ctx.generator_lift_ir {
      Some(outer_ir) => outer_ir
      None => ir
    }
  } else {
    match ctx.loop_definition_ir {
      Some(lifted_ir) => lifted_ir
      None => ir
    }
  }
  let closure_param_syms : Array[SyntaxTree] = []
  for sp in captured_sparams {
    closure_param_syms.push(symbol_node(sp))
  }
  let closure_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", closure_param_syms),
  )
  let closure_field_types = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", field_syms),
  )
  let closure_type_params = emit_tmp(
    definition_ctx,
    definition_ir,
    core_call("svec", field_is_boxed),
  )
  ignore(
    emit_tmp(
      definition_ctx,
      definition_ir,
      core_call("eval_closure_type", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(type_name),
        closure_params,
        closure_field_types,
        closure_type_params,
      ]),
    ),
  )
  definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
  if ctx.loop_definition_ir is Some(_) {
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  let type_ref = SyntaxTree::leaf("globalref", value=type_name)
  let type_ssa = emit_tmp(ctx, ir, type_ref)
  let mut closure_type = type_ssa
  let type_args : Array[SyntaxTree] = []
  for sp in captured_sparams {
    let index = ctx.static_parameters.get(sp).unwrap_or(1)
    let sp_node = SyntaxTree::leaf("static_parameter", value=index.to_string())
    type_args.push(emit_tmp(ctx, ir, sp_node))
  }
  let capture_slots : Array[SyntaxTree] = []
  let capture_force_tmp : Array[Bool] = []
  for name in capture_names {
    match ctx.lookup_slot(name) {
      Some(id) => {
        let slot = ctx.slot_ref(name, id)
        ctx.mark_compiler_slot_read(id)
        let is_boxed = closure_capture_needs_box(name, body, ctx)
        let remapped_arg = ctx.slot_is_remapped_argument
          .get(id)
          .unwrap_or(false)
        capture_slots.push(slot)
        capture_force_tmp.push(
          is_boxed || remapped_arg || !is_valid_body_argument(ctx, slot),
        )
        if !is_boxed {
          let reassigned = ctx.slot_assignment_count.get(id).unwrap_or(0) > 1 ||
            (
              ctx.slot_argument.get(id).unwrap_or(false) &&
              ctx.slot_assignment_count.get(id).unwrap_or(0) > 0
            )
          let captured_value = if reassigned ||
            !is_valid_body_argument(ctx, slot) {
            emit_tmp(ctx, ir, slot)
          } else {
            slot
          }
          type_args.push(
            emit_tmp(
              ctx,
              ir,
              core_call("_typeof_captured_variable", [captured_value]),
            ),
          )
        }
      }
      None if ctx.closure_capture_fields.contains(name) => {
        // 从当前闭包 self 的字段读取更外层捕获；不要回退到全局变量。
        let field = closure_capture_field_node(name, ctx)
        let is_boxed = closure_capture_needs_box(name, body, ctx)
        capture_slots.push(field)
        capture_force_tmp.push(is_boxed)
        if !is_boxed {
          let captured_value = emit_tmp(ctx, ir, field)
          type_args.push(
            emit_tmp(
              ctx,
              ir,
              core_call("_typeof_captured_variable", [captured_value]),
            ),
          )
        }
      }
      None => ()
    }
  }
  if !type_args.is_empty() {
    closure_type = emit_tmp(
      ctx,
      ir,
      core_call("apply_type", [closure_type, ..type_args]),
    )
  }
  // `new` 的参数在 apply_type 之后独立求值；复杂的字段访问会出现两次，
  // 分别用于 `_typeof_captured_variable` 和实际初始化。
  let init_slots : Array[SyntaxTree] = []
  for i in 0..<capture_slots.length() {
    let captured = capture_slots[i]
    if capture_force_tmp[i] || !is_valid_body_argument(ctx, captured) {
      init_slots.push(emit_tmp(ctx, ir, captured))
    } else {
      init_slots.push(captured)
    }
  }
  let init_args : Array[SyntaxTree] = [closure_type, ..init_slots]
  let instance = emit_tmp(ctx, ir, SyntaxTree::node("new", init_args))

  let call_params : Array[@expr.Value] = []
  match raw_sig {
    @expr.Value::Expr(head="call", args=all_args) if all_args.length() >= 1 => {
      let mut i = 1
      while i < all_args.length() {
        call_params.push(all_args[i])
        i += 1
      }
    }
    @expr.Value::Expr(head="tuple" | "block", args=items) =>
      for param in items {
        call_params.push(param)
      }
    _ => call_params.push(raw_sig)
  }
  let sig = match raw_sig {
    @expr.Value::Expr(head="where", ..) =>
      replace_closure_signature_callee(raw_sig, type_name)
    _ =>
      @expr.Value::Expr(
        head="call",
        args=[@expr.Value::Sym(type_name), ..call_params],
      )
  }
  let method_signature_type = if captured_sparams.is_empty() {
    None
  } else {
    let base = emit_tmp(definition_ctx, definition_ir, type_ref)
    let mut signature_type = base
    for sp in captured_sparams {
      let sp_node = match definition_ctx.typevar_value(sp) {
        Some(node) => node
        None => SyntaxTree::leaf("static_parameter", value="1")
      }
      signature_type = emit_tmp(
        definition_ctx,
        definition_ir,
        core_call("apply_type", [signature_type, sp_node]),
      )
    }
    Some(signature_type)
  }
  if define_method {
    let target_ctx = definition_ctx
    let target_ir = match defer_method_ir {
      Some(deferred) => deferred
      None => definition_ir
    }
    let method_result = compile_single_method(
      sig,
      body,
      source,
      target_ctx,
      target_ir,
      false,
      false,
      true,
      None,
      false,
      closure_type=Some(type_name),
      outer_ctx=Some(ctx),
      closure_capture_names=capture_names,
      closure_capture_sparams=captured_sparams,
      closure_signature_type=method_signature_type,
      captured_boxes=has_boxed_capture,
      is_keyword_body=is_keyword_body_closure,
      keyword_original_name=if is_keyword_body_closure { slot_name } else { "" },
      keyword_body_name=if is_keyword_body_closure {
        Some(slot_name)
      } else {
        None
      },
      keyword_body_self_type=if is_keyword_body_closure {
        Some(type_name)
      } else {
        None
      },
      keyword_original_self_type=if keyword_outer_type_name.is_empty() {
        None
      } else {
        Some(keyword_outer_type_name)
      },
      keyword_body_ref_name=if keyword_outer_type_name.is_empty() {
        None
      } else {
        Some(keyword_outer_type_name)
      },
      extra_meta=method_extra_meta,
      source_location=source_location_override,
    )
    if defer_method_ir is None {
      definition_ir.statements.push(SyntaxTree::leaf("latestworld"))
    }
    ignore(method_result)
  }
  if slot_name.length() > 0 {
    let id = match ctx.lookup_slot(slot_name) {
      Some(existing) => existing
      None => ctx.declare_slot(slot_name, always_defined=true, fresh=true)
    }
    let slot = ctx.slot_ref(slot_name, id)
    if defer_slot_assignment {
      return Some(instance)
    }
    let boxed_name = ctx.closure_boxed_ids.get(id).unwrap_or(false)
    let preinitialized_box = boxed_name &&
      ctx.slot_assignment_count.get(id).unwrap_or(0) > 0
    if boxed_name {
      let instance_tmp = emit_tmp(ctx, ir, instance)
      if !preinitialized_box {
        ir.statements.push(SyntaxTree::node("=", [slot, core_call("Box", [])]))
      }
      let box_tmp = emit_tmp(ctx, ir, slot)
      ir.statements.push(
        core_call("setfield!", [box_tmp, symbol_node("contents"), instance_tmp]),
      )
    } else {
      ir.statements.push(SyntaxTree::node("=", [slot, instance]))
    }
    ctx.mark_slot_defined(id)
    ctx.mark_slot_read(id)
    if in_tail_pos {
      if boxed_name {
        let box_tmp = emit_tmp(ctx, ir, slot)
        emit_return_value(
          ctx,
          ir,
          compile_boxed_slot_read(slot_name, box_tmp, ctx, ir),
        )
      } else {
        emit_return_value(ctx, ir, slot)
      }
      return None
    } else {
      return Some(slot)
    }
  }
  if in_tail_pos {
    emit_return_value(ctx, ir, instance)
    None
  } else {
    Some(instance)
  }
}

///|
fn replace_closure_signature_callee(
  sig : @expr.Value,
  type_name : String,
) -> @expr.Value {
  match sig {
    @expr.Value::Expr(head="where", args=[inner, .. specs]) =>
      @expr.Value::Expr(
        head="where",
        args=[replace_closure_signature_callee(inner, type_name), ..specs],
      )
    @expr.Value::Expr(head="call", args=[_, .. params]) =>
      @expr.Value::Expr(
        head="call",
        args=[@expr.Value::Sym(type_name), ..params],
      )
    _ => sig
  }
}

///|
fn append_linear_ir(target : LinearIR, source : LinearIR) -> Unit {
  for stmt in source.statements {
    target.statements.push(stmt)
  }
  if source.slot_header.length() > 0 {
    target.slot_header = source.slot_header
  }
}

///|
fn compile_do_block(
  call_expr : @expr.Value,
  closure_expr : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let (param, body) = match closure_expr {
    @expr.Value::Expr(head="->", args=[param, body]) => (param, body)
    _ => (@expr.Value::Nothing, @expr.Value::Nothing)
  }
  // 与 remove_argument_side_effects 一致：被调用函数和普通位置参数
  // 在闭包创建前求值；此处先冻结 callee，避免它出现在闭包定义之后。
  let has_keyword_do = match call_expr {
    @expr.Value::Expr(head="call", args=call_args) =>
      call_args.any(fn(arg) -> Bool {
        arg is @expr.Value::Expr(head="parameters", ..)
      })
    _ => false
  }
  let frozen_callee = if has_keyword_do {
    None
  } else {
    match call_expr {
      @expr.Value::Expr(head="call", args=call_args) if !call_args.is_empty() =>
        match compile_value(call_args[0], ctx, ir, true, false) {
          Some(node) =>
            if node.head == "globalref" || node.head == "slot" {
              Some(emit_tmp(ctx, ir, node))
            } else {
              Some(node)
            }
          None => None
        }
      _ => None
    }
  }
  let body_line = source_line(body)
  let closure_source_line = if body_line > 1 { body_line - 1 } else { 1 }
  let closure = compile_arrow_function(
    param,
    body,
    call_expr,
    ctx,
    ir,
    false,
    false,
    source_location_override=Some(closure_source_line),
  )
  match call_expr {
    @expr.Value::Expr(head="call", args~) => {
      let closure_node = closure.unwrap_or(SyntaxTree::leaf("nothing"))
      let kw_names : Array[String] = []
      let kw_values : Array[@expr.Value] = []
      for arg in args {
        match arg {
          @expr.Value::Expr(head="parameters", args=params) =>
            for param in params {
              match param {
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
          _ => ()
        }
      }
      if !kw_names.is_empty() {
        let closure_arg = emit_tmp(ctx, ir, closure_node)
        let nt = make_named_tuple(kw_names, kw_values, ctx, ir)
        let positional_args : Array[@expr.Value] = [args[0]]
        let mut arg_index = 1
        while arg_index < args.length() {
          match args[arg_index] {
            @expr.Value::Expr(head="parameters", ..) => ()
            arg => positional_args.push(arg)
          }
          arg_index += 1
        }
        let compiled = compile_args(
          positional_args,
          ctx,
          ir,
          first_positional_override=Some(closure_arg),
        )
        let call = core_call("kwcall", [nt, ..compiled])
        finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
      } else {
        let call_nodes : Array[SyntaxTree] = []
        match frozen_callee {
          Some(callee) => call_nodes.push(callee)
          None => ()
        }
        let remaining_args : Array[@expr.Value] = if args.length() > 1 {
          args[1:].to_owned()
        } else {
          []
        }
        if closure_node.head == "ssavalue" ||
          is_valid_body_argument(ctx, closure_node) {
          call_nodes.push(closure_node)
        } else {
          call_nodes.push(emit_tmp(ctx, ir, closure_node))
        }
        for arg in remaining_args {
          match arg {
            @expr.Value::Expr(head="parameters", ..) => ()
            _ => {
              let node = compile_value(arg, ctx, ir, true, false).unwrap_or(
                SyntaxTree::leaf("nothing"),
              )
              if node.head == "ssavalue" || is_valid_body_argument(ctx, node) {
                call_nodes.push(node)
              } else {
                call_nodes.push(emit_tmp(ctx, ir, node))
              }
            }
          }
        }
        finish_value_expression(
          SyntaxTree::node("call", call_nodes),
          ctx,
          ir,
          needs_value,
          in_tail_pos,
        )
      }
    }
    _ => None
  }
}

///|
/// `let` body 中的命名函数在初始赋值前就可能捕获变量。
/// 预扫描这些函数，让外层初始化直接构造 Box。
fn predeclare_let_capture_boxes(
  body : @expr.Value,
  ctx : LoweringContext,
) -> Unit {
  let stmts = without_line_values(body)
  // 只有被更早的函数前向引用的后续函数名才必须装箱； mutual recursion
  // 中已先定义的函数仍可作为普通字段捕获。
  let fn_names : Array[String] = []
  for stmt in stmts {
    let unwrapped = match stmt {
      @expr.Value::Expr(head="global" | "local", args=[inner]) => inner
      _ => stmt
    }
    match unwrapped {
      @expr.Value::Expr(head="function", args=[sig, _]) =>
        match function_name(sig) {
          Some(name) if !fn_names.contains(name) => fn_names.push(name)
          _ => ()
        }
      @expr.Value::Expr(head="=", args=[sig, _]) if is_function_definition(
          unwrapped,
        ) =>
        match function_name(sig) {
          Some(name) if !fn_names.contains(name) => fn_names.push(name)
          _ => ()
        }
      _ => ()
    }
  }
  let seen_names : Array[String] = []
  for stmt in stmts {
    let unwrapped = match stmt {
      @expr.Value::Expr(head="global" | "local", args=[inner]) => inner
      _ => stmt
    }
    let function_parts = match unwrapped {
      @expr.Value::Expr(head="function", args=[sig, fn_body]) =>
        Some((sig, fn_body))
      @expr.Value::Expr(head="=", args=[sig, fn_body]) if is_function_definition(
          unwrapped,
        ) => Some((sig, fn_body))
      _ => None
    }
    match function_parts {
      Some((sig, fn_body)) => {
        match function_name(sig) {
          Some(name) => if !seen_names.contains(name) { seen_names.push(name) }
          None => ()
        }
        let used : Array[String] = []
        collect_value_names(fn_body, used)
        for other in fn_names {
          if !seen_names.contains(other) && used.contains(other) {
            match ctx.lookup_slot(other) {
              Some(id) => ctx.closure_boxed_ids.set(id, true)
              None => ()
            }
            if !ctx.forward_function_names.contains(other) {
              ctx.forward_function_names.push(other)
            }
          }
        }
        let assigned : Array[String] = []
        if !is_function_definition(stmt) {
          collect_closure_assigned_names(stmt, assigned)
        }
        collect_closure_assigned_names(fn_body, assigned)
        for name in assigned {
          match ctx.lookup_slot(name) {
            Some(id) => ctx.closure_boxed_ids.set(id, true)
            None => ()
          }
        }
      }
      _ => ()
    }
  }
  // @goto 可能绕过顺序赋值；被后续闭包捕获的局部必须在入口 Box，
  // 闭包读取也要保留 isdefined/newvar 检查。
  if value_contains_goto(body) {
    let assigned : Array[String] = []
    collect_closure_assigned_names(body, assigned)
    for name in assigned {
      match ctx.lookup_slot(name) {
        Some(id) => {
          ctx.closure_boxed_ids.set(id, true)
          if !ctx.forward_function_names.contains(name) {
            ctx.forward_function_names.push(name)
          }
        }
        None => ()
      }
    }
  }
}

///|
fn value_contains_goto(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="macrocall", args=macro_args) =>
      macro_is_symbolic_goto(macro_args)
    @expr.Value::Expr(head="quote" | "Quote", ..) => false
    @expr.Value::Expr(args~, ..) => {
      let mut found = false
      for child in args {
        if !found && value_contains_goto(child) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
/// 在 let body 的任何闭包创建之前，为前向递归引用的函数名建立 Box。
fn initialize_let_function_boxes(
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let names : Array[String] = []
  predeclare_let_capture_boxes(body, ctx)
  for name in ctx.slots {
    match ctx.lookup_slot(name) {
      Some(id) if ctx.closure_boxed_ids.get(id).unwrap_or(false) &&
        !ctx.slot_argument.get(id).unwrap_or(false) &&
        ctx.slot_assignment_count.get(id).unwrap_or(0) == 0 => {
        ir.statements.push(
          SyntaxTree::node("=", [ctx.slot_ref(name, id), core_call("Box", [])]),
        )
        ctx.mark_slot_defined(id)
        names.push(name)
      }
      _ => ()
    }
  }
  ignore(names)
}

///|
/// typed captured local 的 Box 属于 let 外层绑定，必须在类型表达式和
/// RHS 求值前存在。只处理调用前已预声明、带显式类型的 Box 槽。
fn initialize_typed_capture_boxes(
  typed_names : Array[String],
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let slot_count = ctx.slots.length()
  for index in 0..<slot_count {
    let id = index + 1
    let name = ctx.slots[index]
    if ctx.closure_boxed_ids.get(id).unwrap_or(false) &&
      typed_names.contains(name) &&
      !ctx.slot_argument.get(id).unwrap_or(false) &&
      ctx.slot_assignment_count.get(id).unwrap_or(0) == 0 {
      ir.statements.push(
        SyntaxTree::node("=", [ctx.slot_ref(name, id), core_call("Box", [])]),
      )
      ctx.mark_slot_defined(id)
    }
  }
}

///|
fn closure_capture_type(name : String, ctx : LoweringContext) -> @expr.Value? {
  let visited : Array[Int32] = []
  fn search(ctx : LoweringContext) -> @expr.Value? {
    if visited.contains(ctx.context_id) {
      return None
    }
    visited.push(ctx.context_id)
    match ctx.outer_ctx {
      Some(outer) =>
        match outer.lookup_slot(name) {
          Some(id) =>
            match outer.slot_type(id) {
              Some(ty) => Some(ty)
              None => search(outer)
            }
          None => search(outer)
        }
      None => None
    }
  }
  search(ctx)
}

///|
/// 当前闭包实例的捕获字段读取。
fn closure_capture_field_node(
  name : String,
  ctx : LoweringContext,
) -> SyntaxTree {
  let self_id = ctx.lookup_slot(ctx.closure_self_name).unwrap_or(1)
  let self_slot = ctx.slot_ref(ctx.closure_self_name, self_id)
  let field = match ctx.closure_capture_indices.get(name) {
    Some(index) => SyntaxTree::leaf("value", value=index.to_string())
    None => symbol_node(name)
  }
  SyntaxTree::node("call", [
    SyntaxTree::leaf("core", value="getfield"),
    self_slot,
    field,
  ])
}

///|
/// `Base.Experimental.@opaque`：生成参数 Tuple 类型、上界 Union 和
/// `new_opaque_closure`。方法体只保留 lambda 风格的紧凑代码。
fn compile_opaque_closure(
  payload : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let arrow = match payload.get(0) {
    Some(value) => value
    None => return None
  }
  let (raw_params, body, source) = match arrow {
    @expr.Value::Expr(head="->", args=[param, body]) =>
      match param {
        @expr.Value::Expr(head="tuple", args=items) => (items, body, arrow)
        other => ([other], body, arrow)
      }
    _ => return None
  }
  let capture_names : Array[String] = []
  let used : Array[String] = []
  collect_value_names(body, used)
  let bound : Array[String] = []
  for param in raw_params {
    collect_assigned_lhs_names(param, bound)
  }
  for name in ctx.slots {
    if name.length() > 0 &&
      name != "#self#" &&
      !bound.contains(name) &&
      used.contains(name) &&
      !capture_names.contains(name) {
      capture_names.push(name)
    }
  }
  capture_names.sort_by(fn(a, b) { a.compare(b) })
  let arg_types : Array[SyntaxTree] = []
  let mut is_va = false
  for param in raw_params {
    match param {
      @expr.Value::Expr(head="...", args=[inner]) => {
        is_va = true
        let element_type = match inner {
          @expr.Value::Expr(head="::", args=[_, ty]) =>
            compile_type_expression(ty, ctx, ir)
          _ => SyntaxTree::leaf("core", value="Any")
        }
        let vararg = emit_tmp(
          ctx,
          ir,
          core_call("apply_type", [
            SyntaxTree::leaf("core", value="Vararg"),
            element_type,
          ]),
        )
        arg_types.push(vararg)
      }
      @expr.Value::Expr(head="::", args=[_, ty]) => {
        let type_node = compile_type_expression(ty, ctx, ir)
        if type_node.head == "ssavalue" ||
          is_valid_body_argument(ctx, type_node) {
          arg_types.push(type_node)
        } else {
          arg_types.push(emit_tmp(ctx, ir, type_node))
        }
      }
      _ => arg_types.push(SyntaxTree::leaf("core", value="Any"))
    }
  }
  let tuple_type = emit_tmp(
    ctx,
    ir,
    core_call(
      "apply_type",
      [SyntaxTree::leaf("core", value="Tuple"), ..arg_types],
    ),
  )
  let return_type = emit_tmp(
    ctx,
    ir,
    core_call("apply_type", [SyntaxTree::leaf("core", value="Union")]),
  )
  let sig = @expr.Value::Expr(
    head="call",
    args=[@expr.Value::Sym("#opaque#"), ..raw_params],
  )
  let body_node = compile_single_method(
    sig,
    body,
    source,
    ctx,
    ir,
    false,
    false,
    true,
    None,
    false,
    closure_type=Some("#opaque#"),
    outer_ctx=Some(ctx),
    closure_capture_names=capture_names,
    opaque_body=true,
    opaque_capture_indices=true,
  )
  let body_ir = match body_node {
    Some(node) =>
      match node.code_info {
        Some(value) => value
        None => LinearIR::new()
      }
    None => LinearIR::new()
  }
  let loc = SyntaxTree::leaf(
    "sourcelocation",
    value=source_line(source).to_string(),
  )
  let oc_method = SyntaxTree::node("opaque_closure_method", [
    SyntaxTree::leaf("nothing"),
    SyntaxTree::leaf("value", value=raw_params.length().to_string()),
    SyntaxTree::leaf("value", value=is_va.to_string()),
    loc,
    SyntaxTree::opaque_code_info(body_ir),
  ])
  let init_args : Array[SyntaxTree] = []
  for name in capture_names {
    match ctx.lookup_slot(name) {
      Some(id) => init_args.push(ctx.slot_ref(name, id))
      None => ()
    }
  }
  let closure = SyntaxTree::node(
    "new_opaque_closure",
    [
      tuple_type,
      return_type,
      SyntaxTree::leaf("core", value="Any"),
      SyntaxTree::leaf("value", value="true"),
      oc_method,
      ..init_args,
    ],
  )
  finish_value_expression(closure, ctx, ir, needs_value, in_tail_pos)
}

///|
fn compile_named_local_function(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let name = function_name(sig).unwrap_or("#function")
  let function_slot_before = ctx.lookup_slot(name)
  let type_name = next_named_closure_type_name(name, ctx)
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  let result = compile_closure_instance(
    type_name,
    sig,
    body,
    source,
    name,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    capture_names~,
  )
  match function_slot_before {
    Some(id) => {
      ctx.slot_function_binding.set(id, true)
      ctx.note_codeinfo_source_assignment(id)
      ctx.mark_binding_read_for_slot(id)
    }
    None => ctx.note_codeinfo_function_binding(name)
  }
  result
}

///|
/// 匿名函数字面量的 `#->#`/`#anon#` 绑定由 desugaring 预先声明。
fn predeclare_anonymous_closure_slots(
  value : @expr.Value,
  ctx : LoweringContext,
) -> Unit {
  match value {
    @expr.Value::Expr(head=head_name, args=[sig, body]) if head_name == "->" ||
      head_name == "function" => {
      let is_named = head_name == "function" &&
        function_name(sig) is Some(_) &&
        function_call_signature(sig) is Some(_)
      if !is_named {
        let name = if head_name == "->" { "#->#" } else { "#anon#" }
        declare_anonymous_closure_slot(name, ctx)
      }
      predeclare_anonymous_closure_slots(body, ctx)
    }
    @expr.Value::Expr(head="quote" | "Quote", ..) => ()
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@eval",
      ) => {
      if ctx.lookup_slot("eval_result") is None {
        ignore(ctx.declare_slot("eval_result", always_defined=true, fresh=true))
      }
      for child in macro_args {
        predeclare_anonymous_closure_slots(child, ctx)
      }
    }
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_name_is(
        macro_args, "@opaque",
      ) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => predeclare_anonymous_closure_slots(child, ctx)
        }
      }
    _ => ()
  }
}

///|
/// 与 `desugaring.jl` 的 `[:local name]` 对应：匿名函数名也是普通局部，
/// 必须在方法体编译前进入 slot 表，才能排在后续捕获局部之前。
fn declare_anonymous_closure_slot(name : String, ctx : LoweringContext) -> Unit {
  if ctx.lookup_slot(name) is None {
    let id = ctx.declare_slot(name, always_defined=true, fresh=true)
    ctx.mark_slot_structural(id)
  }
}

///|
/// `x::T = rhs` 会为参数建立带转换的 argmap 绑定；原参数只负责初始化，
/// 不获得普通赋值的 `single_assign` 元数据。
fn first_assignment_has_type_decl(body : @expr.Value, name : String) -> Bool {
  match body {
    @expr.Value::Expr(head="block" | "toplevel", args~) => {
      let mut result = false
      let mut decided = false
      for stmt in args {
        if decided {
          continue
        }
        match stmt {
          @expr.Value::Line(..) => ()
          @expr.Value::Expr(head="=", args=[lhs, _]) =>
            if canonical_binding_name(lhs).unwrap_or("") == name {
              result = lhs is @expr.Value::Expr(head="::", ..)
              decided = true
            }
          _ => ()
        }
      }
      result
    }
    @expr.Value::Expr(head="=", args=[lhs, _]) =>
      canonical_binding_name(lhs).unwrap_or("") == name &&
      lhs is @expr.Value::Expr(head="::", ..)
    _ => false
  }
}

///|
/// 方法参数一旦在方法体内被赋值，`compile_lambda` 会为整个方法建立 argmap。
/// 在编译方法体前完成重写，避免只改写闭包创建之后的指令。
fn prepare_method_arg_remaps(
  body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  if !ctx.in_function_method {
    return
  }
  let nested_assigned : Array[String] = []
  collect_nested_closure_assigned_names(body, nested_assigned)
  let remapped_args : Array[(String, Int32, Int32, Bool)] = []
  for name in ctx.locally_assigned_names {
    let original = match ctx.lookup_slot(name) {
      Some(id) => id
      None => continue
    }
    if !ctx.slot_argument.get(original).unwrap_or(false) ||
      ctx.slot_is_remapped_argument.get(original).unwrap_or(false) {
      continue
    }
    let remapped = ctx.declare_slot(name, always_defined=true, fresh=true)
    ctx.slot_argument.set(remapped, true)
    ctx.slot_internal.set(remapped, true)
    ctx.slot_is_remapped_argument.set(remapped, true)
    ctx.slot_remap_origin.set(remapped, original)
    if !first_assignment_has_type_decl(body, name) {
      ctx.slot_assignment_count.set(original, 1)
    }
    let boxed = nested_assigned.contains(name)
    if boxed {
      ctx.closure_boxed_ids.set(remapped, true)
    }
    remapped_args.push((name, original, remapped, boxed))
  }
  let mut insert_index = 0
  for entry in remapped_args {
    let (name, original, remapped, _) = entry
    let old_slot = ctx.slot_ref(name, original)
    let new_slot = ctx.slot_ref(name, remapped)
    ir.statements.insert(
      insert_index,
      SyntaxTree::node("=", [new_slot, old_slot]),
    )
    ctx.mark_compiler_slot_read(original)
    insert_index += 1
  }
  for entry in remapped_args {
    let (name, _, remapped, boxed) = entry
    if !boxed {
      continue
    }
    let new_slot = ctx.slot_ref(name, remapped)
    let ssa_id = ctx.fresh_ssa()
    let old_read = SyntaxTree::leaf("ssavalue", value=ssa_id.to_string())
    ir.statements.insert(
      insert_index,
      SyntaxTree::labeled_node("ssa_def", ssa_id.to_string(), [new_slot]),
    )
    insert_index += 1
    let box = core_call("Box", [old_read])
    ir.statements.insert(insert_index, SyntaxTree::node("=", [new_slot, box]))
    insert_index += 1
  }
}

///|
/// 方法参数被闭包捕获时，若闭包内还会赋值，需要把 argmap 槽改为 Box。
fn prepare_function_closure_captures(
  names : Array[String],
  closure_body : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  if !ctx.in_function_method {
    return
  }
  let assigned_in_closure : Array[String] = []
  collect_closure_assigned_names(closure_body, assigned_in_closure)
  let remapped_args : Array[(String, Int32, Int32, Bool)] = []
  for name in names {
    let original = match ctx.lookup_slot(name) {
      Some(id) => id
      None => continue
    }
    if !ctx.slot_argument.get(original).unwrap_or(false) ||
      ctx.slot_is_remapped_argument.get(original).unwrap_or(false) {
      continue
    }
    let outer_reassigned = ctx.locally_assigned_names.contains(name)
    if !assigned_in_closure.contains(name) && !outer_reassigned {
      continue
    }
    let remapped = ctx.declare_slot(name, always_defined=true, fresh=true)
    ctx.slot_argument.set(remapped, true)
    ctx.slot_is_remapped_argument.set(remapped, true)
    ctx.slot_remap_origin.set(remapped, original)
    let boxed = assigned_in_closure.contains(name)
    if boxed {
      ctx.closure_boxed_ids.set(remapped, true)
    }
    remapped_args.push((name, original, remapped, boxed))
  }
  // 参数 remap 作用于整个方法体，包括闭包创建之前已经生成的赋值。
  for entry in remapped_args {
    let (_, original, remapped, _) = entry
    for stmt_index in 0..<ir.statements.length() {
      ir.statements[stmt_index] = rewrite_slot_reference(
        ir.statements[stmt_index],
        original,
        remapped,
      )
    }
  }
  let mut insert_index = 0
  for entry in remapped_args {
    let (name, original, remapped, _) = entry
    let old_slot = ctx.slot_ref(name, original)
    let new_slot = ctx.slot_ref(name, remapped)
    ir.statements.insert(
      insert_index,
      SyntaxTree::node("=", [new_slot, old_slot]),
    )
    insert_index += 1
  }
  for entry in remapped_args {
    let (name, _original, remapped, boxed) = entry
    if !boxed {
      continue
    }
    let old_slot = ctx.slot_ref(name, remapped)
    let ssa_id = ctx.fresh_ssa()
    let old_read = SyntaxTree::leaf("ssavalue", value=ssa_id.to_string())
    ir.statements.insert(
      insert_index,
      SyntaxTree::labeled_node("ssa_def", ssa_id.to_string(), [old_slot]),
    )
    insert_index += 1
    let new_slot = ctx.slot_ref(name, remapped)
    let box = core_call("Box", [old_read])
    ir.statements.insert(insert_index, SyntaxTree::node("=", [new_slot, box]))
    insert_index += 1
  }
}

///|
/// 仅重写当前 lambda 的 slot 引用，不进入已经提升的嵌套 code_info。
fn rewrite_slot_reference(
  tree : SyntaxTree,
  old_id : Int32,
  new_id : Int32,
) -> SyntaxTree {
  if tree.code_info is Some(_) {
    return tree
  }
  if tree.head == "slot" {
    let value = tree.value.unwrap_or("")
    let prefix = old_id.to_string() + "/"
    if value.has_prefix(prefix) {
      let name = value[prefix.length():].to_owned()
      return SyntaxTree::slot_leaf(
        new_id.to_string() + "/" + name,
        tree.binding_id,
      )
    }
  }
  match tree.children {
    Some(children) => {
      let rewritten : Array[SyntaxTree] = []
      for child in children {
        rewritten.push(rewrite_slot_reference(child, old_id, new_id))
      }
      SyntaxTree::node(tree.head, rewritten)
    }
    None => tree
  }
}

///|
/// 函数体中确实存在对该名字的赋值。参数声明本身不计入。
fn _assigned_before_branch_contains(
  ctx : LoweringContext,
  name : String,
) -> Bool {
  ignore(ctx)
  ctx.locally_assigned_names.contains(name)
}

///|
/// 捕获变量若被闭包赋值，或在可能绕过初始化的控制流之后使用，
/// 就必须 box。当前先覆盖“闭包内赋值”这一最常见条件。
fn closure_capture_needs_box(
  name : String,
  body : @expr.Value,
  ctx : LoweringContext,
) -> Bool {
  let assigned : Array[String] = []
  collect_closure_assigned_names(body, assigned)
  if assigned.contains(name) {
    return true
  }
  if ctx.closure_undef_ids.contains(name) {
    return true
  }
  match ctx.lookup_slot(name) {
    Some(id) =>
      ctx.closure_boxed_ids.get(id).unwrap_or(false) ||
      !ctx.slot_always_defined.get(id).unwrap_or(false)
    None => false
  }
}

///|
fn collect_closure_assigned_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      collect_assigned_lhs_names(lhs, names)
      collect_closure_assigned_names(rhs, names)
    }
    @expr.Value::Expr(head=h, args=[lhs, rhs]) if is_updating_assignment(h) &&
      !h.has_prefix(".") => {
      collect_assigned_lhs_names(lhs, names)
      collect_closure_assigned_names(rhs, names)
    }
    @expr.Value::Expr(head="function" | "->", ..) => ()
    @expr.Value::Expr(head="generator", args=gen_args) =>
      // 生成器的迭代规格 `x in xs` 引入闭包参数，不是对外层 x 的赋值；
      // 只继续扫描映射表达式。
      if gen_args.length() > 0 {
        collect_closure_assigned_names(gen_args[0], names)
      }
    @expr.Value::Expr(head="let" | "generator_let", args=[bindings, body]) => {
      // let 的 lhs 是新绑定而不是对外层同名参数的赋值；只扫描绑定 RHS
      // 与 body 中可能出现的其他赋值。
      match bindings {
        @expr.Value::Expr(head="=", args=[_, rhs]) =>
          collect_closure_assigned_names(rhs, names)
        @expr.Value::Expr(head="block", args~) =>
          for binding in args {
            match binding {
              @expr.Value::Expr(head="=", args=[_, rhs]) =>
                collect_closure_assigned_names(rhs, names)
              _ => collect_closure_assigned_names(binding, names)
            }
          }
        _ => ()
      }
      collect_closure_assigned_names(body, names)
    }
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => collect_closure_assigned_names(child, names)
        }
      }
    _ => ()
  }
}

///|
/// 统计当前作用域中的静态赋值次数；跳过嵌套函数与 quote。
fn collect_static_assignment_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head=h, args=[lhs, rhs]) if h == "=" ||
      is_updating_assignment(h) => {
      let lhs_names : Array[String] = []
      collect_assigned_lhs_names(lhs, lhs_names)
      for name in lhs_names {
        names.push(name)
      }
      collect_static_assignment_names(rhs, names)
    }
    @expr.Value::Expr(head="function" | "->", ..) => ()
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        collect_static_assignment_names(child, names)
      }
    _ => ()
  }
}

///|
/// 参数是否建立 argmap 取决于整个作用域的赋值，包括内层闭包对捕获参数的赋值。
fn collect_nested_closure_capture_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="function" | "->", args=[sig, body]) => {
      let bound : Array[String] = []
      for param in positional_parameters(sig) {
        let param_name = parameter_name(param)
        if param_name != "#unused#" && !bound.contains(param_name) {
          bound.push(param_name)
        }
      }
      let used : Array[String] = []
      collect_value_names(body, used)
      let assigned : Array[String] = []
      collect_closure_assigned_names(body, assigned)
      for name in used {
        if !bound.contains(name) && !names.contains(name) {
          names.push(name)
        }
      }
      for name in assigned {
        if !bound.contains(name) && !names.contains(name) {
          names.push(name)
        }
      }
    }
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => collect_nested_closure_capture_names(child, names)
        }
      }
    _ => ()
  }
}

///|
/// 按语句顺序判断 name 的直接赋值是否先于第一个捕获它的内层闭包。
/// 这是 binding analysis 中“支配闭包创建”的简化判定。
fn assignment_before_first_capture(value : @expr.Value, name : String) -> Bool {
  let stmts = without_line_values(value)
  for stmt in stmts {
    let assigned : Array[String] = []
    collect_closure_assigned_names(stmt, assigned)
    if assigned.contains(name) {
      return true
    }
    let captured : Array[String] = []
    collect_nested_closure_capture_names(stmt, captured)
    if captured.contains(name) {
      return false
    }
  }
  false
}

///|
/// 内层闭包是否对 name 赋值（决定外层绑定必须 Box）。
fn collect_nested_assignment_to_name(
  value : @expr.Value,
  name : String,
) -> Bool {
  match value {
    @expr.Value::Expr(head="function" | "->", args=[sig, body]) => {
      for param in positional_parameters(sig) {
        if parameter_name(param) == name {
          return false
        }
      }
      let assigned : Array[String] = []
      collect_closure_assigned_names(body, assigned)
      assigned.contains(name)
    }
    @expr.Value::Expr(head="quote" | "Quote", ..) => false
    @expr.Value::Expr(args~, ..) => {
      let mut found = false
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ =>
            if !found && collect_nested_assignment_to_name(child, name) {
              found = true
            }
        }
      }
      found
    }
    _ => false
  }
}

///|
fn collect_nested_closure_assigned_names(
  value : @expr.Value,
  names : Array[String],
) -> Unit {
  match value {
    @expr.Value::Expr(head="function" | "->", args=[_sig, body]) => {
      let assigned : Array[String] = []
      collect_closure_assigned_names(body, assigned)
      for name in assigned {
        if !names.contains(name) {
          names.push(name)
        }
      }
    }
    @expr.Value::Expr(head="=", args=[_sig, body]) if is_function_definition(
        value,
      ) => {
      let assigned : Array[String] = []
      collect_closure_assigned_names(body, assigned)
      for name in assigned {
        if !names.contains(name) {
          names.push(name)
        }
      }
    }
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => collect_nested_closure_assigned_names(child, names)
        }
      }
    _ => ()
  }
}

///|
/// 收集函数体引用、但不属于自身参数/局部的外层 slot。
fn closure_capture_candidates(
  sig : @expr.Value,
  body : @expr.Value,
  ctx : LoweringContext,
) -> Array[String] {
  let bound : Array[String] = []
  for param in positional_parameters(sig) {
    let name = parameter_name(param)
    if name != "#unused#" && !bound.contains(name) {
      bound.push(name)
    }
  }
  collect_local_binding_names(body, bound, ctx)
  let used : Array[String] = []
  collect_value_names(body, used)
  // 被赋值局部的声明类型也属于闭包捕获（例如 `x::T = ...` 中的 T）。
  let assigned : Array[String] = []
  collect_closure_assigned_names(body, assigned)
  for name in assigned {
    match ctx.lookup_slot(name) {
      Some(id) =>
        match ctx.slot_type(id) {
          Some(ty) => collect_value_names(ty, used)
          None => ()
        }
      None => ()
    }
  }
  let captures : Array[String] = []
  // 字段按绑定名去重；argmap 产生的同名 remap 不是第二个捕获字段。
  for i in 0..<ctx.slots.length() {
    let name = ctx.slots[i]
    let id = i + 1
    if name == "" ||
      name == "#self#" ||
      bound.contains(name) ||
      ctx.slot_is_remapped_argument.get(id).unwrap_or(false) {
      continue
    }
    if (used.contains(name) || assigned.contains(name)) &&
      !captures.contains(name) {
      captures.push(name)
    }
  }
  // 嵌套闭包通过 `getfield #self# outer_field` 间接捕获更外层变量。
  for name in ctx.closure_capture_order {
    if !bound.contains(name) &&
      !captures.contains(name) &&
      (used.contains(name) || assigned.contains(name)) {
      captures.push(name)
    }
  }
  match ctx.outer_ctx {
    Some(outer) =>
      for name in outer.closure_capture_order {
        if !bound.contains(name) &&
          !captures.contains(name) &&
          (used.contains(name) || assigned.contains(name)) {
          captures.push(name)
        }
      }
    None => ()
  }
  captures
}

///|
fn closure_captured_sparams(
  body : @expr.Value,
  ctx : LoweringContext,
) -> Array[String] {
  let used : Array[String] = []
  collect_value_names(body, used)
  let result : Array[String] = []
  for name in used {
    if ctx.static_parameters.contains(name) && !result.contains(name) {
      result.push(name)
    }
  }
  result
}

///|
fn collect_local_binding_names(
  value : @expr.Value,
  names : Array[String],
  ctx : LoweringContext,
) -> Unit {
  match value {
    @expr.Value::Expr(head="function" | "->", ..) => ()
    @expr.Value::Expr(head="local", args~) =>
      for arg in args {
        match canonical_binding_name(arg) {
          Some(name) if !names.contains(name) => names.push(name)
          _ => ()
        }
      }
    @expr.Value::Expr(head="=", args=[lhs, rhs]) => {
      match canonical_binding_name(lhs) {
        Some(name) if !names.contains(name) && ctx.lookup_slot(name) is None =>
          names.push(name)
        _ => ()
      }
      collect_local_binding_names(rhs, names, ctx)
    }
    @expr.Value::Expr(head=_, args~) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => collect_local_binding_names(child, names, ctx)
        }
      }
    _ => ()
  }
}

///|
fn collect_value_names(value : @expr.Value, names : Array[String]) -> Unit {
  match value {
    @expr.Value::Sym(name) if name != "_" &&
      !names.contains(name) &&
      !name.has_prefix("@") => names.push(name)
    @expr.Value::Expr(head="macrocall", args=[_, _, target]) =>
      collect_value_names(target, names)
    @expr.Value::Expr(head="macrocall", args=[_, target]) =>
      collect_value_names(target, names)
    @expr.Value::Expr(head="quote", ..) | @expr.Value::Quote(_) => ()
    @expr.Value::Expr(args~, ..) =>
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => collect_value_names(child, names)
        }
      }
    _ => ()
  }
}

///|
fn compile_local_function_declaration(
  name : String,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let type_name = next_named_closure_type_name(name, ctx)
  compile_closure_instance(
    type_name,
    @expr.Value::Expr(head="tuple", args=[]),
    @expr.Value::Nothing,
    @expr.Value::Nothing,
    name,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    capture_names=[],
    define_method=false,
  )
}
