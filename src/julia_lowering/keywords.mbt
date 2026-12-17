///|
/// 关键字参数方法族，对应 JuliaLowering `desugaring.jl`
/// `keywords_method_def_expr`（2757 行起）：
/// 1. `#f#kw_body#N` 保存真实函数体；
/// 2. 每个可选位置参数生成无关键字包装；
/// 3. 每个可选位置参数生成一个 `Core.kwcall` 方法处理关键字默认值。

///|
fn keyword_parameters(sig : @expr.Value) -> Array[@expr.Value] {
  let call_sig = match function_call_signature(sig) {
    Some(call) => Some(call)
    None =>
      match sig {
        @expr.Value::Expr(head="tuple" | "block", ..) => Some(sig)
        _ => None
      }
  }
  match call_sig {
    Some(@expr.Value::Expr(args=rest, ..)) => {
      for arg in rest {
        match arg {
          @expr.Value::Expr(head="parameters", args=kws) => return kws
          _ => ()
        }
      }
      []
    }
    _ => []
  }
}

///|
fn signature_without_keywords(sig : @expr.Value) -> @expr.Value {
  map_signature_parameters(sig, positional_parameters(sig))
}

///|
fn keyword_decl_name(param : @expr.Value) -> String {
  parameter_name(parameter_without_default(param))
}

///|
fn keyword_decl_type(param : @expr.Value) -> @expr.Value {
  parameter_type(parameter_without_default(param)).unwrap_or(
    @expr.Value::Sym("Any"),
  )
}

///|
fn keyword_is_vararg(param : @expr.Value) -> Bool {
  parameter_is_vararg(parameter_without_default(param))
}

///|
fn _keyword_is_required(param : @expr.Value) -> Bool {
  parameter_default(param) is None && !keyword_is_vararg(param)
}

///|
fn keyword_default_value(param : @expr.Value) -> @expr.Value? {
  parameter_default(param)
}

///|
fn next_keyword_closure_ids() -> (Int32, Int32) {
  let first = module_unique_counter()
  let second = module_unique_counter()
  (first, second)
}

///|
fn make_keyword_body_name(name : String, unique_id : Int32) -> String {
  "#" + name + "#kw_body#" + unique_id.to_string()
}

///|
/// body 签名中 `#self#` 之前的参数都是关键字参数（含 restkw）。
fn keyword_body_self_index(params : Array[@expr.Value]) -> Int32 {
  for i in 0..<params.length() {
    if parameter_name(params[i]) == "#self#" {
      return i
    }
  }
  params.length()
}

///|
fn keyword_body_signature(
  sig : @expr.Value,
  body_name : String,
  kws : Array[@expr.Value],
) -> @expr.Value {
  let callee = @expr.Value::Sym(body_name)
  let params : Array[@expr.Value] = []
  for kw in kws {
    let mut decl = parameter_without_default(kw)
    if keyword_is_vararg(kw) {
      decl = @expr.Value::Expr(head="...", args=[decl])
    }
    params.push(decl)
  }
  // body 方法的参数顺序为函数对象、keywords、原函数对象、位置参数。
  params.push(@expr.Value::Sym("#self#"))
  for param in positional_parameters(sig) {
    params.push(parameter_without_default(param))
  }
  map_signature_parameters(sig, params) |> map_call_callee(callee)
}

///|
fn map_call_callee(sig : @expr.Value, callee : @expr.Value) -> @expr.Value {
  match sig {
    @expr.Value::Expr(head="where", args=[inner, .. rest]) =>
      @expr.Value::Expr(
        head="where",
        args=[map_call_callee(inner, callee), ..rest],
      )
    @expr.Value::Expr(head="::", args=[inner, ty]) =>
      @expr.Value::Expr(head="::", args=[map_call_callee(inner, callee), ty])
    @expr.Value::Expr(head="call", args=[_, .. params]) =>
      @expr.Value::Expr(head="call", args=[callee, ..params])
    _ => sig
  }
}

///|
fn keyword_nkw_meta(count : Int32) -> SyntaxTree {
  SyntaxTree::node("meta", [
    SyntaxTree::leaf("symbol", value="nkw"),
    SyntaxTree::leaf("value", value=count.to_string()),
  ])
}

///|
fn prepend_keyword_meta(body : @expr.Value, meta : @expr.Value) -> @expr.Value {
  match body {
    @expr.Value::Expr(head="block", args~) => {
      let new_args : Array[@expr.Value] = [meta]
      for arg in args {
        new_args.push(arg)
      }
      @expr.Value::Expr(head="block", args=new_args)
    }
    _ => @expr.Value::Expr(head="block", args=[meta, body])
  }
}

///|
fn body_has_bare_nospecialize(body : @expr.Value) -> Bool {
  match body {
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@nospecialize"), ..],
    ) => true
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        if body_has_bare_nospecialize(child) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn remove_bare_nospecialize(body : @expr.Value) -> @expr.Value {
  match body {
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@nospecialize"), ..],
    ) => @expr.Value::Nothing
    @expr.Value::Expr(head="block", args~) => {
      let kept : Array[@expr.Value] = []
      for arg in args {
        match arg {
          @expr.Value::Line(..) => kept.push(arg)
          @expr.Value::Expr(
            head="macrocall",
            args=[@expr.Value::Sym("@nospecialize"), ..],
          ) => ()
          _ => kept.push(remove_bare_nospecialize(arg))
        }
      }
      @expr.Value::Expr(head="block", args=kept)
    }
    _ => body
  }
}

///|
fn compile_keyword_closure_family(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  kws : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
) -> SyntaxTree? {
  let _ = outer_ctx
  let _ = captured_boxes
  let name = function_name(sig).unwrap_or("#function")
  let (first_id, second_id) = next_keyword_closure_ids()
  let body_name = "#" + name + "#kw_body#" + first_id.to_string()
  let type_name = body_name + "#" + second_id.to_string()
  let outer_type_name = "#" + name + "#" + name + "##0"
  let capture_names = closure_capture_candidates(sig, body, ctx)
  prepare_function_closure_captures(capture_names, body, ctx, ir)
  let outer_capture_name = body_name
  declare_anonymous_closure_slot(outer_capture_name, ctx)
  let body_ir = LinearIR::new()
  let body_instance = compile_closure_instance(
    type_name,
    keyword_body_signature(sig, body_name, kws),
    body,
    source,
    body_name,
    ctx,
    ir,
    false,
    false,
    capture_names~,
    is_keyword_body_closure=true,
    keyword_outer_type_name=outer_type_name,
    defer_slot_assignment=true,
    defer_method_ir=Some(body_ir),
    method_extra_meta=[keyword_nkw_meta(kws.length())],
  )
  ignore(body_instance)
  ir.statements.push(
    SyntaxTree::node("=", [
      ctx.slot_ref(body_name, ctx.lookup_slot(body_name).unwrap_or(1)),
      body_instance.unwrap_or(SyntaxTree::leaf("nothing")),
    ]),
  )
  let outer_capture_names = [body_name]
  let outer_instance = compile_closure_instance(
    outer_type_name,
    signature_without_keywords(sig),
    @expr.Value::Nothing,
    source,
    name,
    ctx,
    ir,
    false,
    false,
    capture_names=outer_capture_names,
    define_method=false,
    defer_slot_assignment=true,
  )
  let shared_typevars = compile_method_typevars(
    signature_without_keywords(sig),
    ctx,
    ir,
    only_retained=true,
  )
  let pos_sig = signature_without_keywords(sig)
  let optional = optional_parameters(pos_sig)
  let ordered_defaults = keyword_defaults_depend_on_names(kws)
  let bare_nospecialize = body_has_bare_nospecialize(body)
  // nokw 方法先编译，但其方法定义要等 kw_body 定义之后再进入 IR。
  let nokw_ir = LinearIR::new()
  compile_nokw_methods(
    pos_sig,
    body,
    source,
    kws,
    body_name,
    optional,
    shared_typevars,
    ctx,
    nokw_ir,
    all_nospecialize=bare_nospecialize,
    closure_body_name=body_name,
    closure_outer_type=outer_type_name,
  )
  append_linear_ir(ir, body_ir)
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  append_linear_ir(ir, nokw_ir)
  ir.statements.push(
    SyntaxTree::node("=", [
      ctx.slot_ref(name, ctx.lookup_slot(name).unwrap_or(1)),
      outer_instance.unwrap_or(SyntaxTree::leaf("nothing")),
    ]),
  )
  compile_kwcall_methods(
    pos_sig,
    body,
    source,
    kws,
    body_name,
    optional,
    shared_typevars,
    ordered_defaults,
    ctx,
    ir,
    all_nospecialize=bare_nospecialize,
    closure_body_name=body_name,
    closure_outer_type=outer_type_name,
  )
  // 函数声明在作用域分析中产生一次赋值和读取；关键字 family 的
  // kw_body 与外层函数各有一个 BindingId，且槽可能在实例化时才建立。
  for function_slot_name in [body_name, name] {
    match ctx.lookup_slot(function_slot_name) {
      Some(id) => {
        ctx.note_codeinfo_source_assignment(id)
        ctx.mark_binding_read_for_slot(id)
        if function_slot_name == body_name {
          match ctx.binding_info_for_slot(id) {
            Some(binding) => binding.is_called = true
            None => ()
          }
        }
      }
      None => ()
    }
  }
  let slot = ctx.slot_ref(name, ctx.lookup_slot(name).unwrap_or(1))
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
fn compile_keyword_function(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  kws : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
  closure_mode~ : Bool = false,
) -> SyntaxTree? {
  let name = function_name(sig).unwrap_or("#function")
  if closure_mode {
    return compile_keyword_closure_family(
      sig,
      body,
      source,
      kws,
      ctx,
      ir,
      needs_value,
      in_tail_pos,
      outer_ctx~,
      captured_boxes~,
    )
  }
  let unique_id = module_unique_counter()
  let body_name = make_keyword_body_name(name, unique_id)
  // JuliaLowering 先声明两个全局名，再生成所有方法。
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
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("define_method", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(name),
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))

  let bare_nospecialize = body_has_bare_nospecialize(body)
  let body_without_meta = if bare_nospecialize {
    remove_bare_nospecialize(body)
  } else {
    body
  }
  let body_sig = keyword_body_signature(sig, body_name, kws)
  let body_with_nkw = prepend_keyword_meta(
    body_without_meta,
    @expr.Value::Expr(head="meta_nkw", args=[]),
  )
  // `meta_nkw` 由 compile_value 特判为常量 `(meta :nkw N)`；这里借用
  // expression 的 source 位置保持原函数行号。
  ignore(body_with_nkw)
  let body_result = compile_single_method(
    body_sig,
    body_without_meta,
    source,
    ctx,
    ir,
    false,
    false,
    true,
    None,
    false,
    outer_ctx~,
    captured_boxes~,
    extra_meta=[keyword_nkw_meta(kws.length())],
    all_nospecialize=bare_nospecialize,
    is_keyword_body=true,
    keyword_original_name=name,
    keyword_body_name=Some(body_name),
  )
  ignore(body_result)
  ir.statements.push(SyntaxTree::leaf("latestworld"))

  let pos_sig = signature_without_keywords(sig)
  let optional = optional_parameters(pos_sig)
  let shared_typevars = compile_method_typevars(
    pos_sig,
    ctx,
    ir,
    only_retained=true,
  )
  let _pos_params = positional_parameters(pos_sig)
  let ordered_defaults = keyword_defaults_depend_on_names(kws)
  // 无关键字方法族：从短签名到完整位置签名。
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
    all_nospecialize=bare_nospecialize,
  )
  // Core.kwcall 方法族。
  compile_kwcall_methods(
    pos_sig,
    body,
    source,
    kws,
    body_name,
    optional,
    shared_typevars,
    ordered_defaults,
    ctx,
    ir,
    all_nospecialize=bare_nospecialize,
  )
  if in_tail_pos {
    let node = emit_tmp(ctx, ir, global_node(ctx, name))
    emit_return_value(ctx, ir, node)
    None
  } else if needs_value {
    Some(global_node(ctx, name))
  } else {
    None
  }
}

///|
fn keyword_defaults_have_assignments(kws : Array[@expr.Value]) -> Bool {
  for kw in kws {
    match keyword_default_value(kw) {
      Some(default) if expression_contains_assignment(default) => return true
      _ => ()
    }
  }
  false
}

///|
fn expression_contains_assignment(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="=", ..) => true
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        if expression_contains_assignment(child) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn keyword_defaults_depend_on_names(kws : Array[@expr.Value]) -> Bool {
  let names : Array[String] = []
  for kw in kws {
    if !keyword_is_vararg(kw) {
      names.push(keyword_decl_name(kw))
    }
  }
  for kw in kws {
    match keyword_default_value(kw) {
      Some(default) =>
        for name in names {
          if expression_mentions_name(default, name) {
            return true
          }
        }
      None => ()
    }
  }
  false
}

///|
fn keyword_forward_args(kws : Array[@expr.Value]) -> Array[@expr.Value] {
  let args : Array[@expr.Value] = []
  for kw in kws {
    let name = keyword_decl_name(kw)
    if keyword_is_vararg(kw) {
      args.push(
        @expr.Value::Expr(head="call", args=[
          @expr.Value::Sym("#top_pairs#"),
          @expr.Value::Sym("#core_namedtuple#"),
        ]),
      )
    } else {
      match keyword_default_value(kw) {
        Some(@expr.Value::Char(c)) =>
          args.push(
            @expr.Value::Expr(head="lowered_atom", args=[
              @expr.Value::Sym(char_repr(c)),
            ]),
          )
        Some(default) => args.push(default)
        None =>
          args.push(
            @expr.Value::Expr(head="required_keyword", args=[
              @expr.Value::Sym(name),
            ]),
          )
      }
    }
  }
  args
}

///|
fn make_keyword_body_call(
  body_name : String,
  kws : Array[@expr.Value],
  pos_args : Array[@expr.Value],
) -> @expr.Value {
  let call_args : Array[@expr.Value] = [@expr.Value::Sym(body_name)]
  for arg in keyword_forward_args(kws) {
    call_args.push(arg)
  }
  call_args.push(@expr.Value::Sym("#self#"))
  for arg in pos_args {
    call_args.push(parameter_passthrough(arg))
  }
  @expr.Value::Expr(head="call", args=call_args)
}

///|
fn compile_nokw_methods(
  pos_sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  kws : Array[@expr.Value],
  body_name : String,
  optional : Array[Int32],
  shared_typevars : Map[String, SyntaxTree],
  ctx : LoweringContext,
  ir : LinearIR,
  all_nospecialize~ : Bool = false,
  closure_body_name~ : String = "",
  closure_outer_type~ : String = "",
) -> Unit {
  let params = positional_parameters(pos_sig).map(optional_family_parameter)
  let body_callee = if closure_body_name.is_empty() {
    body_name
  } else {
    "#kwbodyref#"
  }
  let name = function_name(pos_sig).unwrap_or("#function")
  let callee = match function_call_signature(pos_sig) {
    Some(@expr.Value::Expr(head="call", args=[first, ..])) => first
    _ => @expr.Value::Sym(name)
  }
  for opt_index in 0..<optional.length() {
    let count = optional[opt_index]
    let wrapper_params : Array[@expr.Value] = []
    for i in 0..<count {
      wrapper_params.push(parameter_without_default(params[i]))
    }
    let default = parameter_default(params[count]).unwrap_or(
      @expr.Value::Nothing,
    )
    let call_args : Array[@expr.Value] = [@expr.Value::Sym("#self#")]
    for i in 0..<wrapper_params.length() {
      call_args.push(parameter_passthrough(wrapper_params[i]))
    }
    let last_optional = optional[optional.length() - 1]
    let body_args : Array[@expr.Value] = []
    if count < last_optional &&
      defaults_independent_of_prior_optionals(params, optional, opt_index) {
      for j in count..<last_optional {
        let default_name = parameter_name(params[j])
        let default_value = parameter_default(params[j]).unwrap_or(
          @expr.Value::Nothing,
        )
        body_args.push(
          @expr.Value::Expr(head="=", args=[
            @expr.Value::Sym(default_name),
            default_value,
          ]),
        )
        call_args.push(@expr.Value::Sym(default_name))
      }
      call_args.push(
        parameter_default(params[last_optional]).unwrap_or(@expr.Value::Nothing),
      )
    } else {
      call_args.push(default)
    }
    let call_expr = @expr.Value::Expr(head="call", args=call_args)
    body_args.push(call_expr)
    let wrapper_body = @expr.Value::Expr(head="block", args=body_args)
    let wrapper_sig = replace_call_parameters(pos_sig, callee, wrapper_params)
    let default_names : Array[String] = []
    for body_arg in body_args {
      match body_arg {
        @expr.Value::Expr(head="=", args=[lhs, _]) =>
          match canonical_binding_name(lhs) {
            Some(default_name) => default_names.push(default_name)
            None => ()
          }
        _ => ()
      }
    }
    ignore(
      compile_single_method(
        wrapper_sig,
        wrapper_body,
        source,
        ctx,
        ir,
        true,
        true,
        true,
        Some(shared_typevars),
        true,
        all_nospecialize~,
        default_assignment_names=default_names,
        keyword_body_ref_name=if closure_body_name.is_empty() {
          None
        } else {
          Some(body_name)
        },
        kwcall_closure_type=if closure_outer_type.is_empty() {
          None
        } else {
          Some(closure_outer_type)
        },
      ),
    )
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  let full_params = params.map(parameter_without_default)
  let full_sig = map_signature_parameters(pos_sig, full_params)
  let ordered_defaults = keyword_defaults_depend_on_names(kws)
  let full_default_names : Array[String] = []
  let full_body = if ordered_defaults {
    let assigns : Array[@expr.Value] = []
    for kw in kws {
      if keyword_is_vararg(kw) {
        continue
      }
      let kw_name = keyword_decl_name(kw)
      full_default_names.push(kw_name)
      let default = match keyword_default_value(kw) {
        Some(expr) => expr
        None =>
          @expr.Value::Expr(head="required_keyword", args=[
            @expr.Value::Sym(kw_name),
          ])
      }
      assigns.push(
        @expr.Value::Expr(head="=", args=[@expr.Value::Sym(kw_name), default]),
      )
    }
    let call_args : Array[@expr.Value] = [@expr.Value::Sym(body_callee)]
    for kw in kws {
      if keyword_is_vararg(kw) {
        call_args.push(
          @expr.Value::Expr(head="call", args=[
            @expr.Value::Sym("#top_pairs#"),
            @expr.Value::Sym("#core_namedtuple#"),
          ]),
        )
      } else {
        call_args.push(@expr.Value::Sym(keyword_decl_name(kw)))
      }
    }
    call_args.push(@expr.Value::Sym("#self#"))
    for param in full_params {
      call_args.push(parameter_passthrough(param))
    }
    assigns.push(@expr.Value::Expr(head="call", args=call_args))
    @expr.Value::Expr(head="block", args=assigns)
  } else {
    make_keyword_body_call(body_callee, kws, full_params)
  }
  ignore(body)
  ignore(
    compile_single_method(
      full_sig,
      full_body,
      source,
      ctx,
      ir,
      false,
      false,
      true,
      Some(shared_typevars),
      false,
      all_nospecialize~,
      default_assignment_names=full_default_names,
      keyword_body_ref_name=if closure_body_name.is_empty() {
        None
      } else {
        Some(body_name)
      },
      kwcall_closure_type=if closure_outer_type.is_empty() {
        None
      } else {
        Some(closure_outer_type)
      },
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
}

///|
fn compile_kwcall_methods(
  pos_sig : @expr.Value,
  _body : @expr.Value,
  source : @expr.Value,
  kws : Array[@expr.Value],
  body_name : String,
  optional : Array[Int32],
  shared_typevars : Map[String, SyntaxTree],
  ordered_defaults : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
  all_nospecialize~ : Bool = false,
  closure_body_name~ : String = "",
  closure_outer_type~ : String = "",
) -> Unit {
  // 每个可选位置参数对应一个 kwcall 短方法；最后一个处理全部关键字。
  let params = positional_parameters(pos_sig).map(optional_family_parameter)
  let name = function_name(pos_sig).unwrap_or("#function")
  let callee = match function_call_signature(pos_sig) {
    Some(@expr.Value::Expr(head="call", args=[first, ..])) => first
    _ => @expr.Value::Sym(name)
  }
  let last_optional = if optional.is_empty() {
    params.length()
  } else {
    optional[optional.length() - 1]
  }
  let optional_count = optional.length()
  for opt_index in 0..<=optional_count {
    let is_full = opt_index == optional_count
    let count = if is_full { params.length() } else { optional[opt_index] }
    let wrapper_params : Array[@expr.Value] = []
    for i in 0..<count {
      wrapper_params.push(parameter_without_default(params[i]))
    }
    let method_params = if is_full {
      params.map(parameter_without_default)
    } else {
      wrapper_params
    }
    let kwcall_sig = make_kwcall_signature(
      pos_sig,
      method_params,
      unused_self=optional.is_empty(),
    )
    if is_full {
      compile_full_kwcall(
        kwcall_sig,
        source,
        kws,
        body_name,
        method_params,
        ordered_defaults,
        shared_typevars,
        name,
        all_nospecialize,
        ctx,
        ir,
        closure_body_name~,
        closure_outer_type~,
      )
    } else {
      let default = parameter_default(params[count]).unwrap_or(
        @expr.Value::Nothing,
      )
      let call_args : Array[@expr.Value] = [
        @expr.Value::Sym("#kwcall_self#"),
        @expr.Value::Sym("kws"),
        @expr.Value::Sym("#self#"),
      ]
      for param in wrapper_params {
        call_args.push(parameter_passthrough(param))
      }
      let body_args : Array[@expr.Value] = []
      if count < last_optional &&
        defaults_independent_of_prior_optionals(params, optional, opt_index) {
        for j in count..<last_optional {
          let default_name = parameter_name(params[j])
          let default_value = parameter_default(params[j]).unwrap_or(
            @expr.Value::Nothing,
          )
          body_args.push(
            @expr.Value::Expr(head="=", args=[
              @expr.Value::Sym(default_name),
              default_value,
            ]),
          )
          call_args.push(@expr.Value::Sym(default_name))
        }
        call_args.push(
          parameter_default(params[last_optional]).unwrap_or(
            @expr.Value::Nothing,
          ),
        )
      } else {
        call_args.push(default)
      }
      body_args.push(@expr.Value::Expr(head="call", args=call_args))
      let wrapper_body = @expr.Value::Expr(head="block", args=body_args)
      let default_names : Array[String] = []
      for body_arg in body_args {
        match body_arg {
          @expr.Value::Expr(head="=", args=[lhs, _]) =>
            match canonical_binding_name(lhs) {
              Some(default_name) => default_names.push(default_name)
              None => ()
            }
          _ => ()
        }
      }
      ignore(callee)
      ignore(
        compile_single_method(
          kwcall_sig,
          wrapper_body,
          source,
          ctx,
          ir,
          false,
          false,
          true,
          Some(shared_typevars),
          true,
          is_kwcall_self=true,
          all_nospecialize~,
          keyword_original_name=name,
          default_assignment_names=default_names,
          keyword_body_ref_name=if closure_body_name.is_empty() {
            None
          } else {
            Some(body_name)
          },
          kwcall_closure_type=if closure_outer_type.is_empty() {
            None
          } else {
            Some(closure_outer_type)
          },
        ),
      )
      ir.statements.push(SyntaxTree::leaf("latestworld"))
    }
  }
}

///|
fn compile_full_kwcall(
  kwcall_sig : @expr.Value,
  source : @expr.Value,
  kws : Array[@expr.Value],
  body_name : String,
  params : Array[@expr.Value],
  ordered : Bool,
  shared_typevars : Map[String, SyntaxTree],
  name : String,
  all_nospecialize : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
  closure_body_name~ : String = "",
  closure_outer_type~ : String = "",
) -> Unit {
  let kw_names : Array[String] = []
  let mut newvars : Array[String] = []
  for kw in kws {
    if !keyword_is_vararg(kw) {
      kw_names.push(keyword_decl_name(kw))
    }
  }
  let use_ssa_temps = !ordered && !keyword_defaults_have_assignments(kws)
  let mut extra_locals : Array[(String, Bool, Bool)] = []
  for kw_name in kw_names {
    extra_locals.push((kw_name, false, true))
  }
  for kw_name in kw_names {
    newvars.push(kw_name)
  }
  if !kw_names.is_empty() {
    newvars.push("#kwtmp#")
  }
  if !kw_names.is_empty() {
    extra_locals.push(("#kwtmp#", false, true))
  }
  match keyword_rest_name(kws) {
    Some(name) => extra_locals.push((name + "...", false, false))
    None => ()
  }
  if ordered {
    // ordered 路径中 kw 值是普通赋值槽；只有 #kwtmp# 需要 newvar。
    newvars = ["#kwtmp#"]
    let ordered_locals : Array[(String, Bool, Bool)] = []
    if !kw_names.is_empty() {
      ordered_locals.push(("#kwtmp#", false, true))
    }
    for kw_name in kw_names {
      ordered_locals.push((kw_name, false, false))
    }
    match keyword_rest_name(kws) {
      Some(name) => ordered_locals.push((name + "...", false, false))
      None => ()
    }
    extra_locals = ordered_locals
  }
  let custom = fn(cctx : LoweringContext, cir : LinearIR) -> Unit {
    emit_kwcall_ir(
      kws,
      body_name,
      params,
      ordered && !use_ssa_temps,
      kwcall_sig,
      cctx,
      cir,
      closure_body=!closure_body_name.is_empty(),
    )
  }
  ignore(
    compile_single_method(
      kwcall_sig,
      @expr.Value::Nothing,
      source,
      ctx,
      ir,
      false,
      false,
      true,
      Some(shared_typevars),
      false,
      is_kwcall_self=true,
      all_nospecialize~,
      keyword_original_name=name,
      extra_locals~,
      newvar_locals=newvars,
      custom_body=Some(custom),
      keyword_body_ref_name=if closure_body_name.is_empty() {
        None
      } else {
        Some(body_name)
      },
      kwcall_closure_type=if closure_outer_type.is_empty() {
        None
      } else {
        Some(closure_outer_type)
      },
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
}

///|
fn make_kwcall_signature(
  pos_sig : @expr.Value,
  params : Array[@expr.Value],
  unused_self~ : Bool = false,
) -> @expr.Value {
  let self_param = @expr.Value::Sym(
    if unused_self {
      "#unused#"
    } else {
      "#kwcall_self#"
    },
  )
  let kws_param = @expr.Value::Sym("kws")
  let original_param = @expr.Value::Sym("#self#")
  let all_params = [self_param, kws_param, original_param, ..params]
  map_signature_parameters(pos_sig, all_params)
}

///|
fn keyword_rest_name(kws : Array[@expr.Value]) -> String? {
  for kw in kws {
    if keyword_is_vararg(kw) {
      return Some(keyword_decl_name(kw))
    }
  }
  None
}

///|
fn kw_slot(ctx : LoweringContext, name : String) -> SyntaxTree {
  match ctx.lookup_slot(name) {
    Some(id) => ctx.slot_ref(name, id)
    None => global_node(ctx, name)
  }
}

///|
fn kw_kws_slot(ctx : LoweringContext) -> SyntaxTree {
  kw_slot(ctx, "kws")
}

///|
fn emit_kwcall_ir(
  kws : Array[@expr.Value],
  body_name : String,
  pos_params : Array[@expr.Value],
  ordered : Bool,
  method_sig : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  closure_body~ : Bool = false,
) -> Unit {
  let kws_arg = kw_kws_slot(ctx)
  ctx.mark_slot_read(slot_id_of(kws_arg))
  let self_arg = kw_slot(ctx, "#self#")
  ctx.mark_slot_read(slot_id_of(self_arg))
  for param in pos_params {
    let arg = kw_slot(ctx, parameter_name(param))
    ctx.mark_slot_read(slot_id_of(arg))
  }
  let kw_values : Array[SyntaxTree] = []
  for kw in kws {
    if keyword_is_vararg(kw) {
      continue
    }
    let name = keyword_decl_name(kw)
    let sym = symbol_node(name)
    let has = emit_tmp(ctx, ir, core_call("isdefined", [kws_arg, sym]))
    let use_value = ctx.fresh_label()
    let done = ctx.fresh_label()
    ir.statements.push(
      SyntaxTree::labeled_node("gotoifnot", use_value.to_string(), [has]),
    )
    let field = core_call("getfield", [kws_arg, sym])
    let value = emit_keyword_typecheck(kw, field, sym, method_sig, ctx, ir)
    let tmp = kw_slot(ctx, "#kwtmp#")
    ctx.mark_slot_read(slot_id_of(tmp))
    if ordered {
      ir.statements.push(SyntaxTree::node("=", [tmp, value]))
    } else {
      ir.statements.push(
        SyntaxTree::node("=", [tmp, valid_kw_rhs(value, ctx, ir)]),
      )
    }
    ir.statements.push(SyntaxTree::labeled_node("goto", done.to_string(), []))
    ir.statements.push(
      SyntaxTree::labeled_node("label", use_value.to_string(), []),
    )
    let default = match keyword_default_value(kw) {
      Some(expr) =>
        compile_value(expr, ctx, ir, true, false).unwrap_or(
          SyntaxTree::leaf("nothing"),
        )
      None => {
        let err = emit_tmp(ctx, ir, core_call("UndefKeywordError", [sym]))
        SyntaxTree::node("call", [SyntaxTree::leaf("core", value="throw"), err])
      }
    }
    let default_is_slot = default.head == "slot"
    let default = if default_is_slot {
      emit_tmp(ctx, ir, default)
    } else if ordered {
      default
    } else {
      valid_kw_rhs(default, ctx, ir)
    }
    let folded_default = if !default_is_slot && default.head == "ssavalue" {
      match take_last_ssa_rvalue(ir, default) {
        Some(rhs) if rhs.head == "call" &&
          rhs.children().get(0) is Some(callee) &&
          callee.head == "top" &&
          callee.value.unwrap_or("") == "getindex" => Some(rhs)
        Some(rhs) => {
          let id = default.value.unwrap_or("")
          ir.statements.push(SyntaxTree::labeled_node("ssa_def", id, [rhs]))
          None
        }
        None => None
      }
    } else {
      None
    }
    match folded_default {
      Some(rhs) => ir.statements.push(SyntaxTree::node("=", [tmp, rhs]))
      None => ir.statements.push(SyntaxTree::node("=", [tmp, default]))
    }
    ir.statements.push(SyntaxTree::labeled_node("label", done.to_string(), []))
    if ordered {
      let named = kw_slot(ctx, name)
      let value_read = emit_tmp(ctx, ir, tmp)
      ir.statements.push(SyntaxTree::node("=", [named, value_read]))
      ctx.mark_slot_defined(slot_id_of(named))
      ctx.mark_slot_read(slot_id_of(named))
      kw_values.push(named)
    } else {
      let value_read = emit_tmp(ctx, ir, tmp)
      kw_values.push(value_read)
    }
  }
  let rest_name = keyword_rest_name(kws)
  match rest_name {
    Some(name) => {
      let named_names : Array[SyntaxTree] = []
      for kw in kws {
        if !keyword_is_vararg(kw) {
          named_names.push(symbol_node(keyword_decl_name(kw)))
        }
      }
      let excess = if named_names.is_empty() {
        kws_arg
      } else {
        let tuple = emit_tmp(ctx, ir, core_call("tuple", named_names))
        let named_tuple_type = emit_tmp(
          ctx,
          ir,
          core_call("apply_type", [
            SyntaxTree::leaf("core", value="NamedTuple"),
            tuple,
          ]),
        )
        emit_tmp(ctx, ir, top_call("structdiff", [kws_arg, named_tuple_type]))
      }
      let pairs = top_call("pairs", [excess])
      let rest_slot = kw_slot(ctx, name + "...")
      ctx.mark_slot_defined(slot_id_of(rest_slot))
      ir.statements.push(SyntaxTree::node("=", [rest_slot, pairs]))
      ctx.mark_slot_read(slot_id_of(rest_slot))
      kw_values.push(rest_slot)
    }
    None => {
      let keys = emit_tmp(ctx, ir, top_call("keys", [kws_arg]))
      let names : Array[SyntaxTree] = []
      for kw in kws {
        names.push(symbol_node(keyword_decl_name(kw)))
      }
      let tuple = emit_tmp(ctx, ir, core_call("tuple", names))
      let diff = emit_tmp(ctx, ir, top_call("diff_names", [keys, tuple]))
      let empty = emit_tmp(ctx, ir, top_call("isempty", [diff]))
      let ok_label = ctx.fresh_label()
      let done_label = ctx.fresh_label()
      ir.statements.push(
        SyntaxTree::labeled_node("gotoifnot", ok_label.to_string(), [empty]),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("goto", done_label.to_string(), []),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("label", ok_label.to_string(), []),
      )
      let err_args = [kws_arg, kw_slot(ctx, "#self#")]
      let err_args_all = err_args
      for param in pos_params {
        err_args_all.push(kw_slot(ctx, parameter_name(param)))
      }
      ir.statements.push(top_call("kwerr", err_args_all))
      ir.statements.push(
        SyntaxTree::labeled_node("label", done_label.to_string(), []),
      )
    }
  }
  let call_args : Array[SyntaxTree] = [
    if closure_body {
      core_call("getfield", [kw_slot(ctx, "#self#"), symbol_node(body_name)])
    } else {
      global_node(ctx, body_name)
    },
    ..kw_values,
  ]
  let call_args_all = call_args
  call_args_all.push(kw_slot(ctx, "#self#"))
  for param in pos_params {
    call_args_all.push(kw_slot(ctx, parameter_name(param)))
  }
  let callee = emit_tmp(ctx, ir, call_args_all[0])
  call_args_all[0] = callee
  let call = SyntaxTree::node("call", call_args_all)
  let result = emit_tmp(ctx, ir, call)
  emit_return_value(ctx, ir, result)
}

///|
/// 非 ordered 路径把 `(= #kwtmp# rhs)` 直接打印在赋值行内，
/// 因此 globalref / slot 等非 SSA 参数需要先编号。
fn valid_kw_rhs(
  value : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  if is_valid_body_argument(ctx, value) || is_valid_local_rvalue(value) {
    value
  } else {
    emit_tmp(ctx, ir, value)
  }
}

///|
fn emit_keyword_typecheck(
  kw : @expr.Value,
  value : SyntaxTree,
  sym : SyntaxTree,
  method_sig : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let ty = keyword_decl_type(kw)
  match ty {
    @expr.Value::Sym("Any") => value
    _ if expression_mentions_keyword_only_sp(ty, method_sig, ctx) => value
    _ => {
      let value = emit_tmp(ctx, ir, value)
      let type_node = compile_type_expression(ty, ctx, ir)
      let type_arg = if type_node.head == "ssavalue" ||
        is_valid_body_argument(ctx, type_node) {
        type_node
      } else {
        emit_tmp(ctx, ir, type_node)
      }
      let isa = emit_tmp(ctx, ir, core_call("isa", [value, type_arg]))
      let done = ctx.fresh_label()
      let bad = ctx.fresh_label()
      ir.statements.push(
        SyntaxTree::labeled_node("gotoifnot", bad.to_string(), [isa]),
      )
      ir.statements.push(SyntaxTree::labeled_node("goto", done.to_string(), []))
      ir.statements.push(SyntaxTree::labeled_node("label", bad.to_string(), []))
      let bad_type = compile_type_expression(ty, ctx, ir)
      let bad_type_arg = if bad_type.head == "ssavalue" ||
        is_valid_body_argument(ctx, bad_type) {
        bad_type
      } else {
        emit_tmp(ctx, ir, bad_type)
      }
      let err = emit_tmp(
        ctx,
        ir,
        SyntaxTree::node("new", [
          SyntaxTree::leaf("core", value="TypeError"),
          symbol_node("keyword argument"),
          sym,
          bad_type_arg,
          value,
        ]),
      )
      ir.statements.push(
        SyntaxTree::node("call", [SyntaxTree::leaf("core", value="throw"), err]),
      )
      ir.statements.push(
        SyntaxTree::labeled_node("label", done.to_string(), []),
      )
      value
    }
  }
}

///|
/// 类型中仅由关键字使用的静态参数要到 body 方法才有值，
/// 因此不能在 kwcall 包装方法中执行 `isa` 检查。
fn expression_mentions_keyword_only_sp(
  value : @expr.Value,
  sig : @expr.Value,
  ctx : LoweringContext,
) -> Bool {
  match value {
    @expr.Value::Sym(name) if ctx.static_parameters.contains(name) =>
      !signature_uses_static_parameter(sig, name) &&
      !retained_typevar_bound_depends_on(name, sig)
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        if expression_mentions_keyword_only_sp(child, sig, ctx) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn _expression_mentions_static_parameter(
  value : @expr.Value,
  ctx : LoweringContext,
) -> Bool {
  match value {
    @expr.Value::Sym(name) => ctx.static_parameters.contains(name)
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        if _expression_mentions_static_parameter(child, ctx) {
          return true
        }
      }
      false
    }
    _ => false
  }
}
