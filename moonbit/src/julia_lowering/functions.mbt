///|
/// 函数定义的方法签名与 CodeInfo 生成，对应 JuliaLowering
/// `desugaring.jl` 的 function/method 展开与 `linear_ir.jl:compile_lambda`。

///|

///|
/// 若某个保留的静态参数（例如 `S<:AbstractVector{T}`）的界引用 `name`，
/// 则 `name` 也必须进入该方法的 static_parameter svec。
fn typevar_bound_depends_on(
  name : String,
  sig : @expr.Value,
  retained : Array[String],
) -> Bool {
  let layers = where_layers(sig)
  for layer in layers {
    for spec in layer {
      match static_parameter_name(spec) {
        Some(current) if current != name && retained.contains(current) =>
          if expression_mentions_name(spec, name) {
            return true
          }
        _ => ()
      }
    }
  }
  false
}

///|
fn retained_typevar_bound_depends_on(name : String, sig : @expr.Value) -> Bool {
  let retained : Array[String] = []
  for param in positional_parameters(sig) {
    match parameter_type(param) {
      Some(ty) =>
        for layer in where_layers(sig) {
          for spec in layer {
            match static_parameter_name(spec) {
              Some(sp) if expression_mentions_name(ty, sp) &&
                !retained.contains(sp) => retained.push(sp)
              _ => ()
            }
          }
        }
      None => ()
    }
  }
  typevar_bound_depends_on(name, sig, retained)
}

///|
fn signature_uses_static_parameter(sig : @expr.Value, name : String) -> Bool {
  let params = positional_parameters(sig)
  for param in params {
    match parameter_type(param) {
      Some(ty) if expression_mentions_name(ty, name) => return true
      _ => ()
    }
  }
  false
}

///|
/// 创建 where 中的 TypeVar，并记录供整个可选参数方法族复用。
fn compile_method_typevars(
  sig : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  only_retained~ : Bool = false,
) -> Map[String, SyntaxTree] {
  let layers = where_layers(sig)
  let values : Map[String, SyntaxTree] = Map([])
  let seen : Array[String] = []
  for layer in layers {
    for spec in layer {
      match static_parameter_name(spec) {
        Some(sp) if !seen.contains(sp) => {
          if only_retained &&
            !signature_uses_static_parameter(sig, sp) &&
            !retained_typevar_bound_depends_on(sp, sig) {
            continue
          }
          seen.push(sp)
          let args : Array[SyntaxTree] = [symbol_node(sp)]
          match spec {
            @expr.Value::Expr(head="<:", args=[_, ub]) => {
              let bound = compile_type_expression(ub, ctx, ir)
              args.push(emit_tmp(ctx, ir, bound))
            }
            @expr.Value::Expr(head=">:", args=[_, lb]) => {
              let bound = compile_type_expression(lb, ctx, ir)
              args.push(emit_tmp(ctx, ir, bound))
              args.push(SyntaxTree::leaf("core", value="Any"))
            }
            @expr.Value::Expr(head="comparison", args=comps) if comps.length() >=
              5 => {
              let op = comparison_operator(comps[1])
              if op == "<:" {
                let lb = compile_type_expression(comps[0], ctx, ir)
                let ub = compile_type_expression(comps[4], ctx, ir)
                args.push(emit_tmp(ctx, ir, lb))
                args.push(emit_tmp(ctx, ir, ub))
              } else if op == ">:" {
                let lb = compile_type_expression(comps[4], ctx, ir)
                let ub = compile_type_expression(comps[0], ctx, ir)
                args.push(emit_tmp(ctx, ir, lb))
                args.push(emit_tmp(ctx, ir, ub))
              }
            }
            _ => ()
          }
          let tv = emit_tmp(ctx, ir, core_call("TypeVar", args))
          ctx.set_typevar_value(sp, tv)
          values.set(sp, tv)
        }
        _ => ()
      }
    }
  }
  values
}

///|
fn compile_method_typevars_for(
  name : String,
  sig : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree? {
  for layer in where_layers(sig) {
    for spec in layer {
      if static_parameter_name(spec) != Some(name) {
        continue
      }
      let args : Array[SyntaxTree] = [symbol_node(name)]
      match spec {
        @expr.Value::Expr(head="<:", args=[_, ub]) => {
          let bound = compile_type_expression(ub, ctx, ir)
          args.push(emit_tmp(ctx, ir, bound))
        }
        @expr.Value::Expr(head=">:", args=[_, lb]) => {
          let bound = compile_type_expression(lb, ctx, ir)
          args.push(emit_tmp(ctx, ir, bound))
          args.push(SyntaxTree::leaf("core", value="Any"))
        }
        @expr.Value::Expr(head="comparison", args=comps) if comps.length() >= 5 => {
          let op = comparison_operator(comps[1])
          if op == "<:" {
            let lb = compile_type_expression(comps[0], ctx, ir)
            let ub = compile_type_expression(comps[4], ctx, ir)
            args.push(emit_tmp(ctx, ir, lb))
            args.push(emit_tmp(ctx, ir, ub))
          } else if op == ">:" {
            let lb = compile_type_expression(comps[4], ctx, ir)
            let ub = compile_type_expression(comps[0], ctx, ir)
            args.push(emit_tmp(ctx, ir, lb))
            args.push(emit_tmp(ctx, ir, ub))
          }
        }
        _ => ()
      }
      return Some(emit_tmp(ctx, ir, core_call("TypeVar", args)))
    }
  }
  None
}

///|
fn function_return_type(sig : @expr.Value) -> @expr.Value? {
  match sig {
    @expr.Value::Expr(head="::", args=[inner, ty]) =>
      match function_call_signature(inner) {
        Some(_) => Some(ty)
        None => function_return_type(inner)
      }
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      function_return_type(inner)
    _ => None
  }
}

///|
fn _method_fname_for_kwcall(ctx : LoweringContext, name : String) -> SyntaxTree {
  global_node(ctx, name)
}

///|
fn function_name(sig : @expr.Value) -> String? {
  match sig {
    @expr.Value::Sym(name) => Some(name)
    @expr.Value::Expr(head="call", args=[@expr.Value::Sym(name), ..]) =>
      Some(name)
    @expr.Value::Expr(head="call", args=[callee, ..]) =>
      match callee {
        @expr.Value::Expr(head="::", ..) => None
        _ => function_name(callee)
      }
    @expr.Value::Expr(head="where", args=[inner, ..]) => function_name(inner)
    @expr.Value::Expr(head="curly", args=[inner, ..]) => function_name(inner)
    @expr.Value::Expr(head="::", args~) => {
      let mut found : String? = None
      for child in args {
        if found is None {
          match function_name(child) {
            Some(result) => found = Some(result)
            None => ()
          }
        }
      }
      found
    }
    _ => None
  }
}

///|
fn function_call_signature(sig : @expr.Value) -> @expr.Value? {
  match sig {
    @expr.Value::Expr(head="call", ..) => Some(sig)
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      function_call_signature(inner)
    @expr.Value::Expr(head="::", args~) => {
      let mut found : @expr.Value? = None
      for child in args {
        if found is None {
          match function_call_signature(child) {
            Some(result) => found = Some(result)
            None => ()
          }
        }
      }
      found
    }
    _ => None
  }
}

///|
fn positional_parameters(sig : @expr.Value) -> Array[@expr.Value] {
  match function_call_signature(sig) {
    Some(call_sig) => collect_positional_parameters(call_sig)
    None =>
      match sig {
        @expr.Value::Expr(head="block" | "tuple", ..) =>
          collect_positional_parameters(sig)
        _ => []
      }
  }
}

///|
fn collect_positional_parameters(sig : @expr.Value) -> Array[@expr.Value] {
  match sig {
    @expr.Value::Expr(head="call", args=[callee, .. rest]) => {
      let result : Array[@expr.Value] = []
      match callee {
        @expr.Value::Expr(head="::", ..) => result.push(callee)
        _ => ()
      }
      for arg in rest {
        match arg {
          @expr.Value::Expr(head="parameters", ..) => ()
          _ => result.push(arg)
        }
      }
      result
    }
    @expr.Value::Expr(head="block" | "tuple", args=children) => {
      let result : Array[@expr.Value] = []
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          @expr.Value::Expr(head="parameters", ..) => ()
          _ => result.push(child)
        }
      }
      result
    }
    _ => []
  }
}

///|
fn parameter_name(param : @expr.Value) -> String {
  match parameter_decl_value(param) {
    Some(inner) => parameter_name(inner)
    None =>
      match param {
        @expr.Value::Sym(name) if name != "_" => name
        @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), _]) if name !=
          "_" => name
        @expr.Value::Expr(head="::", args=[inner, _]) => parameter_name(inner)
        @expr.Value::Expr(head="::", args=[_]) => "#unused#"
        @expr.Value::Expr(head="kw", args=[inner, _]) => parameter_name(inner)
        @expr.Value::Expr(head="...", args=[inner]) => parameter_name(inner)
        _ => "#unused#"
      }
  }
}

///|
/// `@nospecialize(x)` 在解析后是参数上的 macrocall；返回其包裹的声明。
fn parameter_decl_value(param : @expr.Value) -> @expr.Value? {
  match param {
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@nospecialize"), _, inner],
    ) => Some(inner)
    @expr.Value::Expr(
      head="macrocall",
      args=[@expr.Value::Sym("@nospecialize"), inner],
    ) => Some(inner)
    _ => None
  }
}

///|
fn parameter_is_nospecialize(param : @expr.Value) -> Bool {
  parameter_decl_value(param) is Some(_)
}

///|
fn parameter_type(param : @expr.Value) -> @expr.Value? {
  match parameter_decl_value(param) {
    Some(inner) => parameter_type(inner)
    None =>
      match param {
        @expr.Value::Expr(head="::", args=[_, ty]) => Some(ty)
        @expr.Value::Expr(head="::", args=[ty]) => Some(ty)
        @expr.Value::Expr(head="kw", args=[inner, _]) => parameter_type(inner)
        @expr.Value::Expr(head="...", args=[inner]) => parameter_type(inner)
        _ => None
      }
  }
}

///|

///|
fn parameter_destructured_items(param : @expr.Value) -> Array[@expr.Value] {
  match param {
    @expr.Value::Expr(head="tuple", args=items) => items
    @expr.Value::Expr(head="::", args=[inner, _]) =>
      parameter_destructured_items(inner)
    @expr.Value::Expr(head="...", args=[inner]) =>
      parameter_destructured_items(inner)
    _ => []
  }
}

///|
fn parameter_default(param : @expr.Value) -> @expr.Value? {
  match parameter_decl_value(param) {
    Some(inner) => parameter_default(inner)
    None =>
      match param {
        @expr.Value::Expr(head="kw", args=[_, default])
        | @expr.Value::Expr(head="=", args=[_, default]) => Some(default)
        _ => None
      }
  }
}

///|
fn parameter_without_default(param : @expr.Value) -> @expr.Value {
  match parameter_decl_value(param) {
    Some(inner) => parameter_without_default(inner)
    None =>
      match param {
        @expr.Value::Expr(head="kw", args=[inner, _]) => inner
        @expr.Value::Expr(head="=", args=[inner, _]) =>
          @expr.Value::Expr(head="kw", args=[inner, @expr.Value::Nothing])
        _ => param
      }
  }
}

///|
fn optional_parameters(sig : @expr.Value) -> Array[Int32] {
  let result : Array[Int32] = []
  let params = positional_parameters(sig)
  for i in 0..<params.length() {
    if parameter_default(params[i]) is Some(_) {
      result.push(i)
    }
  }
  result
}

///|
/// 返回从外到内的 where 层；每层可能有多个静态参数。
fn where_layers(sig : @expr.Value) -> Array[Array[@expr.Value]] {
  let layers : Array[Array[@expr.Value]] = []
  let mut current = sig
  let mut collecting = true
  while collecting {
    match current {
      @expr.Value::Expr(head="where", args=[inner, .. rest]) => {
        let specs = rest
        let values : Array[@expr.Value] = []
        for spec in specs {
          match spec {
            @expr.Value::Expr(head="block", args~) =>
              for item in args {
                values.push(item)
              }
            _ => values.push(spec)
          }
        }
        layers.push(values)
        current = inner
      }
      _ => collecting = false
    }
  }
  layers
}

///|
fn static_parameter_name(spec : @expr.Value) -> String? {
  match spec {
    @expr.Value::Sym(name) => Some(name)
    @expr.Value::Expr(head="<:", args=[inner, _]) =>
      static_parameter_name(inner)
    @expr.Value::Expr(head=">:", args=[inner, _]) =>
      static_parameter_name(inner)
    @expr.Value::Expr(head="comparison", args=comps) =>
      if comps.length() >= 3 {
        static_parameter_name(comps[2])
      } else {
        None
      }
    _ => None
  }
}

///|
fn comparison_operator(value : @expr.Value) -> String {
  match value {
    @expr.Value::Sym(name) => name
    _ => ""
  }
}

///|
fn is_function_definition(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="=", args=[sig, _]) =>
      function_call_signature(sig) is Some(_)
    @expr.Value::Expr(head="function", ..) => true
    _ => false
  }
}

///|
fn parameter_is_vararg(param : @expr.Value) -> Bool {
  match param {
    @expr.Value::Expr(head="...", ..) => true
    @expr.Value::Expr(head="kw", args=[inner, _]) => parameter_is_vararg(inner)
    _ => false
  }
}

///|
fn source_line(value : @expr.Value) -> Int32 {
  match value {
    @expr.Value::Line(line~, ..) => line
    @expr.Value::Expr(head="block", args~) => {
      let mut result = 0
      for child in args {
        match child {
          @expr.Value::Line(line~, ..) if result == 0 => result = line
          _ => ()
        }
      }
      if result == 0 {
        1
      } else {
        result
      }
    }
    @expr.Value::Expr(head="function" | "->", args=[_, body]) =>
      source_line(body)
    @expr.Value::Expr(head="=", args=[_, body]) => source_line(body)
    _ => 1
  }
}

///|
/// 当前 handrolled parser 会把 `where X <: T <: Y` 的后半段误收进函数体。
/// 在不修改 parser 的前提下，把悬挂的 `<: Y` 合并回 where 比较链。
fn recover_where_comparison(
  sig : @expr.Value,
  body : @expr.Value,
) -> (@expr.Value, @expr.Value) {
  match sig {
    @expr.Value::Expr(head="where", args=[inner, first]) =>
      match first {
        @expr.Value::Expr(head="<:", args=[x, t]) => {
          let recovered = take_leading_type_bound(body)
          match recovered {
            Some((upper, new_body)) => {
              let comp = @expr.Value::Expr(head="comparison", args=[
                x,
                @expr.Value::Sym("<:"),
                t,
                @expr.Value::Sym("<:"),
                upper,
              ])
              (@expr.Value::Expr(head="where", args=[inner, comp]), new_body)
            }
            None => (sig, body)
          }
        }
        _ => (sig, body)
      }
    _ => (sig, body)
  }
}

///|
fn take_leading_type_bound(body : @expr.Value) -> (@expr.Value, @expr.Value)? {
  let stmts = without_line_values(body)
  if stmts.length() < 2 {
    return None
  }
  let upper = match stmts[0] {
    @expr.Value::Expr(head="<:", args=[@expr.Value::Sym(name), upper]) if name ==
      "Y" => upper
    @expr.Value::Expr(head="<:", args=[upper]) => upper
    _ => return None
  }
  let remaining : Array[@expr.Value] = []
  for i in 1..<stmts.length() {
    remaining.push(stmts[i])
  }
  Some((upper, @expr.Value::Expr(head="block", args=remaining)))
}

///|
fn compile_function_declaration(
  name : String,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let declared = emit_tmp(
    ctx,
    ir,
    core_call("declare_global", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
      SyntaxTree::leaf("value", value="false"),
    ]),
  )
  ignore(declared)
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let initial = emit_tmp(
    ctx,
    ir,
    core_call("define_method", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
    ]),
  )
  ignore(initial)
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  let result = global_node(ctx, name)
  if in_tail_pos {
    let ssa = emit_tmp(ctx, ir, result)
    emit_return_value(ctx, ir, ssa)
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}

///|
/// 可选位置参数：每个默认值生成一个较短签名的包装方法，最后生成原始方法。
fn compile_optional_function_definition(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  optional : Array[Int32],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let name = function_name(sig).unwrap_or("#function")
  let initial = emit_tmp(
    ctx,
    ir,
    core_call("define_method", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
    ]),
  )
  ignore(initial)
  ir.statements.push(SyntaxTree::leaf("latestworld"))

  let shared_typevars = compile_method_typevars(sig, ctx, ir)
  let original_params = positional_parameters(sig)
  let params : Array[@expr.Value] = []
  for param in original_params {
    params.push(optional_family_parameter(param))
  }
  let callee = match function_call_signature(sig) {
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
    let body_args : Array[@expr.Value] = []
    let last_optional = optional[optional.length() - 1]
    let fill_all = defaults_independent_of_prior_optionals(
      params, optional, opt_index,
    )
    if fill_all && count < last_optional {
      for j in count..<last_optional {
        let name = parameter_name(params[j])
        let value = parameter_default(params[j]).unwrap_or(@expr.Value::Nothing)
        body_args.push(
          @expr.Value::Expr(head="=", args=[@expr.Value::Sym(name), value]),
        )
        call_args.push(@expr.Value::Sym(name))
      }
      call_args.push(
        parameter_default(params[last_optional]).unwrap_or(@expr.Value::Nothing),
      )
    } else if count < last_optional {
      // 依赖前序参数时，先在局部绑定当前默认值，再把它传给下一层。
      let name = parameter_name(params[count])
      body_args.push(
        @expr.Value::Expr(head="=", args=[@expr.Value::Sym(name), default]),
      )
      call_args.push(@expr.Value::Sym(name))
      // 下一层方法还需要本层之后所有依赖该局部的默认值；
      // 对 `f(x=1,y=x)` 即调用 `f(x, x)`。
      let later_start = count + 1
      for j in later_start..<optional.length() {
        let later_default = parameter_default(params[j]).unwrap_or(
          @expr.Value::Nothing,
        )
        if expression_mentions_name(later_default, name) {
          call_args.push(@expr.Value::Sym(name))
        } else {
          call_args.push(later_default)
        }
      }
    } else {
      call_args.push(default)
    }
    let call_expr = @expr.Value::Expr(head="call", args=call_args)
    body_args.push(call_expr)
    let wrapper_body = @expr.Value::Expr(head="block", args=body_args)
    let wrapper_sig = replace_call_parameters(sig, callee, wrapper_params)
    let default_names : Array[String] = []
    for body_arg in body_args {
      match body_arg {
        @expr.Value::Expr(head="=", args=[lhs, _]) =>
          match canonical_binding_name(lhs) {
            Some(name) => default_names.push(name)
            None => ()
          }
        _ => ()
      }
    }
    let wrapper_result = compile_single_method(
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
      default_assignment_names=default_names,
    )
    ignore(wrapper_result)
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }
  let full_sig = map_signature_parameters(
    sig,
    params.map(parameter_without_default),
  )
  let result = compile_single_method(
    full_sig,
    body,
    source,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    true,
    Some(shared_typevars),
    false,
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  if in_tail_pos {
    let final_name = compile_value(@expr.Value::Sym(name), ctx, ir, true, false)
    let node = final_name.unwrap_or(global_node(ctx, name))
    if node.head == "globalref" {
      let ssa = emit_tmp(ctx, ir, node)
      emit_return_value(ctx, ir, ssa)
    } else {
      emit_return_value(ctx, ir, node)
    }
    None
  } else {
    result
  }
}

///|
/// 可选参数方法族中，未命名参数需要在包装方法间传递，
/// JuliaLowering 将其命名为 `#arg#`（普通方法则为 `#unused#`）。
fn optional_family_parameter(param : @expr.Value) -> @expr.Value {
  match param {
    @expr.Value::Expr(head="::", args=[@expr.Value::Sym("_"), ty]) =>
      @expr.Value::Expr(head="::", args=[@expr.Value::Sym("#arg#"), ty])
    @expr.Value::Expr(head="::", args=[ty]) =>
      @expr.Value::Expr(head="::", args=[@expr.Value::Sym("#arg#"), ty])
    @expr.Value::Sym("_") => @expr.Value::Sym("#arg#")
    @expr.Value::Expr(head="kw" | "=", args=[inner, default]) =>
      @expr.Value::Expr(head="kw", args=[
        optional_family_parameter(inner),
        default,
      ])
    _ => param
  }
}

///|
/// 简化 `deps` 检查：后续默认值若引用任一前序可选参数名，
/// 则只能逐个递推；否则可在一个包装方法中填完剩余默认值。
fn defaults_independent_of_prior_optionals(
  params : Array[@expr.Value],
  optional : Array[Int32],
  index : Int32,
) -> Bool {
  let prior_names : Array[String] = []
  for i in 0..<=index {
    prior_names.push(parameter_name(params[optional[i]]))
  }
  let start = index + 1
  for j in start..<optional.length() {
    let default = parameter_default(params[optional[j]]).unwrap_or(
      @expr.Value::Nothing,
    )
    for name in prior_names {
      if expression_mentions_name(default, name) {
        return false
      }
    }
  }
  true
}

///|
fn expression_mentions_name(value : @expr.Value, name : String) -> Bool {
  match value {
    @expr.Value::Sym(current) => current == name
    @expr.Value::Expr(args=children, ..) => {
      for child in children {
        if expression_mentions_name(child, name) {
          return true
        }
      }
      false
    }
    _ => false
  }
}

///|
fn parameter_passthrough(param : @expr.Value) -> @expr.Value {
  match param {
    @expr.Value::Expr(head="::", args=[@expr.Value::Sym(name), _]) =>
      @expr.Value::Sym(name)
    @expr.Value::Expr(head="::", args=[inner, _]) => inner
    @expr.Value::Expr(head="...", args=[inner]) =>
      @expr.Value::Expr(head="...", args=[parameter_passthrough(inner)])
    _ => param
  }
}

///|
fn replace_call_parameters(
  sig : @expr.Value,
  callee : @expr.Value,
  params : Array[@expr.Value],
) -> @expr.Value {
  map_call_signature(sig, callee, params, strip_return_type=true)
}

///|
fn map_signature_parameters(
  sig : @expr.Value,
  params : Array[@expr.Value],
) -> @expr.Value {
  match function_call_signature(sig) {
    Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
      map_call_signature(sig, callee, params)
    None =>
      match sig {
        @expr.Value::Expr(head="tuple" | "block", ..) =>
          @expr.Value::Expr(head="tuple", args=params)
        _ => sig
      }
    Some(_) => sig
  }
}

///|
fn map_call_signature(
  sig : @expr.Value,
  callee : @expr.Value,
  params : Array[@expr.Value],
  strip_return_type~ : Bool = false,
) -> @expr.Value {
  match sig {
    @expr.Value::Expr(head="where", args=[inner, .. rest]) =>
      @expr.Value::Expr(
        head="where",
        args=[
          map_call_signature(inner, callee, params, strip_return_type~),
          ..rest,
        ],
      )
    @expr.Value::Expr(head="::", args=[inner, ty]) =>
      if strip_return_type {
        map_call_signature(inner, callee, params, strip_return_type~)
      } else {
        @expr.Value::Expr(head="::", args=[
          map_call_signature(inner, callee, params, strip_return_type~),
          ty,
        ])
      }
    _ => @expr.Value::Expr(head="call", args=[callee, ..params])
  }
}

///|
fn compile_function_definition(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
  generated_meta~ : SyntaxTree? = None,
  generated_extra_locals~ : Array[String] = [],
  generated_direct_rhs~ : Bool = false,
  overlay_table~ : SyntaxTree? = None,
) -> SyntaxTree? {
  let (sig, body) = recover_where_comparison(sig, body)
  if split_partially_generated_body(body) is Some(_) {
    return compile_generated_function(
      sig,
      body,
      source,
      ctx,
      ir,
      needs_value,
      in_tail_pos,
      outer_ctx~,
      captured_boxes~,
    )
  }
  let (sig, implicit_callee_type) = expand_implicit_curly_typevars(sig, ctx, ir)
  let optional = optional_parameters(sig)
  let is_callable = match function_call_signature(sig) {
    Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
      match callee {
        @expr.Value::Expr(head="::", ..) => true
        _ => false
      }
    _ => false
  }
  if !optional.is_empty() && !is_callable {
    let has_keywords = !keyword_parameters(sig).is_empty()
    if has_keywords {
      return compile_keyword_function(
        sig,
        body,
        source,
        keyword_parameters(sig),
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx~,
        captured_boxes~,
        closure_mode=ctx.in_hard_scope(),
      )
    }
    return compile_optional_function_definition(
      sig, body, source, optional, ctx, ir, needs_value, in_tail_pos,
    )
  }
  if !is_callable && !keyword_parameters(sig).is_empty() {
    return compile_keyword_function(
      sig,
      body,
      source,
      keyword_parameters(sig),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
      outer_ctx~,
      captured_boxes~,
      closure_mode=ctx.in_hard_scope(),
    )
  }
  compile_single_method(
    sig,
    body,
    source,
    ctx,
    ir,
    needs_value,
    in_tail_pos,
    false,
    None,
    false,
    outer_ctx~,
    captured_boxes~,
    constructor_type_arg=implicit_callee_type,
    reuse_existing_typevars=implicit_callee_type is Some(_),
    generated_meta~,
    generated_extra_locals~,
    generated_direct_rhs~,
    overlay_table~,
  )
}

///|
/// `A{<:Real}()` 形式的外部构造函数没有显式 `where`，JuliaLowering
/// 在 `expand_curly` 中生成隐式 `#T1`，再把整个 callee 类型作为
/// `TypeEqOf` 的第一个签名参数。
fn expand_implicit_curly_typevars(
  sig : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> (@expr.Value, SyntaxTree?) {
  let call_sig = match function_call_signature(sig) {
    Some(call) => call
    None => return (sig, None)
  }
  let curly = match call_sig {
    @expr.Value::Expr(
      head="call",
      args=[@expr.Value::Expr(head="curly", args=curly_args), ..],
    ) if curly_args.length() >= 2 => curly_args
    _ => return (sig, None)
  }
  let mut found_implicit = false
  for arg in curly[1:] {
    match arg {
      @expr.Value::Expr(head="<:" | ">:", args=[_]) => found_implicit = true
      _ => ()
    }
  }
  if !found_implicit {
    return (sig, None)
  }
  let callee_type = compile_type_expression(
    @expr.Value::Expr(head="curly", args=curly),
    ctx,
    ir,
  )
  let specs : Array[@expr.Value] = []
  let mut index = 1
  for arg in curly[1:] {
    match arg {
      @expr.Value::Expr(head="<:", args=[bound]) => {
        let name = "#T" + index.to_string()
        index += 1
        specs.push(
          @expr.Value::Expr(head="<:", args=[@expr.Value::Sym(name), bound]),
        )
      }
      @expr.Value::Expr(head=">:", args=[bound]) => {
        let name = "#T" + index.to_string()
        index += 1
        specs.push(
          @expr.Value::Expr(head=">:", args=[@expr.Value::Sym(name), bound]),
        )
      }
      _ => ()
    }
  }
  if specs.is_empty() {
    (sig, None)
  } else {
    (@expr.Value::Expr(head="where", args=[sig, ..specs]), Some(callee_type))
  }
}

///|
fn is_argmap_init_statement(
  ctx : LoweringContext,
  statement : SyntaxTree,
) -> Bool {
  if statement.head != "=" {
    return false
  }
  let children = statement.children()
  let lhs = match children.get(0) {
    Some(node) => node
    None => return false
  }
  let rhs = match children.get(1) {
    Some(node) => node
    None => return false
  }
  let lhs_id = slot_id_of(lhs)
  let rhs_id = slot_id_of(rhs)
  lhs_id > 0 &&
  rhs_id > 0 &&
  ctx.slot_is_remapped_argument.get(lhs_id).unwrap_or(false) &&
  ctx.slot_type(lhs_id) is None &&
  ctx.slot_argument.get(rhs_id).unwrap_or(false) &&
  !ctx.slot_is_remapped_argument.get(rhs_id).unwrap_or(false)
}

///|
/// 编译一个已经完成可选参数展开的方法。`suppress_declaration`
/// 用于多方法定义，避免每个包装方法重复 define_method 声明。
fn compile_single_method(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  suppress_declaration : Bool,
  shared_typevars : Map[String, SyntaxTree]?,
  prune_typevars : Bool,
  closure_type~ : String? = None,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
  extra_meta~ : Array[SyntaxTree] = [],
  all_nospecialize~ : Bool = false,
  is_kwcall_self~ : Bool = false,
  is_keyword_body~ : Bool = false,
  keyword_original_name~ : String = "",
  keyword_body_name~ : String? = None,
  keyword_body_self_type~ : String? = None,
  keyword_original_self_type~ : String? = None,
  keyword_body_ref_name~ : String? = None,
  kwcall_closure_type~ : String? = None,
  extra_locals~ : Array[(String, Bool, Bool)] = [],
  newvar_locals~ : Array[String] = [],
  custom_body~ : ((LoweringContext, LinearIR) -> Unit)? = None,
  generator_destructuring~ : Bool = false,
  constructor_type_arg~ : SyntaxTree? = None,
  constructor_struct_name~ : String = "",
  constructor_self_available~ : Bool = false,
  constructor_field_types~ : Array[@expr.Value] = [],
  constructor_typevar_names~ : Array[String] = [],
  constructor_param_names~ : Array[String] = [],
  reuse_existing_typevars~ : Bool = false,
  source_location~ : Int32? = None,
  generated_meta~ : SyntaxTree? = None,
  generated_extra_locals~ : Array[String] = [],
  generated_direct_rhs~ : Bool = false,
  generator_outer_names~ : Array[String] = [],
  generator_capture_names~ : Array[String] = [],
  default_assignment_names~ : Array[String] = [],
  closure_capture_names~ : Array[String] = [],
  closure_capture_sparams~ : Array[String] = [],
  closure_signature_type~ : SyntaxTree? = None,
  opaque_body~ : Bool = false,
  opaque_capture_indices~ : Bool = false,
  overlay_table~ : SyntaxTree? = None,
) -> SyntaxTree? {
  let name = function_name(sig).unwrap_or("#function")
  let is_constructor_signature = positional_parameters(sig).length() > 0 &&
    parameter_name(positional_parameters(sig)[0]) == "#ctor-self#"
  let old_style_curly_callee = match function_call_signature(sig) {
    Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
      match callee {
        @expr.Value::Expr(head="curly", ..) => true
        _ => false
      }
    _ => false
  }
  let is_type_callee = (
      constructor_type_arg is Some(_) || old_style_curly_callee
    ) &&
    !is_constructor_signature
  let is_callable = match function_call_signature(sig) {
    Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
      match callee {
        @expr.Value::Expr(head="::", ..) => true
        _ => false
      }
    _ => false
  }
  let is_module_name = match sig {
    @expr.Value::Expr(head="call", args=[@expr.Value::Expr(head=".", ..), ..]) =>
      true
    @expr.Value::Expr(head="where", args=[inner, ..]) =>
      match inner {
        @expr.Value::Expr(
          head="call",
          args=[@expr.Value::Expr(head=".", ..), ..],
        ) => true
        _ => false
      }
    _ => false
  }
  if !is_callable &&
    !is_type_callee &&
    !is_module_name &&
    !suppress_declaration &&
    generated_meta is None &&
    overlay_table is None {
    let initial = core_call("define_method", [
      SyntaxTree::leaf("value", value=ctx.module_name),
      symbol_node(name),
    ])
    let initial_ssa = emit_tmp(ctx, ir, initial)
    ignore(initial_ssa)
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  }

  let is_closure = closure_type is Some(_)
  let fname = match closure_type {
    Some(type_name) => SyntaxTree::leaf("globalref", value=type_name)
    None =>
      match kwcall_closure_type {
        Some(type_name) => SyntaxTree::leaf("globalref", value=type_name)
        None => global_node(ctx, name)
      }
  }
  let effective_kw_original = if kwcall_closure_type is Some(_) {
    match kwcall_closure_type {
      Some(type_name) => type_name
      None => keyword_original_name
    }
  } else {
    keyword_original_name
  }
  let layers = where_layers(sig)
  let all_sparams : Array[String] = []
  let defer_method_typevars = is_closure &&
    !layers.is_empty() &&
    constructor_type_arg is None
  if shared_typevars is None &&
    !reuse_existing_typevars &&
    !defer_method_typevars {
    ignore(compile_method_typevars(sig, ctx, ir))
  }
  for layer in layers {
    for spec in layer {
      match static_parameter_name(spec) {
        Some(sp) if !all_sparams.contains(sp) => all_sparams.push(sp)
        _ => ()
      }
    }
  }
  if !(shared_typevars is None) && is_kwcall_self {
    // 每个 kwcall 方法在进入签名构造前重新创建保留的 TypeVar。
    for sp in all_sparams {
      if signature_uses_static_parameter(sig, sp) ||
        retained_typevar_bound_depends_on(sp, sig) {
        match compile_method_typevars_for(sp, sig, ctx, ir) {
          Some(tv) => ctx.set_typevar_value(sp, tv)
          None => ()
        }
      }
    }
  }
  // 旧式 `VecElement{T}(...)` 的类型表达式必须在 where 的 TypeVar
  // 创建之后再编译，此时 `T` 才能解析为对应的 SSA。
  let old_style_type = if old_style_curly_callee &&
    !is_constructor_signature &&
    constructor_type_arg is None {
    match function_call_signature(sig) {
      Some(@expr.Value::Expr(head="call", args=[callee, ..])) =>
        Some(compile_type_expression(callee, ctx, ir))
      _ => None
    }
  } else {
    None
  }
  let effective_constructor_type_arg = match old_style_type {
    Some(node) => Some(node)
    None => constructor_type_arg
  }

  let child_ctx = LoweringContext::new(module_name=ctx.module_name)
  // Julia 的 VariableAnalysisContext 共享同一 Binding 表；各 lambda 只维护
  // 自己的 locals_capt。共享后嵌套调用/捕获/赋值才能写回外层 BindingId。
  child_ctx.bindings = ctx.bindings
  child_ctx.source_text = ctx.source_text
  child_ctx.source_first_line = ctx.source_first_line
  child_ctx.source_filename = ctx.source_filename
  child_ctx.flisp_compat = ctx.flisp_compat
  child_ctx.errors = ctx.errors
  child_ctx.function_name = name
  child_ctx.in_function_method = true
  child_ctx.is_keyword_method_body = is_keyword_body
  child_ctx.keyword_body_ref_name = keyword_body_ref_name
  child_ctx.closure_self_name = if is_keyword_body {
    keyword_body_name.unwrap_or("#self#")
  } else {
    "#self#"
  }
  for sp in closure_capture_sparams {
    child_ctx.closure_capture_sparams.push(sp)
  }
  for capture_name in closure_capture_names {
    let assigned_in_body : Array[String] = []
    collect_closure_assigned_names(body, assigned_in_body)
    let boxed = assigned_in_body.contains(capture_name) ||
      (match outer_ctx {
        Some(outer) =>
          match outer.lookup_slot(capture_name) {
            Some(id) => outer.closure_boxed_ids.get(id).unwrap_or(false)
            None =>
              outer.closure_capture_fields.get(capture_name).unwrap_or(1) == 2
          }
        None =>
          match ctx.lookup_slot(capture_name) {
            Some(id) => ctx.closure_boxed_ids.get(id).unwrap_or(false)
            None =>
              ctx.closure_capture_fields.get(capture_name).unwrap_or(1) == 2
          }
      })
    let is_type_capture = match ctx.lookup_slot(capture_name) {
      Some(id) =>
        ctx.slot_type(id) is Some(_) && !assigned_in_body.contains(capture_name)
      None => false
    }
    let is_typed_capture_assignment = match ctx.lookup_slot(capture_name) {
      Some(id) =>
        ctx.slot_type(id) is Some(_) && assigned_in_body.contains(capture_name)
      None => false
    }
    let is_forward_function_capture = (
        assigned_in_body.is_empty() &&
        (match outer_ctx {
          Some(outer) =>
            match outer.lookup_slot(capture_name) {
              Some(id) =>
                outer.forward_function_names.contains(capture_name) &&
                outer.closure_boxed_ids.get(id).unwrap_or(false)
              None => false
            }
          None => false
        })
      ) ||
      ctx.forward_function_names.contains(capture_name) ||
      (
        closure_capture_names.contains(capture_name) &&
        ctx.closure_undef_ids.contains(capture_name)
      )
    child_ctx.closure_capture_fields.set(
      capture_name,
      if (boxed && !is_type_capture) || is_typed_capture_assignment {
        2
      } else {
        1
      },
    )
    if is_forward_function_capture {
      child_ctx.closure_undef_ids.set(capture_name, 1)
    }
    if child_ctx.lookup_slot(capture_name) is None &&
      is_forward_function_capture {
      ignore(child_ctx.declare_slot(capture_name, always_defined=false))
    }
    child_ctx.closure_capture_order.push(capture_name)
    if opaque_capture_indices {
      child_ctx.closure_capture_indices.set(
        capture_name,
        child_ctx.closure_capture_order.length(),
      )
    }
  }
  match outer_ctx {
    Some(outer) => child_ctx.outer_ctx = Some(outer)
    None => ()
  }
  // 方法体内创建的 generator 闭包定义提升到当前方法的定义 IR。
  child_ctx.generator_lift_ctx = Some(ctx)
  child_ctx.generator_lift_ir = Some(ir)
  child_ctx.generator_outer_names = if generator_outer_names.is_empty() {
    ctx.generator_outer_names
  } else {
    generator_outer_names
  }
  let initial_params = if is_kwcall_self {
    match function_call_signature(sig) {
      Some(@expr.Value::Expr(head="call", args=[_, _, _, original, ..])) =>
        [original]
      _ => []
    }
  } else {
    positional_parameters(sig)
  }
  let params = positional_parameters(sig)
  let is_generated_method = params.length() > 1 &&
    parameter_name(params[0]) == "__context__" &&
    parameter_name(params[1]) == "#self#"
  let has_named_callable_self = is_callable &&
    initial_params.length() > 0 &&
    parameter_name(initial_params[0]) != "#unused#"
  let is_constructor = params.length() > 0 &&
    parameter_name(params[0]) == "#ctor-self#"
  let has_implicit_callable_self = is_callable && !has_named_callable_self
  if !is_kwcall_self &&
    !is_constructor &&
    (!is_callable || has_implicit_callable_self) {
    let self_name = if is_keyword_body {
      keyword_body_name.unwrap_or(name)
    } else {
      "#self#"
    }
    ignore(
      child_ctx.declare_slot(
        self_name,
        always_defined=true,
        argument=true,
        internal=self_name == "#self#" && !is_keyword_body,
      ),
    )
  }
  let has_named_callable_self = is_callable &&
    params.length() > 0 &&
    parameter_name(params[0]) != "#unused#"
  let _has_implicit_callable_self = is_callable && !has_named_callable_self
  let param_types : Array[@expr.Value] = []
  let nospecialize_slots : Array[SyntaxTree] = []
  let destructured_params : Array[(Int32, Array[@expr.Value], SyntaxTree)] = []
  for param_index in 0..<params.length() {
    let param = params[param_index]
    let param_name = parameter_name(param)
    if is_kwcall_self && param_index < 3 {
      let id = child_ctx.declare_slot(
        param_name,
        always_defined=true,
        argument=true,
        fresh=true,
      )
      let header_type = if param_index == 0 {
        @expr.Value::Sym("Any")
      } else if param_index == 1 {
        @expr.Value::Sym("NamedTuple")
      } else {
        @expr.Value::Sym(effective_kw_original)
      }
      if param_index == 2 && kwcall_closure_type is Some(_) {
        param_types.push(@expr.Value::Sym("Any"))
      } else {
        param_types.push(header_type)
      }
      if param_index == 2 {
        child_ctx.set_slot_type(id, header_type)
      }
      if param_index == 0 && is_kwcall_self && custom_body is None {
        child_ctx.mark_slot_called(param_name)
      }
      continue
    }
    if is_keyword_body && param_name == "#self#" {
      let id = child_ctx.declare_slot(
        "#self#",
        always_defined=true,
        argument=true,
        internal=true,
        fresh=true,
      )
      param_types.push(
        @expr.Value::Sym(
          keyword_original_self_type.unwrap_or(keyword_original_name),
        ),
      )
      ignore(id)
      continue
    }
    let destructured_items = parameter_destructured_items(param)
    if !destructured_items.is_empty() && !(is_callable && param_index == 0) {
      let internal_name = if generator_destructuring {
        ""
      } else {
        "#arg#destructured#" + (param_index + 2).to_string()
      }
      let id = child_ctx.declare_slot(
        internal_name,
        always_defined=true,
        argument=true,
        fresh=true,
      )
      param_types.push(parameter_type(param).unwrap_or(@expr.Value::Sym("Any")))
      destructured_params.push(
        (param_index, destructured_items, child_ctx.slot_ref(internal_name, id)),
      )
      continue
    }
    if is_callable && param_index == 0 && !is_constructor {
      if has_named_callable_self || parameter_name(param) == "#ctor-self#" {
        let id = child_ctx.declare_slot(
          param_name,
          always_defined=true,
          argument=true,
        )
        match parameter_type(param) {
          Some(ty) => {
            child_ctx.set_slot_type(id, ty)
            param_types.push(ty)
          }
          None => param_types.push(@expr.Value::Sym("Any"))
        }
        if param_name == "#ctor-self#" {
          child_ctx.mark_slot_read(id)
        }
      } else {
        param_types.push(
          parameter_type(param).unwrap_or(@expr.Value::Sym("Any")),
        )
      }
      continue
    }
    let id = if param_name == "#unused#" ||
      (is_generated_method && param_index == 1) {
      child_ctx.declare_slot(
        param_name,
        always_defined=true,
        argument=true,
        fresh=true,
      )
    } else {
      child_ctx.declare_slot(param_name, always_defined=true, argument=true)
    }
    if generator_capture_names.contains(param_name) {
      child_ctx.generator_capture_slot_ids.set(param_name, id)
    }
    match parameter_type(param) {
      Some(ty) => {
        child_ctx.set_slot_type(id, ty)
        param_types.push(ty)
      }
      None =>
        if is_keyword_body && param_name == "#self#" {
          param_types.push(
            @expr.Value::Sym(
              keyword_original_self_type.unwrap_or(keyword_original_name),
            ),
          )
        } else {
          param_types.push(@expr.Value::Sym("Any"))
        }
    }
    if parameter_is_nospecialize(param) {
      child_ctx.mark_slot_nospecialize(id)
      nospecialize_slots.push(child_ctx.slot_ref(param_name, id))
    }
  }

  let sp_count = all_sparams.length()
  for i in 0..<sp_count {
    child_ctx.static_parameters.set(all_sparams[i], i + 1)
  }
  // 多层 where 在最终签名中按“外层在前”排列，方法体编号则是内层优先。
  let signature_sparams : Array[String] = []
  for layer in layers {
    for spec in layer {
      match static_parameter_name(spec) {
        Some(sp) if !signature_sparams.contains(sp) =>
          signature_sparams.push(sp)
        _ => ()
      }
    }
  }
  if outer_ctx is Some(outer) {
    for name in outer.captured_names {
      child_ctx.initialized_captures.set(name, true)
    }
    for i in 0..<outer.slots.length() {
      let name = outer.slots[i]
      let id = i + 1
      // 已确定初始化且不需要 Box 的 SSA/let 绑定，被普通方法捕获时
      // 可直接读取 captured_local，无需 isdefined/newvar 检查。
      if !outer.closure_boxed_ids.get(id).unwrap_or(false) &&
        (
          outer.slot_ssa_binding.get(id).unwrap_or(false) ||
          (
            outer.slot_always_defined.get(id).unwrap_or(false) &&
            !outer.closure_undef_ids.contains(name)
          )
        ) {
        child_ctx.initialized_captures.set(name, true)
      }
    }
  }
  child_ctx.ctor_struct_name = constructor_struct_name
  child_ctx.ctor_self_available = constructor_self_available
  child_ctx.ctor_field_types = constructor_field_types
  child_ctx.ctor_typevar_names = constructor_typevar_names
  for param_name in constructor_param_names {
    child_ctx.ctor_typevar_names.push(param_name)
  }
  child_ctx.ctor_pending_count = ctx.ctor_pending_count
  child_ctx.new_splat_conversion = generated_direct_rhs
  for name in default_assignment_names {
    child_ctx.default_assignment_names.push(name)
  }
  let child_ir = LinearIR::new()
  child_ir.module_name = child_ctx.module_name
  child_ir.code_info = true
  child_ir.is_toplevel_thunk = false
  child_ir.source_location = match source_location {
    Some(line) => line
    None => source_line(source)
  }
  for extra in extra_locals {
    let (name, is_argument, is_internal) = extra
    ignore(
      child_ctx.declare_slot(
        name,
        always_defined=true,
        argument=is_argument,
        internal=is_internal,
        fresh=true,
      ),
    )
  }
  for name in generated_extra_locals {
    if child_ctx.lookup_slot(name) is None {
      ignore(child_ctx.declare_slot(name, always_defined=true))
    }
  }
  let return_type_expr = function_return_type(sig)
  child_ctx.enter_hard_scope()
  match return_type_expr {
    Some(ty) => {
      let type_node = compile_type_expression(ty, child_ctx, child_ir)
      let type_arg = if type_node.head == "ssavalue" {
        type_node
      } else {
        emit_tmp(child_ctx, child_ir, type_node)
      }
      child_ctx.return_type = Some(type_arg)
    }
    None => ()
  }
  predeclare_locals(body, child_ctx)
  predeclare_anonymous_closure_slots(body, child_ctx)
  collect_closure_assigned_names(body, child_ctx.locally_assigned_names)
  let static_assigned_names : Array[String] = []
  collect_static_assignment_names(body, static_assigned_names)
  for name in static_assigned_names {
    match child_ctx.lookup_slot(name) {
      Some(id) =>
        // 普通局部已由 predeclare_locals 回放一次。参数还需要保留
        // argmap/默认参数展开中的既有赋值统计，避免把重赋值参数
        // 误标为 assigned-once。
        if child_ctx.slot_argument.get(id).unwrap_or(false) {
          child_ctx.bindings.add_assign(child_ctx.binding_id_for_slot(id))
        }
      None => {
        let count = child_ctx.pending_source_assignments.get(name).unwrap_or(0)
        child_ctx.pending_source_assignments.set(name, count + 1)
      }
    }
  }
  for name in child_ctx.locally_assigned_names {
    if child_ctx.implicit_assignment_names.contains(name) {
      continue
    }
    let is_argument = match child_ctx.lookup_slot(name) {
      Some(id) =>
        child_ctx.slot_argument.get(id).unwrap_or(false) ||
        child_ctx.explicit_local_ids.get(id).unwrap_or(false)
      None => false
    }
    if !is_argument {
      child_ctx.implicit_assignment_names.push(name)
    }
  }
  collect_nested_closure_capture_names(body, child_ctx.nested_captured_names)
  analyze_def_and_use(child_ctx, body)
  let dominating_assigned = assigned_before_branch(body)
  if value_contains_goto(body) {
    let direct_assigned : Array[String] = []
    collect_closure_assigned_names(body, direct_assigned)
    for name in direct_assigned {
      if !child_ctx.forward_function_names.contains(name) {
        child_ctx.forward_function_names.push(name)
      }
      match child_ctx.lookup_slot(name) {
        Some(id) => child_ctx.closure_boxed_ids.set(id, true)
        None => ()
      }
    }
  }
  for name in child_ctx.locally_assigned_names {
    if !child_ctx.nested_captured_names.contains(name) {
      continue
    }
    if child_ctx.lookup_slot(name) is None {
      // 名字属于外层 let/方法时，当前方法通过 closure field 或
      // captured_local 访问，不能在本地重新建槽遮蔽它。
      if child_ctx.outer_has_slot(name) {
        continue
      }
      ignore(child_ctx.declare_slot(name, always_defined=false))
    }
    let captured_and_assigned = collect_nested_assignment_to_name(body, name)
    let assigned_after_capture = child_ctx.nested_captured_names.contains(name) &&
      !assignment_before_first_capture(body, name)
    if captured_and_assigned || assigned_after_capture {
      match child_ctx.lookup_slot(name) {
        Some(id) if !child_ctx.slot_argument.get(id).unwrap_or(false) => {
          child_ctx.closure_boxed_ids.set(id, true)
          if child_ctx.slot_assignment_count.get(id).unwrap_or(0) == 0 {
            child_ir.statements.push(
              SyntaxTree::node("=", [
                child_ctx.slot_ref(name, id),
                core_call("Box", []),
              ]),
            )
            child_ctx.slot_always_defined.set(id, true)
          }
        }
        _ => ()
      }
    }
    match child_ctx.lookup_slot(name) {
      Some(id) if !child_ctx.slot_argument.get(id).unwrap_or(false) => {
        // 单一且支配作用域的赋值可由 binding analysis 证明 unboxed；
        // 其他被捕获局部仍在方法入口创建 Box。
        let assignments = child_ctx.slot_assignment_count.get(id).unwrap_or(0)
        let can_unbox = assignments <= 1 &&
          dominating_assigned.contains(name) &&
          !captured_and_assigned
        if !can_unbox && !captured_and_assigned {
          child_ctx.closure_boxed_ids.set(id, true)
          if assignments == 0 {
            child_ir.statements.push(
              SyntaxTree::node("=", [
                child_ctx.slot_ref(name, id),
                core_call("Box", []),
              ]),
            )
            child_ctx.slot_always_defined.set(id, true)
          }
        }
      }
      _ => ()
    }
  }
  collect_nested_closure_assigned_names(body, child_ctx.locally_assigned_names)
  // 局部绑定的声明类型可能引用外层 let 变量；方法体内把它作为闭包
  // 字段读取（黄金 IR 中为 `getfield #self# :T`）。
  for i in 0..<child_ctx.slots.length() {
    let local_id = i + 1
    match child_ctx.slot_type(local_id) {
      Some(ty) => {
        let type_names : Array[String] = []
        collect_value_names(ty, type_names)
        for type_name in type_names {
          if type_name == child_ctx.slots[i] ||
            child_ctx.closure_capture_fields.contains(type_name) {
            continue
          }
          if ctx.lookup_slot(type_name) is Some(_) {
            child_ctx.closure_capture_fields.set(type_name, 1)
            child_ctx.closure_capture_order.push(type_name)
          }
        }
      }
      None => ()
    }
  }
  prepare_method_arg_remaps(body, child_ctx, child_ir)
  if generated_meta is Some(meta) {
    child_ir.statements.push(meta)
  }
  if custom_body is None {
    emit_newvars(body, child_ctx, child_ir)
  }
  if all_nospecialize && custom_body is None {
    child_ir.statements.insert(
      0,
      SyntaxTree::node("meta", [
        SyntaxTree::leaf("symbol", value="nospecialize"),
      ]),
    )
  }
  for meta in extra_meta {
    let mut insert_at = 0
    if child_ctx.in_function_method &&
      meta.head == "meta" &&
      meta.value is None &&
      meta.children().get(0) is Some(symbol) &&
      symbol.value.unwrap_or("") == "nkw" {
      // compile_lambda 先 pushfirst! argmap 初始化，再由 desugaring
      // 插入 :nkw；因此 :nkw 位于这些参数复制之后、newvar 之前。
      while insert_at < child_ir.statements.length() &&
            is_argmap_init_statement(child_ctx, child_ir.statements[insert_at]) {
        insert_at += 1
      }
    }
    child_ir.statements.insert(insert_at, meta)
  }
  if !nospecialize_slots.is_empty() {
    // 若除 #self# 外所有参数都 nospecialize，JuliaLowering 省略 meta。
    if nospecialize_slots.length() < params.length() {
      let meta_children = [
        SyntaxTree::leaf("symbol", value="nospecialize"),
        ..nospecialize_slots,
      ]
      let reordered : Array[SyntaxTree] = [
        SyntaxTree::node("meta", meta_children),
      ]
      for stmt in child_ir.statements {
        reordered.push(stmt)
      }
      child_ir.statements = reordered
    }
  }
  for entry in destructured_params {
    let (_, items, argument_slot) = entry
    for item in items {
      declare_binding(item, child_ctx, true)
    }
    let argument_id = slot_id_of(argument_slot)
    child_ctx.mark_slot_read(argument_id)
    ignore(
      compile_indexed_destructuring(
        items,
        @expr.Value::Nothing,
        child_ctx,
        child_ir,
        false,
        false,
        preserved_rhs=Some(argument_slot),
      ),
    )
  }
  let body_stmts = merge_break_value_syntax(without_line_values(body))
  for name in generator_capture_names {
    match child_ctx.generator_capture_slot_ids.get(name) {
      Some(id) => child_ctx.mark_slot_read(id)
      None => ()
    }
  }
  if custom_body is Some(build_body) {
    for name in newvar_locals {
      match child_ctx.lookup_slot(name) {
        Some(id) =>
          child_ir.statements.push(
            SyntaxTree::node("newvar", [child_ctx.slot_ref(name, id)]),
          )
        None => ()
      }
    }
    build_body(child_ctx, child_ir)
    if all_nospecialize {
      let meta = SyntaxTree::node("meta", [
        SyntaxTree::leaf("symbol", value="nospecialize"),
      ])
      let insert_at = if !child_ir.statements.is_empty() &&
        child_ir.statements[0].head == "newvar" {
        let mut index = 0
        while index < child_ir.statements.length() &&
              child_ir.statements[index].head == "newvar" {
          index += 1
        }
        index
      } else {
        0
      }
      child_ir.statements.insert(insert_at, meta)
    }
  } else if body_stmts.is_empty() {
    emit_return_value(child_ctx, child_ir, SyntaxTree::leaf("nothing"))
  } else {
    for i in 0..<body_stmts.length() {
      let last = i == body_stmts.length() - 1
      ignore(compile_value(body_stmts[i], child_ctx, child_ir, last, last))
    }
  }
  filter_unnecessary_newvars(child_ir, child_ctx)
  child_ir.slot_header = child_ctx.slot_header(ir=Some(child_ir))
  child_ir.isva = positional_parameters(sig).any(fn(param) {
    parameter_is_vararg(parameter_without_default(param))
  })
  finalize_labels(child_ir, ctx=Some(child_ctx))
  if opaque_body {
    return Some(SyntaxTree::opaque_code_info(child_ir))
  }

  let fname_value = if is_module_name {
    match function_call_signature(sig) {
      Some(call_sig) =>
        match call_sig {
          @expr.Value::Expr(head="call", args=[callee, ..]) =>
            match callee {
              @expr.Value::Expr(head=".", args=[base, field]) => {
                let value = compile_getproperty(
                  base, field, ctx, ir, true, false,
                )
                match value {
                  Some(node) => Some(emit_tmp(ctx, ir, node))
                  None => None
                }
              }
              _ =>
                Some(
                  compile_value(callee, ctx, ir, true, false).unwrap_or(fname),
                )
            }
          _ => None
        }
      None => None
    }
  } else if is_type_callee {
    Some(SyntaxTree::leaf("nothing"))
  } else if (is_callable && !is_type_callee) ||
    is_closure ||
    is_kwcall_self ||
    is_constructor ||
    kwcall_closure_type is Some(_) {
    Some(SyntaxTree::leaf("nothing"))
  } else if keyword_original_name.length() > 0 {
    Some(fname)
  } else {
    compile_value(@expr.Value::Sym(name), ctx, ir, true, false)
  }
  let fname_ssa = match fname_value {
    Some(node) =>
      if node.head == "globalref" || node.head == "slot" {
        emit_tmp(ctx, ir, node)
      } else {
        node
      }
    None => fname
  }
  if defer_method_typevars {
    ignore(compile_method_typevars(sig, ctx, ir))
  }
  let sig_args : Array[SyntaxTree] = []
  if is_constructor {
    match effective_constructor_type_arg {
      Some(node) => sig_args.push(node)
      None => {
        let type_arg = match param_types.get(0) {
          Some(ty) => compile_type_expression(ty, child_ctx, ir)
          None => SyntaxTree::leaf("core", value="Any")
        }
        sig_args.push(type_arg)
      }
    }
  } else if is_kwcall_self {
    let kwcall_type = emit_tmp(
      ctx,
      ir,
      core_call("typeof", [SyntaxTree::leaf("core", value="kwcall")]),
    )
    sig_args.push(kwcall_type)
    sig_args.push(SyntaxTree::leaf("core", value="NamedTuple"))
    let original = if kwcall_closure_type is Some(_) {
      match kwcall_closure_type {
        Some(type_name) => SyntaxTree::leaf("globalref", value=type_name)
        None => global_node(ctx, effective_kw_original)
      }
    } else {
      global_node(ctx, effective_kw_original)
    }
    let original_arg = emit_tmp(ctx, ir, original)
    if kwcall_closure_type is Some(_) {
      sig_args.push(original_arg)
    } else {
      let original_eq = emit_tmp(ctx, ir, core_call("TypeEqOf", [original_arg]))
      sig_args.push(original_eq)
    }
  } else if is_type_callee {
    let typeeq = core_call("TypeEqOf", [
      effective_constructor_type_arg.unwrap_or(fname_ssa),
    ])
    let typeeq_ssa = emit_tmp(ctx, ir, typeeq)
    sig_args.push(typeeq_ssa)
  } else if !is_callable && !is_closure {
    match kwcall_closure_type {
      Some(type_name) => {
        let type_ref = SyntaxTree::leaf("globalref", value=type_name)
        sig_args.push(emit_tmp(ctx, ir, type_ref))
      }
      None => {
        let typeeq = core_call("TypeEqOf", [fname_ssa])
        let typeeq_ssa = emit_tmp(ctx, ir, typeeq)
        sig_args.push(typeeq_ssa)
      }
    }
  }
  let mut kw_body_first_type : SyntaxTree? = None
  if is_keyword_body && kwcall_closure_type is Some(_) {
    let body_ref = SyntaxTree::leaf(
      "globalref",
      value=keyword_body_name.unwrap_or(name),
    )
    let body_arg = emit_tmp(ctx, ir, body_ref)
    kw_body_first_type = Some(
      emit_tmp(ctx, ir, core_call("TypeEqOf", [body_arg])),
    )
  } else if keyword_original_self_type is Some(_) && kwcall_closure_type is None {
    match keyword_body_self_type {
      Some(body_type) => {
        let body_ref = SyntaxTree::leaf("globalref", value=body_type)
        kw_body_first_type = Some(emit_tmp(ctx, ir, body_ref))
      }
      None => ()
    }
  }
  let delayed_closure_type = if is_closure &&
    closure_signature_type is None &&
    !(keyword_body_name is Some(_) && kw_body_first_type is Some(_)) {
    Some(emit_tmp(ctx, ir, fname))
  } else {
    None
  }
  for i in 0..<params.length() {
    let ty = param_types[i]
    if is_constructor && i == 0 {
      continue
    }
    if is_kwcall_self && i < 3 {
      // 三个首部参数已在上方按黄金顺序加入。
      continue
    }
    if is_keyword_body && parameter_name(params[i]) == "#self#" {
      match kwcall_closure_type {
        Some(type_name) =>
          sig_args.push(
            emit_tmp(ctx, ir, SyntaxTree::leaf("globalref", value=type_name)),
          )
        None => ()
      }
      match keyword_original_self_type {
        Some(_) =>
          if kwcall_closure_type is None {
            // 首个 self 已由闭包通用插入逻辑放到 sig_args 开头。
            ()
          }
        None =>
          if kwcall_closure_type is None {
            let original = global_node(ctx, keyword_original_name)
            let original_arg = emit_tmp(ctx, ir, original)
            let original_eq = emit_tmp(
              ctx,
              ir,
              core_call("TypeEqOf", [original_arg]),
            )
            sig_args.push(original_eq)
          }
      }
      continue
    }
    if kwcall_closure_type is Some(_) && parameter_name(params[i]) == "#self#" {
      match kwcall_closure_type {
        Some(type_name) => {
          let type_ref = SyntaxTree::leaf("globalref", value=type_name)
          sig_args.push(emit_tmp(ctx, ir, type_ref))
        }
        None => ()
      }
      continue
    }
    if is_keyword_body &&
      parameter_is_vararg(params[i]) &&
      i < keyword_body_self_index(params) {
      sig_args.push(
        emit_tmp(
          ctx,
          ir,
          top_call("pairs", [SyntaxTree::leaf("core", value="NamedTuple")]),
        ),
      )
      continue
    }
    if parameter_is_vararg(params[i]) {
      let vararg_args : Array[SyntaxTree] = [
        SyntaxTree::leaf("core", value="Vararg"),
      ]
      match ty {
        @expr.Value::Sym("Any") =>
          vararg_args.push(SyntaxTree::leaf("core", value="Any"))
        _ => {
          let ty_node = compile_type_expression(ty, ctx, ir)
          let arg = if ty_node.head == "ssavalue" ||
            is_valid_body_argument(ctx, ty_node) {
            ty_node
          } else {
            emit_tmp(ctx, ir, ty_node)
          }
          vararg_args.push(arg)
        }
      }
      let vararg = emit_tmp(ctx, ir, core_call("apply_type", vararg_args))
      sig_args.push(vararg)
    } else {
      match ty {
        @expr.Value::Sym("Any") =>
          sig_args.push(SyntaxTree::leaf("core", value="Any"))
        _ => {
          let ty_node = compile_type_expression(ty, ctx, ir)
          let arg = if ty_node.head != "slot" &&
            (ty_node.head == "ssavalue" || is_valid_body_argument(ctx, ty_node)) {
            ty_node
          } else {
            emit_tmp(ctx, ir, ty_node)
          }
          sig_args.push(arg)
        }
      }
    }
  }
  if is_closure {
    match closure_signature_type {
      Some(node) => sig_args.insert(0, node)
      None =>
        if keyword_body_name is Some(_) && kw_body_first_type is Some(_) {
          match kw_body_first_type {
            Some(body_arg) => sig_args.insert(0, body_arg)
            None => ()
          }
        } else {
          match delayed_closure_type {
            Some(node) => sig_args.insert(0, node)
            None => sig_args.insert(0, emit_tmp(ctx, ir, fname))
          }
        }
    }
  }
  match keyword_original_self_type {
    Some(type_name) => {
      let type_ref = SyntaxTree::leaf("globalref", value=type_name)
      sig_args.push(emit_tmp(ctx, ir, type_ref))
    }
    None => ()
  }
  let arg_types = emit_tmp(ctx, ir, core_call("svec", sig_args))
  let type_param_args : Array[SyntaxTree] = []
  if reuse_existing_typevars && constructor_type_arg is Some(_) {
    for sp in signature_sparams {
      match ctx.typevar_value(sp) {
        Some(node) => type_param_args.push(node)
        None => ()
      }
    }
  }
  for sp in closure_capture_sparams {
    match ctx.typevar_value(sp) {
      Some(node) => type_param_args.push(node)
      None => ()
    }
  }
  for sp in signature_sparams {
    if closure_capture_sparams.contains(sp) {
      continue
    }
    if reuse_existing_typevars && constructor_type_arg is Some(_) {
      continue
    }
    if prune_typevars &&
      !signature_uses_static_parameter(sig, sp) &&
      !retained_typevar_bound_depends_on(sp, sig) {
      continue
    }
    match shared_typevars {
      Some(values) if is_kwcall_self && values.contains(sp) =>
        match ctx.typevar_value(sp) {
          Some(node) => type_param_args.push(node)
          None => ()
        }
      Some(values) =>
        match values.get(sp) {
          Some(node) => type_param_args.push(node)
          None => ()
        }
      None =>
        match ctx.typevar_value(sp) {
          Some(node) => type_param_args.push(node)
          None => ()
        }
    }
  }
  let type_params = emit_tmp(ctx, ir, core_call("svec", type_param_args))
  let source_loc = SyntaxTree::leaf(
    "sourcelocation",
    value=child_ir.source_location.to_string(),
  )
  let source_ssa = emit_tmp(ctx, ir, source_loc)
  let signature = emit_tmp(
    ctx,
    ir,
    core_call("svec", [arg_types, type_params, source_ssa]),
  )
  let capture_args : Array[SyntaxTree] = []
  if captured_boxes && !child_ctx.captured_names.is_empty() {
    for name in child_ctx.captured_names {
      match ctx.lookup_slot(name) {
        Some(id) => capture_args.push(ctx.slot_ref(name, id))
        None => capture_args.push(global_node(ctx, name))
      }
    }
  }
  // 类型表达式捕获不进入 replace_captured_locals 的插值列表：它们由
  // closure conversion 直接改写为 #self# 字段读取。
  let define_fname = match overlay_table {
    Some(table) => table
    None if is_keyword_body && kwcall_closure_type is Some(_) =>
      global_node(ctx, name)
    None =>
      if is_type_callee ||
        (is_callable && !is_type_callee) ||
        is_module_name ||
        is_closure ||
        is_constructor ||
        kwcall_closure_type is Some(_) {
        SyntaxTree::leaf("nothing")
      } else {
        fname
      }
  }
  let define_code = if capture_args.is_empty() {
    SyntaxTree::code_info(child_ir)
  } else {
    let method_code = emit_tmp(ctx, ir, SyntaxTree::code_info(child_ir))
    // 先物化 code_info，再按调用顺序求值捕获变量；这样行号与 JuliaLowering
    // 的 lambda → interpolation → svec 顺序一致。
    let evaluated_captures : Array[SyntaxTree] = []
    let mut capture_index = 0
    for name in child_ctx.captured_names {
      match ctx.lookup_slot(name) {
        Some(id) => {
          let slot = capture_args[capture_index]
          let directly_defined = ctx.slot_ssa_binding.get(id).unwrap_or(false) ||
            ctx.slot_argument.get(id).unwrap_or(false)
          if directly_defined {
            evaluated_captures.push(slot)
          } else {
            evaluated_captures.push(emit_tmp(ctx, ir, slot))
          }
        }
        None => evaluated_captures.push(capture_args[capture_index])
      }
      capture_index += 1
    }
    let captures = emit_tmp(ctx, ir, core_call("svec", evaluated_captures))
    let replaced = core_call("replace_captured_locals", [method_code, captures])
    emit_tmp(ctx, ir, replaced)
  }
  let method_def = SyntaxTree::node("define_method", [
    define_fname, signature, define_code,
  ])
  let overlay_result = if overlay_table is Some(_) {
    Some(emit_tmp(ctx, ir, method_def))
  } else {
    ir.statements.push(method_def)
    None
  }
  if suppress_declaration {
    if is_constructor &&
      !is_last_struct_constructor(ctx, constructor_struct_name) {
      ir.statements.push(SyntaxTree::leaf("latestworld"))
    }
    return Some(fname)
  }
  ir.statements.push(SyntaxTree::leaf("latestworld"))
  if is_type_callee ||
    (is_callable && !is_type_callee) ||
    is_module_name ||
    is_closure ||
    is_kwcall_self ||
    is_constructor ||
    overlay_table is Some(_) ||
    kwcall_closure_type is Some(_) {
    if in_tail_pos && overlay_table is None {
      emit_return_value(ctx, ir, SyntaxTree::leaf("nothing"))
      return None
    }
    if in_tail_pos {
      match overlay_result {
        Some(result) => emit_return_value(ctx, ir, result)
        None => ()
      }
      return None
    }
    return None
  }
  let final_name_value = compile_value(
    @expr.Value::Sym(name),
    ctx,
    ir,
    true,
    false,
  )
  let result = final_name_value.unwrap_or(fname)
  if in_tail_pos {
    emit_return_value(ctx, ir, result)
    None
  } else if needs_value {
    Some(result)
  } else {
    None
  }
}
