///|
/// `@generated` 函数降级，对应 JuliaLowering `generated_method_defs`：
/// 额外生成 `#f@generator##0`，普通方法体只保留 SyntaxGeneratedFunctionStub
/// 元数据；部分生成函数还会把 `if @generated` 的生成分支提升为语法模板。

///|
let generated_function_counts : Map[String, Int32] = Map([])

///|
fn compile_generated_macro(
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
) -> SyntaxTree? {
  let payload = macro_payload(args)
  match payload.get(0) {
    Some(@expr.Value::Expr(head="function", args=[sig, body])) =>
      compile_generated_function(
        sig,
        body,
        payload[0],
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx~,
        captured_boxes~,
      )
    Some(@expr.Value::Expr(head="=", args=[sig, body])) if function_call_signature(
        sig,
      )
      is Some(_) =>
      compile_generated_function(
        sig,
        body,
        payload[0],
        ctx,
        ir,
        needs_value,
        in_tail_pos,
        outer_ctx~,
        captured_boxes~,
      )
    _ => None
  }
}

///|
fn compile_generated_function(
  sig : @expr.Value,
  body : @expr.Value,
  source : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
  outer_ctx~ : LoweringContext? = None,
  captured_boxes~ : Bool = false,
) -> SyntaxTree? {
  let name = function_name(sig).unwrap_or("#function")
  let unique_id = generated_function_counts.get(name).unwrap_or(0)
  generated_function_counts.set(name, unique_id + 1)
  let generator_name = "#" + name + "@generator##" + unique_id.to_string()

  // 普通函数的声明先于 generator 全局及方法出现。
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
  ignore(
    emit_tmp(
      ctx,
      ir,
      core_call("declare_global", [
        SyntaxTree::leaf("value", value=ctx.module_name),
        symbol_node(generator_name),
        SyntaxTree::leaf("value", value="false"),
      ]),
    ),
  )
  ir.statements.push(SyntaxTree::leaf("latestworld"))

  let params = positional_parameters(sig)
  let generator_params : Array[@expr.Value] = [
    @expr.Value::Expr(head="::", args=[
      @expr.Value::Sym("__context__"),
      @expr.Value::Sym("SyntaxContext"),
    ]),
    @expr.Value::Expr(head="macrocall", args=[
      @expr.Value::Sym("@nospecialize"),
      @expr.Value::Expr(head="::", args=[
        @expr.Value::Sym("#self#"),
        @expr.Value::Sym("Any"),
      ]),
    ]),
  ]
  for param in params {
    generator_params.push(
      @expr.Value::Expr(head="macrocall", args=[
        @expr.Value::Sym("@nospecialize"),
        generated_untyped_parameter(param),
      ]),
    )
  }
  let generator_sig = @expr.Value::Expr(
    head="call",
    args=[@expr.Value::Sym(generator_name), ..generator_params],
  )
  let partial = split_partially_generated_body(body)
  let generator_body = match partial {
    Some(parts) =>
      @expr.Value::Expr(head="generated_interpolate", args=[
        @expr.Value::Expr(head="block", args=parts.prefix),
        parts.gen_value,
        @expr.Value::Expr(head="block", args=parts.suffix),
      ])
    None => generated_full_body(body)
  }
  ignore(
    compile_single_method(
      generator_sig,
      generator_body,
      source,
      ctx,
      ir,
      false,
      false,
      false,
      None,
      false,
      outer_ctx~,
      captured_boxes~,
    ),
  )

  let stub = generated_stub_node(ctx, generator_name, sig, source)
  let generated_meta = SyntaxTree::node("meta", [
    SyntaxTree::leaf("symbol", value="generated"),
    stub,
  ])
  let normal_body = match partial {
    Some(parts) =>
      @expr.Value::Expr(
        head="block",
        args=[
          ..parts.prefix,
          ..without_line_values(parts.nongen_value),
          ..parts.suffix,
        ],
      )
    None =>
      @expr.Value::Expr(head="block", args=[
        @expr.Value::Expr(head="meta", args=[@expr.Value::Sym("generated_only")]),
        @expr.Value::Return(@expr.Value::Nothing),
      ])
  }
  let extra_locals : Array[String] = []
  match partial {
    Some(parts) =>
      for name in generated_assigned_names(parts.gen_value) {
        if !extra_locals.contains(name) {
          extra_locals.push(name)
        }
      }
    None => ()
  }
  let result = compile_function_definition(
    sig,
    normal_body,
    source,
    ctx,
    ir,
    false,
    false,
    outer_ctx~,
    captured_boxes~,
    generated_meta=Some(generated_meta),
    generated_extra_locals=extra_locals,
    generated_direct_rhs=partial is Some(_),
  )
  if in_tail_pos {
    let function_value = emit_tmp(ctx, ir, global_node(ctx, name))
    emit_return_value(ctx, ir, function_value)
    None
  } else if needs_value {
    Some(emit_tmp(ctx, ir, global_node(ctx, name)))
  } else {
    result
  }
}

///|
fn generated_untyped_parameter(param : @expr.Value) -> @expr.Value {
  let name = parameter_name(param)
  @expr.Value::Expr(head="::", args=[
    @expr.Value::Sym(name),
    @expr.Value::Sym("Any"),
  ])
}

///|
fn generated_stub_node(
  ctx : LoweringContext,
  generator_name : String,
  sig : @expr.Value,
  source : @expr.Value,
) -> SyntaxTree {
  let arg_syms : Array[SyntaxTree] = [symbol_node("#self#")]
  for param in positional_parameters(sig) {
    arg_syms.push(symbol_node(parameter_name(param)))
  }
  let source_ref = "SourceRef:" + source_line(source).to_string()
  let source_code_repr = json_quote(ctx.source_text)
  let line_starts = source_line_starts(ctx.source_text)
  let line_repr = line_starts.map(fn(n) { n.to_string() }).join(", ")
  let source_ref_repr = "Base.SourceRef(Base.SourceCode(" +
    source_code_repr +
    ", 0, Symbol(\"\"), " +
    ctx.source_first_line.to_string() +
    ", [" +
    line_repr +
    "]), 0x00000001, 0x" +
    int_hex(@utf8.encode(ctx.source_text).length()) +
    ")"
  SyntaxTree::node("new", [
    SyntaxTree::leaf("globalref", value="Base.SyntaxGeneratedFunctionStub").with_runtime_value(
      "DataType", "Base.SyntaxGeneratedFunctionStub",
    ),
    SyntaxTree::leaf("value", value="SyntaxContext(#=omitted=#)").with_runtime_value(
      "SyntaxContext",
      "[SL(Main." + ctx.module_name + ",,*),]",
    ),
    SyntaxTree::leaf("value", value=generator_name).with_runtime_symbol(),
    SyntaxTree::leaf("value", value=source_ref).with_runtime_value(
      "Base.SourceRef", source_ref_repr,
    ),
    core_call("svec", arg_syms),
    core_call("svec", []),
  ])
}

///|
fn source_line_starts(text : String) -> Array[Int32] {
  let starts = [1]
  let bytes = @utf8.encode(text)
  for i in 0..<(bytes.length() - 1) {
    if bytes[i].to_int() == 10 {
      starts.push(i + 2)
    }
  }
  starts
}

///|
fn int_hex(value : Int32) -> String {
  let digits = "0123456789abcdef"
  let mut n = value
  let raw : Array[Char] = []
  if n == 0 {
    return "00000000"
  }
  while n > 0 {
    let digit = n % 16
    raw.push(digits.get_char(digit).unwrap_or('0'))
    n /= 16
  }
  let padded = StringBuilder::new()
  for _ in raw.length()..<8 {
    padded.write_char('0')
  }
  for i in 0..<raw.length() {
    padded.write_char(raw[raw.length() - 1 - i])
  }
  padded.to_string()
}

///|
fn generated_full_body(body : @expr.Value) -> @expr.Value {
  let stmts = without_line_values(body)
  let value = if stmts.is_empty() {
    @expr.Value::Nothing
  } else if stmts.length() == 1 {
    stmts[0]
  } else {
    @expr.Value::Expr(head="block", args=stmts)
  }
  @expr.Value::Expr(head="generated_return", args=[value])
}

///|
priv struct PartialGeneratedParts {
  prefix : Array[@expr.Value]
  gen_value : @expr.Value
  nongen_value : @expr.Value
  suffix : Array[@expr.Value]
}

///|
fn split_partially_generated_body(body : @expr.Value) -> PartialGeneratedParts? {
  let stmts = without_line_values(body)
  for i in 0..<stmts.length() {
    match stmts[i] {
      @expr.Value::Expr(head="if", args=[cond, gen_body, nongen_body]) if expression_is_generated_macro(
          cond,
        ) => {
        let prefix : Array[@expr.Value] = []
        for j in 0..<i {
          prefix.push(stmts[j])
        }
        let suffix : Array[@expr.Value] = []
        let mut j = i + 1
        while j < stmts.length() {
          suffix.push(stmts[j])
          j += 1
        }
        return Some({
          prefix,
          gen_value: generated_quoted_value(gen_body),
          nongen_value: nongen_body,
          suffix,
        })
      }
      _ => ()
    }
  }
  None
}

///|
fn expression_is_generated_macro(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="macrocall", args~) =>
      macro_name_is(args, "@generated")
    _ => false
  }
}

///|
fn generated_quoted_value(body : @expr.Value) -> @expr.Value {
  match body {
    @expr.Value::Expr(head="block", args=stmts) => {
      let mut meaningful = 0
      for stmt in stmts {
        match stmt {
          @expr.Value::Line(..) => ()
          _ => meaningful += 1
        }
      }
      if meaningful == 1 {
        let mut result = @expr.Value::Nothing
        for stmt in stmts {
          match stmt {
            @expr.Value::Line(..) => ()
            @expr.Value::Expr(head="quote", args=[inner]) =>
              result = @expr.Value::Quote(inner)
            @expr.Value::Quote(inner) => result = @expr.Value::Quote(inner)
            _ => result = @expr.Value::Quote(stmt)
          }
        }
        result
      } else {
        @expr.Value::Quote(body)
      }
    }
    _ => @expr.Value::Quote(body)
  }
}

///|
fn generated_assigned_names(value : @expr.Value) -> Array[String] {
  let names : Array[String] = []
  let stmts = match value {
    @expr.Value::Quote(inner) => without_line_values(inner)
    @expr.Value::Expr(head="quote", args=[inner]) => without_line_values(inner)
    _ => without_line_values(value)
  }
  for stmt in stmts {
    match stmt {
      @expr.Value::Expr(head="=", args=[lhs, _]) =>
        match canonical_binding_name(lhs) {
          Some(name) if !names.contains(name) => names.push(name)
          _ => ()
        }
      _ => ()
    }
  }
  names
}

///|
fn compile_generated_return(
  value : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let compiled = compile_value(value, ctx, ir, true, false).unwrap_or(
    SyntaxTree::leaf("nothing"),
  )
  let value_ssa = emit_tmp(ctx, ir, compiled)
  let asserted = emit_tmp(
    ctx,
    ir,
    julia_lowering_call(ctx, "generated_assert_syntax", [value_ssa]),
  )
  let template = SyntaxTree::node("block", [
    SyntaxTree::node("syntaxunquote", [
      SyntaxTree::node("call", [
        SyntaxTree::leaf(
          "globalref",
          value="JuliaLowering.generated_assert_syntax",
        ),
        generated_template_block(value),
      ]),
    ]),
  ])
  compile_generated_interpolation([asserted], template, ctx, ir)
}

///|
fn compile_generated_interpolate(
  prefix : @expr.Value,
  gen_value : @expr.Value,
  suffix : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let quoted = generated_quote_inner(gen_value)
  let quoted_block = match quoted {
    @expr.Value::Expr(head="block", ..) => quoted
    _ =>
      @expr.Value::Expr(head="block", args=[
        @expr.Value::Line(line=1, file=@expr.Value::Nothing),
        quoted,
      ])
  }
  let inert = SyntaxTree::leaf("inert", value=legacy_quote_repr(quoted_block))
  inert.literal = Some(quoted_block)
  let copyast = SyntaxTree::node("copyast", [inert])
  let copy_ssa = emit_tmp(ctx, ir, copyast)
  let asserted = emit_tmp(
    ctx,
    ir,
    julia_lowering_call(ctx, "generated_assert_syntax", [copy_ssa]),
  )
  let template_assert = SyntaxTree::node("call", [
    SyntaxTree::leaf("globalref", value="JuliaLowering.generated_assert_syntax"),
    SyntaxTree::node("block", [copyast]),
  ])
  let template = SyntaxTree::node(
    "block",
    [
      ..generated_template_children(prefix),
      SyntaxTree::node("syntaxunquote", [template_assert]),
      ..generated_template_children(suffix),
    ],
  )
  compile_generated_interpolation([asserted], template, ctx, ir)
}

///|
fn compile_generated_interpolation(
  values : Array[SyntaxTree],
  template : SyntaxTree,
  ctx : LoweringContext,
  ir : LinearIR,
) -> Unit {
  let vals = emit_tmp(ctx, ir, core_call("svec", values))
  let vals_outer = emit_tmp(ctx, ir, core_call("svec", [vals]))
  let interpolated = julia_lowering_call(ctx, "interpolate_syntax", [
    syntax_template_runtime_value(template),
    vals_outer,
  ])
  emit_return_value(ctx, ir, interpolated)
}

///|
fn generated_quote_inner(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Quote(inner) => inner
    @expr.Value::Expr(head="quote", args=[inner]) => inner
    _ => value
  }
}

///|
fn generated_template_children(value : @expr.Value) -> Array[SyntaxTree] {
  let children : Array[SyntaxTree] = []
  match value {
    @expr.Value::Expr(head="block", args~) =>
      for stmt in args {
        match stmt {
          @expr.Value::Line(..) => ()
          _ => children.push(generated_template(stmt))
        }
      }
    _ => children.push(generated_template(value))
  }
  children
}

///|
fn generated_template_block(value : @expr.Value) -> SyntaxTree {
  SyntaxTree::node("block", generated_template_children(value))
}

///|
fn generated_template(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Sym(name) => SyntaxTree::leaf("syntaxsymbol", value=name)
    @expr.Value::Line(..) => SyntaxTree::leaf("nothing")
    @expr.Value::Expr(head="block", ..) => generated_template_block(value)
    @expr.Value::Expr(head~, args~) => {
      let children : Array[SyntaxTree] = []
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => children.push(generated_template(child))
        }
      }
      SyntaxTree::node(head, children)
    }
    _ =>
      match LoweringContext::constant_value(value) {
        Some(node) => node
        None => SyntaxTree::leaf("value", value=@expr.serialize(value))
      }
  }
}
