///|
/// 将 `importpath`/点路径转换为 `inert` 中的 `(. A B C)` 数据。
/// 对应 JuliaLowering `expand_importpath`。
fn import_path_node(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Sym(name) =>
      SyntaxTree::node(".", [SyntaxTree::leaf("value", value=name)])
    @expr.Value::Expr(head=".", args=path_args) => {
      let children : Array[SyntaxTree] = []
      for part in path_args {
        match part {
          @expr.Value::Sym(name) =>
            children.push(SyntaxTree::leaf("value", value=name))
          @expr.Value::Quote(@expr.Value::Sym(name)) =>
            children.push(SyntaxTree::leaf("value", value=name))
          _ =>
            children.push(
              SyntaxTree::leaf("value", value=@expr.serialize(part)),
            )
        }
      }
      SyntaxTree::node(".", children)
    }
    _ => SyntaxTree::leaf("inert", value=@expr.serialize(value))
  }
}

///|
fn inert_import_path(value : @expr.Value) -> SyntaxTree {
  SyntaxTree::node("inert", [import_path_node(value)])
}

///|
fn compile_one_import_spec(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Expr(head="as", args=[path, kw_alias]) => {
      let alias_node = match kw_alias {
        @expr.Value::Sym(name) => SyntaxTree::leaf("value", value=name)
        _ => SyntaxTree::leaf("value", value=@expr.serialize(kw_alias))
      }
      SyntaxTree::node("inert", [
        SyntaxTree::node("as", [import_path_node(path), alias_node]),
      ])
    }
    _ => inert_import_path(value)
  }
}

///|
fn julia_lowering_call(
  ctx : LoweringContext,
  name : String,
  args : Array[SyntaxTree],
) -> SyntaxTree {
  let display_module = if ctx.flisp_compat {
    "Main.JuliaLowering."
  } else {
    "JuliaLowering."
  }
  let function_ref = SyntaxTree::leaf("globalref", value=display_module + name).with_runtime_value(
    "typeof(Main.JuliaLowering." + name + ")",
    "Main.JuliaLowering." + name,
  )
  let children = [function_ref]
  for arg in args {
    children.push(arg)
  }
  SyntaxTree::node("call", children)
}

///|
fn compile_import_or_using(
  is_using : Bool,
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let from_path : @expr.Value? = if args.length() == 1 {
    match args[0] {
      @expr.Value::Expr(head=":", args=colon_args) if colon_args.length() >= 2 =>
        Some(colon_args[0])
      _ => None
    }
  } else {
    None
  }
  if from_path is Some(from) {
    let mut paths : Array[@expr.Value] = []
    match args[0] {
      @expr.Value::Expr(head=":", args=colon_args) =>
        paths = colon_args[1:].to_owned()
      _ => ()
    }
    let call_args : Array[SyntaxTree] = [
      SyntaxTree::leaf("value", value=if is_using { "false" } else { "true" }),
      SyntaxTree::leaf("value", value=ctx.module_name),
      inert_import_path(from),
    ]
    for path in paths {
      call_args.push(compile_one_import_spec(path))
    }
    ir.statements.push(julia_lowering_call(ctx, "eval_import", call_args))
    ir.statements.push(SyntaxTree::leaf("latestworld"))
  } else {
    for spec in args {
      let call = if is_using {
        julia_lowering_call(ctx, "eval_using", [
          SyntaxTree::leaf("value", value=ctx.module_name),
          compile_one_import_spec(spec),
        ])
      } else {
        julia_lowering_call(ctx, "eval_import", [
          SyntaxTree::leaf("value", value="true"),
          SyntaxTree::leaf("value", value=ctx.module_name),
          SyntaxTree::leaf("nothing"),
          compile_one_import_spec(spec),
        ])
      }
      ir.statements.push(call)
      ir.statements.push(SyntaxTree::leaf("latestworld"))
    }
  }
  let nothing = SyntaxTree::leaf("nothing")
  if in_tail_pos {
    emit_return_value(ctx, ir, nothing)
    None
  } else if needs_value {
    Some(nothing)
  } else {
    None
  }
}

///|
fn compile_public_declaration(
  is_export : Bool,
  args : Array[@expr.Value],
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  if args.is_empty() {
    return finish_value_expression(
      SyntaxTree::leaf("nothing"),
      ctx,
      ir,
      needs_value,
      in_tail_pos,
    )
  }
  let names : Array[String] = []
  for arg in args {
    match arg {
      @expr.Value::Sym(name) => names.push(json_quote(name))
      _ => names.push(json_quote(@expr.serialize(arg)))
    }
  }
  let public_names = "[" + names.join(", ") + "]"
  let call = julia_lowering_call(ctx, "eval_public", [
    SyntaxTree::leaf("value", value=ctx.module_name),
    SyntaxTree::leaf("value", value=if is_export { "true" } else { "false" }),
    SyntaxTree::leaf("value", value=public_names).with_runtime_value(
      "Vector{String}", public_names,
    ),
  ])
  finish_value_expression(call, ctx, ir, needs_value, in_tail_pos)
}
