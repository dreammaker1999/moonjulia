///|
/// Quote 表达式构造，对应 JuliaLowering macro_expansion.jl 中
/// `expand_syntaxquote` 与 flisp 兼容的 quote 插值规则。
///
/// 普通 quote 不是直接输出一个 inert AST，而是在运行时用 `Core._expr`
/// 构造表达式；只有 `$` 插值中的表达式会在当前作用域求值。

///|
fn compile_quote(
  child : @expr.Value,
  ctx : LoweringContext,
  ir : LinearIR,
  needs_value : Bool,
  in_tail_pos : Bool,
) -> SyntaxTree? {
  let unwrapped = match child {
    @expr.Value::Quote(inner) => inner
    _ => child
  }
  match unwrapped {
    @expr.Value::Expr(head="$", args=[inner]) => {
      let value = compile_value(inner, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      let value = if value.head == "globalref" || value.head == "slot" {
        emit_tmp(ctx, ir, value)
      } else {
        value
      }
      finish_value_expression(value, ctx, ir, needs_value, in_tail_pos)
    }
    _ => {
      let has_interpolation = quote_contains_interpolation(unwrapped)
      if !has_interpolation {
        let template = quote_inert_template(unwrapped)
        let inert = SyntaxTree::node("inert", [template])
        let copied = emit_tmp(ctx, ir, SyntaxTree::node("copyast", [inert]))
        finish_value_expression(copied, ctx, ir, needs_value, in_tail_pos)
      } else {
        let result = compile_quote_node(unwrapped, 1, false, ctx, ir)
        finish_value_expression(result, ctx, ir, needs_value, in_tail_pos)
      }
    }
  }
}

///|
fn quote_contains_interpolation(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head="$", ..) => true
    @expr.Value::Expr(head=".", args=[base, rhs]) => {
      let base_has_interpolation = quote_contains_interpolation(base)
      let rhs_has_interpolation = match rhs {
        @expr.Value::Quote(inner) => quote_contains_interpolation(inner)
        _ => quote_contains_interpolation(rhs)
      }
      base_has_interpolation || rhs_has_interpolation
    }
    @expr.Value::Quote(_) => false
    @expr.Value::Expr(head="quote", args=children) => {
      // 内层 quote 的 `$$` 仍需要外层构造表达式。
      let mut found = false
      for child in children {
        if !found && quote_contains_interpolation(child) {
          found = true
        }
      }
      found
    }
    @expr.Value::Expr(args=children, ..) => {
      let mut found = false
      for child in children {
        if !found && quote_contains_interpolation(child) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
fn quote_inert_template(value : @expr.Value) -> SyntaxTree {
  match value {
    @expr.Value::Line(..) => SyntaxTree::leaf("nothing")
    @expr.Value::Sym(name) => SyntaxTree::leaf("value", value=name)
    @expr.Value::Quote(inner) =>
      SyntaxTree::node("inert", [quote_inert_template(inner)])
    @expr.Value::Expr(head~, args=children) => {
      let nodes : Array[SyntaxTree] = []
      for child in children {
        match child {
          @expr.Value::Line(..) => ()
          _ => nodes.push(quote_inert_template(child))
        }
      }
      SyntaxTree::node(head, nodes)
    }
    _ =>
      match LoweringContext::constant_value(value) {
        Some(node) => node
        None => SyntaxTree::leaf("value", value=@expr.serialize(value))
      }
  }
}

///|
fn compile_quote_node(
  value : @expr.Value,
  depth : Int32,
  dot_rhs : Bool,
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  match value {
    @expr.Value::Line(line~, ..) => {
      let location = if ctx.source_filename.is_empty() {
        ":" + line.to_string()
      } else {
        ctx.source_filename + ":" + line.to_string()
      }
      SyntaxTree::leaf("value", value=":(#= " + location + " =#)").with_runtime_value(
        "LineNumberNode",
        ":(#= :" + line.to_string() + " =#)",
        quoted=true,
      )
    }
    @expr.Value::Sym(name) => symbol_node(name)
    @expr.Value::Quote(inner) =>
      if dot_rhs {
        compile_quote_node(inner, depth, true, ctx, ir)
      } else {
        let quoted = quote_inert_template(inner)
        let inner_inert = SyntaxTree::node("inert", [quoted])
        let outer_inert = SyntaxTree::node("inert", [inner_inert])
        emit_tmp(ctx, ir, SyntaxTree::node("copyast", [outer_inert]))
      }
    @expr.Value::Expr(head="inert", args=[inner]) =>
      SyntaxTree::node("inert", [
        compile_quote_node(inner, depth + 1, false, ctx, ir),
      ])
    @expr.Value::Expr(head="$", args=[inner]) if depth == 1 => {
      let compiled = compile_value(inner, ctx, ir, true, false).unwrap_or(
        SyntaxTree::leaf("nothing"),
      )
      if dot_rhs {
        let arg = if compiled.head == "slot" ||
          is_valid_body_argument(ctx, compiled) {
          compiled
        } else {
          emit_tmp(ctx, ir, compiled)
        }
        emit_tmp(ctx, ir, core_call("QuoteNode", [arg]))
      } else if compiled.head == "ssavalue" ||
        is_valid_body_argument(ctx, compiled) {
        compiled
      } else {
        emit_tmp(ctx, ir, compiled)
      }
    }
    @expr.Value::Expr(head="$", args=[inner]) => {
      let quoted = compile_quote_node(inner, depth - 1, false, ctx, ir)
      emit_quote_expr("$", [quoted], ctx, ir)
    }
    @expr.Value::Expr(head=_, args=_children) if depth == 1 &&
      !quote_contains_interpolation(value) => {
      let inert = SyntaxTree::node("inert", [quote_inert_template(value)])
      emit_tmp(ctx, ir, SyntaxTree::node("copyast", [inert]))
    }
    @expr.Value::Expr(head~, args=children) => {
      let child_depth = if head == "quote" { depth + 1 } else { depth }
      let nodes : Array[SyntaxTree] = [symbol_node(head)]
      let mut splatted : @expr.Value? = None
      let mut last_expr_index = children.length() - 1
      while last_expr_index > 0 &&
            children[last_expr_index] is @expr.Value::Line(..) {
        last_expr_index -= 1
      }
      for i in 0..<children.length() {
        match children[i] {
          @expr.Value::Expr(
            head="$",
            args=[@expr.Value::Expr(head="...", args=[inner])],
          ) if depth == 1 && i == last_expr_index => splatted = Some(inner)
          _ => {
            let child_dot_rhs = head == "." && i == 1
            if child_dot_rhs &&
              children[i] is @expr.Value::Quote(name) &&
              value_is_macro_name_path(value) {
              let quoted = quote_inert_template(name)
              let inner_inert = SyntaxTree::node("inert", [quoted])
              let outer_inert = SyntaxTree::node("inert", [inner_inert])
              nodes.push(
                emit_tmp(ctx, ir, SyntaxTree::node("copyast", [outer_inert])),
              )
            } else {
              nodes.push(
                compile_quote_node(
                  children[i],
                  child_depth,
                  child_dot_rhs,
                  ctx,
                  ir,
                ),
              )
            }
          }
        }
      }
      match splatted {
        Some(inner) => {
          let prefix = emit_tmp(ctx, ir, core_call("tuple", nodes))
          let values = compile_value(inner, ctx, ir, true, false).unwrap_or(
            SyntaxTree::leaf("nothing"),
          )
          let values = if is_valid_body_argument(ctx, values) {
            values
          } else {
            emit_tmp(ctx, ir, values)
          }
          emit_tmp(
            ctx,
            ir,
            core_call("_apply_iterate", [
              SyntaxTree::leaf("top", value="iterate"),
              SyntaxTree::leaf("core", value="_expr"),
              prefix,
              values,
            ]),
          )
        }
        None => emit_quote_expr_call(nodes, ctx, ir)
      }
    }
    _ =>
      match LoweringContext::constant_value(value) {
        Some(node) => node
        None => SyntaxTree::leaf("value", value=@expr.serialize(value))
      }
  }
}

///|
/// 判断当前 `.` 节点是否是 macrocall 的限定宏名。普通 quoted field 名称
/// 与宏名在 Expr 表示中需要不同的引用包装。
fn value_is_macro_name_path(value : @expr.Value) -> Bool {
  match value {
    @expr.Value::Expr(head=".", args=[_, @expr.Value::Quote(name)]) =>
      match name {
        @expr.Value::Sym(text) => text.has_prefix("@")
        _ => false
      }
    _ => false
  }
}

///|
fn emit_quote_expr(
  head : String,
  args : Array[SyntaxTree],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  let nodes : Array[SyntaxTree] = [symbol_node(head), ..args]
  emit_quote_expr_call(nodes, ctx, ir)
}

///|
fn emit_quote_expr_call(
  args : Array[SyntaxTree],
  ctx : LoweringContext,
  ir : LinearIR,
) -> SyntaxTree {
  emit_tmp(ctx, ir, core_call("_expr", args))
}
