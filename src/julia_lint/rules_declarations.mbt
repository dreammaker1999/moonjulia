///|
/// Extract the binding name from a parameter syntax node. Only wrappers that
/// can occur directly in a signature are unwrapped; call expressions in
/// default values are deliberately not traversed.
fn parameter_name(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> (@julia_syntax.SyntaxNode, String)? {
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    let name = node_text(ctx, node)
    if name == "..." {
      return None
    }
    return Some((node, name))
  }
  let k = node.kind()
  if k == @julia_syntax.k_sym_u3a_u3a {
    let kids = children(node)
    if kids.length() == 2 {
      let first = kids[0]
      if first.is_leaf() && @julia_syntax.is_identifier_kind(first.kind()) {
        return parameter_name(ctx, first)
      }
    }
    return None
  }
  let allowed = k == @julia_syntax.k_sym_u3d ||
    k == @julia_syntax.k_parens ||
    (
      k == @julia_syntax.k_call &&
      @julia_syntax.is_postfix_op_call_flags(node.head().flags())
    )
  if allowed {
    match first_child(node) {
      Some(first) => return parameter_name(ctx, first)
      None => ()
    }
  }
  None
}

///|
fn signature_parameter_nodes(
  node : @julia_syntax.SyntaxNode,
) -> Array[@julia_syntax.SyntaxNode] {
  let out : Array[@julia_syntax.SyntaxNode] = []
  let kids = children(node)
  if kids.length() < 2 {
    return out
  }
  // The first child is the callee/function name, never a parameter.
  for child in kids[1:] {
    if child.kind() == @julia_syntax.k_parameters {
      for parameter in children(child) {
        out.push(parameter)
      }
    } else if child.is_leaf() &&
      (
        @julia_syntax.is_identifier_kind(child.kind()) ||
        child.kind() == @julia_syntax.k_sym_u3a_u3a ||
        child.kind() == @julia_syntax.k_sym_u3d ||
        child.kind() == @julia_syntax.k_parens ||
        child.kind() == @julia_syntax.k_call
      ) {
      out.push(child)
    }
  }
  out
}

///|
fn signature_call(node : @julia_syntax.SyntaxNode) -> @julia_syntax.SyntaxNode? {
  if !is_function_node(node) {
    return None
  }
  match first_child(node) {
    Some(first) if first.kind() == @julia_syntax.k_call => Some(first)
    _ => None
  }
}

///|
fn check_duplicate_arguments(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    match signature_call(node) {
      Some(call) => {
        let seen : Array[String] = []
        for parameter in signature_parameter_nodes(call) {
          match parameter_name(ctx, parameter) {
            Some((name_node, name)) =>
              if seen.contains(name) {
                push_node(
                  ctx,
                  "duplicate-argument",
                  Error,
                  name_node,
                  "Duplicate argument `" + name + "` in function signature",
                  None,
                )
              } else {
                seen.push(name)
              }
            None => ()
          }
        }
      }
      None => ()
    }
    true
  })
}

///|
fn is_function_signature_span(
  signatures : Array[(Int32, Int32)],
  node : @julia_syntax.SyntaxNode,
) -> Bool {
  let (start, end) = span_of(node)
  signatures.any(fn(span) { span.0 == start && span.1 == end })
}

///|
fn collect_signature_spans(
  root : @julia_syntax.SyntaxNode,
) -> Array[(Int32, Int32)] {
  let spans : Array[(Int32, Int32)] = []
  walk(root, fn(node) {
    match signature_call(node) {
      Some(call) => spans.push(span_of(call))
      None => ()
    }
    true
  })
  spans
}

///|
fn check_keyword_group(
  ctx : LintCtx,
  arguments : Array[@julia_syntax.SyntaxNode],
  seen : Array[String],
) -> Unit {
  for argument in arguments {
    if argument.kind() == @julia_syntax.k_parameters {
      check_keyword_group(ctx, children(argument), seen)
    } else if argument.kind() == @julia_syntax.k_sym_u3d {
      match first_child(argument) {
        Some(lhs) =>
          match simple_name(ctx, lhs) {
            Some(name) =>
              if seen.contains(name) {
                push_node(
                  ctx,
                  "duplicate-keyword-argument",
                  Error,
                  lhs,
                  "Duplicate keyword argument `" + name + "`",
                  None,
                )
              } else {
                seen.push(name)
              }
            None => ()
          }
        None => ()
      }
    }
  }
}

///|
fn check_duplicate_keyword_arguments(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let signatures = collect_signature_spans(root)
  walk(root, fn(node) {
    if (
        node.kind() == @julia_syntax.k_call ||
        node.kind() == @julia_syntax.k_dotcall
      ) &&
      @julia_syntax.is_prefix_call_flags(node.head().flags()) &&
      !is_function_signature_span(signatures, node) {
      let kids = children(node)
      if kids.length() >= 2 {
        check_keyword_group(ctx, kids[1:].to_owned(), [])
      }
    }
    true
  })
}

///|
fn infix_split(
  node : @julia_syntax.SyntaxNode,
) -> (
  @julia_syntax.SyntaxNode,
  @julia_syntax.SyntaxNode,
  @julia_syntax.SyntaxNode,
)? {
  if node.kind() != @julia_syntax.k_call &&
    node.kind() != @julia_syntax.k_dotcall {
    return None
  }
  if !@julia_syntax.is_infix_op_call_flags(node.head().flags()) {
    return None
  }
  let kids = children(node)
  if kids.length() != 3 {
    return None
  }
  Some((kids[0], kids[1], kids[2]))
}

///|
fn comparison_code(op : String) -> Int32 {
  match op {
    "==" => 1
    "!=" | "≠" => 2
    "<" => 3
    "<=" | "≤" => 4
    ">" => 5
    ">=" | "≥" => 6
    "===" => 7
    "!==" => 8
    _ => 0
  }
}

///|
fn check_special_comparisons(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
  want_nothing~ : Bool,
  want_missing~ : Bool,
) -> Unit {
  walk(root, fn(node) {
    match infix_split(node) {
      Some((lhs, op_node, rhs)) => {
        let op = node_text(ctx, op_node)
        let code = comparison_code(op)
        let left = unwrap_parens(lhs)
        let right = unwrap_parens(rhs)
        let left_text = if left.is_leaf() { node_text(ctx, left) } else { "" }
        let right_text = if right.is_leaf() {
          node_text(ctx, right)
        } else {
          ""
        }
        if want_nothing &&
          (code == 1 || code == 2) &&
          (left_text == "nothing" || right_text == "nothing") {
          let new_op = if code == 1 { "===" } else { "!==" }
          let fix : TextEdit = {
            start: op_node.start(),
            end: op_node.start() + op_node.span(),
            replacement: new_op,
            applicability: Safe,
            description: "Use `" + new_op + "` to compare with `nothing`",
          }
          push_node(
            ctx,
            "nothing-comparison",
            Error,
            node,
            "Comparing with `nothing` using `" + op + "`; use `" + new_op + "`",
            Some(fix),
          )
        }
        if want_missing &&
          code >= 1 &&
          code <= 6 &&
          (left_text == "missing" || right_text == "missing") {
          let other = if left_text == "missing" { rhs } else { lhs }
          let other_text = node_text(ctx, other).trim().to_string()
          let fix : TextEdit? = if code == 1 || code == 2 {
            let replacement = if code == 1 {
              "ismissing(" + other_text + ")"
            } else {
              "!ismissing(" + other_text + ")"
            }
            Some({
              start: node_start(node),
              end: node_end(node),
              replacement,
              applicability: Unsafe,
              description: "Use `ismissing` to test for `missing`",
            })
          } else {
            None
          }
          push_node(
            ctx,
            "missing-comparison",
            Error,
            node,
            "Comparing with `missing` yields `missing`; use `ismissing`",
            fix,
          )
        }
      }
      None => ()
    }
    true
  })
}
