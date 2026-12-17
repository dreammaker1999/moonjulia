///|
fn _direct_child_text(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> String? {
  for child in children(node) {
    if child.is_leaf() {
      let text = node_text(ctx, child)
      if !text.is_empty() {
        return Some(text)
      }
    }
  }
  None
}

///|
fn is_arrow_function(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  if node.kind().name() == "->" {
    return true
  }
  if node.kind() != @julia_syntax.k_call {
    return false
  }
  for child in children(node) {
    if child.is_leaf() && node_text(ctx, child) == "->" {
      return true
    }
  }
  false
}

///|
fn closes_break_scope(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  let k = node.kind()
  k == @julia_syntax.k_function ||
  k == @julia_syntax.k_macro ||
  k == @julia_syntax.k_macrocall ||
  k == @julia_syntax.k_do ||
  k == @julia_syntax.k_quote ||
  k == @julia_syntax.k_generator ||
  k == @julia_syntax.k_module ||
  k == @julia_syntax.k_baremodule ||
  k == @julia_syntax.k_comprehension ||
  k == @julia_syntax.k_typed_comprehension ||
  is_arrow_function(ctx, node)
}

///|
fn check_break_outside_loop(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let depth = [0]
  let saved : Array[Int32] = []
  walk(
    root,
    fn(node) {
      let k = node.kind()
      if k == @julia_syntax.k_for || k == @julia_syntax.k_while {
        saved.push(depth[0])
        depth[0] = depth[0] + 1
      } else if closes_break_scope(ctx, node) {
        saved.push(depth[0])
        depth[0] = 0
      }
      if (k == @julia_syntax.k_break || k == @julia_syntax.k_continue) &&
        depth[0] == 0 {
        let word = if k == @julia_syntax.k_break { "break" } else { "continue" }
        push_node(
          ctx,
          "break-outside-loop",
          Error,
          node,
          "`" + word + "` used outside of a loop",
          None,
        )
      }
      true
    },
    leave=fn(node) {
      let k = node.kind()
      if k == @julia_syntax.k_for ||
        k == @julia_syntax.k_while ||
        closes_break_scope(ctx, node) {
        match saved.pop() {
          Some(value) => depth[0] = value
          None => ()
        }
      }
    },
  )
}

///|
fn boolean_value(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> (Bool, @julia_syntax.SyntaxNode)? {
  let inner = unwrap_parens(node)
  if inner.is_leaf() {
    match node_text(ctx, inner) {
      "true" => Some((true, inner))
      "false" => Some((false, inner))
      _ => None
    }
  } else {
    None
  }
}

///|
fn report_constant_condition(
  ctx : LintCtx,
  condition : @julia_syntax.SyntaxNode,
  value : Bool,
) -> Unit {
  match boolean_value(ctx, condition) {
    Some((constant, literal)) if constant == value =>
      push_node(
        ctx,
        "constant-condition",
        Warning,
        literal,
        "Condition is always `" + (if value { "true" } else { "false" }) + "`",
        None,
      )
    _ => ()
  }
}

///|
fn check_constant_condition(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    let k = node.kind()
    let kids = children(node)
    if (k == @julia_syntax.k_if || k == @julia_syntax.k_elseif) &&
      kids.length() >= 1 {
      report_constant_condition(ctx, kids[0], true)
      report_constant_condition(ctx, kids[0], false)
    } else if k == @julia_syntax.k_while && kids.length() >= 1 {
      // `while true` is a normal idiom when the body contains `break`.
      report_constant_condition(ctx, kids[0], false)
    } else if k.name() == "&&" || k.name() == "||" {
      for child in kids {
        report_constant_condition(ctx, child, true)
        report_constant_condition(ctx, child, false)
      }
    }
    true
  })
}

///|
fn assignment_operator(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> (@julia_syntax.SyntaxNode, Int32, Int32)? {
  let kids = children(node)
  if kids.length() < 2 {
    return None
  }
  let start = node_end(kids[0])
  let end = node_start(kids[1])
  let mut i = start
  while i < end {
    if ctx.source.byte(i) == 61 {
      let before = if i > 0 { ctx.source.byte(i - 1) } else { -1 }
      let after = if i + 1 < ctx.source.length() {
        ctx.source.byte(i + 1)
      } else {
        -1
      }
      if before != 61 &&
        before != 33 &&
        before != 60 &&
        before != 62 &&
        before != 43 &&
        before != 45 &&
        before != 42 &&
        before != 47 &&
        after != 61 {
        return Some((node, i, i + 1))
      }
    }
    i = i + 1
  }
  None
}

///|
fn check_condition_assignment(
  ctx : LintCtx,
  condition : @julia_syntax.SyntaxNode,
) -> Unit {
  let inner = unwrap_parens(condition)
  if inner.kind() == @julia_syntax.k_sym_u3d {
    let fix = match assignment_operator(ctx, inner) {
      Some((_, start, end)) =>
        Some({
          start,
          end,
          replacement: "==",
          applicability: Safe,
          description: "Replace `=` with `==`",
        })
      None => None
    }
    push_node(
      ctx,
      "assignment-in-condition",
      Warning,
      inner,
      "Assignment in condition; did you mean `==`?",
      fix,
    )
  }
}

///|
fn check_assignment_in_condition(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    let k = node.kind()
    if k == @julia_syntax.k_if ||
      k == @julia_syntax.k_elseif ||
      k == @julia_syntax.k_while {
      let kids = children(node)
      if !kids.is_empty() {
        check_condition_assignment(ctx, kids[0])
      }
    }
    true
  })
}

///|
fn is_exit_call(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  if node.kind() != @julia_syntax.k_call {
    return false
  }
  match first_child(node) {
    Some(callee) =>
      match simple_name(ctx, callee) {
        Some("throw") | Some("error") | Some("rethrow") => true
        _ => false
      }
    None => false
  }
}

///|
fn block_body(
  node : @julia_syntax.SyntaxNode,
) -> Array[@julia_syntax.SyntaxNode] {
  if node.kind() == @julia_syntax.k_block {
    return children(node)
  }
  let kids = children(node)
  if kids.length() >= 2 && kids[1].kind() == @julia_syntax.k_block {
    return children(kids[1])
  }
  []
}

///|
fn if_exits(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  let kids = children(node)
  if kids.length() < 2 || kids[1].kind() != @julia_syntax.k_block {
    return false
  }
  let main = block_body(kids[1])
  if main.is_empty() || !statement_exits(ctx, main[main.length() - 1]) {
    return false
  }
  let mut has_else = false
  for i in 2..<kids.length() {
    let child = kids[i]
    if child.kind() == @julia_syntax.k_elseif {
      if !if_exits(ctx, child) {
        return false
      }
      has_else = true
    } else if child.kind() == @julia_syntax.k_block {
      let other = block_body(child)
      if other.is_empty() || !statement_exits(ctx, other[other.length() - 1]) {
        return false
      }
      has_else = true
    }
  }
  has_else
}

///|
fn statement_exits(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  let k = node.kind()
  if k == @julia_syntax.k_return ||
    k == @julia_syntax.k_break ||
    k == @julia_syntax.k_continue ||
    is_exit_call(ctx, node) {
    return true
  }
  if k == @julia_syntax.k_if {
    return if_exits(ctx, node)
  }
  if k == @julia_syntax.k_block {
    let stmts = children(node)
    return !stmts.is_empty() && statement_exits(ctx, stmts[stmts.length() - 1])
  }
  false
}

///|
fn scan_unreachable_statements(
  ctx : LintCtx,
  statements : Array[@julia_syntax.SyntaxNode],
) -> Unit {
  let mut exited = false
  for statement in statements {
    if exited {
      push_node(
        ctx,
        "unreachable-code",
        Warning,
        statement,
        "Unreachable code",
        None,
      )
    } else if statement_exits(ctx, statement) {
      exited = true
    }
  }
}

///|
fn check_unreachable_code(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    let k = node.kind()
    if k == @julia_syntax.k_block || k == @julia_syntax.k_toplevel {
      scan_unreachable_statements(ctx, children(node))
    }
    true
  })
}
