///|
fn is_unused_closure(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  let k = node.kind()
  k == @julia_syntax.k_function ||
  k == @julia_syntax.k_macrocall ||
  k == @julia_syntax.k_do ||
  k == @julia_syntax.k_generator ||
  k == @julia_syntax.k_comprehension ||
  k == @julia_syntax.k_typed_comprehension ||
  is_arrow_function(ctx, node)
}

///|
fn collect_name_counts(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  names : Array[String],
  counts : Map[String, Int32],
  bailed : Array[Bool],
) -> Unit {
  if is_unused_closure(ctx, node) {
    bailed[0] = true
    return
  }
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    let text = node_text(ctx, node)
    if names.contains(text) {
      match counts.get(text) {
        Some(count) => counts.set(text, count + 1)
        None => counts.set(text, 1)
      }
    }
    return
  }
  for child in children(node) {
    if bailed[0] {
      return
    }
    collect_name_counts(ctx, child, names, counts, bailed)
  }
}

///|
fn check_function_unused_bindings(
  ctx : LintCtx,
  function : @julia_syntax.SyntaxNode,
) -> Unit {
  let kids = children(function)
  if kids.length() < 2 || kids[1].kind() != @julia_syntax.k_block {
    return
  }
  let body = kids[1]
  let names : Array[String] = []
  let name_nodes : Array[@julia_syntax.SyntaxNode] = []
  let blocked : Array[String] = []
  for statement in children(body) {
    if statement.kind() == @julia_syntax.k_sym_u3d {
      let assign_kids = children(statement)
      if assign_kids.length() == 2 {
        match simple_name(ctx, assign_kids[0]) {
          Some(name) if !name.has_prefix("_") =>
            if names.contains(name) {
              if !blocked.contains(name) {
                blocked.push(name)
              }
            } else {
              names.push(name)
              name_nodes.push(assign_kids[0])
            }
          _ => ()
        }
      }
    }
  }
  if names.is_empty() {
    return
  }
  let counts : Map[String, Int32] = Map::new()
  let bailed = [false]
  for statement in children(body) {
    collect_name_counts(ctx, statement, names, counts, bailed)
    if bailed[0] {
      return
    }
  }
  for i in 0..<names.length() {
    let name = names[i]
    if blocked.contains(name) {
      continue
    }
    let count = match counts.get(name) {
      Some(value) => value
      None => 0
    }
    // The assignment lhs itself accounts for one occurrence. Property names
    // and keyword names may add conservative false negatives, never false
    // positives from a missing use.
    if count <= 1 {
      push_node(
        ctx,
        "unused-binding",
        Warning,
        name_nodes[i],
        "`" + name + "` is assigned but never used",
        None,
      )
    }
  }
}

///|
fn check_unused_bindings(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    if is_function_node(node) {
      check_function_unused_bindings(ctx, node)
    }
    true
  })
}
