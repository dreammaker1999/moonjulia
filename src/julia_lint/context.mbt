///|
/// Mutable lint context. Offsets are already UTF-8 byte offsets in the CST.
priv struct LintCtx {
  source : @julia_syntax.SourceBytes
  enabled : Array[String]
  mut findings : Array[Finding]
}

///|
fn LintCtx::enabled(self : LintCtx, id : String) -> Bool {
  self.enabled.contains(id)
}

///|
fn push_finding(
  ctx : LintCtx,
  rule : String,
  severity : Severity,
  start : Int32,
  end : Int32,
  message : String,
  fix : TextEdit?,
) -> Unit {
  if start < 0 || end < start || end > ctx.source.length() {
    return
  }
  ctx.findings.push({ rule, severity, start, end, message, fix, })
}

///|

///|
/// Raw nonterminal spans can include filtered leading/trailing trivia (and
/// block keywords). Trim to the first/last retained descendant so public
/// finding ranges point at actual source tokens.
fn node_start(node : @julia_syntax.SyntaxNode) -> Int32 {
  match node.children() {
    Some(kids) if !kids.is_empty() => node_start(kids[0])
    _ => node.start()
  }
}

///|
fn node_end(node : @julia_syntax.SyntaxNode) -> Int32 {
  match node.children() {
    Some(kids) if !kids.is_empty() => node_end(kids[kids.length() - 1])
    _ => node.start() + node.span()
  }
}

///|
fn span_of(node : @julia_syntax.SyntaxNode) -> (Int32, Int32) {
  (node_start(node), node_end(node))
}

///|
fn push_node(
  ctx : LintCtx,
  rule : String,
  severity : Severity,
  node : @julia_syntax.SyntaxNode,
  message : String,
  fix : TextEdit?,
) -> Unit {
  let (start, end) = span_of(node)
  push_finding(ctx, rule, severity, start, end, message, fix)
}

///|
fn children(node : @julia_syntax.SyntaxNode) -> Array[@julia_syntax.SyntaxNode] {
  match node.children() {
    Some(kids) => kids
    None => []
  }
}

///|
fn node_text(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> String {
  let (start, end) = span_of(node)
  ctx.source.slice(start, end)
}

///|
fn is_leaf_text(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  text : String,
) -> Bool {
  node.is_leaf() && node_text(ctx, node) == text
}

///|
fn unwrap_parens(node : @julia_syntax.SyntaxNode) -> @julia_syntax.SyntaxNode {
  let mut current = node
  let mut done = false
  while !done && current.kind() == @julia_syntax.k_parens {
    let kids = children(current)
    if kids.length() == 1 {
      current = kids[0]
    } else {
      done = true
    }
  }
  current
}

///|
fn simple_name(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> String? {
  let node = unwrap_parens(node)
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    return Some(node_text(ctx, node))
  }
  None
}

///|
fn first_child(node : @julia_syntax.SyntaxNode) -> @julia_syntax.SyntaxNode? {
  let kids = children(node)
  if kids.is_empty() {
    None
  } else {
    Some(kids[0])
  }
}

///|
fn _child_named(
  node : @julia_syntax.SyntaxNode,
  kind : @julia_syntax.Kind,
) -> @julia_syntax.SyntaxNode? {
  for child in children(node) {
    if child.kind() == kind {
      return Some(child)
    }
  }
  None
}

///|
fn is_function_node(node : @julia_syntax.SyntaxNode) -> Bool {
  node.kind() == @julia_syntax.k_function ||
  node.kind() == @julia_syntax.k_macro
}

///|
fn _is_scope_node(node : @julia_syntax.SyntaxNode) -> Bool {
  let k = node.kind()
  k == @julia_syntax.k_function ||
  k == @julia_syntax.k_macrocall ||
  k == @julia_syntax.k_do ||
  k == @julia_syntax.k_generator ||
  k == @julia_syntax.k_comprehension ||
  k == @julia_syntax.k_typed_comprehension ||
  k == @julia_syntax.k_let ||
  k == @julia_syntax.k_for ||
  k == @julia_syntax.k_while ||
  k == @julia_syntax.k_module ||
  k == @julia_syntax.k_baremodule
}

///|
/// Depth-first walk with enter/leave callbacks. The callback returns false to
/// skip the children of the current node.
fn walk(
  node : @julia_syntax.SyntaxNode,
  enter : (@julia_syntax.SyntaxNode) -> Bool,
  leave~ : (@julia_syntax.SyntaxNode) -> Unit = fn(_) { () },
) -> Unit {
  if enter(node) {
    for child in children(node) {
      walk(child, enter, leave~)
    }
  }
  leave(node)
}
