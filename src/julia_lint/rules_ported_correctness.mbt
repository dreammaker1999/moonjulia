///|
/// Conservative CST ports of ten fatou correctness/suspicious rules. All
/// helpers are file-private in MoonBit's package-wide namespace and use the
/// `p10_` prefix. Unknown syntax is withheld rather than guessed.

///|
fn p10_is_unlowered_kind(k : @julia_syntax.Kind) -> Bool {
  k == @julia_syntax.k_macrocall || k == @julia_syntax.k_quote
}

///|
fn p10_has_unlowered_ancestor(
  ancestors : Array[@julia_syntax.SyntaxNode],
) -> Bool {
  ancestors.any(fn(node) { p10_is_unlowered_kind(node.kind()) })
}

///|
fn p10_is_arrow(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool {
  node.kind() == @julia_syntax.k_sym_u2d_u3e || is_arrow_function(ctx, node)
}

///|
fn p10_peel_signature(
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode {
  let mut current = unwrap_parens(node)
  let mut done = false
  while !done {
    let k = current.kind()
    if k == @julia_syntax.k_where || k == @julia_syntax.k_sym_u3a_u3a {
      let kids = children(current)
      if kids.length() >= 2 {
        current = kids[0]
      } else {
        done = true
      }
    } else {
      done = true
    }
  }
  current
}

///|
fn p10_is_short_definition_lhs(node : @julia_syntax.SyntaxNode) -> Bool {
  let core = p10_peel_signature(node)
  if core.kind() == @julia_syntax.k_call ||
    core.kind() == @julia_syntax.k_dotcall {
    true
  } else {
    children(core).any(fn(child) {
      child.kind() == @julia_syntax.k_call ||
      child.kind() == @julia_syntax.k_dotcall
    })
  }
}

///|
fn p10_short_definition_lhs(
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  if node.kind() != @julia_syntax.k_sym_u3d {
    return None
  }
  let kids = children(node)
  if kids.length() >= 2 && p10_is_short_definition_lhs(kids[0]) {
    Some(kids[0])
  } else {
    None
  }
}

///|
fn p10_opens_local_const_scope(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  from : @julia_syntax.SyntaxNode,
) -> Bool {
  let k = node.kind()
  if is_function_node(node) ||
    p10_is_arrow(ctx, node) ||
    k == @julia_syntax.k_try {
    true
  } else if k == @julia_syntax.k_do ||
    k == @julia_syntax.k_let ||
    k == @julia_syntax.k_for ||
    k == @julia_syntax.k_while {
    from.kind() == @julia_syntax.k_block
  } else if k == @julia_syntax.k_generator ||
    k == @julia_syntax.k_comprehension ||
    k == @julia_syntax.k_typed_comprehension {
    from.kind() != @julia_syntax.k_iteration
  } else if k == @julia_syntax.k_sym_u3d {
    let kids = children(node)
    kids.length() >= 2 && p10_is_short_definition_lhs(kids[0])
  } else {
    false
  }
}

///|
fn p10_const_is_local(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  ancestors : Array[@julia_syntax.SyntaxNode],
) -> Bool {
  let mut from = node
  let mut verdict : Bool? = None
  let mut i = ancestors.length() - 1
  while i >= 0 {
    let ancestor = ancestors[i]
    if p10_is_unlowered_kind(ancestor.kind()) {
      return false
    }
    if verdict is None {
      let k = ancestor.kind()
      if k == @julia_syntax.k_module ||
        k == @julia_syntax.k_baremodule ||
        k == @julia_syntax.k_struct {
        verdict = Some(false)
      } else if p10_opens_local_const_scope(ctx, ancestor, from) {
        verdict = Some(true)
      }
    }
    from = ancestor
    i = i - 1
  }
  match verdict {
    Some(value) => value
    None => false
  }
}

///|
fn p10_const_in_function(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  ancestors : Array[@julia_syntax.SyntaxNode],
) -> Bool {
  let mut from = node
  let mut found = false
  let mut i = ancestors.length() - 1
  while i >= 0 {
    let ancestor = ancestors[i]
    if p10_is_unlowered_kind(ancestor.kind()) {
      return false
    }
    if p10_opens_local_const_scope(ctx, ancestor, from) &&
      (
        is_function_node(ancestor) ||
        p10_is_arrow(ctx, ancestor) ||
        ancestor.kind() == @julia_syntax.k_do ||
        ancestor.kind() == @julia_syntax.k_generator ||
        ancestor.kind() == @julia_syntax.k_comprehension ||
        ancestor.kind() == @julia_syntax.k_typed_comprehension ||
        ancestor.kind() == @julia_syntax.k_sym_u3d
      ) {
      found = true
    }
    from = ancestor
    i = i - 1
  }
  found
}

///|
fn p10_const_walk(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  ancestors : Array[@julia_syntax.SyntaxNode],
  target : String,
) -> Unit {
  let k = node.kind()
  let kids = children(node)
  let inner_modifier = kids.any(fn(child) {
    child.kind() == @julia_syntax.k_global ||
    child.kind() == @julia_syntax.k_local
  })
  let outer_modifier = k == @julia_syntax.k_global || k == @julia_syntax.k_local
  let has_const = kids.any(fn(child) { child.kind() == @julia_syntax.k_const })
  let scope_pair = (outer_modifier && has_const) ||
    (k == @julia_syntax.k_const && inner_modifier)
  let is_local_pair = (k == @julia_syntax.k_local && has_const) ||
    (
      k == @julia_syntax.k_const &&
      kids.any(fn(child) { child.kind() == @julia_syntax.k_local })
    )
  let is_global_pair = (k == @julia_syntax.k_global && has_const) ||
    (
      k == @julia_syntax.k_const &&
      kids.any(fn(child) { child.kind() == @julia_syntax.k_global })
    )
  if target == "local-const" &&
    scope_pair &&
    is_local_pair &&
    !p10_has_unlowered_ancestor(ancestors) {
    push_node(
      ctx,
      "local-const",
      Error,
      node,
      "`local const` declaration is not supported",
      None,
    )
  }
  if target == "global-const-in-function" &&
    scope_pair &&
    is_global_pair &&
    p10_const_in_function(ctx, node, ancestors) {
    push_node(
      ctx,
      "global-const-in-function",
      Error,
      node,
      "`global const` declaration inside a function",
      None,
    )
  }
  if target == "const-local" && k == @julia_syntax.k_const && !scope_pair {
    let parent_is_modifier = match ancestors.last() {
      Some(parent) =>
        parent.kind() == @julia_syntax.k_global ||
        parent.kind() == @julia_syntax.k_local
      None => false
    }
    if !parent_is_modifier && p10_const_is_local(ctx, node, ancestors) {
      push_node(
        ctx,
        "const-local",
        Error,
        node,
        "`const` declaration on a local variable",
        None,
      )
    }
  }
  let next = ancestors.copy()
  next.push(node)
  for child in children(node) {
    p10_const_walk(ctx, child, next, target)
  }
}

///|
fn check_const_local(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  if ctx.enabled("const-local") {
    p10_const_walk(ctx, root, [], "const-local")
  }
}

///|
fn check_local_const(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  if ctx.enabled("local-const") {
    p10_const_walk(ctx, root, [], "local-const")
  }
}

///|
fn check_global_const_in_function(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  if ctx.enabled("global-const-in-function") {
    p10_const_walk(ctx, root, [], "global-const-in-function")
  }
}

///|
fn p10_is_noteq_text(text : String) -> Bool {
  text == "!=" || text == "≠"
}

///|
fn p10_noteq_callee(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  if node.is_leaf() {
    if p10_is_noteq_text(node_text(ctx, node)) {
      return Some(node)
    }
    return None
  }
  let k = node.kind()
  if k == @julia_syntax.k_parens ||
    k == @julia_syntax.k_quote ||
    k == @julia_syntax.k_sym_u3a ||
    k == @julia_syntax.k_sym_u2e ||
    k == @julia_syntax.k_var {
    let kids = children(node)
    let mut i = kids.length() - 1
    while i >= 0 {
      match p10_noteq_callee(ctx, kids[i]) {
        Some(found) => return Some(found)
        None => i = i - 1
      }
    }
  }
  None
}

///|
fn p10_defined_noteq(
  ctx : LintCtx,
  signature : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  let core = p10_peel_signature(signature)
  let kids = children(core)
  if kids.is_empty() {
    return None
  }
  if (
      core.kind() == @julia_syntax.k_call ||
      core.kind() == @julia_syntax.k_dotcall
    ) &&
    @julia_syntax.is_infix_op_call_flags(core.head().flags()) &&
    kids.length() == 3 {
    let op = kids[1]
    if op.is_leaf() && p10_is_noteq_text(node_text(ctx, op)) {
      return Some(op)
    }
    return None
  }
  if core.kind() == @julia_syntax.k_call ||
    core.kind() == @julia_syntax.k_dotcall {
    return p10_noteq_callee(ctx, kids[0])
  }
  None
}

///|
fn p10_report_noteq(
  ctx : LintCtx,
  signature : @julia_syntax.SyntaxNode,
) -> Unit {
  match p10_defined_noteq(ctx, signature) {
    Some(op) => {
      let text = node_text(ctx, op)
      push_node(
        ctx,
        "noteq-definition",
        Warning,
        op,
        "`" +
        text +
        "` is defined as `!(==)` and should not be overloaded; define `==` instead",
        None,
      )
    }
    None => ()
  }
}

///|
fn check_noteq_definition(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    if is_function_node(node) {
      match first_child(node) {
        Some(signature) => p10_report_noteq(ctx, signature)
        None => ()
      }
    } else {
      match p10_short_definition_lhs(node) {
        Some(lhs) => p10_report_noteq(ctx, lhs)
        None => ()
      }
    }
    true
  })
}

///|
fn p10_signature_call(
  signature : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  let core = p10_peel_signature(signature)
  if core.kind() == @julia_syntax.k_call ||
    core.kind() == @julia_syntax.k_dotcall {
    Some(core)
  } else if core.numchildren() > 0 {
    // Parenthesized signature wrappers are retained by the expression CST.
    for child in children(core) {
      match p10_signature_call(child) {
        Some(found) => return Some(found)
        None => ()
      }
    }
    None
  } else {
    None
  }
}

///|
fn p10_method_signature(
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  if node.kind() == @julia_syntax.k_macro ||
    node.kind() == @julia_syntax.k_macrocall {
    return None
  }
  if is_function_node(node) {
    // Long-form bodies end in a block; short-form `f(x) = ...` ends in the
    // body expression. Bodyless `function f end` has a bare name instead,
    // and its later signature normalization returns None.
    return first_child(node)
  }
  p10_short_definition_lhs(node)
}

///|
fn p10_core_type_names() -> Array[String] {
  [
    "Int", "Int8", "Int16", "Int32", "Int64", "Int128", "UInt", "UInt8", "UInt16",
    "UInt32", "UInt64", "UInt128", "Float16", "Float32", "Float64", "Bool", "Char",
    "String", "Symbol",
  ]
}

///|
fn p10_literal_type(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> String? {
  let value = unwrap_parens(node)
  let k = value.kind()
  if k == @julia_syntax.k_integer {
    let text = node_text(ctx, value).replace(old="_", new="")
    let mut decimal = text.length() > 0
    for c in text {
      if c < '0' || c > '9' {
        decimal = false
      }
    }
    // Large values may widen to Int128/BigInt; nine digits stay safely in
    // Int on every supported platform and cover ordinary defaults.
    if decimal && text.length() <= 9 {
      return Some("Int")
    }
    return None
  }
  if k == @julia_syntax.k_float {
    return Some("Float64")
  }
  if k == @julia_syntax.k_float32 {
    return Some("Float32")
  }
  if k == @julia_syntax.k_bool {
    return Some("Bool")
  }
  if k == @julia_syntax.k_char || k == @julia_syntax.k_char_2 {
    return Some("Char")
  }
  if k == @julia_syntax.k_string && value.is_leaf() {
    let text = node_text(ctx, value)
    if text.has_prefix("\"") && !text.contains("$") {
      return Some("String")
    }
  }
  None
}

///|
fn p10_literal_satisfies(actual : String, declared : String) -> Bool {
  match actual {
    "Int" => declared == "Int" || declared == "Int32" || declared == "Int64"
    other => declared == other
  }
}

///|
fn p10_collect_type_shadows(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Set[String] {
  let shadowed : Set[String] = Set([])
  walk(root, fn(node) {
    let k = node.kind()
    if k == @julia_syntax.k_struct || k == @julia_syntax.k_module {
      match first_child(node) {
        Some(child) =>
          match simple_name(ctx, child) {
            Some(name) => shadowed.insert(name)
            None => ()
          }
        None => ()
      }
    } else if k == @julia_syntax.k_import || k == @julia_syntax.k_using {
      let has_colon = p10_colon_node(node) is Some(_)
      let items = if has_colon {
        p10_colon_items(ctx, node)
      } else if k == @julia_syntax.k_import {
        p10_whole_module_items(ctx, node)
      } else {
        []
      }
      for (_, imported) in items {
        shadowed.insert(imported)
      }
    } else if k == @julia_syntax.k_where {
      for (_, parameter) in p10_where_parameters(ctx, node) {
        shadowed.insert(parameter)
      }
    } else if is_function_node(node) {
      match signature_call(node) {
        Some(call) =>
          for parameter in signature_parameter_nodes(call) {
            match parameter_name(ctx, parameter) {
              Some((_, parameter_name)) => shadowed.insert(parameter_name)
              None => ()
            }
          }
        None => ()
      }
    } else if k == @julia_syntax.k_sym_u3d {
      match first_child(node) {
        Some(lhs) =>
          match simple_name(ctx, lhs) {
            Some(name) => shadowed.insert(name)
            None => ()
          }
        None => ()
      }
    }
    true
  })
  shadowed
}

///|
fn p10_check_kwarg_parameters(
  ctx : LintCtx,
  shadowed : Set[String],
  call : @julia_syntax.SyntaxNode,
) -> Unit {
  for child in children(call) {
    if child.kind() != @julia_syntax.k_parameters {
      continue
    }
    for argument in children(child) {
      if argument.kind() != @julia_syntax.k_sym_u3d {
        continue
      }
      let parts = children(argument)
      if parts.length() < 2 || parts[0].kind() != @julia_syntax.k_sym_u3a_u3a {
        continue
      }
      let annotation = children(parts[0])
      if annotation.length() < 2 {
        continue
      }
      let declared = match simple_name(ctx, annotation[1]) {
        Some(name) if p10_core_type_names().contains(name) => name
        _ => continue
      }
      if shadowed.contains(declared) {
        continue
      }
      let actual = match p10_literal_type(ctx, parts[1]) {
        Some(name) => name
        None => continue
      }
      if p10_literal_satisfies(actual, declared) {
        continue
      }
      let parameter = match parameter_name(ctx, parts[0]) {
        Some((_, name)) => name
        None => "?"
      }
      let literal = node_text(ctx, parts[1]).trim().to_owned()
      push_node(
        ctx,
        "kwarg-default-mismatch",
        Error,
        argument,
        "keyword argument `" +
        parameter +
        "` is declared `::" +
        declared +
        "`, but its default `" +
        literal +
        "` has type `" +
        actual +
        "`",
        None,
      )
    }
  }
}

///|
fn check_kwarg_default_mismatch(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let shadowed = p10_collect_type_shadows(ctx, root)
  walk(root, fn(node) {
    match p10_method_signature(node) {
      Some(signature) =>
        match p10_signature_call(signature) {
          Some(call) => p10_check_kwarg_parameters(ctx, shadowed, call)
          None => ()
        }
      None => ()
    }
    true
  })
}

///|
fn p10_signature_name(
  ctx : LintCtx,
  call : @julia_syntax.SyntaxNode,
) -> String? {
  let kids = children(call)
  if kids.is_empty() {
    return None
  }
  let callee = kids[0]
  if callee.kind() == @julia_syntax.k_macrocall {
    return None
  }
  if callee.is_leaf() && @julia_syntax.is_identifier_kind(callee.kind()) {
    return Some(node_text(ctx, callee))
  }
  let k = callee.kind()
  if k == @julia_syntax.k_sym_u2e ||
    k == @julia_syntax.k_quote ||
    k == @julia_syntax.k_parens ||
    k == @julia_syntax.k_var {
    let text = node_text(ctx, callee).trim().to_owned()
    if !text.contains("(") {
      return Some(text)
    }
  }
  None
}

///|
fn p10_parameter_type_key(
  ctx : LintCtx,
  parameter : @julia_syntax.SyntaxNode,
) -> String? {
  if parameter.kind() == @julia_syntax.k_sym_u3d {
    let kids = children(parameter)
    if kids.is_empty() {
      return None
    }
    return p10_parameter_type_key(ctx, kids[0])
  }
  if parameter.kind() == @julia_syntax.k_parens {
    let kids = children(parameter)
    if kids.length() == 1 {
      return p10_parameter_type_key(ctx, kids[0])
    }
  }
  if parameter.kind() == @julia_syntax.k_sym_u3a_u3a {
    let kids = children(parameter)
    if kids.length() >= 2 {
      return Some(node_text(ctx, kids[1]).trim().to_owned())
    }
    return None
  }
  if parameter.is_leaf() && @julia_syntax.is_identifier_kind(parameter.kind()) {
    return Some("Any")
  }
  // Unrecognized parameter shapes make the whole signature opaque.
  None
}

///|
fn p10_method_key(
  ctx : LintCtx,
  signature : @julia_syntax.SyntaxNode,
) -> String? {
  let call = match p10_signature_call(signature) {
    Some(call) => call
    None => return None
  }
  let name = match p10_signature_name(ctx, call) {
    Some(name) => name
    None => return None
  }
  let mut key = name + "|"
  let kids = children(call)
  for argument in kids[1:] {
    if argument.kind() == @julia_syntax.k_parameters {
      continue
    }
    if !(argument.is_leaf() && @julia_syntax.is_identifier_kind(argument.kind())) &&
      argument.kind() != @julia_syntax.k_sym_u3a_u3a &&
      argument.kind() != @julia_syntax.k_sym_u3d &&
      argument.kind() != @julia_syntax.k_parens &&
      argument.kind() != @julia_syntax.k_call {
      return None
    }
    let parameter = argument
    let ty = match p10_parameter_type_key(ctx, parameter) {
      Some(ty) => ty
      None => return None
    }
    if node_text(ctx, parameter).contains("...") {
      key += "vararg:"
    }
    key += ty + ";"
  }
  let where_nodes : Array[@julia_syntax.SyntaxNode] = []
  let mut current = signature
  let mut done = false
  while !done && current.kind() == @julia_syntax.k_where {
    where_nodes.push(current)
    let kids = children(current)
    if kids.length() >= 2 {
      current = kids[0]
    } else {
      done = true
    }
  }
  for clause in where_nodes {
    let kids = children(clause)
    if kids.length() >= 2 {
      key += "where:" + node_text(ctx, kids[1]).trim().to_owned() + ";"
    }
  }
  Some(key)
}

///|
fn p10_duplicate_container(
  ctx : LintCtx,
  container : @julia_syntax.SyntaxNode,
  seen : Array[String],
) -> Unit {
  for child in children(container) {
    let k = child.kind()
    if k == @julia_syntax.k_module || k == @julia_syntax.k_baremodule {
      let nested : Array[String] = []
      for part in children(child) {
        if part.kind() == @julia_syntax.k_block {
          p10_duplicate_container(ctx, part, nested)
        }
      }
    } else if p10_method_signature(child) is Some(signature) {
      match p10_method_key(ctx, signature) {
        Some(key) =>
          if seen.contains(key) {
            push_node(
              ctx,
              "duplicate-method",
              Warning,
              child,
              "this definition replaces an earlier method with the same signature",
              None,
            )
          } else {
            seen.push(key)
          }
        None => ()
      }
    } else if k == @julia_syntax.k_toplevel ||
      k == @julia_syntax.k_wrapper ||
      k == @julia_syntax.k_block {
      p10_duplicate_container(ctx, child, seen)
    }
    // Conditionals, macro calls, quotes and all other containers are not
    // descended into: their definitions may be conditional or rewritten.
  }
}

///|
fn check_duplicate_method(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  if root.kind() == @julia_syntax.k_module ||
    root.kind() == @julia_syntax.k_baremodule {
    let seen : Array[String] = []
    for child in children(root) {
      if child.kind() == @julia_syntax.k_block {
        p10_duplicate_container(ctx, child, seen)
      }
    }
  } else {
    p10_duplicate_container(ctx, root, [])
  }
}

///|
fn p10_first_name_node(
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    return Some(node)
  }
  for child in children(node) {
    match p10_first_name_node(child) {
      Some(found) => return Some(found)
      None => ()
    }
  }
  None
}

///|
fn p10_last_name_node(
  node : @julia_syntax.SyntaxNode,
) -> @julia_syntax.SyntaxNode? {
  if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
    return Some(node)
  }
  let kids = children(node)
  let mut i = kids.length() - 1
  while i >= 0 {
    match p10_last_name_node(kids[i]) {
      Some(found) => return Some(found)
      None => i = i - 1
    }
  }
  None
}

///|
/// Keeping alias and path extraction together avoids treating the module
/// prefix as an imported item.
fn p10_import_item(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> (@julia_syntax.SyntaxNode, String)? {
  if node.kind() == @julia_syntax.k_as {
    let kids = children(node)
    if kids.length() >= 2 {
      match p10_last_name_node(kids[kids.length() - 1]) {
        Some(name_node) => return Some((name_node, node_text(ctx, name_node)))
        None => ()
      }
    }
    if !kids.is_empty() {
      return p10_import_item(ctx, kids[0])
    }
    return None
  }
  match p10_last_name_node(node) {
    Some(name_node) => Some((name_node, node_text(ctx, name_node)))
    None => None
  }
}

///|
fn p10_colon_node(node : @julia_syntax.SyntaxNode) -> @julia_syntax.SyntaxNode? {
  for child in children(node) {
    if child.kind() == @julia_syntax.k_sym_u3a {
      return Some(child)
    }
  }
  None
}

///|
fn p10_colon_items(
  ctx : LintCtx,
  import_node : @julia_syntax.SyntaxNode,
) -> Array[(@julia_syntax.SyntaxNode, String)] {
  let out : Array[(@julia_syntax.SyntaxNode, String)] = []
  match p10_colon_node(import_node) {
    Some(colon) => {
      let kids = children(colon)
      // The first importpath is the module prefix, not an imported item.
      for i in 1..<kids.length() {
        match p10_import_item(ctx, kids[i]) {
          Some(item) => out.push(item)
          None => ()
        }
      }
    }
    None => ()
  }
  out
}

///|
fn p10_whole_module_items(
  ctx : LintCtx,
  import_node : @julia_syntax.SyntaxNode,
) -> Array[(@julia_syntax.SyntaxNode, String)] {
  let out : Array[(@julia_syntax.SyntaxNode, String)] = []
  let kids = children(import_node)
  let has_alias = kids.any(fn(child) { child.kind() == @julia_syntax.k_as })
  for child in kids {
    let kind = child.kind()
    let wanted = if has_alias {
      kind == @julia_syntax.k_as
    } else {
      kind == @julia_syntax.k_importpath
    }
    if wanted {
      let extracted = if kind == @julia_syntax.k_as {
        p10_import_item(ctx, child)
      } else {
        match p10_first_name_node(child) {
          Some(name_node) => Some((name_node, node_text(ctx, name_node)))
          None => None
        }
      }
      match extracted {
        Some(item) => out.push(item)
        None => ()
      }
    }
  }
  out
}

///|
fn p10_collect_names_outside_imports(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
  names : Array[String],
) -> Set[String] {
  let used : Set[String] = Set([])
  walk(root, fn(node) {
    if node.kind() == @julia_syntax.k_import ||
      node.kind() == @julia_syntax.k_using {
      return false
    }
    if node.is_leaf() && @julia_syntax.is_identifier_kind(node.kind()) {
      let name = node_text(ctx, node)
      if names.contains(name) {
        used.insert(name)
      }
    }
    true
  })
  used
}

///|
fn p10_has_include_call(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Bool {
  let found = [false]
  walk(root, fn(node) {
    if found[0] {
      return false
    }
    if node.kind() == @julia_syntax.k_call {
      match first_child(node) {
        Some(callee) if simple_name(ctx, callee) == Some("include") =>
          found[0] = true
        _ => ()
      }
    }
    !found[0]
  })
  found[0]
}

///|
fn check_unused_import(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  // Another included file may use a name imported here. Without include
  // projection information, withhold all import findings for this file.
  if p10_has_include_call(ctx, root) {
    return
  }
  let imports : Array[(@julia_syntax.SyntaxNode, String)] = []
  let whole_using : Array[Bool] = []
  walk(root, fn(node) {
    let k = node.kind()
    if k != @julia_syntax.k_import && k != @julia_syntax.k_using {
      return true
    }
    let has_colon = p10_colon_node(node) is Some(_)
    let items = if has_colon {
      p10_colon_items(ctx, node)
    } else if k == @julia_syntax.k_import {
      p10_whole_module_items(ctx, node)
    } else {
      []
    }
    for item in items {
      imports.push(item)
      whole_using.push(false)
    }
    false
  })
  let imported_names = imports.map(fn(item) { item.1 })
  let used = p10_collect_names_outside_imports(ctx, root, imported_names)
  for i in 0..<imports.length() {
    let (name_node, name) = imports[i]
    if whole_using[i] || used.contains(name) {
      continue
    }
    push_node(
      ctx,
      "unused-import",
      Warning,
      name_node,
      "`" + name + "` is imported but never used",
      None,
    )
  }
}

///|
fn p10_where_parameters(
  ctx : LintCtx,
  signature : @julia_syntax.SyntaxNode,
) -> Array[(@julia_syntax.SyntaxNode, String)] {
  let out : Array[(@julia_syntax.SyntaxNode, String)] = []
  let mut current = signature
  let mut done = false
  while !done && current.kind() == @julia_syntax.k_where {
    let kids = children(current)
    if kids.length() < 2 {
      done = true
    } else {
      let clause = kids[1]
      if clause.kind() == @julia_syntax.k_braces {
        for spec in children(clause) {
          match simple_name(ctx, spec) {
            Some(name) => out.push((spec, name))
            None => {
              let parts = children(spec)
              if !parts.is_empty() {
                match simple_name(ctx, parts[0]) {
                  Some(name) => out.push((parts[0], name))
                  None => ()
                }
              }
            }
          }
        }
      } else {
        match simple_name(ctx, clause) {
          Some(name) => out.push((clause, name))
          None => {
            let parts = children(clause)
            if !parts.is_empty() {
              match simple_name(ctx, parts[0]) {
                Some(name) => out.push((parts[0], name))
                None => ()
              }
            }
          }
        }
      }
      current = kids[0]
    }
  }
  out
}

///|
fn p10_name_used_except(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  name : String,
  declaration : @julia_syntax.SyntaxNode,
) -> Bool {
  let (ds, de) = span_of(declaration)
  let used = [false]
  walk(node, fn(current) {
    if used[0] {
      return false
    }
    if current.is_leaf() &&
      @julia_syntax.is_identifier_kind(current.kind()) &&
      node_text(ctx, current) == name {
      let (s, e) = span_of(current)
      if s != ds || e != de {
        used[0] = true
      }
    }
    !used[0]
  })
  used[0]
}

///|
fn check_unused_type_parameter(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    let signature = match p10_method_signature(node) {
      Some(signature) => signature
      None => return true
    }
    for (declaration, name) in p10_where_parameters(ctx, signature) {
      if name.to_array().all(fn(c) { c == '_' }) {
        continue
      }
      if !p10_name_used_except(ctx, node, name, declaration) {
        push_node(
          ctx,
          "unused-type-parameter",
          Warning,
          declaration,
          "type parameter `" + name + "` is never used",
          None,
        )
      }
    }
    true
  })
}

///|
fn p10_loop_binding_names(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  out : Array[(@julia_syntax.SyntaxNode, String)],
) -> Unit {
  let current = unwrap_parens(node)
  match simple_name(ctx, current) {
    Some(name) => {
      out.push((current, name))
      return
    }
    None => ()
  }
  let k = current.kind()
  if k == @julia_syntax.k_tuple || k == @julia_syntax.k_parens {
    for child in children(current) {
      p10_loop_binding_names(ctx, child, out)
    }
  } else if k == @julia_syntax.k_sym_u3a_u3a || k == @julia_syntax.k_outer {
    let kids = children(current)
    if !kids.is_empty() {
      p10_loop_binding_names(ctx, kids[0], out)
    }
  }
}

///|
fn p10_statement_loop_bindings(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> Array[(@julia_syntax.SyntaxNode, String)] {
  let out : Array[(@julia_syntax.SyntaxNode, String)] = []
  for child in children(node) {
    if child.kind() != @julia_syntax.k_iteration {
      continue
    }
    for spec in children(child) {
      let parts = children(spec)
      if parts.length() >= 2 {
        p10_loop_binding_names(ctx, parts[0], out)
      }
    }
  }
  out
}

///|
fn p10_loop_walk(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  enclosing : Array[String],
) -> Unit {
  let k = node.kind()
  if k == @julia_syntax.k_macrocall || k == @julia_syntax.k_quote {
    return
  }
  if is_function_node(node) ||
    p10_is_arrow(ctx, node) ||
    k == @julia_syntax.k_do ||
    k == @julia_syntax.k_module ||
    k == @julia_syntax.k_baremodule {
    for child in children(node) {
      p10_loop_walk(ctx, child, [])
    }
    return
  }
  let is_statement_for = k == @julia_syntax.k_for &&
    children(node).any(fn(child) { child.kind() == @julia_syntax.k_block })
  if is_statement_for {
    let bindings = p10_statement_loop_bindings(ctx, node)
    let visible = enclosing.copy()
    for (name_node, name) in bindings {
      if visible.contains(name) {
        push_node(
          ctx,
          "loop-variable-shadow",
          Warning,
          name_node,
          "loop variable `" + name + "` shadows the enclosing loop's variable",
          None,
        )
      }
      visible.push(name)
    }
    for child in children(node) {
      p10_loop_walk(ctx, child, visible)
    }
  } else {
    for child in children(node) {
      p10_loop_walk(ctx, child, enclosing)
    }
  }
}

///|
fn check_loop_variable_shadow(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  p10_loop_walk(ctx, root, [])
}

///|
fn p10_module_walk(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  parent_name : String?,
) -> Unit {
  let k = node.kind()
  if p10_is_unlowered_kind(k) {
    return
  }
  if is_function_node(node) || p10_is_arrow(ctx, node) {
    for child in children(node) {
      p10_module_walk(ctx, child, None)
    }
    return
  }
  if k == @julia_syntax.k_module || k == @julia_syntax.k_baremodule {
    let name_node = match first_child(node) {
      Some(child) =>
        match simple_name(ctx, child) {
          Some(_) => Some(child)
          None => None
        }
      None => None
    }
    match (name_node, parent_name) {
      (Some(name_node), Some(parent)) =>
        if node_text(ctx, name_node) == parent {
          push_node(
            ctx,
            "module-shadows-parent",
            Warning,
            name_node,
            "module `" + parent + "` has the same name as its parent module",
            None,
          )
        }
      _ => ()
    }
    let name = match name_node {
      Some(value) => node_text(ctx, value)
      None => parent_name.unwrap_or("")
    }
    for child in children(node) {
      p10_module_walk(ctx, child, Some(name))
    }
  } else {
    for child in children(node) {
      p10_module_walk(ctx, child, parent_name)
    }
  }
}

///|
fn check_module_shadows_parent(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  p10_module_walk(ctx, root, None)
}

///|
/// Parse a case and invoke one checker directly for focused positive/negative
/// coverage while registry wiring remains outside this delegated file.
fn p10_direct_count(
  source : String,
  id : String,
  check : (LintCtx, @julia_syntax.SyntaxNode) -> Unit,
) -> Int32 raise {
  let stream = @julia_syntax.parse_all_stream(source)
  @julia_syntax.validate_tokens(stream)
  assert_false(@julia_syntax.any_error(stream.diagnostics()))
  let root = @julia_syntax.build_expr_syntax_tree(stream)
  assert_false(@julia_syntax.any_error(stream.diagnostics()))
  let ctx : LintCtx = {
    source: @julia_syntax.SourceBytes::new(source),
    enabled: [id],
    findings: [],
  }
  check(ctx, root)
  ctx.findings.length()
}

///|
test "p10 direct checker positive and negative cases" {
  let cases : Array[
    (String, String, Bool, (LintCtx, @julia_syntax.SyntaxNode) -> Unit),
  ] = [
    (
      "const-local", "function f()\n const x=1\n x\nend\n", true, check_const_local,
    ),
    (
      "const-local", "const X=1\nmodule M\nconst Y=2\nend\n", false, check_const_local,
    ),
    (
      "local-const", "function f()\n local const x=1\n x\nend\n", true, check_local_const,
    ),
    ("local-const", "const X=1\n", false, check_local_const),
    (
      "global-const-in-function", "function f()\n global const X=1\nend\n", true,
      check_global_const_in_function,
    ),
    (
      "global-const-in-function", "for i in 1:2\n global const X=i\nend\n", false,
      check_global_const_in_function,
    ),
    (
      "duplicate-method", "f(x::Int)=1\nf(y::Int)=2\n", true, check_duplicate_method,
    ),
    (
      "duplicate-method", "f(x::Int)=1\nf(y::String)=2\n", false, check_duplicate_method,
    ),
    (
      "kwarg-default-mismatch", "f(; x::Int=1.0)=x\n", true, check_kwarg_default_mismatch,
    ),
    (
      "kwarg-default-mismatch", "f(; x::Int=1)=x\n", false, check_kwarg_default_mismatch,
    ),
    (
      "noteq-definition", "!=(a::Int,b::Int)=false\n", true, check_noteq_definition,
    ),
    ("noteq-definition", "f(a,b)=a!=b\n", false, check_noteq_definition),
    (
      "unused-import", "using Base: sortperm as sp, sum\nprintln(sum([1]))\n", true,
      check_unused_import,
    ),
    (
      "unused-import", "using Base: sum\nprintln(sum([1]))\n", false, check_unused_import,
    ),
    ("unused-import", "import A.B\nA.f()\n", false, check_unused_import),
    (
      "unused-type-parameter", "function f(x) where {T}\n x+1\nend\n", true, check_unused_type_parameter,
    ),
    (
      "unused-type-parameter", "function f(x::T) where {T}\n x\nend\n", false, check_unused_type_parameter,
    ),
    (
      "loop-variable-shadow", "for i in 1:3\n for i in 1:2\n  println(i)\n end\nend\n",
      true, check_loop_variable_shadow,
    ),
    (
      "loop-variable-shadow", "for i in 1:3\n for j in 1:2\n  println(i,j)\n end\nend\n",
      false, check_loop_variable_shadow,
    ),
    (
      "module-shadows-parent", "module A\nmodule A\nend\nend\n", true, check_module_shadows_parent,
    ),
    (
      "module-shadows-parent", "module A\nmodule B\nend\nend\n", false, check_module_shadows_parent,
    ),
  ]
  for (id, source, positive, check) in cases {
    let count = p10_direct_count(source, id, check)
    if positive {
      assert_true(count > 0, msg="missing " + id + " for " + source)
    } else {
      assert_eq(count, 0, msg="unexpected " + id + " for " + source)
    }
  }
}
