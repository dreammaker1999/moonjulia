///|
/// Structural helpers for the readability/performance/suspicious rules ported
/// from fatou. They deliberately do not attempt type inference: only bare
/// names, closed argument lists and exact AST shapes are accepted.
fn ported_same_span(
  a : @julia_syntax.SyntaxNode,
  b : @julia_syntax.SyntaxNode,
) -> Bool {
  span_of(a) == span_of(b)
}

///|
/// Unlike `span_of`, include closing brackets/parentheses omitted by the
/// filtered CST's last retained descendant.
fn ported_full_end(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Int32 {
  let trimmed = node_end(node)
  let raw_end = node.start() + node.span()
  if raw_end <= trimmed {
    return trimmed
  }
  let mut result = trimmed
  let mut i = trimmed
  while i < raw_end {
    let byte = ctx.source.byte(i)
    if byte == 41 || byte == 93 || byte == 125 {
      result = i + 1
    } else if byte == 35 {
      break
    }
    i = i + 1
  }
  result
}

///|
fn ported_expr_start(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Int32 {
  if node.kind() == @julia_syntax.k_parens &&
    node.start() >= 0 &&
    ctx.source.byte(node.start()) == 40 {
    return node.start()
  }
  node_start(node)
}

///|
fn ported_expr_text(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> String {
  let start = ported_expr_start(ctx, node)
  let end = ported_full_end(ctx, node)
  if start < 0 || end < start || end > ctx.source.length() {
    return node_text(ctx, node)
  }
  ctx.source.slice(start, end)
}

///|
fn ported_raw_end(node : @julia_syntax.SyntaxNode) -> Int32 {
  node.start() + node.span()
}

///|
fn ported_hash_between(ctx : LintCtx, start : Int32, end : Int32) -> Bool {
  if start < 0 || end < start || end > ctx.source.length() {
    return true
  }
  ctx.source.slice(start, end).contains("#")
}

///|
/// Comments outside the retained expression are deleted by a replacement;
/// comments inside it travel with the reused source text.
fn ported_comment_outside(
  ctx : LintCtx,
  whole : @julia_syntax.SyntaxNode,
  kept : @julia_syntax.SyntaxNode,
) -> Bool {
  let whole_start = node_start(whole)
  let whole_end = ported_raw_end(whole)
  let kept_start = ported_expr_start(ctx, kept)
  let kept_end = ported_full_end(ctx, kept)
  ported_hash_between(ctx, whole_start, kept_start) ||
  ported_hash_between(ctx, kept_end, whole_end)
}

///|
fn ported_direct_splat(node : @julia_syntax.SyntaxNode) -> Bool {
  if node.kind() == @julia_syntax.k_sym_u2e_u2e_u2e {
    return true
  }
  if !node.is_leaf() {
    for child in children(node) {
      if child.kind() == @julia_syntax.k_sym_u2e_u2e_u2e {
        return true
      }
    }
  }
  false
}

///|
/// Match a closed prefix call. Keyword arguments, splats, generators with an
/// unknown arity and extra parameters all make the shape unknown.
fn ported_call_args(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  name : String?,
  arity : Int32,
  broadcast~ : Bool = false,
) -> Array[@julia_syntax.SyntaxNode]? {
  let expected_kind = if broadcast {
    @julia_syntax.k_dotcall
  } else {
    @julia_syntax.k_call
  }
  if node.kind() != expected_kind ||
    !@julia_syntax.is_prefix_call_flags(node.head().flags()) {
    return None
  }
  let kids = children(node)
  if kids.length() < 1 {
    return None
  }
  match name {
    Some(wanted) => if simple_name(ctx, kids[0]) != Some(wanted) { return None }
    None => ()
  }
  let args : Array[@julia_syntax.SyntaxNode] = []
  for child in kids[1:] {
    let k = child.kind()
    if k == @julia_syntax.k_parameters {
      if !children(child).is_empty() {
        return None
      }
    } else if k == @julia_syntax.k_kw ||
      k == @julia_syntax.k_sym_u3d ||
      ported_direct_splat(child) {
      return None
    } else {
      args.push(child)
    }
  }
  if args.length() != arity {
    return None
  }
  Some(args)
}

///|
fn ported_named_call(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  name : String,
  arity : Int32,
) -> Array[@julia_syntax.SyntaxNode]? {
  ported_call_args(ctx, node, Some(name), arity)
}

///|
fn ported_is_signature(
  node : @julia_syntax.SyntaxNode,
  signatures : Array[(Int32, Int32)],
) -> Bool {
  is_function_signature_span(signatures, node)
}

///|
/// A deliberately conservative local-name gate. An assignment, parameter or
/// function of the same name anywhere in the file suppresses a replacement;
/// this can miss unrelated instances, but avoids calling a shadowed helper.
fn ported_shadow_names(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Array[String] {
  let names : Array[String] = []
  let add = fn(name : String) { if !names.contains(name) { names.push(name) } }
  walk(root, fn(node) {
    match signature_call(node) {
      Some(call) => {
        match first_child(call) {
          Some(callee) =>
            match simple_name(ctx, callee) {
              Some(name) => add(name)
              None => ()
            }
          None => ()
        }
        for parameter in signature_parameter_nodes(call) {
          match parameter_name(ctx, parameter).map(fn(pair) { pair.1 }) {
            Some(name) => add(name)
            None => ()
          }
        }
      }
      None => ()
    }
    if node.kind() == @julia_syntax.k_sym_u3d {
      match first_child(node) {
        Some(lhs) =>
          match simple_name(ctx, lhs) {
            Some(name) => add(name)
            None => ()
          }
        None => ()
      }
    }
    true
  })
  names
}

///|
fn ported_shadowed(names : Array[String], name : String) -> Bool {
  names.contains(name)
}

///|
fn ported_bool(ctx : LintCtx, node : @julia_syntax.SyntaxNode) -> Bool? {
  let node = unwrap_parens(node)
  if node.kind() != @julia_syntax.k_bool {
    return None
  }
  match node_text(ctx, node) {
    "true" => Some(true)
    "false" => Some(false)
    _ => None
  }
}

///|
fn ported_integer_is(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  text : String,
) -> Bool {
  let node = unwrap_parens(node)
  node.kind() == @julia_syntax.k_integer && node_text(ctx, node) == text
}

///|
fn ported_tight_unary_operand(node : @julia_syntax.SyntaxNode) -> Bool {
  let node = unwrap_parens(node)
  if node.is_leaf() {
    return true
  }
  let k = node.kind()
  if k == @julia_syntax.k_parens ||
    k == @julia_syntax.k_tuple ||
    k == @julia_syntax.k_vect ||
    k == @julia_syntax.k_comprehension ||
    k == @julia_syntax.k_typed_comprehension ||
    k == @julia_syntax.k_braces ||
    k == @julia_syntax.k_curly ||
    k == @julia_syntax.k_ref ||
    k == @julia_syntax.k_sym_u2e {
    return true
  }
  if k == @julia_syntax.k_call || k == @julia_syntax.k_dotcall {
    let flags = node.head().flags()
    return @julia_syntax.is_prefix_call_flags(flags) ||
      @julia_syntax.is_prefix_op_call_flags(flags)
  }
  false
}

///|
fn ported_negated_source(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> String {
  let text = ported_expr_text(ctx, node)
  if ported_tight_unary_operand(node) {
    "!" + text
  } else {
    "!(" + text + ")"
  }
}

///|
fn check_comparison_negation(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    if node.kind() == @julia_syntax.k_call &&
      @julia_syntax.is_prefix_op_call_flags(node.head().flags()) {
      let kids = children(node)
      if kids.length() == 2 && is_leaf_text(ctx, kids[0], "!") {
        let operand = kids[1]
        let paren = unwrap_parens(operand)
        if operand.kind() == @julia_syntax.k_parens &&
          paren.kind() == @julia_syntax.k_call {
          match infix_split(paren) {
            Some((lhs, op_node, rhs)) => {
              let op = node_text(ctx, op_node)
              let negated = match op {
                "==" => Some("!=")
                "!=" => Some("==")
                "===" => Some("!==")
                "!==" => Some("===")
                "≠" => Some("==")
                "≡" => Some("≢")
                "≢" => Some("≡")
                _ => None
              }
              match negated {
                Some(new_op) => {
                  let mut fix : TextEdit? = None
                  let comments = ported_hash_between(
                      ctx,
                      node_start(node),
                      node_start(paren),
                    ) ||
                    ported_hash_between(
                      ctx,
                      node_end(paren),
                      ported_raw_end(node),
                    )
                  if ported_negation_fix_position(ctx, root, node) && !comments {
                    let start = node_start(paren)
                    let op_start = op_node.start()
                    let op_end = op_start + op_node.span()
                    let end = node_end(paren)
                    let left = ctx.source.slice(start, op_start)
                    let right = ctx.source.slice(op_end, end)
                    fix = Some({
                      start: node_start(node),
                      end: ported_full_end(ctx, node),
                      replacement: left + new_op + right,
                      applicability: Safe,
                      description: "Rewrite the comparison directly",
                    })
                  }
                  push_finding(
                    ctx,
                    "comparison-negation",
                    Warning,
                    node_start(node),
                    ported_full_end(ctx, node),
                    "write the comparison directly instead of negating it with `!`",
                    fix,
                  )
                  let _ = lhs
                  let _ = rhs
                }
                None => ()
              }
            }
            None => ()
          }
        }
      }
    }
    true
  })
}

///|
fn ported_negation_fix_position(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
  target : @julia_syntax.SyntaxNode,
) -> Bool {
  // Locate the parent with a small parent-aware traversal. Without a parent
  // pointer, only provably delimited positions receive a fix.
  let result = [false]
  let stack : Array[(@julia_syntax.SyntaxNode, @julia_syntax.SyntaxNode?)] = [
    (root, None),
  ]
  while !stack.is_empty() && !result[0] {
    let popped = stack.pop()
    guard popped is Some((node, parent)) else { break }
    if ported_same_span(node, target) {
      match parent {
        None => result[0] = true
        Some(p) => {
          let k = p.kind()
          if k == @julia_syntax.k_call &&
            @julia_syntax.is_infix_op_call_flags(p.head().flags()) {
            result[0] = ported_op_text_is_and_or(ctx, p)
          } else if k == @julia_syntax.k_toplevel ||
            k == @julia_syntax.k_block ||
            k == @julia_syntax.k_parens ||
            k == @julia_syntax.k_return ||
            k == @julia_syntax.k_sym_u3d ||
            k == @julia_syntax.k_sym_u2d_u3e ||
            k == @julia_syntax.k_sym_u3f ||
            k == @julia_syntax.k_vect ||
            k == @julia_syntax.k_tuple ||
            k == @julia_syntax.k_call ||
            k == @julia_syntax.k_if ||
            k == @julia_syntax.k_elseif ||
            k == @julia_syntax.k_while {
            result[0] = if k == @julia_syntax.k_call {
              let not_callee = match first_child(p) {
                Some(callee) => !ported_same_span(callee, node)
                None => true
              }
              @julia_syntax.is_prefix_call_flags(p.head().flags()) && not_callee
            } else {
              true
            }
          }
        }
      }
    } else {
      for child in children(node) {
        stack.push((child, Some(node)))
      }
    }
  }
  result[0]
}

///|
fn ported_op_text_is_and_or(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
) -> Bool {
  match infix_split(node) {
    Some((_, op, _)) => {
      let text = node_text(ctx, op)
      text == "&&" || text == "||"
    }
    None => false
  }
}

///|
fn check_eager_broadcast(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  let reducers = ["all", "any", "count", "maximum", "minimum", "prod", "sum"]
  walk(root, fn(node) {
    if ported_is_signature(node, signatures) {
      return true
    }
    let name = match first_child(node) {
      Some(callee) => simple_name(ctx, callee)
      None => None
    }
    match name {
      Some(reducer) if reducers.contains(reducer) &&
        !ported_shadowed(shadows, reducer) =>
        match ported_named_call(ctx, node, reducer, 1) {
          Some(args) =>
            match ported_call_args(ctx, args[0], None, 1, broadcast=true) {
              Some(broadcast_parts) => {
                let func = children(args[0])[0]
                let operand = broadcast_parts[0]
                let broadcast = args[0]
                let func_end = node_end(func)
                let operand_start = node_start(operand)
                let comments = ported_hash_between(
                    ctx,
                    node_start(broadcast),
                    node_start(func),
                  ) ||
                  ported_hash_between(ctx, func_end, operand_start) ||
                  ported_hash_between(
                    ctx,
                    ported_full_end(ctx, operand),
                    ported_raw_end(broadcast),
                  )
                let fix : TextEdit? = if comments {
                  None
                } else {
                  Some({
                    start: node_start(broadcast),
                    end: ported_full_end(ctx, broadcast),
                    replacement: ported_expr_text(ctx, func) +
                    ", " +
                    ported_expr_text(ctx, operand),
                    applicability: Unsafe,
                    description: "Pass the mapped function directly to the reducer",
                  })
                }
                push_node(
                  ctx,
                  "eager-broadcast",
                  Warning,
                  node,
                  "pass the function to `" +
                  reducer +
                  "` instead of allocating the broadcast result",
                  fix,
                )
              }
              None => ()
            }
          None => ()
        }
      _ => ()
    }
    true
  })
}

///|
fn check_index_from_length(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    if node.kind() == @julia_syntax.k_for {
      let kids = children(node)
      if kids.length() >= 2 {
        let body = kids[kids.length() - 1]
        for index in 0..<(kids.length() - 1) {
          let iteration = kids[index]
          if iteration.kind() == @julia_syntax.k_iteration {
            for spec in children(iteration) {
              ported_check_for_spec(ctx, body, spec)
            }
          } else {
            ported_check_for_spec(ctx, body, iteration)
          }
        }
      }
    }
    true
  })
}

///|
fn ported_check_for_spec(
  ctx : LintCtx,
  body : @julia_syntax.SyntaxNode,
  spec : @julia_syntax.SyntaxNode,
) -> Unit {
  let binding = match infix_split(spec) {
    Some(parts) => Some(parts)
    None => {
      let kids = children(spec)
      let head = spec.kind().name()
      if kids.length() == 2 && (head == "in" || head == "∈" || head == "=") {
        Some((kids[0], kids[0], kids[1]))
      } else if kids.length() == 3 &&
        (is_leaf_text(ctx, kids[1], "in") || is_leaf_text(ctx, kids[1], "∈")) {
        Some((kids[0], kids[1], kids[2]))
      } else {
        None
      }
    }
  }
  match binding {
    Some((pattern, _, iterable)) => {
      let iterable_kind = iterable.kind()
      if iterable.is_leaf() &&
        (
          iterable_kind == @julia_syntax.k_integer ||
          iterable_kind == @julia_syntax.k_bin_int ||
          iterable_kind == @julia_syntax.k_hex_int ||
          iterable_kind == @julia_syntax.k_oct_int ||
          iterable_kind == @julia_syntax.k_float ||
          iterable_kind == @julia_syntax.k_float32
        ) {
        push_node(
          ctx,
          "index-from-length",
          Warning,
          iterable,
          "iterating a numeric literal runs the loop body once; did you mean a range?",
          None,
        )
        return
      }
      let loop_var = simple_name(ctx, pattern)
      let range = infix_split(iterable)
      match range {
        Some((lower, op, bound)) => {
          if node_text(ctx, op) != ":" || !ported_integer_is(ctx, lower, "1") {
            return
          }
          let length_call = bound
          let length_name = match first_child(length_call) {
            Some(callee) => simple_name(ctx, callee)
            None => None
          }
          let arity = match length_name {
            Some("length") => 1
            Some("size") => 2
            _ => 0
          }
          if arity == 0 {
            return
          }
          match
            ported_named_call(
              ctx,
              length_call,
              length_name.unwrap_or(""),
              arity,
            ) {
            Some(call_args) => {
              let coll = call_args[0]
              let coll_name = match simple_name(ctx, coll) {
                Some(name) => name
                None => return
              }
              let mut indexes = false
              walk(body, fn(part) {
                if part.kind() == @julia_syntax.k_ref {
                  let ref_kids = children(part)
                  if ref_kids.length() >= 2 &&
                    simple_name(ctx, ref_kids[0]) == Some(coll_name) {
                    for index in ref_kids[1:] {
                      if ported_mentions_name(
                          ctx,
                          index,
                          loop_var.unwrap_or(""),
                        ) {
                        indexes = true
                      }
                    }
                  }
                }
                true
              })
              if !indexes {
                return
              }
              let replacement = if arity == 1 { "eachindex" } else { "axes" }
              let mut fix : TextEdit? = None
              let callee = first_child(length_call)
              match callee {
                Some(callee) if !ported_hash_between(
                    ctx,
                    node_start(iterable),
                    node_end(callee),
                  ) =>
                  fix = Some({
                    start: node_start(iterable),
                    end: node_end(callee),
                    replacement,
                    applicability: Unsafe,
                    description: "Use `" +
                    replacement +
                    "` for the iteration indices",
                  })
                _ => ()
              }
              push_node(
                ctx,
                "index-from-length",
                Warning,
                iterable,
                "iterate `" +
                replacement +
                "(" +
                coll_name +
                (if arity == 2 { ", d" } else { "" }) +
                ")` instead of a one-based `" +
                length_name.unwrap_or("") +
                "` range",
                fix,
              )
            }
            None => ()
          }
        }
        None => ()
      }
    }
    None => ()
  }
}

///|
fn ported_mentions_name(
  ctx : LintCtx,
  node : @julia_syntax.SyntaxNode,
  name : String,
) -> Bool {
  if name.is_empty() {
    return false
  }
  let found = [false]
  walk(node, fn(part) {
    if simple_name(ctx, part) == Some(name) {
      found[0] = true
    }
    !found[0]
  })
  found[0]
}

///|
fn check_length_findall(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  walk(root, fn(node) {
    if ported_is_signature(node, signatures) ||
      ported_shadowed(shadows, "length") ||
      ported_shadowed(shadows, "findall") {
      return true
    }
    match ported_named_call(ctx, node, "length", 1) {
      Some(outer_args) => {
        let inner = outer_args[0]
        let inner_name = match first_child(inner) {
          Some(callee) => simple_name(ctx, callee)
          None => None
        }
        match inner_name {
          Some("findall") => {
            let args = match ported_named_call(ctx, inner, "findall", 1) {
              Some(args) => Some(args)
              None => ported_named_call(ctx, inner, "findall", 2)
            }
            match args {
              Some(findall_args) => {
                let mut fix : TextEdit? = None
                if !ported_shadowed(shadows, "count") &&
                  !ported_hash_between(
                    ctx,
                    node_start(node),
                    node_start(findall_args[0]),
                  ) &&
                  !ported_hash_between(
                    ctx,
                    ported_full_end(
                      ctx,
                      findall_args[findall_args.length() - 1],
                    ),
                    ported_raw_end(node),
                  ) {
                  let args_text = ctx.source.slice(
                    node_start(findall_args[0]),
                    ported_full_end(
                      ctx,
                      findall_args[findall_args.length() - 1],
                    ),
                  )
                  fix = Some({
                    start: node_start(node),
                    end: ported_full_end(ctx, node),
                    replacement: "count(" + args_text + ")",
                    applicability: Unsafe,
                    description: "Count matches directly without building an index vector",
                  })
                }
                push_node(
                  ctx,
                  "length-findall",
                  Warning,
                  node,
                  "call `count` instead of measuring `findall`'s index vector",
                  fix,
                )
              }
              None => ()
            }
          }
          _ => ()
        }
      }
      None => ()
    }
    true
  })
}

///|
fn check_length_zero(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  walk(root, fn(node) {
    if ported_is_signature(node, signatures) ||
      ported_shadowed(shadows, "length") {
      return true
    }
    match infix_split(node) {
      Some((lhs, op_node, rhs)) => {
        let op = node_text(ctx, op_node)
        let left_call = ported_named_call(ctx, lhs, "length", 1)
        let right_call = if left_call is None {
          ported_named_call(ctx, rhs, "length", 1)
        } else {
          None
        }
        let (call_args, bound, oriented_op) = match (left_call, right_call) {
          (Some(args), _) => (Some(args), rhs, op)
          (_, Some(args)) => {
            let mirrored = match op {
              "<" => ">"
              ">" => "<"
              "<=" => ">="
              "≤" => "≥"
              ">=" => "<="
              "≥" => "≤"
              "==" => "=="
              "!=" => "!="
              _ => ""
            }
            (Some(args), lhs, mirrored)
          }
          _ => (None, rhs, "")
        }
        match call_args {
          Some(args) if !oriented_op.is_empty() => {
            let empty = if ported_integer_is(ctx, bound, "0") {
              match oriented_op {
                "==" | "<=" | "≤" => Some(true)
                "!=" | ">" => Some(false)
                _ => None
              }
            } else if ported_integer_is(ctx, bound, "1") {
              match oriented_op {
                "<" => Some(true)
                ">=" | "≥" => Some(false)
                _ => None
              }
            } else {
              None
            }
            match empty {
              Some(is_empty) => {
                let coll = args[0]
                let mut fix : TextEdit? = None
                if !ported_shadowed(shadows, "isempty") &&
                  !ported_comment_outside(ctx, node, coll) {
                  let replacement = (if is_empty { "" } else { "!" }) +
                    "isempty(" +
                    ported_expr_text(ctx, coll) +
                    ")"
                  fix = Some({
                    start: node_start(node),
                    end: ported_full_end(ctx, node),
                    replacement,
                    applicability: Safe,
                    description: "Rewrite as an `isempty` test",
                  })
                }
                push_node(
                  ctx,
                  "length-zero",
                  Warning,
                  node,
                  if is_empty {
                    "test `isempty` instead of comparing `length` to a bound"
                  } else {
                    "test `!isempty` instead of comparing `length` to a bound"
                  },
                  fix,
                )
              }
              None => ()
            }
          }
          _ => ()
        }
      }
      None => ()
    }
    true
  })
}

///|
fn check_redundant_boolean(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  walk(root, fn(node) {
    if node.kind() == @julia_syntax.k_sym_u3f {
      let kids = children(node)
      if kids.length() == 3 {
        let condition = kids[0]
        let then_value = ported_bool(ctx, kids[1])
        let else_value = ported_bool(ctx, kids[2])
        match (then_value, else_value) {
          (Some(then_bool), Some(else_bool)) if then_bool != else_bool => {
            let negated = !then_bool
            let rewrite = if negated {
              ported_negated_source(ctx, condition)
            } else {
              ported_expr_text(ctx, condition)
            }
            let fix : TextEdit? = if ported_comment_outside(
                ctx, node, condition,
              ) {
              None
            } else {
              Some({
                start: node_start(node),
                end: ported_full_end(ctx, node),
                replacement: rewrite,
                applicability: Safe,
                description: "Replace the conditional with its boolean test",
              })
            }
            push_node(
              ctx,
              "redundant-boolean",
              Warning,
              node,
              "this conditional just yields `" + rewrite + "`",
              fix,
            )
          }
          _ => ()
        }
      }
      return true
    }
    match infix_split(node) {
      Some((lhs, op_node, rhs)) => {
        let lhs_bool = ported_bool(ctx, lhs)
        let rhs_bool = ported_bool(ctx, rhs)
        let (kept, literal) = match (lhs_bool, rhs_bool) {
          (None, Some(value)) => (Some(lhs), Some(value))
          (Some(value), None) => (Some(rhs), Some(value))
          _ => (None, None)
        }
        match (kept, literal) {
          (Some(operand), Some(literal_value)) => {
            let op = node_text(ctx, op_node)
            let negated = match (op, literal_value) {
              ("==", true) | ("!=", false) => Some(false)
              ("==", false) | ("!=", true) => Some(true)
              _ => None
            }
            match negated {
              Some(is_negated) => {
                let rewrite = if is_negated {
                  ported_negated_source(ctx, operand)
                } else {
                  ported_expr_text(ctx, operand)
                }
                let fix : TextEdit? = if ported_comment_outside(
                    ctx, node, operand,
                  ) {
                  None
                } else {
                  Some({
                    start: node_start(node),
                    end: ported_full_end(ctx, node),
                    replacement: rewrite,
                    applicability: Unsafe,
                    description: "Drop the comparison to a boolean literal",
                  })
                }
                push_node(
                  ctx,
                  "redundant-boolean",
                  Warning,
                  node,
                  "comparing to a boolean literal is redundant: write `" +
                  rewrite +
                  "`",
                  fix,
                )
              }
              None => ()
            }
          }
          _ => ()
        }
      }
      None => ()
    }
    true
  })
}

///|
fn check_sorted_extremum(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  walk(root, fn(node) {
    if node.kind() != @julia_syntax.k_ref || ported_shadowed(shadows, "sort") {
      return true
    }
    let kids = children(node)
    if kids.length() != 2 {
      return true
    }
    let sort = kids[0]
    let selector = kids[1]
    match ported_named_call(ctx, sort, "sort", 1) {
      Some(args) => {
        let reducer = if ported_integer_is(ctx, selector, "1") ||
          is_leaf_text(ctx, selector, "begin") {
          Some("minimum")
        } else if is_leaf_text(ctx, selector, "end") {
          Some("maximum")
        } else {
          None
        }
        match reducer {
          Some(name) => {
            let coll = args[0]
            let mut fix : TextEdit? = None
            if !ported_shadowed(shadows, name) &&
              !ported_comment_outside(ctx, node, coll) {
              fix = Some({
                start: node_start(node),
                end: ported_full_end(ctx, node),
                replacement: name + "(" + ported_expr_text(ctx, coll) + ")",
                applicability: Unsafe,
                description: "Replace sorted indexing with an extremum reduction",
              })
            }
            push_node(
              ctx,
              "sorted-extremum",
              Warning,
              node,
              "call `" +
              name +
              "` instead of sorting the whole collection to read one end",
              fix,
            )
          }
          None => ()
        }
      }
      None => ()
    }
    let _ = signatures
    true
  })
}

///|
fn check_typeof_comparison(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  walk(root, fn(node) {
    if ported_is_signature(node, signatures) ||
      ported_shadowed(shadows, "typeof") {
      return true
    }
    match infix_split(node) {
      Some((lhs, op_node, rhs)) => {
        let op = node_text(ctx, op_node)
        let negated = match op {
          "==" => Some(false)
          "!=" => Some(true)
          _ => None
        }
        match negated {
          Some(is_negated) => {
            let left_is_typeof = match first_child(lhs) {
              Some(callee) => simple_name(ctx, callee) == Some("typeof")
              None => false
            }
            let right_is_typeof = match first_child(rhs) {
              Some(callee) => simple_name(ctx, callee) == Some("typeof")
              None => false
            }
            if left_is_typeof && right_is_typeof {
              return true
            }
            let left_typeof = ported_named_call(ctx, lhs, "typeof", 1)
            let right_typeof = ported_named_call(ctx, rhs, "typeof", 1)
            let (call_args, ty) = match (left_typeof, right_typeof) {
              (Some(args), _) => (Some(args), rhs)
              (_, Some(args)) => (Some(args), lhs)
              _ => (None, rhs)
            }
            match call_args {
              Some(args) => {
                let value = args[0]
                let mut fix : TextEdit? = None
                if ported_tight_unary_operand(value) &&
                  !ported_hash_between(
                    ctx,
                    node_start(node),
                    ported_raw_end(node),
                  ) {
                  let value_text = ported_expr_text(ctx, value)
                  let type_text = ported_expr_text(ctx, ty)
                  let replacement = if is_negated {
                    "!(" + value_text + " isa " + type_text + ")"
                  } else {
                    value_text + " isa " + type_text
                  }
                  fix = Some({
                    start: node_start(node),
                    end: ported_full_end(ctx, node),
                    replacement,
                    applicability: Unsafe,
                    description: "Rewrite as an `isa` test",
                  })
                }
                push_node(
                  ctx,
                  "typeof-comparison",
                  Warning,
                  node,
                  if is_negated {
                    "`typeof(x) != T` is an exact-type test; use `!(x isa T)` to include subtypes"
                  } else {
                    "`typeof(x) == T` is an exact-type test; use `x isa T` to include subtypes"
                  },
                  fix,
                )
              }
              None => ()
            }
          }
          None => ()
        }
      }
      None => ()
    }
    true
  })
}

///|
fn discouraged_suggestion(name : String) -> String? {
  let pointer = "prefer a safe alternative; the caller must guarantee the pointer stays valid"
  match name {
    "exit" => Some("let the caller decide when the process ends")
    "cd" =>
      Some(
        "use the `cd(f, dir)` do-block form so the working directory is restored",
      )
    "redirect_stdout" => Some("use the `redirect_stdout(f, io)` do-block form")
    "redirect_stderr" => Some("use the `redirect_stderr(f, io)` do-block form")
    "unsafe_load"
    | "unsafe_store!"
    | "unsafe_wrap"
    | "unsafe_string"
    | "pointer_from_objref"
    | "unsafe_pointer_to_objref" => Some(pointer)
    _ => None
  }
}

///|
fn ported_call_has_do(
  root : @julia_syntax.SyntaxNode,
  target : @julia_syntax.SyntaxNode,
) -> Bool {
  let found = [false]
  let stack : Array[@julia_syntax.SyntaxNode] = [root]
  while !stack.is_empty() && !found[0] {
    let popped = stack.pop()
    guard popped is Some(node) else { break }
    if node.kind() == @julia_syntax.k_do {
      let kids = children(node)
      if !kids.is_empty() && ported_same_span(kids[0], target) {
        found[0] = true
      }
    }
    for child in children(node) {
      stack.push(child)
    }
  }
  found[0]
}

///|
fn check_discouraged_function(
  ctx : LintCtx,
  root : @julia_syntax.SyntaxNode,
) -> Unit {
  let signatures = collect_signature_spans(root)
  let shadows = ported_shadow_names(ctx, root)
  walk(root, fn(node) {
    if node.kind() != @julia_syntax.k_call ||
      !@julia_syntax.is_prefix_call_flags(node.head().flags()) ||
      ported_is_signature(node, signatures) {
      return true
    }
    let kids = children(node)
    if kids.length() < 1 {
      return true
    }
    let name = match simple_name(ctx, kids[0]) {
      Some(name) => name
      None => return true
    }
    let suggestion = match discouraged_suggestion(name) {
      Some(suggestion) => suggestion
      None => return true
    }
    if ported_shadowed(shadows, name) || ported_call_has_do(root, node) {
      return true
    }
    let positional_count = kids.length() - 1
    if (name == "cd" || name == "redirect_stdout" || name == "redirect_stderr") &&
      (positional_count == 2 || kids[1:].any(ported_direct_splat)) {
      return true
    }
    push_node(
      ctx,
      "discouraged-function",
      Warning,
      kids[0],
      "`" + name + "` is discouraged: " + suggestion,
      None,
    )
    true
  })
}

///|
fn ported_run_rule(
  source : String,
  id : String,
  check : (LintCtx, @julia_syntax.SyntaxNode) -> Unit,
) -> Array[Finding] {
  let stream = @julia_syntax.parse_all_stream(source)
  let root = @julia_syntax.build_expr_syntax_tree(stream)
  let ctx : LintCtx = {
    source: @julia_syntax.SourceBytes::new(source),
    enabled: [id],
    findings: [],
  }
  check(ctx, root)
  ctx.findings
}

///|
fn ported_expect_positive(
  source : String,
  id : String,
  check : (LintCtx, @julia_syntax.SyntaxNode) -> Unit,
) -> Finding raise {
  let findings = ported_run_rule(source, id, check)
  if findings.length() != 1 {
    fail("expected one " + id + " for " + source)
  }
  findings[0]
}

///|
fn ported_expect_negative(
  source : String,
  id : String,
  check : (LintCtx, @julia_syntax.SyntaxNode) -> Unit,
) -> Unit raise {
  let findings = ported_run_rule(source, id, check)
  if !findings.is_empty() {
    fail("unexpected " + id + " for " + source)
  }
}

///|
test "ported comparison-negation positive negative and safe edit" {
  let finding = ported_expect_positive(
    "!(a == b)\n", "comparison-negation", check_comparison_negation,
  )
  assert_eq(finding.severity, Warning)
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "a != b")
      assert_eq(edit.applicability, Safe)
    }
    None => fail("expected comparison fix")
  }
  ported_expect_negative(
    "!(a < b)\n", "comparison-negation", check_comparison_negation,
  )
  ported_expect_negative(
    "a .== b\n", "comparison-negation", check_comparison_negation,
  )
}

///|
test "ported eager-broadcast positive negative and unsafe edit" {
  let finding = ported_expect_positive(
    "total = sum(abs.(xs))\n", "eager-broadcast", check_eager_broadcast,
  )
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "abs, xs")
      assert_eq(edit.applicability, Unsafe)
    }
    None => fail("expected eager-broadcast fix")
  }
  ported_expect_negative(
    "total = sum(abs, xs)\n", "eager-broadcast", check_eager_broadcast,
  )
  ported_expect_negative(
    "sum(f.(x); dims=1)\n", "eager-broadcast", check_eager_broadcast,
  )
}

///|
test "ported index-from-length range and numeric iteration" {
  let finding = ported_expect_positive(
    "for i in 1:length(x)\n  println(x[i])\nend\n", "index-from-length", check_index_from_length,
  )
  assert_true(finding.fix is Some(_))
  ignore(
    ported_expect_positive(
      "for i in 3.5\n  println(i)\nend\n", "index-from-length", check_index_from_length,
    ),
  )
  ported_expect_negative(
    "for i in 1:length(x)\n  println(i)\nend\n", "index-from-length", check_index_from_length,
  )
  ported_expect_negative(
    "for i in eachindex(x)\n  println(x[i])\nend\n", "index-from-length", check_index_from_length,
  )
}

///|
test "ported length-findall positive negative and unsafe edit" {
  let finding = ported_expect_positive(
    "n = length(findall(isodd, xs))\n", "length-findall", check_length_findall,
  )
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "count(isodd, xs)")
      assert_eq(edit.applicability, Unsafe)
    }
    None => fail("expected length-findall fix")
  }
  ported_expect_negative(
    "n = length(xs)\n", "length-findall", check_length_findall,
  )
}

///|
test "ported length-zero six comparisons and safe edit" {
  let finding = ported_expect_positive(
    "length(xs) == 0\n", "length-zero", check_length_zero,
  )
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "isempty(xs)")
      assert_eq(edit.applicability, Safe)
    }
    None => fail("expected length-zero fix")
  }
  ignore(
    ported_expect_positive("0 < length(xs)\n", "length-zero", check_length_zero),
  )
  ignore(
    ported_expect_positive("length(xs) < 1\n", "length-zero", check_length_zero),
  )
  ported_expect_negative("length(xs) == 1\n", "length-zero", check_length_zero)
  ported_expect_negative("length(xs) >= 0\n", "length-zero", check_length_zero)
}

///|
test "ported redundant-boolean comparison and ternary safety" {
  let comparison = ported_expect_positive(
    "x == false\n", "redundant-boolean", check_redundant_boolean,
  )
  match comparison.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "!x")
      assert_eq(edit.applicability, Unsafe)
    }
    None => fail("expected boolean comparison fix")
  }
  let ternary = ported_expect_positive(
    "c ? true : false\n", "redundant-boolean", check_redundant_boolean,
  )
  match ternary.fix {
    Some(edit) => assert_eq(edit.applicability, Safe)
    None => fail("expected ternary fix")
  }
  ported_expect_negative(
    "x === true\n", "redundant-boolean", check_redundant_boolean,
  )
  ported_expect_negative(
    "c ? true : true\n", "redundant-boolean", check_redundant_boolean,
  )
}

///|
test "ported sorted-extremum ends only and unsafe edit" {
  let finding = ported_expect_positive(
    "lowest = sort(scores)[1]\n", "sorted-extremum", check_sorted_extremum,
  )
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "minimum(scores)")
      assert_eq(edit.applicability, Unsafe)
    }
    None => fail("expected sorted-extremum fix")
  }
  ignore(
    ported_expect_positive(
      "highest = sort(scores)[end]\n", "sorted-extremum", check_sorted_extremum,
    ),
  )
  ported_expect_negative(
    "second = sort(scores)[2]\n", "sorted-extremum", check_sorted_extremum,
  )
  ported_expect_negative(
    "sort(scores; rev=true)[1]\n", "sorted-extremum", check_sorted_extremum,
  )
}

///|
test "ported typeof-comparison exact-type and identity exclusions" {
  let finding = ported_expect_positive(
    "typeof(x) == Integer\n", "typeof-comparison", check_typeof_comparison,
  )
  match finding.fix {
    Some(edit) => {
      assert_eq(edit.replacement, "x isa Integer")
      assert_eq(edit.applicability, Unsafe)
    }
    None => fail("expected typeof-comparison fix")
  }
  ported_expect_negative(
    "typeof(x) === Integer\n", "typeof-comparison", check_typeof_comparison,
  )
  ported_expect_negative(
    "typeof(a) == typeof(b)\n", "typeof-comparison", check_typeof_comparison,
  )
}

///|
test "ported discouraged-function defaults and callback forms" {
  ignore(
    ported_expect_positive(
      "exit(1)\n", "discouraged-function", check_discouraged_function,
    ),
  )
  ignore(
    ported_expect_positive(
      "unsafe_load(p)\n", "discouraged-function", check_discouraged_function,
    ),
  )
  ported_expect_negative(
    "Base.exit(1)\n", "discouraged-function", check_discouraged_function,
  )
  ported_expect_negative(
    "cd(dir) do\n  println(pwd())\nend\n", "discouraged-function", check_discouraged_function,
  )
  ported_expect_negative(
    "cd(f, dir)\n", "discouraged-function", check_discouraged_function,
  )
}
