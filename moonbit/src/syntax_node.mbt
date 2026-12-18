///|
/// Filtered, source-aware syntax tree corresponding to JuliaSyntax.SyntaxNode.
#derive(Eq, Debug)
pub struct SyntaxNode {
  head : SyntaxHead
  start : Int32
  span : Int32
  orig_kind : Kind
  val : String?
  children : Array[SyntaxNode]?
}

///|
pub fn SyntaxNode::kind(self : SyntaxNode) -> Kind {
  self.head.kind
}

///|
pub fn SyntaxNode::head(self : SyntaxNode) -> SyntaxHead {
  self.head
}

///|
pub fn SyntaxNode::span(self : SyntaxNode) -> Int32 {
  self.span
}

///|
pub fn SyntaxNode::start(self : SyntaxNode) -> Int32 {
  self.start
}

///|
pub fn SyntaxNode::is_leaf(self : SyntaxNode) -> Bool {
  self.children is None
}

///|
pub fn SyntaxNode::numchildren(self : SyntaxNode) -> Int32 {
  match self.children {
    Some(cs) => cs.length()
    None => 0
  }
}

///|
pub fn SyntaxNode::children(self : SyntaxNode) -> Array[SyntaxNode]? {
  self.children
}

///|
fn syntax_from_green(
  node : GreenNode,
  source : SourceBytes,
  keep_parens : Bool,
  keep_error_trivia~ : Bool = false,
  inside_error~ : Bool = false,
) -> SyntaxNode {
  let in_error = inside_error || (keep_error_trivia && node.kind() == k_error)
  if node.is_leaf() {
    let text = source.slice(node.start, node.start + node.span)
    return {
      head: node.head,
      start: node.start,
      span: node.span,
      orig_kind: node.orig_kind,
      val: Some(text),
      children: None,
    }
  }
  let cs : Array[SyntaxNode] = []
  match node.children {
    Some(children) =>
      for child in children {
        if child.kind() == k_tombstone {
          // TOMBSTONE marks a parameter-list span whose role was discarded.
          // Its children remain part of the enclosing block.
          if !child.is_leaf() {
            match child.children {
              Some(grandchildren) =>
                for gc in grandchildren {
                  if gc.kind() != k_tombstone &&
                    (!is_trivia_flags(gc.flags()) || is_error_kind(gc.kind())) {
                    cs.push(
                      syntax_from_green(
                        gc,
                        source,
                        keep_parens,
                        keep_error_trivia~,
                        inside_error=in_error,
                      ),
                    )
                  }
                }
              None => ()
            }
          }
        } else if !is_trivia_flags(child.flags()) || is_error_kind(child.kind()) {
          let converted = syntax_from_green(
            child,
            source,
            keep_parens,
            keep_error_trivia~,
            inside_error=in_error,
          )
          if !keep_parens &&
            child.kind() == k_parens &&
            converted.numchildren() == 1 {
            match converted.children {
              Some(grandchildren) =>
                if grandchildren.length() == 1 {
                  cs.push(grandchildren[0])
                } else {
                  cs.push(converted)
                }
              None => cs.push(converted)
            }
          } else {
            cs.push(converted)
          }
        }
      }
    None => ()
  }
  {
    head: node.head,
    start: node.start,
    span: node.span,
    orig_kind: k_none,
    val: None,
    children: Some(cs),
  }
}

///|
/// Build the tree used by Expr conversion: grouping parens are retained and
/// trivia tokens nested inside error nodes remain available as ErrorVal.
pub fn build_expr_syntax_tree(stream : ParseStream) -> SyntaxNode {
  build_syntax_tree(stream, keep_parens=true, keep_error_trivia=true)
}

///|
pub fn build_syntax_tree(
  stream : ParseStream,
  keep_parens~ : Bool = false,
  keep_error_trivia~ : Bool = false,
) -> SyntaxNode {
  validate_literal_tokens(stream)
  let nodes = stream.output_nodes()
  // The final emitted node is the tree root. Anything before it that is not
  // trivia is an additional toplevel sibling (partial productions); Julia
  // wraps these in `wrapper`, and unwraps again when only one remains.
  let root_index = nodes.length() - 1
  let mut root_start_index = 0
  let root = nodes[root_index]
  if root.is_nonterminal() {
    root_start_index = root_index - root.node_span()
  }
  let extra_rev : Array[(Int32, Int32)] = []
  if root.is_nonterminal() {
    let mut j = root_start_index - 1
    let mut end_byte = stream.next_byte() - root.byte_span
    while j >= 0 {
      let n = nodes[j]
      let start = end_byte - n.byte_span
      extra_rev.push((j, start))
      let size = if n.is_nonterminal() { 1 + n.node_span() } else { 1 }
      end_byte = start
      j -= size
    }
  }
  let extra : Array[SyntaxNode] = []
  let mut ei = extra_rev.length() - 1
  while ei >= 0 {
    let (j, start) = extra_rev[ei]
    let n = nodes[j]
    let kw_include = n.kind() != k_tombstone &&
      (!is_trivia_flags(n.flags()) || is_error_kind(n.kind()))
    if kw_include {
      let gh = GreenNode::from_raw_at(nodes, j, start)
      extra.push(
        syntax_from_green(
          gh,
          stream.text_bytes(),
          keep_parens,
          keep_error_trivia~,
        ),
      )
    }
    ei -= 1
  }
  let green = build_green_tree(stream)
  let main = syntax_from_green(
    green,
    stream.text_bytes(),
    keep_parens,
    keep_error_trivia~,
  )
  if extra.length() == 0 {
    return main
  }
  let children = {
    extra.push(main)
    extra
  }
  if children.length() == 1 {
    return children[0]
  }
  {
    head: SyntaxHead::new(k_wrapper, flags=NON_TERMINAL_FLAG),
    start: 0,
    span: stream.next_byte(),
    orig_kind: k_none,
    val: None,
    children: Some(children),
  }
}

///|
/// JuliaSyntax.validate_tokens: recompute literal values and replace invalid
/// terminal kinds with the corresponding `Error*` kind.
fn validate_literal_tokens(stream : ParseStream) -> Unit {
  let nodes = stream.output_nodes()
  let source = stream.text_bytes()
  let mut pos = 0
  for i in 0..<nodes.length() {
    let node = nodes[i]
    if node.is_terminal() && node.kind() != k_tombstone {
      let start = pos
      let end = pos + node.byte_span
      match
        validate_literal_token(source, node.kind(), node.flags(), start, end) {
        Some(errk) =>
          stream.reset_node(
            { byte_index: end, node_index: i + 1, },
            kind=Some(errk),
            flags=Some(EMPTY_FLAGS),
          )
        None => ()
      }
      pos = end
    }
  }
}

///|
fn display_leaf(node : SyntaxNode) -> String {
  let text = node.val.unwrap_or("")
  let k = node.head.kind
  if k == k_integer ||
    k == k_bin_int ||
    k == k_hex_int ||
    k == k_oct_int ||
    k == k_float ||
    k == k_float32 ||
    k == k_bool ||
    k == k_string ||
    k == k_char ||
    k == k_cmd_string {
    return literal_sexpr_value(text, k, node.head.flags)
  }
  if k == k_str_macro_name {
    return "@" + normalize_identifier(text) + "_str"
  }
  if k == k_cmd_macro_name {
    return "@" + normalize_identifier(text) + "_cmd"
  }
  if node.orig_kind == k_string && has_flags(node.head.flags, RAW_STRING_FLAG) {
    return decode_julia_escapes(text, raw=true)
  }
  // ErrorVal: tokens nested inside error nodes display as ✘, except the
  // generic invisible `error` kind which prints its untokenized name.
  if is_error_kind(k) && k != k_error {
    return text
  }
  if k == k_placeholder {
    return "□"
  }
  // parse_julia_literal: identifiers, operators and keywords keep their text;
  // syntax kinds have value `nothing`; every other token kind only occurs
  // nested inside errors and is an ErrorVal displayed as ✘.
  if is_identifier_kind(k) || is_operator_kind(k) || is_keyword_kind(k) {
    return normalize_identifier(text)
  }
  if is_syntax_kind(k) {
    return "nothing"
  }
  "✘"
}

///|
/// `repr(::String)` in Julia (print_quoted): escapes `"`, `$`, backslash and
/// non-printable characters. See `julia_repr_string`.
fn repr_moon_string(text : String) -> String {
  julia_repr_string(text)
}

///|
fn hex2(v : Int32) -> String {
  let digits = "0123456789abcdef".to_array()
  digits[(v >> 4) & 15].to_string() + digits[v & 15].to_string()
}

///|
fn repr_moon_char(text : String) -> String {
  let chars = text.to_array()
  if chars.length() != 1 {
    return "'" + text + "'"
  }
  julia_repr_char(chars[0])
}

///|
fn sexpr_node(node : SyntaxNode, show_kind : Bool) -> String {
  if node.is_leaf() {
    if is_error_kind(node.kind()) &&
      node.kind() != k_sym_u40 &&
      node.kind() != k_sym_u2c &&
      node.kind() != k_sym_u3b {
      return "(" + untokenize_head(node.head) + ")"
    }
    let mut out = display_leaf(node)
    if show_kind {
      out += "::" + node.kind().name()
    }
    out
  } else {
    let mut out = "(" +
      untokenize_head(node.head, orig_kind=Some(node.orig_kind))
    match node.children {
      Some(cs) =>
        for child in cs {
          out += " " + sexpr_node(child, show_kind)
        }
      None => ()
    }
    out + ")"
  }
}

///|
pub fn SyntaxNode::to_sexpr(
  self : SyntaxNode,
  show_kind~ : Bool = false,
) -> String {
  sexpr_node(self, show_kind)
}

///|
/// Display a leaf exactly like JuliaSyntax.leaf_string (without numeric
/// literal conversion, which is added by the literal-parsing layer).
fn _syntax_leaf_display(node : SyntaxNode) -> String {
  let text = node.val.unwrap_or("")
  if is_identifier_kind(node.kind()) ||
    is_word_operator_kind(node.kind()) ||
    node.kind() == k_bool {
    return text
  }
  if node.kind() == k_string ||
    node.kind() == k_char ||
    node.kind() == k_cmd_string {
    return repr_moon_string(text)
  }
  text
}

///|
pub fn parse_all_syntax(text : String) -> SyntaxNode {
  build_syntax_tree(parse_all_stream(text))
}

///|
pub fn parse_statement_syntax(text : String) -> SyntaxNode {
  build_syntax_tree(parse_statement_stream(text))
}

///|
pub fn parse_atom_syntax(text : String) -> SyntaxNode {
  build_syntax_tree(parse_atom_stream(text))
}
