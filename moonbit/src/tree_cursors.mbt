///|
/// A forward-only cursor over the flat raw-node encoding. `index` points at
/// the current node; `start` is its zero-based byte offset.
pub struct GreenTreeCursor {
  nodes : Array[RawGreenNode]
  index : Int32
  start : Int32
}

///|
pub fn GreenTreeCursor::new(stream : ParseStream) -> GreenTreeCursor {
  let nodes = stream.output_nodes()
  let index = nodes.length() - 1
  let start = stream.next_byte() - nodes[index].byte_span
  { nodes, index, start, }
}

///|
/// Cursor for an arbitrary output node with known byte start offset.
pub fn GreenTreeCursor::at(
  nodes : Array[RawGreenNode],
  index : Int32,
  start : Int32,
) -> GreenTreeCursor {
  { nodes, index, start, }
}

///|
pub fn GreenNode::from_raw_at(
  nodes : Array[RawGreenNode],
  index : Int32,
  start : Int32,
) -> GreenNode {
  GreenNode::from_cursor(GreenTreeCursor::at(nodes, index, start))
}

///|
pub fn GreenTreeCursor::head(self : GreenTreeCursor) -> SyntaxHead {
  self.nodes[self.index].head
}

///|
pub fn GreenTreeCursor::kind(self : GreenTreeCursor) -> Kind {
  self.nodes[self.index].kind()
}

///|
pub fn GreenTreeCursor::flags(self : GreenTreeCursor) -> Int32 {
  self.nodes[self.index].flags()
}

///|
pub fn GreenTreeCursor::span(self : GreenTreeCursor) -> Int32 {
  self.nodes[self.index].byte_span
}

///|
pub fn GreenTreeCursor::byte_start(self : GreenTreeCursor) -> Int32 {
  self.start
}

///|
pub fn GreenTreeCursor::byte_end(self : GreenTreeCursor) -> Int32 {
  self.start + self.span() - 1
}

///|
pub fn GreenTreeCursor::is_leaf(self : GreenTreeCursor) -> Bool {
  self.nodes[self.index].is_terminal()
}

///|
pub fn GreenTreeCursor::numchildren(self : GreenTreeCursor) -> Int32 {
  self.nodes[self.index].node_span()
}

///|
/// Return cursors for direct children, in source order.
pub fn GreenTreeCursor::children(
  self : GreenTreeCursor,
) -> Array[GreenTreeCursor] {
  if self.is_leaf() {
    return []
  }
  let child_indices : Array[Int32] = []
  let limit = self.index - self.numchildren()
  let mut i = self.index - 1
  while i >= limit {
    child_indices.push(i)
    let node = self.nodes[i]
    i -= if node.is_nonterminal() { 1 + node.node_span() } else { 1 }
  }
  let result : Array[GreenTreeCursor] = []
  let mut pos = self.start
  let mut j = child_indices.length() - 1
  while j >= 0 {
    let index = child_indices[j]
    result.push({ nodes: self.nodes, index, start: pos, })
    pos += self.nodes[index].byte_span
    j -= 1
  }
  result
}

///|
/// Cursor over the same flat green nodes as `GreenTreeCursor`, kept in the
/// "red" view: every cursor carries the absolute byte range of the node in the
/// original source, so callers do not need to thread offsets themselves.
pub struct RedTreeCursor {
  green : GreenTreeCursor
}

///|
pub fn RedTreeCursor::new(stream : ParseStream) -> RedTreeCursor {
  { green: GreenTreeCursor::new(stream), }
}

///|
pub fn RedTreeCursor::at(
  nodes : Array[RawGreenNode],
  index : Int32,
  start : Int32,
) -> RedTreeCursor {
  { green: GreenTreeCursor::at(nodes, index, start), }
}

///|
pub fn RedTreeCursor::green(self : RedTreeCursor) -> GreenTreeCursor {
  self.green
}

///|
pub fn RedTreeCursor::head(self : RedTreeCursor) -> SyntaxHead {
  self.green.head()
}

///|
pub fn RedTreeCursor::kind(self : RedTreeCursor) -> Kind {
  self.green.kind()
}

///|
pub fn RedTreeCursor::flags(self : RedTreeCursor) -> Int32 {
  self.green.flags()
}

///|
pub fn RedTreeCursor::span(self : RedTreeCursor) -> Int32 {
  self.green.span()
}

///|
pub fn RedTreeCursor::byte_start(self : RedTreeCursor) -> Int32 {
  self.green.byte_start()
}

///|
pub fn RedTreeCursor::byte_end(self : RedTreeCursor) -> Int32 {
  self.green.byte_end()
}

///|
pub fn RedTreeCursor::is_leaf(self : RedTreeCursor) -> Bool {
  self.green.is_leaf()
}

///|
pub fn RedTreeCursor::numchildren(self : RedTreeCursor) -> Int32 {
  self.green.numchildren()
}

///|
/// Return red cursors for direct children, in source order.
pub fn RedTreeCursor::children(self : RedTreeCursor) -> Array[RedTreeCursor] {
  self.green.children().map(fn(child) { { green: child, } })
}

///|
#derive(Eq, Debug)
pub struct GreenNode {
  head : SyntaxHead
  start : Int32
  span : Int32
  orig_kind : Kind
  children : Array[GreenNode]?
}

///|
pub fn GreenNode::leaf(
  head : SyntaxHead,
  start : Int32,
  span : Int32,
  orig_kind : Kind,
) -> GreenNode {
  { head, start, span, orig_kind, children: None, }
}

///|
pub fn GreenNode::branch(
  head : SyntaxHead,
  start : Int32,
  span : Int32,
  children : Array[GreenNode],
) -> GreenNode {
  { head, start, span, orig_kind: k_none, children: Some(children), }
}

///|
pub fn GreenNode::head(self : GreenNode) -> SyntaxHead {
  self.head
}

///|
pub fn GreenNode::kind(self : GreenNode) -> Kind {
  self.head.kind
}

///|
pub fn GreenNode::flags(self : GreenNode) -> Int32 {
  self.head.flags
}

///|
pub fn GreenNode::span(self : GreenNode) -> Int32 {
  self.span
}

///|
pub fn GreenNode::is_leaf(self : GreenNode) -> Bool {
  self.children is None
}

///|
pub fn GreenNode::numchildren(self : GreenNode) -> Int32 {
  match self.children {
    Some(cs) => cs.length()
    None => 0
  }
}

///|
pub fn GreenNode::children(self : GreenNode) -> Array[GreenNode]? {
  self.children
}

///|
fn GreenNode::from_cursor(cursor : GreenTreeCursor) -> GreenNode {
  if cursor.is_leaf() {
    GreenNode::leaf(
      cursor.head(),
      cursor.start,
      cursor.span(),
      cursor.nodes[cursor.index].orig_kind,
    )
  } else {
    let children = cursor.children().map(GreenNode::from_cursor)
    GreenNode::branch(cursor.head(), cursor.start, cursor.span(), children)
  }
}

///|
pub fn build_green_tree(stream : ParseStream) -> GreenNode {
  let cursor = GreenTreeCursor::new(stream)
  if cursor.kind() == k_tombstone {
    let children = cursor.children().map(GreenNode::from_cursor)
    GreenNode::branch(
      SyntaxHead::new(k_wrapper, flags=NON_TERMINAL_FLAG),
      0,
      stream.next_byte(),
      children,
    )
  } else {
    GreenNode::from_cursor(cursor)
  }
}

///|
fn head_suffix(head : SyntaxHead) -> String {
  let k = head.kind
  let mut suffix = ""
  if is_trivia_flags(head.flags) {
    suffix += "-t"
  }
  if is_infix_op_call_flags(head.flags) {
    suffix += "-i"
  }
  if is_prefix_op_call_flags(head.flags) {
    suffix += "-pre"
  }
  if is_postfix_op_call_flags(head.flags) {
    suffix += "-post"
  }
  if k == k_dots_identifier || k == k_nrow || k == k_ncat || k == k_typed_ncat {
    let n = numeric_flags(head.flags)
    if n != 0 {
      suffix += "-" + n.to_string()
    }
  } else if k == k_string_2 || k == k_char_2 || k == k_cmdstring {
    if has_flags(head.flags, TRIPLE_STRING_FLAG) {
      suffix += "-s"
    }
    if has_flags(head.flags, RAW_STRING_FLAG) {
      suffix += "-r"
    }
  } else if k == k_tuple || k == k_block || k == k_macrocall {
    if has_flags(head.flags, PARENS_FLAG) {
      suffix += "-p"
    }
    if (k == k_tuple || k == k_macrocall) &&
      has_flags(head.flags, TRAILING_COMMA_FLAG) {
      suffix += "-,"
    }
  } else if k == k_quote {
    if has_flags(head.flags, COLON_QUOTE) {
      suffix += "-:"
    }
  } else if k == k_toplevel {
    if has_flags(head.flags, TOPLEVEL_SEMICOLONS_FLAG) {
      suffix += "-;"
    }
  } else if k == k_function {
    if has_flags(head.flags, SHORT_FORM_FUNCTION_FLAG) {
      suffix += "-="
    }
  } else if k == k_struct {
    if has_flags(head.flags, MUTABLE_FLAG) {
      suffix += "-mut"
    }
  } else if k == k_module {
    if has_flags(head.flags, BARE_MODULE_FLAG) {
      suffix += "-bare"
    }
  }
  if k == k_call ||
    k == k_dotcall ||
    k == k_vect ||
    k == k_curly ||
    k == k_braces ||
    k == k_sym_u3c_u3a ||
    k == k_sym_u3e_u3a {
    if has_flags(head.flags, TRAILING_COMMA_FLAG) {
      suffix += "-,"
    }
  }
  suffix
}

///|
pub fn untokenize_head(head : SyntaxHead, orig_kind~ : Kind? = None) -> String {
  let base = match orig_kind {
    Some(k) if is_operator_kind(k) => k.name()
    _ => head.kind.name()
  }
  base + head_suffix(head)
}

///|
/// JuliaSyntax-compatible compact tree representation. Leaves print as
/// `start-end::kind` when positions are included by the caller.
pub fn GreenNode::to_sexpr(
  self : GreenNode,
  source~ : SourceBytes? = None,
) -> String {
  if self.is_leaf() {
    let name = untokenize_head(self.head)
    match source {
      Some(bytes) => {
        let _ = bytes
        name
      }
      None => name
    }
  } else {
    let mut out = "(" + untokenize_head(self.head)
    match self.children {
      Some(cs) =>
        for child in cs {
          out += " " + child.to_sexpr(source~)
        }
      None => ()
    }
    out + ")"
  }
}
