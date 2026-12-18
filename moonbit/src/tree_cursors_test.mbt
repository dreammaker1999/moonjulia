///|
fn collect_red_leaves(
  cursor : @julia_syntax.RedTreeCursor,
  leaves : Array[@julia_syntax.RedTreeCursor],
) -> Unit {
  if cursor.is_leaf() {
    leaves.push(cursor)
    return
  }
  for child in cursor.children() {
    collect_red_leaves(child, leaves)
  }
}

///|
fn red_leaf_start(
  leaves : Array[@julia_syntax.RedTreeCursor],
  source : @julia_syntax.SourceBytes,
  text : String,
) -> Int32? {
  for leaf in leaves {
    if source.slice(leaf.byte_start(), leaf.byte_end() + 1) == text {
      return Some(leaf.byte_start())
    }
  }
  None
}

///|
test "RedTreeCursor traverses with absolute byte ranges" {
  let text = "f(x, y)"
  let stream = @julia_syntax.ParseStream::new(text)
  ignore(@julia_syntax.parse_bang(stream, rule="all"))
  let root = @julia_syntax.RedTreeCursor::new(stream)
  assert_eq(root.kind(), @julia_syntax.k_toplevel)
  assert_eq(root.byte_start(), 0)
  assert_eq(root.byte_end(), text.length() - 1)
  assert_true(!root.is_leaf())
  let children = root.children()
  assert_eq(children.length(), 1)
  let call = children[0]
  assert_eq(call.kind(), @julia_syntax.k_call)
  assert_eq(call.byte_start(), 0)
  assert_eq(call.byte_end(), text.length() - 1)
  let leaves : Array[@julia_syntax.RedTreeCursor] = []
  collect_red_leaves(root, leaves)
  assert_true(leaves.length() >= 4)
  let mut next_start = 0
  for leaf in leaves {
    assert_eq(leaf.byte_start(), next_start)
    next_start = leaf.byte_end() + 1
  }
  assert_eq(next_start, text.length())
}

///|
test "RedTreeCursor locates tokens by source offset" {
  let text = "f(x, y)"
  let stream = @julia_syntax.ParseStream::new(text)
  ignore(@julia_syntax.parse_bang(stream, rule="all"))
  let leaves : Array[@julia_syntax.RedTreeCursor] = []
  collect_red_leaves(@julia_syntax.RedTreeCursor::new(stream), leaves)
  let source = @julia_syntax.SourceBytes::new(text)
  assert_eq(red_leaf_start(leaves, source, "f"), Some(0))
  assert_eq(red_leaf_start(leaves, source, "x"), Some(2))
  assert_eq(red_leaf_start(leaves, source, "y"), Some(5))
}
