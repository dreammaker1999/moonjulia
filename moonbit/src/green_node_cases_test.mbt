///|
/// Tests converted from JuliaSyntax test/green_node.jl (structural portion;
/// the Julia pretty-printer layout is covered separately by highlight tests).
test "GreenNode spans heads and children" {
  let t = @julia_syntax.parse_statement_green("aa + b")
  assert_eq(t.span(), 6)
  assert_false(t.is_leaf())
  assert_eq(t.kind(), @julia_syntax.k_call)
  assert_eq(t.flags(), 0x0088)
  assert_eq(t.numchildren(), 5)
  match t.children() {
    Some(cs) => {
      let spans = cs.map(fn(c) { c.span() })
      assert_eq(spans, [2, 1, 1, 1, 1])
      let expected_kinds = [
        @julia_syntax.k_identifier, @julia_syntax.k_whitespace, @julia_syntax.k_identifier,
        @julia_syntax.k_whitespace, @julia_syntax.k_identifier,
      ]
      for i in 0..<5 {
        assert_eq(cs[i].kind(), expected_kinds[i])
        assert_eq(
          cs[i].flags(),
          if i == 1 || i == 3 {
            @julia_syntax.TRIVIA_FLAG
          } else {
            0
          },
        )
      }
      assert_true(cs[0].is_leaf())
      assert_false(cs[0].is_leaf() == false)
    }
    None => fail("expected children")
  }
  let t2 = @julia_syntax.parse_statement_green("aa + b")
  assert_eq(t2.span(), t.span())
  assert_eq(t2.flags(), t.flags())
  assert_eq(t2.numchildren(), t.numchildren())
}

///|
test "SyntaxNode child access, show_kind and byte offsets" {
  let text = "a*b + c"
  let tree = @julia_syntax.parse_statement_syntax(text)
  let src = @julia_syntax.SourceFile::new(text)
  let cs = tree.children.unwrap()
  assert_eq(cs.length(), 3)
  assert_eq(cs[0].sourcetext(src), "a*b")
  assert_eq(cs[1].sourcetext(src), "+")
  assert_eq(cs[2].sourcetext(src), "c")
  assert_eq(cs[0].children.unwrap()[0].sourcetext(src), "a")
  assert_eq(cs[0].children.unwrap()[1].sourcetext(src), "*")
  assert_eq(cs[0].children.unwrap()[2].sourcetext(src), "b")
  assert_eq(cs[1].byte_range(), (5, 5))
  assert_eq(cs[2].source_location(src), (1, 7))
  assert_false(tree.is_leaf())
  assert_true(cs[2].is_leaf())
  assert_eq(
    tree.to_sexpr(show_kind=true),
    "(call-i (call-i a::Identifier *::Identifier b::Identifier) +::Identifier c::Identifier)",
  )

  // parsestmt(SyntaxNode, "begin a end\nbegin b end", 13)
  let offset_text = "begin a end\nbegin b end"
  let st = @julia_syntax.ParseStream::with_start_index(offset_text, 13)
  st.bump_trivia() |> ignore
  ignore(@julia_syntax.parse_bang(st, rule="statement"))
  let shifted = @julia_syntax.build_syntax_tree(st)
  assert_eq(shifted.byte_range(), (13, 23))
  let bnode = shifted.children.unwrap()[0]
  assert_eq(bnode.sourcetext(@julia_syntax.SourceFile::new(offset_text)), "b")
  assert_eq(bnode.byte_range(), (19, 19))
}

///|
test "GreenNode macro call shape" {
  let t = @julia_syntax.parse_statement_green("f(@x(y), z)")
  assert_eq(t.kind(), @julia_syntax.k_call)
  // The macrocall is the second child after `f` and `(`.
  let macro_node : @julia_syntax.GreenNode? = match t.children() {
    Some(cs) => {
      let mut found : @julia_syntax.GreenNode? = None
      for c in cs {
        if c.kind() == @julia_syntax.k_macrocall {
          found = Some(c)
        }
      }
      found
    }
    None => None
  }
  match macro_node {
    Some(m) => {
      assert_eq(m.span(), 5)
      assert_true(m.numchildren() >= 3)
      match m.children() {
        Some(mcs) => {
          let mut found_name = false
          for c in mcs {
            if c.kind() == @julia_syntax.k_macro_name {
              found_name = true
              assert_eq(c.span(), 2)
            }
          }
          assert_true(found_name)
        }
        None => fail("macrocall children")
      }
    }
    None => fail("missing macrocall")
  }
}
