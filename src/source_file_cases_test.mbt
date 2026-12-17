///|
/// Tests converted from JuliaSyntax test/source_files.jl.
test "SourceFile lines and columns" {
  assert_eq(@julia_syntax.SourceFile::new("a").source_location(1), (1, 1))
  assert_eq(@julia_syntax.SourceFile::new("a").source_location(2), (1, 2))
  assert_eq(@julia_syntax.SourceFile::new("a\n").source_location(2), (1, 2))
  assert_eq(@julia_syntax.SourceFile::new("a\n").source_location(3), (2, 1))
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").source_location(3), (2, 1))
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").source_location(4), (2, 2))
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").source_location(5), (3, 1))
  assert_eq(@julia_syntax.SourceFile::new("\n\n").source_location(1), (1, 1))
  assert_eq(@julia_syntax.SourceFile::new("\n\n").source_location(2), (2, 1))
  assert_eq(@julia_syntax.SourceFile::new("\n\n").source_location(3), (3, 1))
  assert_eq(
    @julia_syntax.SourceFile::new("a", first_line=7).source_location(2),
    (7, 2),
  )
  assert_eq(
    @julia_syntax.SourceFile::new("a\n", first_line=7).source_location(3),
    (8, 1),
  )

  let sf = @julia_syntax.SourceFile::new("a\nbb\nccc\ndddd", first_index=10)
  assert_eq(sf.source_location(13), (2, 2))
  assert_eq(sf.source_line(15), 3)
  assert_eq(sf.source_line_range(10), (10, 11))
  assert_eq(sf.source_line_range(11), (10, 11))
  assert_eq(sf.source_line_range(12), (12, 14))
  assert_eq(sf.source_line_range(14), (12, 14))
  assert_eq(sf.source_line_range(15), (15, 18))
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").source_line(2), 1)
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").source_line(3), 2)
}

///|
test "SourceFile indexing and utf8 offsets" {
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").slice(1, 2), "a\n")
  assert_eq(@julia_syntax.SourceFile::new("a\nb\n").slice(3, 4), "b\n")
  let unicode = @julia_syntax.SourceFile::new("αβ")
  assert_eq(unicode.slice(1, 2), "α")
  assert_eq(unicode.byte(4), 0xB2) // second UTF-8 byte of β (β = CE B2)

  let sf = @julia_syntax.SourceFile::new("abcd", first_index=10)
  assert_eq(sf.firstindex(), 10)
  assert_eq(sf.lastindex(), 13)
  assert_eq(sf.byte(10), 'a'.to_int())
  assert_eq(sf.slice(10, 11), "ab")

  let x = @julia_syntax.SourceFile::new("xαx", first_index=10)
  assert_eq(x.thisind(10), 10)
  assert_eq(x.thisind(11), 11)
  assert_eq(x.thisind(12), 11)
  assert_eq(x.thisind(13), 13)
  assert_eq(
    @julia_syntax.SourceFile::new("abcd", first_index=10).slice(11, 12),
    "bc",
  )
}

///|
test "SourceFile highlight single-line ranges" {
  let src = @julia_syntax.SourceFile::new("abcd\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(1, 0), "abcd\n⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(2, 1), "abcd\n#⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(3, 2), "abcd\n# ⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(4, 3), "abcd\n#  ⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(5, 4), "abcd\n#   ⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(6, 5), "abcd\nαβγδ\n⊔\n+-*/")
  assert_eq(src.highlight_range(19, 18), "abcd\nαβγδ\n+-*/\n#   ⊔")

  assert_eq(
    src.highlight_range(1, 0, context_lines_after=0, note=Some("hi")),
    "abcd\n└ ── hi",
  )
  assert_eq(src.highlight_range(1, 4), "abcd\n└──┘\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(2, 4), "abcd\n#└─┘\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(3, 4), "abcd\n# └┘\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(4, 4), "abcd\n#  ⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(5, 5), "abcd\n#   ⊔\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(6, 6), "abcd\nαβγδ\n⊔\n+-*/")
  assert_eq(src.highlight_range(6, 9), "abcd\nαβγδ\n└┘\n+-*/")
  assert_eq(src.highlight_range(8, 8), "abcd\nαβγδ\n#⊔\n+-*/")
}

///|
test "SourceFile highlight multibyte and multiline ranges" {
  let src = @julia_syntax.SourceFile::new("abcd\nαβγδ\n+-*/")
  assert_eq(src.highlight_range(8, 13), "abcd\nαβγδ\n#└─┘\n+-*/")
  assert_eq(
    @julia_syntax.SourceFile::new("a α").highlight_range(3, 4),
    "a α\n# ⊔",
  )
  assert_eq(
    @julia_syntax.SourceFile::new("a\nα").highlight_range(1, 4),
    "┌\na\nα\n┘",
  )
  assert_eq(
    @julia_syntax.SourceFile::new("a\nb\nα").highlight_range(3, 3),
    "a\nb\n⊔\nα",
  )
  assert_eq(@julia_syntax.SourceFile::new("").highlight_range(1, 0), "⊔")

  assert_eq(
    src.highlight_range(1, 7),
    "┌───\nabcd\nαβγδ\n┘\n+-*/",
  )
  assert_eq(src.highlight_range(2, 7), "#┌──\nabcd\nαβγδ\n┘\n+-*/")
  assert_eq(src.highlight_range(2, 9), "#┌──\nabcd\nαβγδ\n#┘\n+-*/")
  assert_eq(src.highlight_range(4, 9), "#  ┌\nabcd\nαβγδ\n#┘\n+-*/")
  assert_eq(src.highlight_range(5, 9), "#   ┌\nabcd\nαβγδ\n#┘\n+-*/")
  assert_eq(
    src.highlight_range(6, 15),
    "abcd\n┌───\nαβγδ\n+-*/\n┘",
  )
  assert_eq(src.highlight_range(8, 15), "abcd\n#┌──\nαβγδ\n+-*/\n┘")
  assert_eq(
    src.highlight_range(1, 18),
    "┌───\nabcd\nαβγδ\n+-*/\n#──┘",
  )
}

///|
test "SourceFile highlight context and notes" {
  let src = @julia_syntax.SourceFile::new("abcd\nαβγδ\n+-*/")
  assert_eq(
    src.highlight_range(8, 13, context_lines_before=0, context_lines_after=0),
    "αβγδ\n#└─┘",
  )
  assert_eq(
    src.highlight_range(8, 13, context_lines_after=0),
    "abcd\nαβγδ\n#└─┘",
  )
  assert_eq(
    src.highlight_range(8, 13, context_lines_before=0),
    "αβγδ\n#└─┘\n+-*/",
  )
  assert_eq(
    src.highlight_range(1, 18, context_lines_inner=0),
    "┌───\nabcd\n⋮\n+-*/\n#──┘",
  )
  assert_eq(
    src.highlight_range(8, 13, note=Some("hello")),
    "abcd\nαβγδ\n#└─┘ ── hello\n+-*/",
  )
  assert_eq(
    src.highlight_range(1, 13, note=Some("hello")),
    "┌───\nabcd\nαβγδ\n#──┘ ── hello\n+-*/",
  )
}

///|
test "diagnostic source rendering" {
  let src = @julia_syntax.SourceFile::new(
    "a -- b -- c",
    filename=Some("somefile.jl"),
  )
  // `--` occupies zero-based bytes 2:3.
  let d = @julia_syntax.Diagnostic::error(2, 3, "invalid operator")
  assert_eq(
    @julia_syntax.show_diagnostic(src, d),
    "# Error @ somefile.jl:1:3\na -- b -- c\n# └┘ ── invalid operator\n",
  )
  let w = @julia_syntax.Diagnostic::warning(
    1, 3, "parenthesizing macro names is unnecessary",
  )
  let mac = @julia_syntax.SourceFile::new("@(a)")
  assert_eq(
    @julia_syntax.show_diagnostic(mac, w),
    "# Warning @ line 1:2\n@(a)\n#└─┘ ── parenthesizing macro names is unnecessary\n",
  )
}

///|
test "SyntaxNode byte and character ranges" {
  let src_text = "ab + αβ"
  let tree = @julia_syntax.parse_statement_syntax(src_text)
  let source = @julia_syntax.SourceFile::new(src_text)
  assert_eq(tree.numchildren(), 3)
  let left = match tree.children {
    Some(cs) => cs[0]
    None => abort("missing children")
  }
  assert_eq(source.slice(left.start() + 1, left.start() + left.span()), "ab")
  assert_eq(left.byte_range(), (1, 2))
  let beta = match left.children {
    Some(_) => abort("unexpected nested call")
    None => left
  }
  let _ = beta
  // The rightmost child covers the two-byte characters αβ (6..9).
  let right = match tree.children {
    Some(cs) => cs[2]
    None => abort("missing children")
  }
  assert_eq(right.byte_range(), (6, 9))
  assert_eq(source.char_range_of_node(right), (6, 8))
  assert_eq(source.slice(6, 9), "αβ")

  // syntax_node.jl: sourcetext and source_location of children.
  let ts = @julia_syntax.SourceFile::new(src_text)
  assert_eq(tree.sourcetext(ts), src_text)
  assert_eq(left.sourcetext(ts), "ab")
  assert_eq(tree.children.unwrap()[1].sourcetext(ts), "+")
  assert_eq(right.sourcetext(ts), "αβ")
  assert_eq(right.source_line(ts), 1)
  assert_eq(right.source_location(ts), (1, 6))

  let loc_src = @julia_syntax.SourceFile::new("a*b + c")
  let loc_tree = @julia_syntax.parse_statement_syntax("a*b + c")
  let plus = loc_tree.children.unwrap()[1]
  assert_eq(plus.source_location(loc_src), (1, 5))
  let cnode = loc_tree.children.unwrap()[2]
  assert_eq(cnode.source_location(loc_src), (1, 7))
}
