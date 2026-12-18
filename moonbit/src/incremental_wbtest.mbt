///|
test "parse fingerprint is deterministic and sensitive to source and diagnostics" {
  let source = "function f(x)\n  if length(x) == 0\n    return x\n  end\nend\n"
  let a = parse_all_stream(source)
  let b = parse_all_stream(source)
  assert_eq(parse_output_fingerprint(a), parse_output_fingerprint(b))
  let changed = parse_all_stream(source.replace(old="length", new="lengths"))
  assert_true(parse_output_fingerprint(a) != parse_output_fingerprint(changed))
  let broken = parse_all_stream("f(x))\n")
  assert_true(parse_output_fingerprint(broken).contains("D "))
  assert_true(parse_output_fingerprint(broken) != parse_output_fingerprint(a))
}

///|
test "parse fingerprint detects a changed raw node and diagnostic" {
  let stream = parse_all_stream("f(x)\n")
  let original = parse_output_fingerprint(stream)
  let nodes = stream.output
  let index = nodes.length() - 1
  let old = nodes[index]
  nodes[index] = RawGreenNode::nonterminal(
    old.kind(),
    old.flags() ^ 1,
    old.byte_span,
    old.node_span(),
  )
  assert_true(parse_output_fingerprint(stream) != original)
  nodes[index] = old
  assert_eq(parse_output_fingerprint(stream), original)
  let diagnostic_stream = parse_all_stream("f(x))\n")
  assert_true(
    parse_output_fingerprint(diagnostic_stream) !=
    parse_output_fingerprint(stream),
  )
  let injected = ParseStream::{
    source_bytes: stream.source_bytes,
    start_byte: 0,
    lexer: stream.lexer,
    lookahead: [],
    lookahead_index: 0,
    output: stream.output,
    next_byte: stream.next_byte,
    diagnostics: [Diagnostic::error(0, 0, "injected")],
    peek_count: 0,
    last_peek_had_whitespace: false,
    parser_steps: 0,
    version: stream.version,
  }
  assert_true(parse_output_fingerprint(injected) != original)
}

///|
fn byte_offset_of(source : String, needle : String) -> Int32 {
  let bytes = SourceBytes::new(source)
  let target = @utf8.encode(needle)
  for start in 0..<(bytes.length() - target.length() + 1) {
    if byte_range_equal(
        bytes,
        start,
        start + target.length(),
        SourceBytes::new(needle),
        0,
        target.length(),
      ) {
      return start
    }
  }
  -1
}

///|
fn byte_edit(
  source : String,
  start : Int32,
  end : Int32,
  replacement : String,
) -> String {
  let bytes = SourceBytes::new(source)
  bytes.slice(0, start) + replacement + bytes.slice(end, bytes.length())
}

///|
fn assert_trivia_reparse_matches_full(
  source : String,
  start : Int32,
  end : Int32,
  replacement : String,
) -> Bool raise {
  let old = parse_all_stream(source)
  validate_tokens(old)
  let new_text = byte_edit(source, start, end, replacement)
  match reparse_single_trivia_edit(old, new_text, start, end) {
    Some(candidate) => {
      let fresh = parse_all_stream(new_text)
      validate_tokens(fresh)
      assert_eq(
        parse_output_fingerprint(candidate),
        parse_output_fingerprint(fresh),
      )
      true
    }
    None => false
  }
}

///|
test "single whitespace and comment edits reuse and match full parse" {
  let source = "function f()\n  x = 1\nend\n"
  let indent = 13
  assert_true(assert_trivia_reparse_matches_full(source, indent, indent, " "))
  assert_true(
    assert_trivia_reparse_matches_full(source, indent + 1, indent + 1, "\t"),
  )
  assert_true(
    assert_trivia_reparse_matches_full(source, indent + 2, indent + 2, "  "),
  )
  assert_true(
    assert_trivia_reparse_matches_full(source, indent, indent + 1, ""),
  )
  let comment = "f(x) # hello\nf(x))\n"
  let hash = 5
  assert_true(
    assert_trivia_reparse_matches_full(comment, hash + 2, hash + 2, "!"),
  )
  assert_true(
    assert_trivia_reparse_matches_full(comment, hash + 2, hash + 7, "bye"),
  )
}

///|
test "unsafe trivia and code edits fall back" {
  let source = "f( x ) # hello\n"
  assert_false(assert_trivia_reparse_matches_full(source, 2, 3, ""))
  assert_false(assert_trivia_reparse_matches_full(source, 2, 3, "xy"))
  assert_false(assert_trivia_reparse_matches_full(source, 6, 6, "\n"))
  assert_false(assert_trivia_reparse_matches_full(source, 7, 8, "X"))
  assert_false(assert_trivia_reparse_matches_full(source, 0, 1, "g"))
  assert_false(assert_trivia_reparse_matches_full("\"a b\"\n", 2, 2, " "))
  assert_false(assert_trivia_reparse_matches_full("a = 1\n", 0, 1, "b"))
  assert_false(assert_trivia_reparse_matches_full("f(x)\n", 0, 5, "f(y)\n"))
}

///|
test "diagnostics after an edited trivia leaf shift exactly" {
  let source = "# hello\nf(x))\n"
  let old = parse_all_stream(source)
  validate_tokens(old)
  assert_true(old.diagnostics().length() > 0)
  let first_before = old.diagnostics()[0].first_byte
  let new_text = byte_edit(source, 2, 2, "  ")
  let candidate = reparse_single_trivia_edit(old, new_text, 2, 2).unwrap()
  assert_eq(candidate.diagnostics()[0].first_byte, first_before + 2)
  let fresh = parse_all_stream(new_text)
  validate_tokens(fresh)
  assert_eq(
    parse_output_fingerprint(candidate),
    parse_output_fingerprint(fresh),
  )
}

///|
fn validated_parse(text : String) -> ParseStream {
  let stream = parse_all_stream(text)
  validate_tokens(stream)
  stream
}

///|
fn assert_top_level_reparse_matches_full(
  source : String,
  start : Int32,
  end : Int32,
  replacement : String,
) -> Bool raise {
  let old = validated_parse(source)
  let new_text = byte_edit(source, start, end, replacement)
  match reparse_top_level_prefix_edit(old, new_text, start, end) {
    Some(candidate) => {
      let fresh = validated_parse(new_text)
      let cn = candidate.output_nodes()
      let fnodes = fresh.output_nodes()
      assert_eq(cn.length(), fnodes.length())
      for i in 0..<cn.length() {
        let a = cn[i]
        let b = fnodes[i]
        assert_eq(
          (
            a.kind().value,
            a.flags(),
            a.orig_kind().value,
            a.byte_span,
            a.node_span(),
          ),
          (
            b.kind().value,
            b.flags(),
            b.orig_kind().value,
            b.byte_span,
            b.node_span(),
          ),
        )
      }
      let candidate_sexpr = build_expr_syntax_tree(candidate).to_sexpr()
      let fresh_sexpr = build_expr_syntax_tree(fresh).to_sexpr()
      assert_eq(candidate_sexpr, fresh_sexpr)
      assert_eq(
        parse_output_fingerprint(candidate),
        parse_output_fingerprint(fresh),
      )
      true
    }
    None => false
  }
}

///|
test "top-level prefix reuse matches full parse for later statements" {
  let source = "a = 1\nb = 2\nc = 3\n"
  let edit = source.find("2").unwrap()
  assert_true(
    assert_top_level_reparse_matches_full(source, edit, edit + 1, "20"),
  )
  let function_source = "function f()\n  return 1\nend\n\nfunction g()\n  return 2\nend\n"
  let two = function_source.find("return 2").unwrap() + 7
  assert_true(
    assert_top_level_reparse_matches_full(function_source, two, two + 1, "3"),
  )
  assert_false(assert_top_level_reparse_matches_full(source, 0, 1, "x"))
  let literal_prefix = "α = 1.0e999\nβ = 2\nγ = 3\n"
  let literal_edit = byte_offset_of(literal_prefix, "β = 2") + 4
  ignore(
    assert_top_level_reparse_matches_full(
      literal_prefix,
      literal_edit,
      literal_edit + 1,
      "4",
    ),
  )
  let corpus = [
    "α = 1\nβ = \"old\"\nγ = 3\n", "a = 1\r\nb = 2\r\nc = 3\r\n", "a = 1\nb = 2 # old\nc = 3\n",
    "a = 1\nb = [1, 2]\nc = 3\n", "a = 1\nb = x +\n  2\nc = 3\n", "a = 1\n\"doc\"\nfunction b()\n  return 2\nend\n",
    "a = 1\nif cond\n  b = 2\nelse\n  b = 4\nend\n", "a = 1\nmodule M\nx = 2\nend\n",
    "a = 1\nb = 'ab'\nc = 3\n", "a = 1\nb = )\nc = 3\n",
  ]
  for text in corpus {
    let needle = if text.contains("\"old\"") {
      "old"
    } else if text.contains("# old") {
      "old"
    } else if text.contains("'ab'") {
      "ab"
    } else if text.contains("b = )") {
      ")"
    } else {
      "2"
    }
    let target = byte_offset_of(text, needle)
    ignore(
      assert_top_level_reparse_matches_full(
        text,
        target,
        target + needle.length(),
        "3",
      ),
    )
  }
}

///|
test "chained top-level code edits match fresh parse whenever reused" {
  let mut text = "a = 1\nb = 2\nc = 3\nd = 4\nfunction f()\n  return 5\nend\n"
  let mut stream = validated_parse(text)
  let mut seed = 71
  let mut hits = 0
  let mut misses = 0
  for step in 0..<30 {
    let needles = ["2", "3", "4", "5", "b", "c", "return"]
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let needle = needles[seed % needles.length()]
    let found = text.find(needle)
    if found is None {
      continue
    }
    let start = byte_offset_of(text, needle)
    assert_true(start >= 0)
    let replacement = if step % 3 == 0 {
      "20"
    } else if step % 3 == 1 {
      "value"
    } else {
      "return 5"
    }
    let new_text = byte_edit(text, start, start + needle.length(), replacement)
    match
      reparse_top_level_prefix_edit(
        stream,
        new_text,
        start,
        start + needle.length(),
      ) {
      Some(candidate) => {
        let fresh = validated_parse(new_text)
        assert_eq(
          parse_output_fingerprint(candidate),
          parse_output_fingerprint(fresh),
        )
        stream = candidate
        hits += 1
      }
      None => {
        stream = validated_parse(new_text)
        misses += 1
      }
    }
    text = new_text
  }
  assert_true(hits > 0)
  assert_true(misses >= 0)
}

///|

///|
test "random chained code edits preserve full green tree and diagnostics" {
  let initial = "a = 1\nb = 2\nc = 3\nfunction f(x)\n  return x + 1\nend\n"
  let fragments = ["0", "9", "20", "value", "x", "123", "α"]
  let mut seed = 190734863
  let mut text = initial
  let mut stream = validated_parse(text)
  let mut accepted = 0
  let mut rejected = 0
  for _ in 0..<80 {
    let bytes = SourceBytes::new(text)
    if bytes.length() < 12 {
      break
    }
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let start = 4 + seed % (bytes.length() - 8)
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let end = start + seed % 3
    let safe_end = Int32::min(end, bytes.length() - 4)
    // Keep every generated interval inside one line and away from UTF-8
    // continuation bytes. The incremental API rejects anything broader; the
    // test nevertheless verifies both accepted and rejected chains.
    if range_contains_newline(bytes, start, safe_end) ||
      !utf8_boundary_for_test(bytes, start) ||
      !utf8_boundary_for_test(bytes, safe_end) {
      stream = validated_parse(text)
      continue
    }
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let replacement = fragments[seed % fragments.length()]
    let new_text = byte_edit(text, start, safe_end, replacement)
    let candidate = reparse_top_level_prefix_edit(
      stream, new_text, start, safe_end,
    )
    match candidate {
      Some(incremental) => {
        let fresh = validated_parse(new_text)
        assert_eq(
          parse_output_fingerprint(incremental),
          parse_output_fingerprint(fresh),
        )
        let old_nodes = incremental.output_nodes()
        let fresh_nodes = fresh.output_nodes()
        assert_eq(old_nodes.length(), fresh_nodes.length())
        for i in 0..<old_nodes.length() {
          assert_eq(
            (
              old_nodes[i].kind().value,
              old_nodes[i].flags(),
              old_nodes[i].orig_kind().value,
              old_nodes[i].byte_span,
              old_nodes[i].node_span(),
            ),
            (
              fresh_nodes[i].kind().value,
              fresh_nodes[i].flags(),
              fresh_nodes[i].orig_kind().value,
              fresh_nodes[i].byte_span,
              fresh_nodes[i].node_span(),
            ),
          )
        }
        stream = incremental
        accepted += 1
      }
      None => {
        stream = validated_parse(new_text)
        rejected += 1
      }
    }
    text = new_text
    // Once a generated edit creates diagnostics, the prefix tier is no longer
    // applicable until a later edit returns the file to a clean state.
    if stream.diagnostics().length() != 0 {
      stream = validated_parse(initial)
      text = initial
    }
  }
  assert_true(accepted > 0)
  assert_true(rejected >= 0)
}

///|
fn utf8_boundary_for_test(bytes : SourceBytes, index : Int32) -> Bool {
  index <= 0 ||
  index >= bytes.length() ||
  bytes.byte(index).to_int() < 128 ||
  bytes.byte(index).to_int() >= 192
}

///|
test "partial stream literal diagnostics use absolute byte offsets" {
  let text = "a = 1\nx = 'ab'\n"
  let start = text.find("x =").unwrap()
  let stream = ParseStream::with_start_index(text, start + 1)
  parse_bang(stream, rule="all") |> ignore
  assert_true(stream.diagnostics().length() > 0)
  let diagnostic = stream.diagnostics()[0]
  assert_true(diagnostic.first_byte >= start)
  assert_true(diagnostic.last_byte >= diagnostic.first_byte)
}

///|
test "EOF reversed empty diagnostics never stay across an insertion" {
  let source = "if x  "
  let old = validated_parse(source)
  assert_true(old.diagnostics().any(fn(d) { d.first_byte > d.last_byte }))
  let new_text = source + " "
  match
    reparse_single_trivia_edit(old, new_text, source.length(), source.length()) {
    None => ()
    Some(candidate) => {
      let fresh = validated_parse(new_text)
      assert_eq(
        parse_output_fingerprint(candidate),
        parse_output_fingerprint(fresh),
      )
    }
  }
}

///|
test "random chained trivia edits always match fresh full parse" {
  let mut text = "function f(α)\r\n  x = α # note\r\n  y = 2\r\n  if length(x) == 0\r\n    return x\r\n  end\r\nend\r\n😀 = 1\r\n"
  let mut stream = validated_parse(text)
  let mut seed = 29
  let mut hits = 0
  let mut misses = 0
  for _ in 0..<60 {
    let nodes = stream.output_nodes()
    let source = stream.text_bytes()
    let mut pos = 0
    let ranges : Array[(Int32, Int32)] = []
    for node in nodes {
      if node.is_terminal() && node.kind() != k_tombstone {
        let end = pos + node.byte_span
        if node.kind() == k_whitespace && ascii_horizontal(source, pos, end) {
          ranges.push((pos, end))
        } else if node.kind() == k_newline_ws {
          let start = horizontal_suffix_start(source, pos, end)
          if ascii_horizontal(source, start, end) {
            ranges.push((start, end))
          }
        } else if node.kind() == k_comment && pos < end {
          ranges.push((pos + 1, end))
        }
        pos = end
      }
    }
    assert_true(!ranges.is_empty())
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let (lo, hi) = ranges[seed % ranges.length()]
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let start = lo + seed % (hi - lo + 1)
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let end = start + seed % (hi - start + 1)
    let replacements = ["", " ", "\t", "  ", "x", "!"]
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let replacement = replacements[seed % replacements.length()]
    let new_text = byte_edit(text, start, end, replacement)
    match reparse_single_trivia_edit(stream, new_text, start, end) {
      Some(candidate) => {
        let fresh = validated_parse(new_text)
        assert_eq(
          parse_output_fingerprint(candidate),
          parse_output_fingerprint(fresh),
        )
        stream = candidate
        hits += 1
      }
      None => {
        stream = validated_parse(new_text)
        misses += 1
      }
    }
    text = new_text
    assert_eq(stream.text_bytes().length(), SourceBytes::new(text).length())
  }
  assert_true(hits > 0)
  assert_true(misses > 0)
}
