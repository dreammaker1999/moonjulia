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
  assert_true(assert_trivia_reparse_matches_full(source, indent, indent + 1, ""))
  let comment = "f(x) # hello\nf(x))\n"
  let hash = 5
  assert_true(assert_trivia_reparse_matches_full(comment, hash + 2, hash + 2, "!"))
  assert_true(assert_trivia_reparse_matches_full(comment, hash + 2, hash + 7, "bye"))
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
  assert_eq(parse_output_fingerprint(candidate), parse_output_fingerprint(fresh))
}

///|
fn validated_parse(text : String) -> ParseStream {
  let stream = parse_all_stream(text)
  validate_tokens(stream)
  stream
}

///|
test "EOF reversed empty diagnostics never stay across an insertion" {
  let source = "if x  "
  let old = validated_parse(source)
  assert_true(old.diagnostics().any(fn(d) { d.first_byte > d.last_byte }))
  let new_text = source + " "
  match reparse_single_trivia_edit(old, new_text, source.length(), source.length()) {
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
