///|
fn assert_same_line_starts(actual : SourceMap, text : String) -> Unit raise {
  let expected = source_map(text)
  assert_eq(actual.text, text)
  assert_eq(actual.line_starts.length(), expected.line_starts.length())
  for i in 0..<expected.line_starts.length() {
    assert_eq(actual.line_starts[i], expected.line_starts[i])
  }
}

///|
fn utf8_boundaries(bytes : Bytes) -> Array[Int32] {
  let boundaries : Array[Int32] = [0]
  for i in 1..<bytes.length() {
    if (bytes[i].to_int() & 0xC0) != 0x80 {
      boundaries.push(i)
    }
  }
  boundaries.push(bytes.length())
  boundaries
}

///|
test "line table patch matches rescan at line and UTF-8 boundaries" {
  let texts = [
    "", "\n", "\n\n", "abc", "ab\ncd\nef\n", "a\r\nb\r\n", "😀\nx\n", "αβ\r\nγ😀δ\n",
  ]
  let replacements = ["", "z", "\n", "\n\n", "x\ny\n", "\r\n", "😀", "β\n"]
  for text in texts {
    let original = source_map(text)
    let boundaries = utf8_boundaries(original.bytes)
    for start in boundaries {
      for end in boundaries {
        if end < start {
          continue
        }
        for replacement in replacements {
          let patched = original.patch(start, end, replacement)
          let edited = _replace_range(text, { start, end, }, replacement)
          assert_same_line_starts(patched, edited)
        }
      }
    }
  }
}

///|
test "sequential incremental edits preserve text, positions and cache invalidation" {
  let doc = make_document(
    "file:///test.jl", "function f()\n  x = 😀\nend\n", 1,
  )
  let replacements = ["return x\n", "\n", "β", "", "end\n"]
  for step in 0..<80 {
    let boundaries = utf8_boundaries(doc.map.bytes)
    let a = (step * 17 + 3) % boundaries.length()
    let b = (step * 29 + 7) % boundaries.length()
    let start = boundaries[Int32::min(a, b)]
    let end = boundaries[Int32::max(a, b)]
    let replacement = replacements[step % replacements.length()]
    let expected = _replace_range(doc.text, { start, end, }, replacement)
    doc.replace(start, end, replacement, 2)
    assert_same_line_starts(doc.map, expected)
    let rescanned = source_map(expected)
    for offset in utf8_boundaries(doc.map.bytes) {
      let actual = doc.map.position(offset)
      let expected_position = rescanned.position(offset)
      assert_eq(actual.line, expected_position.line)
      assert_eq(actual.character, expected_position.character)
    }
  }
}

///|
test "source map converts UTF-16 columns and clamps positions" {
  let map = source_map("α😀x\nβ\n")
  assert_eq(map.position(0), { line: 0, character: 0, })
  assert_eq(map.position(2), { line: 0, character: 1, })
  assert_eq(map.position(6), { line: 0, character: 3, })
  assert_eq(map.position(8), { line: 1, character: 0, })
  assert_eq(map.offset({ line: 0, character: 2, }), 6)
  assert_eq(map.offset({ line: 99, character: 0, }), 11)
  assert_eq(map.offset({ line: 0, character: 99, }), 7)
}

///|
fn published_diagnostics(doc : Document) -> Array[@json.Json] raise {
  let message = publish_diagnostics(doc)
  let params = field(Some(message), "params").unwrap()
  match field(Some(params), "diagnostics").unwrap() {
    @json.Json::Array(items) => items
    _ => fail("expected diagnostics array")
  }
}

///|
fn assert_diagnostics_match_fresh_parse(
  doc : Document,
  expected_text : String,
) -> Unit raise {
  let actual = published_diagnostics(doc)
  let fresh = make_document(doc.uri, expected_text, doc.version)
  let expected = published_diagnostics(fresh)
  assert_eq(actual.length(), expected.length())
  for i in 0..<expected.length() {
    assert_eq(actual[i].stringify(), expected[i].stringify())
  }
}

///|
test "horizontal whitespace edits shift diagnostics and match fresh parse" {
  let doc = make_document(
    "file:///whitespace.jl", "function f()\n  x = 1\n  y = 2\n  if length(x) == 0\n    return x\n  end\nend\n",
    1,
  )
  let initial = published_diagnostics(doc)
  assert_true(
    initial.any(fn(item) {
      field(Some(item), "source") == Some(json_string("julia-lint"))
    }),
  )
  let indent = @utf8.encode("function f()\n").length()
  let whitespace = doc.whitespace_spans.map(fn(span) {
    "\{span.start}:\{span.end}"
  })
  assert_true(whitespace.contains("\{indent}:\{indent + 2}"))

  // Insert at the beginning, middle and end of the same indentation run. The
  // latter two edits exercise continuation of the patched token span.
  let edits = [
    (indent, indent, " "),
    (indent + 1, indent + 1, "\t"),
    (indent + 3, indent + 3, "  "),
    (indent, indent + 1, ""),
  ]
  let mut expected_text = doc.text
  for (start, end, replacement) in edits {
    expected_text = _replace_range(expected_text, { start, end, }, replacement)
    doc.replace(start, end, replacement, doc.version + 1)
    assert_true(doc.diagnostics_valid)
    assert_true(doc.cached_parse is None)
    assert_diagnostics_match_fresh_parse(doc, expected_text)
    // Publishing an unchanged version must not invalidate or duplicate them.
    ignore(published_diagnostics(doc))
    assert_true(doc.diagnostics_valid)
  }
}

///|
test "semantic and ambiguous edits invalidate shifted diagnostics" {
  let cases = [
    ("f(x)\n", 1, 1, ""),
    ("f(x)\n", 1, 2, " "),
    ("f(x)\n", 1, 1, "\n"),
    ("f( x )\n", 2, 3, ""),
    ("f( x )\n", 2, 3, "x"),
    ("# x\nf(x)\n", 2, 2, " "),
    ("\"a b\"\n", 2, 2, " "),
    ("f(x)\n", 0, 5, "f(y)\n"),
    ("f( x\n)\n", 2, 4, " "),
  ]
  for (text, start, end, replacement) in cases {
    let doc = make_document("file:///fallback.jl", text, 1)
    ignore(published_diagnostics(doc))
    doc.replace(start, end, replacement, 2)
    assert_true(!doc.diagnostics_valid)
    let expected_text = _replace_range(text, { start, end, }, replacement)
    assert_diagnostics_match_fresh_parse(doc, expected_text)
  }
}

///|
test "randomized whitespace edit chains match fresh diagnostics" {
  let doc = make_document(
    "file:///random-whitespace.jl",
    "function f(α)\n  x = α\n  y = 2\n  if length(x) == 0\n    return x\n  end\nend\ng = 😀\n",
    1,
    strict_incremental_oracle=true,
  )
  ignore(published_diagnostics(doc))
  let mut seed = 17
  let mut reused = 0
  for _step in 0..<36 {
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let candidates = doc.whitespace_spans.filter(fn(span) {
      if span.start > span.end || span.end > doc.map.bytes.length() {
        return false
      }
      for i in span.start..<span.end {
        let b = doc.map.bytes[i].to_int()
        if b != 32 && b != 9 {
          return false
        }
      }
      true
    })
    assert_true(!candidates.is_empty())
    let span = candidates[seed % candidates.length()]
    let old_len = span.end - span.start
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let start = span.start + seed % (old_len + 1)
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let end = start + seed % (span.end - start + 1)
    let replacements = ["", " ", "\t", "  "]
    seed = (seed * 1103515245 + 12345) & 0x7FFFFFFF
    let mut replacement = replacements[seed % replacements.length()]
    if start == span.start && end == span.end && replacement.is_empty() {
      replacement = " "
    }
    let expected_text = _replace_range(doc.text, { start, end, }, replacement)
    doc.replace(start, end, replacement, doc.version + 1)
    if doc.diagnostics_valid {
      reused += 1
    }
    assert_diagnostics_match_fresh_parse(doc, expected_text)
    assert_eq(doc.text, expected_text)
  }
  assert_true(reused > 0)
}

///|
test "LSP consumes one verified incremental parse and counts fallbacks" {
  let doc = make_document(
    "file:///incremental.jl",
    "# comment\nfunction f()\n  x = 1\nend\n",
    1,
    strict_incremental_oracle=true,
  )
  ignore(published_diagnostics(doc))
  let hits_before = doc.incremental_token_hits
  let fallbacks_before = doc.incremental_fallbacks
  let insertion = 5
  let expected_text = _replace_range(
    doc.text,
    { start: insertion, end: insertion, },
    "  ",
  )
  doc.replace(insertion, insertion, "  ", 2)
  ignore(published_diagnostics(doc))
  assert_eq(doc.incremental_token_hits, hits_before + 1)
  let parsed = doc.parsed()
  let fresh = make_document(doc.uri, expected_text, 2)
  let fresh_parsed = fresh.parsed()
  assert_eq(
    @julia_syntax.parse_output_fingerprint(parsed.stream),
    @julia_syntax.parse_output_fingerprint(fresh_parsed.stream),
  )

  // A second edit before parsing cannot reuse the first edit's base. The LSP
  // explicitly clears the pending base for multi-change batches as well.
  doc.replace(insertion, insertion, " ", 3)
  doc.replace(insertion + 1, insertion + 1, " ", 4)
  ignore(published_diagnostics(doc))
  assert_true(doc.incremental_fallbacks > fallbacks_before)

  let code_offset = doc.text.find("x = 1").unwrap()
  doc.replace(code_offset, code_offset + 1, "y", 5)
  ignore(published_diagnostics(doc))
  assert_true(doc.incremental_fallbacks > fallbacks_before)
  assert_true(doc.text.contains("y = 1"))
}

///|
test "default incremental path handles EOF diagnostics without stale positions" {
  let doc = make_document("file:///eof-diag.jl", "if x  ", 1)
  ignore(published_diagnostics(doc))
  let hits_before = doc.incremental_token_hits
  doc.replace(6, 6, " ", 2)
  let actual = published_diagnostics(doc)
  let fresh = make_document(doc.uri, doc.text, 2)
  let expected = published_diagnostics(fresh)
  assert_eq(actual.length(), expected.length())
  for i in 0..<expected.length() {
    assert_eq(actual[i].stringify(), expected[i].stringify())
  }
  assert_eq(doc.incremental_token_hits, hits_before)
}

///|
test "literal diagnostics are not duplicated by LSP validation" {
  let doc = make_document("file:///literal-diag.jl", "x = 'ab'\n", 1)
  let diagnostics = published_diagnostics(doc)
  let literal = diagnostics.filter(fn(item) {
    field(Some(item), "source") == Some(json_string("julia-syntax"))
  })
  assert_eq(literal.length(), 1)
}

///|
test "ripple memoizes lint by document URI and revision" {
  let analysis = AnalysisDb::new()
  let text = "function f(x)\n  return x\nend\n"
  let uri = "file:///ripple.jl"
  let doc = make_document(uri, text, 1, analysis~)
  let other_uri = "file:///other.jl"
  let other = make_document(
    other_uri,
    "function g(y)\n  return y\nend\n",
    1,
    analysis~,
  )
  let first = analysis.lint(doc)
  let second = analysis.lint(doc)
  assert_eq(first.length(), second.length())
  assert_eq(analysis.compute_count(uri), 1)

  ignore(analysis.lint(other))
  assert_eq(analysis.compute_count(other_uri), 1)
  let offset = text.find("return").unwrap()
  doc.replace(offset, offset + 6, "retur", 2)
  ignore(analysis.lint(doc))
  assert_eq(analysis.compute_count(uri), 2)
  ignore(analysis.lint(doc))
  assert_eq(analysis.compute_count(uri), 2)
  ignore(analysis.lint(other))
  assert_eq(analysis.compute_count(other_uri), 1)
  let latest = doc.text.find("retur").unwrap()
  doc.replace(latest, latest + 5, "return", 3)
  analysis.release_parsed(uri)
  ignore(analysis.lint(doc))
  assert_eq(analysis.compute_count(uri), 3)
}

///|
test "LSP top-level code edit reuses prefix and matches fresh document" {
  let text = "a = 1\nb = 2\nc = 3\n"
  let doc = make_document("file:///top-level.jl", text, 1)
  ignore(published_diagnostics(doc))
  let target = text.find("2").unwrap()
  doc.replace(target, target + 1, "20", 2)
  ignore(published_diagnostics(doc))
  assert_eq(doc.incremental_top_level_hits, 1)
  let fresh = make_document(doc.uri, doc.text, 2)
  assert_eq(
    @julia_syntax.parse_output_fingerprint(doc.parsed().stream),
    @julia_syntax.parse_output_fingerprint(fresh.parsed().stream),
  )

  let strict = make_document(
    "file:///top-level-strict.jl",
    text,
    1,
    strict_incremental_oracle=true,
  )
  ignore(published_diagnostics(strict))
  strict.replace(target, target + 1, "4", 2)
  let actual = published_diagnostics(strict)
  let expected = published_diagnostics(fresh)
  for i in 0..<expected.length() {
    assert_eq(actual[i].stringify(), expected[i].stringify())
  }
  assert_eq(strict.incremental_top_level_hits, 1)
  assert_eq(strict.incremental_equivalence_rejects, 0)
}

///|
test "random code edits preserve top-level parse and lint equivalence" {
  let initial = "a = 1\nb = 2\nc = 3\nd = 4\n"
  let doc = make_document(
    "file:///top-level-random.jl",
    initial,
    1,
    strict_incremental_oracle=true,
  )
  ignore(published_diagnostics(doc))
  let edits = [
    ("2", "20"),
    ("3", "30"),
    ("4", "40"),
    ("20", "2"),
    ("b", "value_b"),
    ("c", "value_c"),
    ("40", "5"),
  ]
  let mut version = 1
  for (needle, replacement) in edits {
    let offset = doc.text.find(needle).unwrap()
    doc.replace(offset, offset + needle.length(), replacement, version + 1)
    version += 1
    let actual = published_diagnostics(doc)
    let fresh = make_document(doc.uri, doc.text, version)
    let expected = published_diagnostics(fresh)
    assert_eq(actual.length(), expected.length())
    for i in 0..<expected.length() {
      assert_eq(actual[i].stringify(), expected[i].stringify())
    }
  }
  assert_true(doc.incremental_top_level_hits > 0)
  assert_eq(doc.incremental_equivalence_rejects, 0)
}

///|
test "failed incremental equivalence is rejected and fully reparsed" {
  let doc = make_document(
    "file:///incremental-reject.jl",
    "# abc\nf(x)\n",
    1,
    strict_incremental_oracle=true,
  )
  ignore(published_diagnostics(doc))
  let parsed = doc.parsed()
  let nodes = parsed.stream.output
  let root = nodes.length() - 1
  let old = nodes[root]
  nodes[root] = @julia_syntax.RawGreenNode::nonterminal(
    old.kind(),
    old.flags() ^ 1,
    old.byte_span,
    old.node_span(),
  )
  let rejects_before = doc.incremental_equivalence_rejects
  let hits_before = doc.incremental_token_hits
  doc.replace(3, 3, "x", 2)
  ignore(published_diagnostics(doc))
  assert_eq(doc.incremental_equivalence_rejects, rejects_before + 1)
  assert_eq(doc.incremental_token_hits, hits_before)
  let fresh = make_document(doc.uri, doc.text, 2)
  assert_eq(
    @julia_syntax.parse_output_fingerprint(doc.parsed().stream),
    @julia_syntax.parse_output_fingerprint(fresh.parsed().stream),
  )
}

///|
test "lint enablement is part of diagnostic cache validity" {
  let doc = make_document(
    "file:///settings.jl", "function f()\n  unused = 1\nend\n", 1,
  )
  let without_lint = publish_diagnostics(doc, lint_enabled=false)
  assert_eq(json_array_length(without_lint), 0)
  let with_lint = published_diagnostics(doc)
  assert_true(!with_lint.is_empty())
  let without_lint_again = publish_diagnostics(doc, lint_enabled=false)
  assert_eq(json_array_length(without_lint_again), 0)
}

///|
test "pull diagnostics follows server lint configuration" {
  let server = LanguageServer::new()
  let uri = "file:///pull-settings.jl"
  let doc = make_document(uri, "function f()\n  unused = 1\nend\n", 1)
  server.documents.set(uri, doc)
  server.lint_enabled = false
  let request = object([
    ("jsonrpc", json_string("2.0")),
    ("id", json_number(91)),
    ("method", json_string("textDocument/diagnostic")),
    ("params", object([("textDocument", object([("uri", json_string(uri))]))])),
  ])
  let disabled = server.handle_json(request)
  let disabled_result = field(Some(disabled[0]), "result").unwrap()
  assert_eq(json_array_length(disabled_result), 0)
  server.lint_enabled = true
  let enabled = server.handle_json(request)
  let enabled_result = field(Some(enabled[0]), "result").unwrap()
  assert_true(json_array_length(enabled_result) > 0)
}

///|
fn json_array_length(message : @json.Json) -> Int32 {
  let params = field(Some(message), "params").unwrap_or(message)
  let items = match field(Some(params), "diagnostics") {
    Some(value) => Some(value)
    None => field(Some(params), "items")
  }
  match items {
    Some(@json.Json::Array(items)) => items.length()
    _ => -1
  }
}

///|
test "parser diagnostic last byte is converted to an exclusive LSP end" {
  let doc = make_document("file:///error.jl", "f(x))\n", 1)
  let diagnostics = published_diagnostics(doc)
  assert_true(!diagnostics.is_empty())
  let parser_diagnostic = diagnostics.filter(fn(item) {
    field(Some(item), "source") == Some(json_string("julia-syntax"))
  })
  assert_true(!parser_diagnostic.is_empty())
  for item in parser_diagnostic {
    let range = field(Some(item), "range").unwrap()
    let start = lsp_position(field(Some(range), "start"))
    let end = lsp_position(field(Some(range), "end"))
    assert_true(end.character > start.character)
    let bytes = @utf8.encode(doc.text)
    let start_offset = doc.map.offset(start)
    let end_offset = doc.map.offset(end)
    assert_true(end_offset > start_offset)
    assert_true(end_offset <= bytes.length())
  }
}
