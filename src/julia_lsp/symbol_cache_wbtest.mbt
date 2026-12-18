///|
test "symbol cache JSON round trip preserves ranges and definitions" {
  let server = test_server()
  let text = "function cached(x)\n  return x\nend\n"
  let doc = open_test_document(server, "file:///cached.jl", text)
  let symbols = doc.analysis.symbols(doc)
  let json = symbols_to_json(text, symbols)
  let restored = symbols_from_json(
    json,
    source_content_hash(text),
    @utf8.encode(text).length(),
  ).unwrap()
  let unicode_text = "# α\nfunction β(x)\n  return x\nend\n"
  let unicode_doc = make_document("file:///unicode-cache.jl", unicode_text, 1)
  let unicode_symbols = unicode_doc.analysis.symbols(unicode_doc)
  assert_eq(
    symbols_from_json(
      symbols_to_json(unicode_text, unicode_symbols),
      source_content_hash(unicode_text),
      @utf8.encode(unicode_text).length(),
    ).unwrap(),
    unicode_symbols,
  )
  assert_eq(restored, symbols)

  let invalid = object([
    ("format", json_number(symbol_cache_format)),
    ("hash", json_string(source_content_hash(text))),
    (
      "definitions",
      @json.Json::array([
        object([
          ("name", json_string("cached")),
          ("kind", json_number(0)),
          ("signature", json_string("function cached(x)")),
          ("documentation", @json.Json::null()),
          ("start", json_number(0)),
          ("end", json_number(9999)),
          ("selectionStart", json_number(9)),
          ("selectionEnd", json_number(15)),
        ]),
      ]),
    ),
    ("references", @json.Json::array([])),
  ])
  assert_true(
    symbols_from_json(
      invalid,
      source_content_hash(text),
      @utf8.encode(text).length(),
    )
    is None,
  )
  let wrong_version = object([
    ("format", json_number(999)),
    ("hash", json_string(source_content_hash(text))),
  ])
  assert_true(
    symbols_from_json(
      wrong_version,
      source_content_hash(text),
      @utf8.encode(text).length(),
    )
    is None,
  )
  let wrong_hash = symbols_to_json(text, symbols)
  assert_true(
    symbols_from_json(
      wrong_hash,
      source_content_hash(text + " changed"),
      @utf8.encode(text).length(),
    )
    is None,
  )
  assert_eq(source_content_hash(text), source_content_hash(text))
  assert_true(source_content_hash(text) != source_content_hash(text + " "))

  // Regression guard for the extraction-structure change: a shard written by
  // the previous extractor (format 1, whose selection range stopped at the
  // underscore in `protocol_name`) must be rejected even though its source
  // hash and ranges are otherwise valid. Only the format bump keeps a stale
  // shard from being mixed into a freshly computed index.
  let stale_format = 1
  let stale_shard = object([
    ("format", json_number(stale_format)),
    ("hash", json_string(source_content_hash(text))),
    (
      "definitions",
      @json.Json::array([
        object([
          ("name", json_string("cached")),
          ("kind", json_number(0)),
          ("signature", json_string("cached(x")),
          ("documentation", @json.Json::null()),
          ("start", json_number(9)),
          ("end", json_number(14)),
          ("selectionStart", json_number(9)),
          ("selectionEnd", json_number(14)),
        ]),
      ]),
    ),
    ("references", @json.Json::array([])),
  ])
  assert_true(
    symbols_from_json(
      stale_shard,
      source_content_hash(text),
      @utf8.encode(text).length(),
    )
    is None,
  )
  assert_true(stale_format != symbol_cache_format)
}

///|
test "cache directory name is derived from the format version" {
  // The on-disk directory and the JSON `format` field share one source of
  // truth, so a version bump invalidates both at once and they cannot drift.
  assert_eq(symbol_cache_dir_name(), "symbols-v\{symbol_cache_format}")
  assert_true(symbol_cache_dir_name().contains("\{symbol_cache_format}"))
}
