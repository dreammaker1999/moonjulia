///|
/// Protocol-level workspace lifecycle tests. These intentionally use JSON-RPC
/// messages rather than calling index helpers directly, so URI normalization,
/// initialization and request dispatch are covered together.
fn test_request(
  server : LanguageServer,
  id : Int32,
  request_method : String,
  params : @json.Json,
) -> @json.Json raise {
  let responses = server.handle_json(
    object([
      ("jsonrpc", json_string("2.0")),
      ("id", json_number(id)),
      ("method", json_string(request_method)),
      ("params", params),
    ]),
  )
  assert_eq(responses.length(), 1)
  field(Some(responses[0]), "result").unwrap_or(@json.Json::null())
}

///|
fn test_notification(
  server : LanguageServer,
  notification_method : String,
  params : @json.Json,
) -> Array[@json.Json] {
  server.handle_json(
    object([
      ("jsonrpc", json_string("2.0")),
      ("method", json_string(notification_method)),
      ("params", params),
    ]),
  )
}

///|
fn text_document_position(
  uri : String,
  line : Int32,
  character : Int32,
) -> @json.Json {
  object([
    ("textDocument", object([("uri", json_string(uri))])),
    ("position", position_json({ line, character, })),
  ])
}

///|
fn result_location_uris(result : @json.Json) -> Array[String] {
  let uris : Array[String] = []
  match result {
    @json.Json::Array(items) =>
      for item in items {
        match string_field(Some(item), "uri") {
          Some(uri) => uris.push(uri)
          None => ()
        }
      }
    _ => ()
  }
  uris
}

///|
fn result_location_ranges(result : @json.Json) -> Array[(Int32, Int32)] {
  let ranges : Array[(Int32, Int32)] = []
  match result {
    @json.Json::Array(items) =>
      for item in items {
        let range = field(Some(item), "range")
        let start = field(range, "start")
        let end = field(range, "end")
        let line = int_field(start, "line").unwrap_or(-1)
        let character = int_field(start, "character").unwrap_or(-1)
        let end_character = int_field(end, "character").unwrap_or(-1)
        ranges.push((line * 10000 + character, line * 10000 + end_character))
      }
    _ => ()
  }
  ranges
}

///|
test "protocol workspace navigation tracks disk changes and editor ownership" {
  let root = join_path(
    @env.get_env_var("TEMP").unwrap_or("."),
    "julia-syntax-protocol-\{protocol_test_nonce()}",
  )
  @fs.remove_dir(root) catch {
    _ => ()
  }
  @fs.create_dir(root) catch {
    _ => ()
  }
  let a_path = join_path(root, "a.jl")
  let b_path = join_path(root, "b.jl")
  let original_a = "function protocol_name(x)\n  return x\nend\n"
  let original_b = "answer = protocol_name(1)\n"
  @fs.write_string_to_file(a_path, original_a) catch {
    _ => ()
  }
  @fs.write_string_to_file(b_path, original_b) catch {
    _ => ()
  }
  let a_uri = path_to_file_uri(a_path)
  let b_uri = path_to_file_uri(b_path)
  let server = LanguageServer::new()
  let initialized = test_request(
    server,
    1,
    "initialize",
    object([
      (
        "workspaceFolders",
        @json.Json::array([
          object([("uri", json_string(path_to_file_uri(root)))]),
        ]),
      ),
    ]),
  )
  assert_true(field(Some(initialized), "capabilities") is Some(_))
  ignore(test_notification(server, "initialized", object([])))
  assert_true(server.workspace_documents.contains(a_uri))
  let b_doc = server.workspace_documents.get(b_uri).unwrap()
  let target = identifier_reference_at(b_doc, 11)
  assert_true(target is Some(_))
  ignore(refresh_workspace_index(server))
  assert_eq(server.index.definitions_named("protocol_name").length(), 1)

  let definition = test_request(
    server,
    2,
    "textDocument/definition",
    text_document_position(b_uri, 0, 11),
  )
  let uris = result_location_uris(definition)
  assert_eq(uris, [a_uri])
  let ranges = result_location_ranges(definition)
  // The selection range covers the function name itself: `protocol_name`
  // occupies characters [9, 22) of `function protocol_name(x)`.
  assert_eq(ranges, [(9, 22)])
  let outline = test_request(
    server,
    7,
    "textDocument/documentSymbol",
    object([("textDocument", object([("uri", json_string(a_uri))]))]),
  )
  match outline {
    @json.Json::Array(items) => assert_eq(items.length(), 1)
    _ => fail("expected workspace document symbols")
  }

  let references = test_request(
    server,
    3,
    "textDocument/references",
    object([
      ("textDocument", object([("uri", json_string(a_uri))])),
      ("position", position_json({ line: 0, character: 10, })),
      ("context", object([("includeDeclaration", json_number(0))])),
    ]),
  )
  let reference_uris = result_location_uris(references)
  assert_true(reference_uris.contains(a_uri) == false)
  assert_true(reference_uris.contains(b_uri))

  // Open the disk-backed file with unsaved contents. A watched-file event must
  // not overwrite those editor buffers.
  let edited_a = "function editor_name(x)\n  return x\nend\n"
  let opened = test_notification(
    server,
    "textDocument/didOpen",
    object([
      (
        "textDocument",
        object([
          ("uri", json_string(a_uri)),
          ("languageId", json_string("julia")),
          ("version", json_number(7)),
          ("text", json_string(edited_a)),
        ]),
      ),
    ]),
  )
  assert_eq(opened.length(), 1)
  @fs.write_string_to_file(a_path, original_a) catch {
    _ => ()
  }
  ignore(
    test_notification(
      server,
      "workspace/didChangeWatchedFiles",
      object([
        (
          "changes",
          @json.Json::array([
            object([("uri", json_string(a_uri)), ("type", json_number(2))]),
          ]),
        ),
      ]),
    ),
  )
  assert_eq(server.documents.get(a_uri).unwrap().text, edited_a)

  // Closing a disk-backed editor restores the on-disk version, not the unsaved
  // buffer.
  ignore(
    test_notification(
      server,
      "textDocument/didClose",
      object([("textDocument", object([("uri", json_string(a_uri))]))]),
    ),
  )
  assert_false(server.documents.contains(a_uri))
  assert_eq(server.workspace_documents.get(a_uri).unwrap().text, original_a)

  // A scratch document outside the workspace disappears completely on close.
  let scratch_uri = "file:///scratch-protocol.jl"
  ignore(
    test_notification(
      server,
      "textDocument/didOpen",
      object([
        (
          "textDocument",
          object([
            ("uri", json_string(scratch_uri)),
            ("version", json_number(1)),
            ("text", json_string("function scratch_name\nend\n")),
          ]),
        ),
      ]),
    ),
  )
  assert_true(server.workspace_documents.contains(scratch_uri))
  ignore(
    test_notification(
      server,
      "textDocument/didClose",
      object([("textDocument", object([("uri", json_string(scratch_uri))]))]),
    ),
  )
  assert_false(server.workspace_documents.contains(scratch_uri))
  assert_eq(server.index.definitions_named("scratch_name").length(), 0)

  // Deleting a workspace file removes its definitions and references.
  @fs.remove_file(b_path) catch {
    _ => ()
  }
  ignore(
    test_notification(
      server,
      "workspace/didChangeWatchedFiles",
      object([
        (
          "changes",
          @json.Json::array([
            object([("uri", json_string(b_uri)), ("type", json_number(3))]),
          ]),
        ),
      ]),
    ),
  )
  assert_false(server.workspace_documents.contains(b_uri))
  assert_eq(server.index.references_named("protocol_name").length(), 1)

  @fs.remove_file(a_path) catch {
    _ => ()
  }
  @fs.remove_file(b_path) catch {
    _ => ()
  }
  let cache_dir = symbol_cache_directory(root)
  for name in (@fs.read_dir(cache_dir) catch { _ => [] }) {
    @fs.remove_file(join_path(cache_dir, name.to_string())) catch {
      _ => ()
    }
  }
  @fs.remove_dir(cache_dir) catch {
    _ => ()
  }
  @fs.remove_dir(join_path(root, ".julia-syntax")) catch {
    _ => ()
  }
  @fs.remove_dir(root) catch {
    _ => ()
  }
}

///|
let protocol_counter : Ref[Int32] = Ref(0)

///|
fn protocol_test_nonce() -> String {
  protocol_counter.val += 1
  protocol_counter.val.to_string()
}
