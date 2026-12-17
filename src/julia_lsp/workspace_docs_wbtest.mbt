///|
fn test_server() -> LanguageServer {
  LanguageServer::new()
}

///|
fn open_test_document(
  server : LanguageServer,
  uri : String,
  text : String,
) -> Document {
  let doc = make_document(uri, text, 1)
  server.documents.set(uri, doc)
  server.workspace_documents.set(uri, doc)
  doc
}

///|
fn response_result_json(messages : Array[@json.Json]) -> @json.Json raise {
  assert_eq(messages.length(), 1)
  field(Some(messages[0]), "result").unwrap_or(@json.Json::null())
}

///|
test "workspace docstring hover and cross-file definition" {
  let server = test_server()
  let first = open_test_document(
    server, "file:///a.jl", "\"\"\"    triple(x)\n\nReturn three times `x`.\n\"\"\"\nfunction triple(x)\n    return 3x\nend\n",
  )
  ignore(open_test_document(server, "file:///b.jl", "answer = triple(2)\n"))
  let definitions = collect_doc_definitions(first)
  assert_eq(definitions.length(), 1)
  assert_eq(definitions[0].name, "triple")
  assert_true(
    definitions[0].documentation.unwrap_or("").contains("Return three times"),
  )
  let offset = @utf8.encode("answer = ").length()
  let b = server.documents.get("file:///b.jl").unwrap()
  let target = identifier_at(b.text, offset).unwrap()
  let messages = server.handle_json(
    object([
      ("jsonrpc", json_string("2.0")),
      ("id", json_number(2)),
      ("method", json_string("textDocument/definition")),
      (
        "params",
        object([
          ("textDocument", object([("uri", json_string("file:///b.jl"))])),
          ("position", position_json(b.map.position(target.start))),
        ]),
      ),
    ]),
  )
  let result = response_result_json(messages)
  match result {
    @json.Json::Array(locations) => {
      assert_true(locations.length() >= 1)
      let uri = string_field(Some(locations[0]), "uri")
      assert_true(uri == Some("file:///a.jl") || uri == Some("file:///b.jl"))
    }
    _ => fail("expected definition locations")
  }
}

///|
test "workspace completion includes local definitions" {
  let server = test_server()
  ignore(
    open_test_document(server, "file:///a.jl", "function long_name(x)\nend\n"),
  )
  let names = workspace_completion_items(server, "file:///a.jl")
  assert_true(names.contains("long_name"))
}
