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
  let doc = make_document(uri, text, 1, analysis=server.analysis)
  server.documents.set(uri, doc)
  server.workspace_documents.set(uri, doc)
  doc
}

///|
fn byte_offset_for_test(text : String, needle : String, from : Int32) -> Int32 {
  let bytes = @utf8.encode(text)
  let target = @utf8.encode(needle)
  let mut start = from
  while start + target.length() <= bytes.length() {
    let mut equal = true
    for i in 0..<target.length() {
      if bytes[start + i] != target[i] {
        equal = false
        break
      }
    }
    if equal {
      return start
    }
    start += 1
  }
  -1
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
  let definitions = first.analysis.symbols(first).definitions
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
test "CST outline and references exclude strings and comments" {
  let server = test_server()
  let text = "# phantom\nfunction visible(x)\n  println(\"phantom\")\n  return visible\nend\n"
  let doc = open_test_document(server, "file:///symbols.jl", text)
  let symbols = doc.analysis.symbols(doc)
  assert_eq(symbols.definitions.length(), 1)
  assert_eq(symbols.definitions[0].name, "visible")
  let names = symbols.references.map(fn(reference) { reference.name })
  assert_true(names.contains("visible"))
  assert_false(names.contains("phantom"))
  let first_count = doc.analysis.symbol_count(doc.uri)
  ignore(doc.analysis.symbols(doc))
  assert_eq(doc.analysis.symbol_count(doc.uri), first_count)

  let target = byte_offset_for_test(text, "visible", 10)
  let json = references_named_in_document(doc.uri, doc, "visible", target, true)
  match json {
    @json.Json::Array(items) => assert_eq(items.length(), 2)
    _ => fail("expected reference locations")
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

///|
test "@enum declarations are indexed with docstring and hover signature" {
  let server = test_server()
  let text = "\"\"\"    ErrorKind\n\n错误类型枚举。\n\"\"\"\n@enum ErrorKind begin\n    Tag\n    Custom\nend\n"
  let doc = open_test_document(server, "file:///enum.jl", text)
  let definitions = doc.analysis.symbols(doc).definitions
  assert_eq(definitions.length(), 1)
  assert_eq(definitions[0].name, "ErrorKind")
  assert_true(definitions[0].signature.contains("@enum ErrorKind"))
  assert_true(
    definitions[0].documentation.unwrap_or("").contains("错误类型枚举"),
  )
  // The enum name must be an indexed reference so references/rename work.
  let names = doc.analysis.symbols(doc).references.map(fn(r) { r.name })
  assert_true(names.contains("ErrorKind"))
  // Hover resolves through the workspace index to the enum signature + doc.
  let offset = byte_offset_for_test(text, "@enum ErrorKind", 0) + 6
  let messages = server.handle_json(
    object([
      ("jsonrpc", json_string("2.0")),
      ("id", json_number(3)),
      ("method", json_string("textDocument/hover")),
      (
        "params",
        object([
          ("textDocument", object([("uri", json_string("file:///enum.jl"))])),
          ("position", position_json(doc.map.position(offset))),
        ]),
      ),
    ]),
  )
  let result = response_result_json(messages)
  let contents = field(Some(result), "contents").unwrap_or(@json.Json::null())
  let hover_text = string_field(Some(contents), "value").unwrap_or("")
  assert_true(hover_text.contains("@enum ErrorKind"))
  assert_true(hover_text.contains("错误类型枚举"))
}

///|
test "struct with supertype indexes its name, docstring and selection" {
  let server = test_server()
  let text = "\"\"\"\nDetailed error info.\n\"\"\"\nstruct VerboseError <: ParseError\n    kind::Symbol\n    VerboseError(kind::Symbol) = new(kind)\nend\n"
  let doc = open_test_document(server, "file:///verbose.jl", text)
  let definitions = doc.analysis.symbols(doc).definitions
  // The struct type itself (kind Struct) must be indexed, not only its inner
  // constructors. `struct Foo <: Bar` nests the name in an operator node.
  let struct_defs = definitions.filter(fn(d) {
    d.name == "VerboseError" && d.kind == Struct
  })
  assert_eq(struct_defs.length(), 1)
  let type_def = struct_defs[0]
  assert_true(
    type_def.documentation.unwrap_or("").contains("Detailed error info"),
  )
  // selection must cover the type name, not the whole `<:` header.
  let name_start = byte_offset_for_test(text, "VerboseError <:", 0)
  assert_eq(type_def.selection_start, name_start)
  assert_eq(type_def.selection_end, name_start + "VerboseError".length())
}

///|
/// A qualified method definition `function Base.show(...)` must be indexed
/// under the method name `show`, not the module qualifier `Base`. Otherwise
/// every `Base.xxx` method collapses onto the key `Base` and hover on `show`
/// falls through to the "no index" message.
test "qualified method definition indexes the method name and hover resolves it" {
  let server = test_server()
  let text = "function Base.show(io::IO, err::VerboseError)\n    print(io, err)\nend\n"
  let doc = open_test_document(server, "file:///baseshow.jl", text)
  let definitions = doc.analysis.symbols(doc).definitions
  let fn_defs = definitions.filter(fn(d) { d.kind == Function })
  assert_eq(fn_defs.length(), 1)
  let def = fn_defs[0]
  assert_eq(def.name, "show")
  assert_true(def.signature.contains("Base.show"))
  assert_true(def.signature.has_suffix(")"))
  // selection must cover the method name `show`, not the module `Base`.
  let show_start = byte_offset_for_test(text, "show", 0)
  assert_eq(def.selection_start, show_start)
  assert_eq(def.selection_end, show_start + "show".length())
  // Hover on `show` resolves to the workspace definition, not the fallback.
  let messages = server.handle_json(
    object([
      ("jsonrpc", json_string("2.0")),
      ("id", json_number(4)),
      ("method", json_string("textDocument/hover")),
      (
        "params",
        object([
          (
            "textDocument",
            object([("uri", json_string("file:///baseshow.jl"))]),
          ),
          ("position", position_json(doc.map.position(show_start))),
        ]),
      ),
    ]),
  )
  let result = response_result_json(messages)
  let contents = field(Some(result), "contents").unwrap_or(@json.Json::null())
  let hover_text = string_field(Some(contents), "value").unwrap_or("")
  assert_true(hover_text.contains("Base.show"))
  assert_false(hover_text.contains("No indexed definition found"))
}

///|
/// format_source must normalize CRLF to a single LF, never a double blank line.
test "format_source normalizes CRLF without inserting blank lines" {
  let text = "function foo(x)\r\n    y = x + 1   \r\n    return y\r\nend\r\n"
  let formatted = format_source(text)
  assert_eq(formatted, "function foo(x)\n    y = x + 1\n    return y\nend\n")
  assert_false(formatted.contains("\n\n"))
  assert_false(formatted.contains("\r"))
}

///|
/// The token-based formatter indents blocks, spaces operators/commas and keeps
/// comments on their own lines.
test "format_source indents blocks and spaces tokens" {
  let text = "function foo(x,y)\n# a comment\n  z=x+y\n  if z>0\n   return z\n  else\n    return -z\n  end\nend\n"
  let expected = "function foo(x, y)\n    # a comment\n    z = x + y\n    if z > 0\n        return z\n    else\n        return -z\n    end\nend\n"
  assert_eq(format_source(text), expected)
}

///|
/// Formatting is idempotent: formatting an already formatted document is a
/// no-op. This is required so save-time formatting cannot drift.
test "format_source is idempotent" {
  let text = "function foo(x)\n    y = x + 1\n    if y > 0\n        return y\n    end\nend\n"
  let once = format_source(text)
  assert_eq(format_source(once), once)
}

///|
/// The formatter works from tokens, so incomplete code still formats without
/// throwing and without mangling the tokens that are present.
test "format_source handles incomplete code" {
  let text = "function f(x\n    y = x + 1\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("function f(x"))
  assert_true(formatted.contains("y = x + 1"))
  assert_false(formatted.contains("\r"))
}

///|
/// Strings and comments must be preserved byte-for-byte, including a `#`
/// inside a string literal (which is not a comment).
test "format_source preserves strings and inline hashes" {
  let text = "x = \"a # b\"\ny = [1,2,3] # trailing\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("\"a # b\""))
  assert_true(formatted.contains("y = [1, 2, 3]"))
  assert_true(formatted.contains("# trailing"))
}

///|
/// String interpolation and nested strings must be preserved verbatim: the
/// formatter merges each string literal into one token using its raw source.
test "format_source preserves interpolation and nested strings" {
  let text = "x = \"hi $name!\"\ny = \"sum=$(a+b)\"\nz = \"a $(f(\"b\")) c\"\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("\"hi $name!\""))
  assert_true(formatted.contains("\"sum=$(a+b)\""))
  assert_true(formatted.contains("\"a $(f(\"b\")) c\""))
  assert_false(formatted.contains("$ name"))
}

///|
/// Char literals and transpose both use `'`; keep them distinct.
test "format_source handles char literals, transpose and ternary" {
  let text = "c='a'\ny=x'\nt=x>0?x:-x\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("c = 'a'"))
  assert_true(formatted.contains("y = x'"))
  assert_true(formatted.contains("x > 0 ? x : -x"))
}

///|
/// A `for` inside a comprehension is closed by `]`, not `end`. It must not be
/// counted as a block opener, otherwise the safety indent check is unbalanced
/// and the whole document falls back to the unformatted source.
test "format_source handles comprehension for without falling back" {
  let text = "function f(xs)\n  ys=[x+1 for x in xs]\n  return ys\nend\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("[x + 1 for x in xs]"))
  // Block indentation must actually be applied (i.e. no fallback).
  assert_true(formatted.contains("    ys = [x + 1 for x in xs]"))
  assert_false(formatted == text)
}

///|
/// Compound assignments and indexing must not gain spaces: the tokenizer
/// splits `*=`/`+=` into two tokens and `a[i]` into three; naive spacing would
/// produce `x * = 2` (invalid) and `a [i]` (wrong style).
test "format_source keeps compound assignment, unary bang and indexing tight" {
  let text = "function f(a, x)\n  x*=2\n  y=!isempty(a)\n  z=a[1:3]\n  return x\nend\n"
  let formatted = format_source(text)
  assert_true(formatted.contains("x *= 2"))
  assert_false(formatted.contains("x * = 2"))
  assert_true(formatted.contains("!isempty(a)"))
  assert_true(formatted.contains("a[1:3]"))
  assert_false(formatted.contains("a [1:3]"))
}

///|
/// The callee-name helper must keep plain functions, curly type parameters and
/// quoted operators indexing under their method name, not a qualifier or type.
test "callee name handles curly and quoted-operator signatures" {
  let server = test_server()
  let text = "function f{T}(x::T)\nend\nfunction Base.:+(a, b)\nend\n"
  let doc = open_test_document(server, "file:///callee.jl", text)
  let names = doc.analysis.symbols(doc).definitions.map(fn(d) { d.name })
  assert_true(names.contains("f"))
  assert_true(names.contains("+"))
  assert_false(names.contains("Base"))
  assert_false(names.contains("T"))
}
