///|
fn json_object(value : @json.Json?, key : String) -> @json.Json? {
  match value {
    Some(@json.Json::Object(values)) => values.get(key)
    _ => None
  }
}

///|
fn json_int(value : @json.Json?, key : String) -> Int32? {
  match json_object(value, key) {
    Some(@json.Json::Number(number, repr~)) =>
      match repr {
        Some(text) =>
          Some(@string.parse_int(text) catch { _ => number.to_int() })
        None => Some(number.to_int())
      }
    _ => None
  }
}

///|
fn json_string(value : @json.Json?, key : String) -> String? {
  match json_object(value, key) {
    Some(@json.Json::String(text)) => Some(text)
    _ => None
  }
}

///|
fn json_array(value : @json.Json?, key : String) -> Array[@json.Json] {
  match json_object(value, key) {
    Some(@json.Json::Array(items)) => items
    _ => []
  }
}

///|
fn json_number_value(value : @json.Json) -> Int32 {
  @string.parse_int(value.stringify()) catch {
    _ => 0
  }
}

///|
fn has_fold(result : @json.Json, start : Int32, end : Int32) -> Bool {
  match result {
    @json.Json::Array(items) => {
      let mut found = false
      for item in items {
        if json_int(Some(item), "startLine") == Some(start) &&
          json_int(Some(item), "endLine") == Some(end) {
          found = true
        }
      }
      found
    }
    _ => false
  }
}

///|
fn selection_lines(result : @json.Json) -> Array[Int32] {
  let lines : Array[Int32] = []
  let first = match result {
    @json.Json::Array(items) if !items.is_empty() => items[0]
    _ => return lines
  }
  let mut current : @json.Json? = Some(first)
  while true {
    match current {
      Some(node) => {
        let range = json_object(Some(node), "range")
        let start = json_object(range, "start")
        lines.push(json_int(start, "line").unwrap_or(-1))
        current = json_object(Some(node), "parent")
      }
      None => break
    }
  }
  lines
}

///|
fn semantic_data(result : @json.Json) -> Array[Int32] {
  let values : Array[Int32] = []
  match json_object(Some(result), "data") {
    Some(@json.Json::Array(items)) =>
      for item in items {
        values.push(json_number_value(item))
      }
    _ => ()
  }
  values
}

///|
fn decoded_semantic_types(result : @json.Json) -> Array[Int32] {
  let types : Array[Int32] = []
  let data = semantic_data(result)
  let mut index = 0
  while index + 4 < data.length() {
    types.push(data[index + 3])
    index += 5
  }
  types
}

///|
test "folding ignores keywords in text and selection expands to ancestors" {
  let text =
    #|module M
    #|function f(x)
    #|    if x > 0
    #|        println("function end") # if end
    #|    end
    #|    return [
    #|        1,
    #|        2,
    #|    ]
    #|end
    #|end
  let doc = @julia_lsp.structure_document("file:///structure-test.jl", text, 1)
  let folds = @julia_lsp.folding_range_result(doc)
  assert_true(has_fold(folds, 0, 10))
  assert_true(has_fold(folds, 1, 9))
  assert_true(has_fold(folds, 2, 4))
  assert_true(has_fold(folds, 5, 8))

  let selections = @julia_lsp.selection_range_result(doc, [
    @julia_lsp.structure_text_position(2, 8),
  ])
  let lines = selection_lines(selections)
  assert_true(lines.length() >= 3)
  assert_eq(lines[0], 2)
  assert_eq(lines[lines.length() - 1], 0)
}

///|
test "semantic tokens use fixed legend and relative LSP positions" {
  let text =
    #|module M
    #|function f(x)
    #|    # comment
    #|    println("value", 42)
    #|end
    #|end
  let doc = @julia_lsp.structure_document("file:///structure-test.jl", text, 1)
  assert_eq(@julia_lsp.semantic_token_legend(), [
    "namespace", "type", "function", "variable", "keyword", "string", "number", "comment",
  ])
  let result = @julia_lsp.semantic_tokens_result(doc)
  let data = semantic_data(result)
  assert_true(!data.is_empty())
  assert_eq(data.length() % 5, 0)
  let mut index = 0
  let mut line = 0
  let mut character = 0
  while index + 4 < data.length() {
    let delta_line = data[index]
    let delta_character = data[index + 1]
    assert_true(delta_line >= 0)
    assert_true(delta_character >= 0)
    line += delta_line
    character = if delta_line == 0 {
      character + delta_character
    } else {
      delta_character
    }
    assert_true(line >= 0 && character >= 0)
    index += 5
  }
  let types = decoded_semantic_types(result)
  assert_true(types.contains(0))
  assert_true(types.contains(2))
  assert_true(types.contains(3))
  assert_true(types.contains(4))
  assert_true(types.contains(5))
  assert_true(types.contains(6))
  assert_true(types.contains(7))
}

///|
test "signature help tracks the active argument through nested calls" {
  let text = "println(length([1, 2]), \"outer\", 3)"
  let offset = "println(length([1, 2]), \"outer\", ".length()
  let doc = @julia_lsp.structure_document("file:///structure-test.jl", text, 1)
  let help = @julia_lsp.signature_help_result(doc, offset)
  match help {
    Some(result) => {
      assert_eq(json_int(Some(result), "activeSignature"), Some(0))
      assert_eq(json_int(Some(result), "activeParameter"), Some(1))
      let signatures = json_array(Some(result), "signatures")
      assert_true(!signatures.is_empty())
      let label = json_string(signatures.get(0), "label").unwrap_or("")
      assert_true(label.has_prefix("println("))
    }
    None => fail("expected println signature")
  }
  assert_true(@julia_lsp.signature_help_result(doc, 0) is None)
}

///|
test "code action turns a safe lint fix into a workspace edit" {
  let doc = @julia_lsp.structure_document(
    "file:///structure-test.jl", "if (x = 5)\nend\n", 1,
  )
  let actions = @julia_lsp.code_action_result(
    doc,
    @julia_lsp.structure_source_range(4, 9),
    None,
  )
  let items = match actions {
    @json.Json::Array(items) => items
    _ => fail("expected action array")
  }
  assert_true(!items.is_empty())
  let action = items[0]
  let preferred = json_object(Some(action), "isPreferred")
  assert_eq(preferred, Some(@json.Json::boolean(true)))
  let changes = json_object(json_object(Some(action), "edit"), "changes")
  let file_edits = match changes {
    Some(@json.Json::Object(values)) =>
      match values.get("file:///structure-test.jl") {
        Some(@json.Json::Array(values)) => values
        _ => []
      }
    _ => []
  }
  assert_true(!file_edits.is_empty())
  assert_eq(json_string(file_edits.get(0), "newText"), Some("=="))
}

///|
test "pull diagnostics returns a full report without a notification envelope" {
  let doc = @julia_lsp.structure_document(
    "file:///structure-test.jl", "x == nothing\n", 1,
  )
  let report = @julia_lsp.pull_diagnostics_result(doc)
  assert_eq(json_string(Some(report), "kind"), Some("full"))
  let items = json_array(Some(report), "items")
  assert_true(!items.is_empty())
  assert_true(json_object(Some(report), "jsonrpc") is None)
  assert_true(json_object(Some(report), "method") is None)
}
