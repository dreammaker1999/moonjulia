///|
pub struct LanguageServer {
  documents : Map[String, Document]
  mut shutdown_requested : Bool
  mut lint_enabled : Bool
}

///|
pub fn LanguageServer::new() -> LanguageServer {
  { documents: {}, shutdown_requested: false, lint_enabled: true, }
}

///|
pub fn LanguageServer::handle_json(
  self : LanguageServer,
  message : @json.Json,
) -> Array[@json.Json] {
  let id = field(Some(message), "id")
  let method = string_field(Some(message), "method").unwrap_or("")
  let params = field(Some(message), "params")
  if method == "exit" {
    self.shutdown_requested = true
    return []
  }
  if method == "shutdown" {
    return [response_result(id, @json.Json::null())]
  }
  if method == "initialize" {
    let capabilities = object([
      ("textDocumentSync", json_number(2)),
      (
        "workspace",
        object([
          (
            "workspaceFolders",
            object([
              ("supported", @json.Json::boolean(true)),
              ("changeNotifications", @json.Json::boolean(true)),
            ]),
          ),
        ]),
      ),
      ("documentFormattingProvider", @json.Json::boolean(true)),
      ("documentRangeFormattingProvider", @json.Json::boolean(true)),
      ("documentSymbolProvider", @json.Json::boolean(true)),
      ("workspaceSymbolProvider", @json.Json::boolean(true)),
      (
        "completionProvider",
        object([
          (
            "triggerCharacters",
            @json.Json::array([json_string("."), json_string("\\")]),
          ),
        ]),
      ),
      ("hoverProvider", @json.Json::boolean(true)),
      ("definitionProvider", @json.Json::boolean(true)),
      ("referencesProvider", @json.Json::boolean(true)),
      (
        "renameProvider",
        object([("prepareProvider", @json.Json::boolean(false))]),
      ),
      ("foldingRangeProvider", @json.Json::boolean(true)),
      ("selectionRangeProvider", @json.Json::boolean(true)),
      ("documentLinkProvider", @json.Json::null()),
      ("semanticTokensProvider", @json.Json::null()),
    ])
    let result = object([
      ("capabilities", capabilities),
      (
        "serverInfo",
        object([
          ("name", json_string("julia-syntax-lsp")),
          ("version", json_string("0.1.0")),
        ]),
      ),
    ])
    return [response_result(id, result)]
  }
  if method == "initialized" {
    return []
  }
  if method == "workspace/didChangeConfiguration" {
    let settings = field(params, "settings")
    let root = if field(settings, "juliaToolchain") is Some(_) {
      field(settings, "juliaToolchain")
    } else {
      settings
    }
    match field(field(root, "lint"), "enabled") {
      Some(value) => self.lint_enabled = value == @json.Json::boolean(true)
      None => ()
    }
    let notifications : Array[@json.Json] = []
    for _, doc in self.documents {
      notifications.push(
        publish_diagnostics(doc, lint_enabled=self.lint_enabled),
      )
    }
    return notifications
  }
  if method == "textDocument/didOpen" {
    let doc_params = field(params, "textDocument")
    let uri = string_field(doc_params, "uri").unwrap_or("")
    let text = string_field(doc_params, "text").unwrap_or("")
    let version = int_field(doc_params, "version").unwrap_or(1)
    let doc = { uri, text, version, }
    self.documents.set(uri, doc)
    return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
  }
  if method == "textDocument/didChange" {
    let doc_id = field(params, "textDocument")
    let uri = string_field(doc_id, "uri").unwrap_or("")
    let version = int_field(doc_id, "version").unwrap_or(1)
    let changes = array_field(params, "contentChanges")
    let mut text = match self.documents.get(uri) {
      Some(doc) => doc.text
      None => ""
    }
    for change in changes {
      match field(Some(change), "range") {
        Some(range_json) => {
          let map = source_map(text)
          let start = lsp_position(field(Some(range_json), "start"))
          let end = lsp_position(field(Some(range_json), "end"))
          let start_offset = map.offset(start)
          let end_offset = map.offset(end)
          let replacement = string_field(Some(change), "text").unwrap_or("")
          text = replace_range(
            text,
            { start: start_offset, end: end_offset, },
            replacement,
          )
        }
        None => text = string_field(Some(change), "text").unwrap_or(text)
      }
    }
    let doc = { uri, text, version, }
    self.documents.set(uri, doc)
    return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
  }
  if method == "textDocument/didSave" {
    let uri = string_field(field(params, "textDocument"), "uri").unwrap_or("")
    match self.documents.get(uri) {
      Some(doc) =>
        return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
      None => ()
    }
    return []
  }
  if method == "textDocument/didClose" {
    let uri = string_field(field(params, "textDocument"), "uri").unwrap_or("")
    self.documents.remove(uri)
    return [
      notification(
        "textDocument/publishDiagnostics",
        object([
          ("uri", json_string(uri)),
          ("diagnostics", @json.Json::array([])),
        ]),
      ),
    ]
  }
  if method == "textDocument/formatting" ||
    method == "textDocument/rangeFormatting" {
    let uri = string_field(field(params, "textDocument"), "uri").unwrap_or("")
    match self.documents.get(uri) {
      Some(doc) => {
        let formatted = format_source(doc.text)
        let map = source_map(doc.text)
        let full_range = { start: 0, end: @utf8.encode(doc.text).length(), }
        let edit = object([
          ("range", range_json(map, full_range)),
          ("newText", json_string(formatted)),
        ])
        return [response_result(id, @json.Json::array([edit]))]
      }
      None => return [response_result(id, @json.Json::array([]))]
    }
  }
  if method == "textDocument/documentSymbol" {
    let uri = string_field(field(params, "textDocument"), "uri").unwrap_or("")
    match self.documents.get(uri) {
      Some(doc) => return [response_result(id, document_symbols(doc))]
      None => ()
    }
  }
  if method == "workspace/symbol" {
    let query = string_field(params, "query").unwrap_or("")
    let symbols : Array[@json.Json] = []
    for uri, doc in self.documents {
      match document_symbols(doc) {
        @json.Json::Array(items) =>
          for item in items {
            let name = string_field(Some(item), "name").unwrap_or("")
            if query.is_empty() || name.has_prefix(query) {
              let location = object([
                ("uri", json_string(uri)),
                (
                  "range",
                  field(Some(item), "selectionRange").unwrap_or(
                    @json.Json::null(),
                  ),
                ),
              ])
              symbols.push(
                object([
                  ("name", json_string(name)),
                  ("kind", field(Some(item), "kind").unwrap_or(json_number(12))),
                  ("location", location),
                ]),
              )
            }
          }
        _ => ()
      }
    }
    return [response_result(id, @json.Json::array(symbols))]
  }
  let position = lsp_position(field(params, "position"))
  let uri = string_field(field(params, "textDocument"), "uri").unwrap_or("")
  let doc = self.documents.get(uri)
  let offset = match doc {
    Some(doc) => source_map(doc.text).offset(position)
    None => 0
  }
  if method == "textDocument/completion" {
    match doc {
      Some(doc) => return [response_result(id, completion_items(doc, offset))]
      None => ()
    }
  }
  if method == "textDocument/hover" {
    match doc {
      Some(doc) =>
        return [
          response_result(
            id,
            hover_result(doc, offset).unwrap_or(@json.Json::null()),
          ),
        ]
      None => ()
    }
  }
  if method == "textDocument/references" {
    match doc {
      Some(doc) => {
        let include = match
          field(field(params, "context"), "includeDeclaration") {
          Some(value) => value == @json.Json::boolean(true)
          None => false
        }
        return [
          response_result(id, references_in_document(uri, doc, offset, include)),
        ]
      }
      None => ()
    }
  }
  if method == "textDocument/definition" {
    match doc {
      Some(doc) => {
        let locations = references_in_document(uri, doc, offset, true)
        match locations {
          @json.Json::Array(items) =>
            if items.is_empty() {
              return [response_result(id, @json.Json::null())]
            }
          _ => ()
        }
        return [response_result(id, locations)]
      }
      None => ()
    }
  }
  if method == "textDocument/rename" {
    match doc {
      Some(doc) => {
        let new_name = string_field(params, "newName").unwrap_or("")
        let target = identifier_at(doc.text, offset)
        match target {
          Some(_) => {
            let locations = references_in_document(uri, doc, offset, true)
            let edits : Array[@json.Json] = []
            match locations {
              @json.Json::Array(items) =>
                for location in items {
                  let range = field(Some(location), "range").unwrap_or(
                    @json.Json::null(),
                  )
                  edits.push(
                    object([
                      ("range", range),
                      ("newText", json_string(new_name)),
                    ]),
                  )
                }
              _ => ()
            }
            let changes : Map[String, @json.Json] = {}
            changes.set(uri, @json.Json::array(edits))
            return [
              response_result(
                id,
                object([("changes", @json.Json::object(changes))]),
              ),
            ]
          }
          None => ()
        }
      }
      None => ()
    }
  }
  if id is Some(_) {
    return [response_error(id, -32601, "method not found: " + method)]
  }
  []
}

///|
fn lsp_position(value : @json.Json?) -> TextPosition {
  {
    line: int_field(value, "line").unwrap_or(0),
    character: int_field(value, "character").unwrap_or(0),
  }
}
