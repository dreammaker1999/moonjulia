///|
pub struct LanguageServer {
  documents : Map[String, Document]
  priv analysis : AnalysisDb
  priv index : WorkspaceIndex
  priv mut pending_roots : Array[String]
  mut shutdown_requested : Bool
  mut lint_enabled : Bool
  workspace_documents : Map[String, Document]
}

///|
pub fn LanguageServer::new() -> LanguageServer {
  {
    documents: {},
    analysis: AnalysisDb::new(),
    index: WorkspaceIndex::new(),
    pending_roots: [],
    shutdown_requested: false,
    lint_enabled: true,
    workspace_documents: {},
  }
}

///|
fn LanguageServer::document(self : LanguageServer, uri : String) -> Document? {
  match self.documents.get(uri) {
    Some(doc) => Some(doc)
    None => self.workspace_documents.get(uri)
  }
}

///|
pub fn LanguageServer::handle_json(
  self : LanguageServer,
  message : @json.Json,
) -> Array[@json.Json] {
  let id = field(Some(message), "id")
  let kw_method = string_field(Some(message), "method").unwrap_or("")
  let params = field(Some(message), "params")
  if kw_method == "exit" {
    self.shutdown_requested = true
    return []
  }
  if kw_method == "shutdown" {
    return [response_result(id, @json.Json::null())]
  }
  if kw_method == "initialize" {
    self.pending_roots = workspace_root_uris(params)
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
      (
        "signatureHelpProvider",
        object([
          (
            "triggerCharacters",
            @json.Json::array([json_string("("), json_string(",")]),
          ),
        ]),
      ),
      ("codeActionProvider", @json.Json::boolean(true)),
      (
        "diagnosticProvider",
        object([
          ("identifier", json_string("julia-lint")),
          ("interFileDependencies", @json.Json::boolean(false)),
          ("workspaceDiagnostics", @json.Json::boolean(false)),
        ]),
      ),
      ("documentLinkProvider", @json.Json::null()),
      (
        "semanticTokensProvider",
        object([
          (
            "legend",
            object([
              (
                "tokenTypes",
                @json.Json::array(semantic_token_legend().map(json_string)),
              ),
              ("tokenModifiers", @json.Json::array([])),
            ]),
          ),
          ("full", @json.Json::boolean(true)),
          ("range", @json.Json::boolean(false)),
        ]),
      ),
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
  if kw_method == "initialized" {
    // The initialize params are not replayed by all clients, so roots are
    // captured there and consumed once when initialization completes.
    if !self.pending_roots.is_empty() {
      ignore(load_workspace_roots(self, self.pending_roots))
      self.pending_roots = []
    }
    return []
  }
  if kw_method == "workspace/didChangeConfiguration" {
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
  if kw_method == "textDocument/didOpen" {
    let doc_params = field(params, "textDocument")
    let uri = normalize_document_uri(
      string_field(doc_params, "uri").unwrap_or(""),
    )
    let text = string_field(doc_params, "text").unwrap_or("")
    let version = int_field(doc_params, "version").unwrap_or(1)
    let doc = make_document(uri, text, version, analysis=self.analysis)
    self.documents.set(uri, doc)
    self.workspace_documents.set(uri, doc)
    return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
  }
  if kw_method == "textDocument/didChange" {
    let doc_id = field(params, "textDocument")
    let uri = normalize_document_uri(string_field(doc_id, "uri").unwrap_or(""))
    let version = int_field(doc_id, "version").unwrap_or(1)
    let changes = array_field(params, "contentChanges")
    let doc = match self.documents.get(uri) {
      Some(doc) => doc
      None => {
        let text = string_field(field(params, "textDocument"), "text").unwrap_or(
          "",
        )
        make_document(uri, text, version, analysis=self.analysis)
      }
    }
    for change in changes {
      match field(Some(change), "range") {
        Some(range_json) => {
          let start = lsp_position(field(Some(range_json), "start"))
          let end = lsp_position(field(Some(range_json), "end"))
          let start_offset = doc.map.offset(start)
          let end_offset = doc.map.offset(end)
          let replacement = string_field(Some(change), "text").unwrap_or("")
          doc.replace(start_offset, end_offset, replacement, version)
        }
        None =>
          doc.replace_all(
            string_field(Some(change), "text").unwrap_or(doc.text),
            version,
          )
      }
    }
    doc.version = version
    if changes.length() != 1 {
      doc.cached_parse = None
      doc.diagnostics_valid = false
      doc.diagnostic_spans = []
      doc.whitespace_spans = []
    }
    self.documents.set(uri, doc)
    self.workspace_documents.set(uri, doc)
    return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
  }
  if kw_method == "workspace/didChangeWatchedFiles" {
    for change in array_field(params, "changes") {
      let uri = normalize_document_uri(
        string_field(Some(change), "uri").unwrap_or(""),
      )
      let kind = int_field(Some(change), "type").unwrap_or(0)
      if self.documents.contains(uri) {
        // Unsaved editor state wins over on-disk churn.
        continue
      }
      if kind == 3 {
        self.workspace_documents.remove(uri)
        self.index.remove(uri)
        self.analysis.release_parsed(uri)
      } else {
        ignore(reload_workspace_uri(self, uri))
      }
    }
    return []
  }
  if kw_method == "textDocument/didSave" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) =>
        return [publish_diagnostics(doc, lint_enabled=self.lint_enabled)]
      None => ()
    }
    return []
  }
  if kw_method == "textDocument/didClose" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    self.documents.remove(uri)
    if self.workspace_documents.contains(uri) {
      // A file discovered from disk remains in the workspace after its editor
      // closes. reload_workspace_uri restores the on-disk buffer; an unsaved
      // scratch document has no disk representation and must disappear.
      if !reload_workspace_uri(self, uri) {
        self.workspace_documents.remove(uri)
        self.index.remove(uri)
        self.analysis.release_parsed(uri)
      }
    } else {
      self.analysis.release_parsed(uri)
    }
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
  if kw_method == "textDocument/formatting" ||
    kw_method == "textDocument/rangeFormatting" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) => {
        let formatted = format_source(doc.text)
        let map = doc.map
        let full_range = { start: 0, end: doc.map.bytes.length(), }
        let edit = object([
          ("range", range_json(map, full_range)),
          ("newText", json_string(formatted)),
        ])
        return [response_result(id, @json.Json::array([edit]))]
      }
      None => return [response_result(id, @json.Json::array([]))]
    }
  }
  if kw_method == "textDocument/foldingRange" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) => return [response_result(id, folding_range_result(doc))]
      None => ()
    }
  }
  if kw_method == "textDocument/selectionRange" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    let positions : Array[TextPosition] = []
    for position in array_field(params, "positions") {
      positions.push(lsp_position(Some(position)))
    }
    match self.document(uri) {
      Some(doc) =>
        return [response_result(id, selection_range_result(doc, positions))]
      None => ()
    }
  }
  if kw_method == "textDocument/semanticTokens/full" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) => return [response_result(id, semantic_tokens_result(doc))]
      None => ()
    }
  }
  if kw_method == "textDocument/diagnostic" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) =>
        return [
          response_result(
            id,
            pull_diagnostics_result(doc, lint_enabled=self.lint_enabled),
          ),
        ]
      None => ()
    }
  }
  if kw_method == "textDocument/codeAction" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    let range = field(params, "range")
    let start = lsp_position(field(range, "start"))
    let end = lsp_position(field(range, "end"))
    match self.document(uri) {
      Some(doc) => {
        let source_range = {
          start: doc.map.offset(start),
          end: doc.map.offset(end),
        }
        let diagnostics = field(field(params, "context"), "diagnostics")
        return [
          response_result(
            id,
            code_action_result(doc, source_range, diagnostics),
          ),
        ]
      }
      None => ()
    }
  }
  if kw_method == "textDocument/documentSymbol" {
    let uri = normalize_document_uri(
      string_field(field(params, "textDocument"), "uri").unwrap_or(""),
    )
    match self.document(uri) {
      Some(doc) => return [response_result(id, document_symbols(doc))]
      None => ()
    }
  }
  if kw_method == "workspace/symbol" {
    let query = string_field(params, "query").unwrap_or("")
    let symbols : Array[@json.Json] = []
    let index = refresh_workspace_index(self)
    for uri, definitions in index_shards(index) {
      for definition in definitions {
        if query.is_empty() || definition.name.has_prefix(query) {
          match self.workspace_documents.get(uri) {
            Some(target_doc) => {
              let range = range_json(target_doc.map, {
                start: definition.selection_start,
                end: definition.selection_end,
              })
              let location = object([
                ("uri", json_string(uri)),
                ("range", range),
              ])
              symbols.push(
                object([
                  ("name", json_string(definition.name)),
                  ("kind", json_number(symbol_kind_lsp(definition.kind))),
                  ("location", location),
                ]),
              )
            }
            None => ()
          }
        }
      }
    }
    return [response_result(id, @json.Json::array(symbols))]
  }
  let position = lsp_position(field(params, "position"))
  let uri = normalize_document_uri(
    string_field(field(params, "textDocument"), "uri").unwrap_or(""),
  )
  let doc = self.document(uri)
  let offset = match doc {
    Some(doc) => doc.map.offset(position)
    None => 0
  }
  if kw_method == "textDocument/completion" {
    match doc {
      Some(doc) =>
        return [
          response_result(
            id,
            completion_items(
              doc,
              offset,
              workspace_names=workspace_completion_items(self, uri),
            ),
          ),
        ]
      None => ()
    }
  }
  if kw_method == "textDocument/hover" {
    match doc {
      Some(doc) => {
        let workspace_hover = match identifier_reference_at(doc, offset) {
          Some(target) =>
            find_workspace_definition(
              self,
              uri,
              @utf8.decode_lossy(doc.map.bytes[target.start:target.end]),
            )
          None => None
        }
        let result = match workspace_hover {
          Some(definition) => definition_hover_json(definition)
          None => hover_result(doc, offset).unwrap_or(@json.Json::null())
        }
        return [response_result(id, result)]
      }
      None => ()
    }
  }
  if kw_method == "textDocument/signatureHelp" {
    match doc {
      Some(doc) => {
        let builtin = signature_help_result(doc, offset)
        let result = match builtin {
          Some(result) => Some(result)
          None => workspace_signature_help(self, uri, doc, offset)
        }
        return [response_result(id, result.unwrap_or(@json.Json::null()))]
      }
      None => ()
    }
  }
  if kw_method == "textDocument/references" {
    match doc {
      Some(doc) => {
        let kw_include = match
          field(field(params, "context"), "includeDeclaration") {
          Some(value) => value == @json.Json::boolean(true)
          None => false
        }
        let kw_local = references_in_document(uri, doc, offset, kw_include)
        let target = identifier_reference_at(doc, offset)
        let name = match target {
          Some(range) =>
            @utf8.decode_lossy(doc.map.bytes[range.start:range.end])
          None => ""
        }
        let workspace : Array[@json.Json] = []
        if !name.is_empty() {
          for reference in refresh_workspace_index(self).references_named(name) {
            if reference.uri != uri && (kw_include || !reference.is_definition) {
              match self.workspace_documents.get(reference.uri) {
                Some(other_doc) =>
                  workspace.push(
                    location_json(reference.uri, other_doc.map, reference.range),
                  )
                None => ()
              }
            }
          }
        }
        return [response_result(id, merge_location_json(kw_local, workspace))]
      }
      None => ()
    }
  }
  if kw_method == "textDocument/definition" {
    match doc {
      Some(doc) => {
        let target = identifier_reference_at(doc, offset)
        let name = match target {
          Some(range) =>
            @utf8.decode_lossy(doc.map.bytes[range.start:range.end])
          None => ""
        }
        let local_locations = match target {
          Some(target) => definitions_in_document(uri, doc, name, target.start)
          None => @json.Json::array([])
        }
        let workspace_locations = if name.is_empty() {
          []
        } else {
          workspace_definition_locations(self, name)
        }
        let locations = merge_location_json(
          local_locations, workspace_locations,
        )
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
  if kw_method == "textDocument/rename" {
    match doc {
      Some(doc) => {
        let new_name = string_field(params, "newName").unwrap_or("")
        let target = identifier_reference_at(doc, offset)
        match target {
          Some(target_range) => {
            let name = @utf8.decode_lossy(
              doc.map.bytes[target_range.start:target_range.end],
            )
            let changes : Map[String, @json.Json] = Map([])
            let edits_by_uri : Map[String, Array[@json.Json]] = Map([])
            for
              reference in refresh_workspace_index(self).references_named(name) {
              let edits = edits_by_uri.get(reference.uri).unwrap_or([])
              match self.workspace_documents.get(reference.uri) {
                Some(target_doc) =>
                  edits.push(
                    object([
                      ("range", range_json(target_doc.map, reference.range)),
                      ("newText", json_string(new_name)),
                    ]),
                  )
                None => ()
              }
              edits_by_uri.set(reference.uri, edits)
            }
            for target_uri, edits in edits_by_uri {
              if !edits.is_empty() {
                changes.set(target_uri, @json.Json::array(edits))
              }
            }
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
    return [response_error(id, -32601, "method not found: " + kw_method)]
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
