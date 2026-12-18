///|
/// JSON persistence for syntax symbol shards. The cache is content-addressed
/// and versioned by the extractor format; it never stores runtime bindings or
/// macro expansions as authoritative facts. Callers must still validate the
/// source hash and ranges before using a loaded value.
///
/// Bump this whenever the extraction structure changes (fields, ranges, or
/// selection semantics). A bump invalidates every shard written by an older
/// extractor, so a stale shard can never be mixed into a freshly computed
/// index. The on-disk directory name is derived from this value via
/// `symbol_cache_dir_name`, so the JSON `format` field and the directory can
/// never drift apart again.
let symbol_cache_format = 3

///|
/// Single source of truth for the versioned on-disk cache directory. Keeping
/// this derived from `symbol_cache_format` means one version bump invalidates
/// both the JSON payload and the directory holding it.
#warnings("-unused_value")
fn symbol_cache_dir_name() -> String {
  "symbols-v\{symbol_cache_format}"
}

///|
fn source_content_hash(text : String) -> String {
  @crypto.bytes_to_hex_string(@crypto.sha256(@utf8.encode(text)))
}

///|
#warnings("-unused_value")
fn symbols_to_json(text : String, symbols : DocumentSymbols) -> @json.Json {
  let definitions = symbols.definitions.map(fn(definition) {
    object([
      ("name", json_string(definition.name)),
      ("kind", json_number(definition.kind.to_int())),
      ("signature", json_string(definition.signature)),
      (
        "documentation",
        match definition.documentation {
          Some(value) => json_string(value)
          None => @json.Json::null()
        },
      ),
      ("start", json_number(definition.start)),
      ("end", json_number(definition.end)),
      ("selectionStart", json_number(definition.selection_start)),
      ("selectionEnd", json_number(definition.selection_end)),
    ])
  })
  let references = symbols.references.map(fn(reference) {
    object([
      ("name", json_string(reference.name)),
      ("start", json_number(reference.start)),
      ("end", json_number(reference.end)),
      ("definition", @json.Json::boolean(reference.is_definition)),
    ])
  })
  object([
    ("format", json_number(symbol_cache_format)),
    ("hash", json_string(source_content_hash(text))),
    ("definitions", @json.Json::array(definitions)),
    ("references", @json.Json::array(references)),
  ])
}

///|
#warnings("-unused_value")
fn symbols_from_json(
  json : @json.Json,
  expected_hash : String,
  source_length : Int32,
) -> DocumentSymbols? {
  let format = int_field(Some(json), "format").unwrap_or(-1)
  let hash = string_field(Some(json), "hash").unwrap_or("")
  if format != symbol_cache_format || hash != expected_hash {
    return None
  }
  let definitions : Array[DocDefinition] = []
  let references : Array[SymbolReference] = []
  match field(Some(json), "definitions") {
    Some(@json.Json::Array(items)) =>
      for item in items {
        let name = string_field(Some(item), "name").unwrap_or("")
        let kind = symbol_kind_from_int(
          int_field(Some(item), "kind").unwrap_or(-1),
        )
        let signature = string_field(Some(item), "signature").unwrap_or("")
        let documentation = match field(Some(item), "documentation") {
          Some(@json.Json::String(value)) => Some(value)
          _ => None
        }
        let start = int_field(Some(item), "start").unwrap_or(-1)
        let end = int_field(Some(item), "end").unwrap_or(-1)
        let selection_start = int_field(Some(item), "selectionStart").unwrap_or(
          -1,
        )
        let selection_end = int_field(Some(item), "selectionEnd").unwrap_or(-1)
        if name.is_empty() ||
          kind is None ||
          !valid_range(start, end, source_length) ||
          !valid_range(selection_start, selection_end, source_length) {
          return None
        }
        definitions.push({
          name,
          kind: kind.unwrap(),
          signature,
          documentation,
          start,
          end,
          selection_start,
          selection_end,
        })
      }
    _ => return None
  }
  match field(Some(json), "references") {
    Some(@json.Json::Array(items)) =>
      for item in items {
        let name = string_field(Some(item), "name").unwrap_or("")
        let start = int_field(Some(item), "start").unwrap_or(-1)
        let end = int_field(Some(item), "end").unwrap_or(-1)
        if name.is_empty() || !valid_range(start, end, source_length) {
          return None
        }
        let is_definition = field(Some(item), "definition") ==
          Some(@json.Json::boolean(true))
        references.push({ name, start, end, is_definition, })
      }
    _ => return None
  }
  Some({ definitions, references, })
}

///|
fn valid_range(start : Int32, end : Int32, source_length : Int32) -> Bool {
  start >= 0 && start < end && end <= source_length
}

///|
fn symbol_kind_to_int(kind : SymbolKind) -> Int32 {
  match kind {
    Function => 0
    Macro => 1
    Struct => 2
    Module => 3
    Variable => 4
  }
}

///|
fn symbol_kind_from_int(value : Int32) -> SymbolKind? {
  match value {
    0 => Some(Function)
    1 => Some(Macro)
    2 => Some(Struct)
    3 => Some(Module)
    4 => Some(Variable)
    _ => None
  }
}
