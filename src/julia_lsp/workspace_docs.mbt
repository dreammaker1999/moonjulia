///|
/// Workspace documentation index. This follows JuliaWorkspaces' split between
/// local binding/method information and external SymbolServer stores: local
/// definitions and docstrings are indexed from CST, while unknown Base/Core
/// names keep the conservative built-in documentation path in features.mbt.
priv struct DocDefinition {
  name : String
  signature : String
  documentation : String?
  start : Int32
  end : Int32
}

///|
fn collect_doc_definitions(doc : Document) -> Array[DocDefinition] {
  let parsed = doc.parsed()
  let root = match parsed.root {
    Some(root) => root
    None => return []
  }
  let definitions : Array[DocDefinition] = []
  walk_docs(root, None, fn(node, parent) {
    let kind = node.kind()
    if kind == @julia_syntax.k_function || kind == @julia_syntax.k_macro {
      let kids = children_node(node)
      if !kids.is_empty() {
        let signature = kids[0]
        let name = definition_name(doc.text, signature)
        if !name.is_empty() {
          definitions.push({
            name,
            signature: source_slice(doc.text, signature),
            documentation: attached_docstring(doc.text, parent),
            start: node_start(signature),
            end: node_end(signature),
          })
        }
      }
    } else if kind == @julia_syntax.k_struct ||
      kind == @julia_syntax.k_module ||
      kind == @julia_syntax.k_baremodule {
      let name = simple_declaration_name(doc.text, node)
      if !name.is_empty() {
        definitions.push({
          name,
          signature: source_slice(doc.text, node),
          documentation: attached_docstring(doc.text, parent),
          start: node_start(node),
          end: node_end(node),
        })
      }
    }
  })
  definitions
}

///|
fn walk_docs(
  node : @julia_syntax.SyntaxNode,
  parent : @julia_syntax.SyntaxNode?,
  visit : (@julia_syntax.SyntaxNode, @julia_syntax.SyntaxNode?) -> Unit,
) -> Unit {
  visit(node, parent)
  for child in children_node(node) {
    walk_docs(child, Some(node), visit)
  }
}

///|
fn node_start(node : @julia_syntax.SyntaxNode) -> Int32 {
  let kids = children_node(node)
  if kids.is_empty() {
    node.start()
  } else {
    node_start(kids[0])
  }
}

///|
fn node_end(node : @julia_syntax.SyntaxNode) -> Int32 {
  let kids = children_node(node)
  if kids.is_empty() {
    node.start() + node.span()
  } else {
    node_end(kids[kids.length() - 1])
  }
}

///|
fn children_node(
  node : @julia_syntax.SyntaxNode,
) -> Array[@julia_syntax.SyntaxNode] {
  match node.children() {
    Some(kids) => kids
    None => []
  }
}

///|
fn source_slice(text : String, node : @julia_syntax.SyntaxNode) -> String {
  let bytes = @utf8.encode(text)
  let start = node_start(node)
  let end = node_end(node)
  @utf8.decode_lossy(bytes[start:end])
}

///|
fn definition_name(text : String, node : @julia_syntax.SyntaxNode) -> String {
  let mut current = node
  let mut depth = 0
  while depth < 8 {
    if current.is_leaf() && @julia_syntax.is_identifier_kind(current.kind()) {
      let value = source_slice(text, current)
      // The last identifier in `Base.foo` / parametric signatures is the name.
      if current.kind() != @julia_syntax.k_identifier || !value.has_prefix("@") {
        return value
      }
    }
    let kids = children_node(current)
    if kids.is_empty() {
      break
    }
    current = kids[0]
    depth += 1
  }
  ""
}

///|
fn simple_declaration_name(
  text : String,
  node : @julia_syntax.SyntaxNode,
) -> String {
  for child in children_node(node) {
    if child.is_leaf() && @julia_syntax.is_identifier_kind(child.kind()) {
      return source_slice(text, child)
    }
    if child.kind() == @julia_syntax.k_curly {
      for nested in children_node(child) {
        if nested.is_leaf() && @julia_syntax.is_identifier_kind(nested.kind()) {
          return source_slice(text, nested)
        }
      }
    }
  }
  ""
}

///|
fn attached_docstring(
  text : String,
  parent : @julia_syntax.SyntaxNode?,
) -> String? {
  let parent = match parent {
    Some(parent) if parent.kind() == @julia_syntax.k_doc => parent
    _ => return None
  }
  let kids = children_node(parent)
  if kids.length() < 2 {
    return None
  }
  // The doc node's first retained child is the string literal; the second is
  // the declaration. Use its raw source span, which includes the delimiters.
  let literal = kids[0]
  let start = literal.start()
  let end = start + literal.span()
  let bytes = @utf8.encode(text)
  let raw = @utf8.decode_lossy(bytes[start:end]).trim()
  if raw.has_prefix("\"\"\"") && raw.has_suffix("\"\"\"") {
    Some(unescape_doc_text(raw[3:raw.length() - 3].trim()))
  } else if raw.has_prefix("\"") && raw.has_suffix("\"") {
    Some(unescape_doc_text(raw[1:raw.length() - 1]))
  } else {
    None
  }
}

///|
fn unescape_doc_text(text : StringView) -> String {
  // Static docstrings are shown as Markdown. Decode the two common Julia
  // escapes without evaluating the string or running Julia code.
  text.replace(old="\\\"", new="\"").replace(old="\\n", new="\n").to_owned()
}

///|
fn find_workspace_definition(
  server : LanguageServer,
  _uri : String,
  name : String,
) -> DocDefinition? {
  let matches : Array[DocDefinition] = []
  for (_, doc) in server.workspace_documents {
    for definition in collect_doc_definitions(doc) {
      // Duplicate method overloads are useful for signature help, but a plain
      // hover/definition must not choose one arbitrarily.
      if definition.name == name {
        matches.push(definition)
      }
    }
  }
  if matches.is_empty() {
    return None
  }
  // Prefer a documented overload; otherwise the first method is a useful
  // signature summary. Full overload resolution belongs to the workspace index
  // and is intentionally not guessed here.
  let mut selected = matches[0]
  for definition in matches {
    if definition.documentation is Some(_) {
      selected = definition
      break
    }
  }
  Some(selected)
}

///|
fn definition_hover_json(definition : DocDefinition) -> @json.Json {
  let signature = "```julia\n" + definition.signature + "\n```"
  let value = match definition.documentation {
    Some(doc) => signature + "\n\n" + doc
    None => signature
  }
  object([
    (
      "contents",
      object([("kind", json_string("markdown")), ("value", json_string(value))]),
    ),
  ])
}

///|
fn workspace_completion_items(
  server : LanguageServer,
  uri : String,
) -> Array[String] {
  let names : Array[String] = []
  let add = fn(definitions : Array[DocDefinition]) {
    for definition in definitions {
      if !names.contains(definition.name) {
        names.push(definition.name)
      }
    }
  }
  match server.documents.get(uri) {
    Some(doc) => add(collect_doc_definitions(doc))
    None => ()
  }
  for (_, doc) in server.workspace_documents {
    add(collect_doc_definitions(doc))
  }
  names
}

///|
fn workspace_signatures(
  server : LanguageServer,
  uri : String,
  name : String,
) -> Array[String] {
  let signatures : Array[String] = []
  let add = fn(definitions : Array[DocDefinition]) {
    for definition in definitions {
      if definition.name == name && !signatures.contains(definition.signature) {
        signatures.push(definition.signature)
      }
    }
  }
  match server.documents.get(uri) {
    Some(doc) => add(collect_doc_definitions(doc))
    None => ()
  }
  for (_, doc) in server.workspace_documents {
    add(collect_doc_definitions(doc))
  }
  signatures
}

///|
fn merge_location_json(
  kw_local : @json.Json,
  workspace : Array[@json.Json],
) -> @json.Json {
  let items : Array[@json.Json] = []
  let add = fn(item : @json.Json) {
    let key = item.stringify()
    if !items.any(fn(existing) { existing.stringify() == key }) {
      items.push(item)
    }
  }
  match kw_local {
    @json.Json::Array(locations) =>
      for item in locations {
        add(item)
      }
    _ => ()
  }
  for item in workspace {
    add(item)
  }
  @json.Json::array(items)
}

///|
fn workspace_signature_help(
  server : LanguageServer,
  uri : String,
  doc : Document,
  offset : Int32,
) -> @json.Json? {
  let bytes = doc.map.bytes
  let mut open = offset - 1
  let mut depth = 0
  while open >= 0 {
    let b = bytes[open].to_int()
    if b == 41 {
      depth += 1
    } else if b == 40 {
      if depth == 0 {
        break
      }
      depth -= 1
    }
    open -= 1
  }
  if open < 0 {
    return None
  }
  let mut name_end = open
  while name_end > 0 &&
        (
          bytes[name_end - 1].to_int() == 32 ||
          bytes[name_end - 1].to_int() == 9
        ) {
    name_end -= 1
  }
  let name_range = identifier_at_bytes(bytes, name_end)
  let name = match name_range {
    Some(range) if range.end == name_end =>
      @utf8.decode_lossy(bytes[range.start:range.end])
    _ => return None
  }
  let signatures = workspace_signatures(server, uri, name)
  if signatures.is_empty() {
    return None
  }
  let mut commas = 0
  let mut i = open + 1
  let mut paren_depth = 0
  while i < offset {
    let b = bytes[i].to_int()
    if b == 40 || b == 91 || b == 123 {
      paren_depth += 1
    } else if b == 41 || b == 93 || b == 125 {
      paren_depth -= 1
    } else if b == 44 && paren_depth == 0 {
      commas += 1
    }
    i += 1
  }
  let active = Int32::max(0, commas)
  let infos = signatures.map(fn(signature) {
    let parameters : Array[@json.Json] = []
    object([
      ("label", json_string(signature)),
      ("parameters", @json.Json::array(parameters)),
    ])
  })
  Some(
    object([
      ("signatures", @json.Json::array(infos)),
      ("activeSignature", json_number(0)),
      ("activeParameter", json_number(active)),
    ]),
  )
}

///|
fn workspace_definition_locations(
  server : LanguageServer,
  _uri : String,
  name : String,
) -> Array[@json.Json] {
  let locations : Array[@json.Json] = []
  let add = fn(definitions : Array[DocDefinition], definition_uri : String) {
    for definition in definitions {
      if definition.name == name {
        match server.workspace_documents.get(definition_uri) {
          Some(doc) =>
            locations.push(
              location_json(definition_uri, doc.map, {
                start: definition.start,
                end: definition.end,
              }),
            )
          None => ()
        }
      }
    }
  }
  for definition_uri, doc in server.workspace_documents {
    add(collect_doc_definitions(doc), definition_uri)
  }
  locations
}
