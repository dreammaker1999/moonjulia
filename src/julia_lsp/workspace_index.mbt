///|
/// Per-URI workspace index. Each shard is produced by the memoized CST symbol
/// query and invalidated only when that document's parse generation changes.
/// Name lookups merge shards lazily; no AST walk is done for unrelated files.
priv struct WorkspaceIndex {
  shards : Map[String, DocumentSymbols]
}

///|
fn WorkspaceIndex::new() -> WorkspaceIndex {
  { shards: Map([]), }
}

///|
fn WorkspaceIndex::update(
  self : WorkspaceIndex,
  uri : String,
  symbols : DocumentSymbols,
) -> Unit {
  self.shards.set(uri, symbols)
}

///|
fn WorkspaceIndex::remove(self : WorkspaceIndex, uri : String) -> Unit {
  self.shards.remove(uri) |> ignore
}

///|
fn refresh_workspace_index(server : LanguageServer) -> WorkspaceIndex {
  for uri, doc in server.workspace_documents {
    server.index.update(uri, doc.analysis.symbols(doc))
  }
  let removed : Array[String] = []
  for uri, _ in server.index.shards {
    if !server.workspace_documents.contains(uri) {
      removed.push(uri)
    }
  }
  for uri in removed {
    server.index.remove(uri)
  }
  server.index
}

///|
fn WorkspaceIndex::definitions_named(
  self : WorkspaceIndex,
  name : String,
) -> Array[(String, DocDefinition)] {
  let matches : Array[(String, DocDefinition)] = []
  for uri, symbols in self.shards {
    for definition in symbols.definitions {
      if definition.name == name {
        matches.push((uri, definition))
      }
    }
  }
  matches
}

///|
fn WorkspaceIndex::references_named(
  self : WorkspaceIndex,
  name : String,
) -> Array[IndexedReference] {
  let matches : Array[IndexedReference] = []
  for uri, symbols in self.shards {
    for reference in symbols.references {
      if reference.name == name {
        matches.push({
          uri,
          range: { start: reference.start, end: reference.end, },
          is_definition: reference.is_definition,
        })
      }
    }
  }
  matches
}

///|
fn index_shards(index : WorkspaceIndex) -> Map[String, Array[DocDefinition]] {
  let result : Map[String, Array[DocDefinition]] = Map([])
  for uri, symbols in index.shards {
    result.set(uri, symbols.definitions)
  }
  result
}

///|
fn WorkspaceIndex::names(self : WorkspaceIndex) -> Array[String] {
  let names : Array[String] = []
  for _, symbols in self.shards {
    for definition in symbols.definitions {
      if !names.contains(definition.name) {
        names.push(definition.name)
      }
    }
  }
  names
}

///|
priv struct IndexedReference {
  uri : String
  range : SourceRange
  is_definition : Bool
}
