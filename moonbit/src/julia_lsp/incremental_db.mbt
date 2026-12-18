///|
/// Edit generation is the revision input for the memoized analysis graph.
/// CSTs contain mutable lexer state and stay in Document's parse cache; this
/// layer memoizes semantic products and tracks dependencies by URI without
/// retaining and comparing another copy of the full source text.
#derive(Eq)
priv struct AnalysisInput {
  parse_generation : Int32
}

///|
priv struct AnalysisDb {
  db : @ripple.Database
  documents : @ripple.Input[String, AnalysisInput]
  parsed_results : Map[String, Ref[ParsedDocument?]]
  parse_generations : Map[String, Int32]
  lint_query : @ripple.Query[String, Array[@julia_lint.Finding]]
  symbols_query : @ripple.Query[String, DocumentSymbols]
  lint_computes : Map[String, Int32]
  symbol_computes : Map[String, Int32]
}

///|
fn AnalysisDb::new() -> AnalysisDb {
  let db = @ripple.Database::new()
  let documents : @ripple.Input[String, AnalysisInput] = db.input()
  documents.register(db.runtime())
  let parsed_results : Map[String, Ref[ParsedDocument?]] = Map([])
  let parse_generations : Map[String, Int32] = Map([])
  let lint_computes : Map[String, Int32] = Map([])
  let symbol_computes : Map[String, Int32] = Map([])
  let lint_query = db.query(fn(rt, uri) {
    // Record the document input dependency. Downstream workspace queries can
    // depend on this query without reading every document themselves.
    ignore(documents.get(rt, uri))
    lint_computes.set(uri, lint_computes.get(uri).unwrap_or(0) + 1)
    match parsed_results.get(uri) {
      Some(result) =>
        match result.val {
          Some(parsed) =>
            match parsed.root {
              Some(root) => @julia_lint.lint_tree(parsed.text, root)
              None => []
            }
          None => []
        }
      None => []
    }
  })
  lint_query.register(db.runtime())
  let symbols_query = db.query(fn(rt, uri) {
    ignore(documents.get(rt, uri))
    symbol_computes.set(uri, symbol_computes.get(uri).unwrap_or(0) + 1)
    match parsed_results.get(uri) {
      Some(result) =>
        match result.val {
          Some(parsed) =>
            match parsed.root {
              Some(root) => index_syntax_symbols(parsed.text, root)
              None => { definitions: [], references: [], }
            }
          None => { definitions: [], references: [], }
        }
      None => { definitions: [], references: [], }
    }
  })
  symbols_query.register(db.runtime())
  {
    db,
    documents,
    parsed_results,
    parse_generations,
    lint_query,
    symbols_query,
    lint_computes,
    symbol_computes,
  }
}

///|
fn AnalysisDb::register(self : AnalysisDb, uri : String) -> Unit {
  if !self.parsed_results.contains(uri) {
    self.parsed_results.set(uri, Ref(None))
  }
}

///|
fn AnalysisDb::store_parsed(self : AnalysisDb, doc : Document) -> Unit {
  self.register(doc.uri)
  match self.parsed_results.get(doc.uri) {
    Some(result) => result.val = doc.cached_parse
    None => ()
  }
}

///|
fn AnalysisDb::set_parsed(self : AnalysisDb, doc : Document) -> Unit {
  self.store_parsed(doc)
  let generation = self.parse_generations.get(doc.uri).unwrap_or(0) + 1
  self.parse_generations.set(doc.uri, generation)
  ignore(
    self.documents.set(self.db.runtime(), doc.uri, {
      parse_generation: generation,
    }),
  )
}

///|
fn AnalysisDb::release_parsed(self : AnalysisDb, uri : String) -> Unit {
  match self.parsed_results.get(uri) {
    Some(result) => result.val = None
    None => ()
  }
}

///|
fn AnalysisDb::lint(
  self : AnalysisDb,
  doc : Document,
) -> Array[@julia_lint.Finding] {
  ignore(doc.parsed())
  self.store_parsed(doc)
  self.lint_query.fetch(self.db.runtime(), doc.uri)
}

///|
fn AnalysisDb::symbols(self : AnalysisDb, doc : Document) -> DocumentSymbols {
  match doc.persisted_symbols {
    Some(symbols) => return symbols
    None => ()
  }
  ignore(doc.parsed())
  self.store_parsed(doc)
  self.symbols_query.fetch(self.db.runtime(), doc.uri)
}

///|
/// Used by the whitebox tests to assert that analysis results are cached.
#warnings("-unused_value")
fn AnalysisDb::compute_count(self : AnalysisDb, uri : String) -> Int32 {
  self.lint_computes.get(uri).unwrap_or(0)
}

///|
/// Used by the whitebox tests to assert that analysis results are cached.
#warnings("-unused_value")
fn AnalysisDb::symbol_count(self : AnalysisDb, uri : String) -> Int32 {
  self.symbol_computes.get(uri).unwrap_or(0)
}
