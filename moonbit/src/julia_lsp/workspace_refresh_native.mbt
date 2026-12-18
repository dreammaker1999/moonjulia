///|
fn reload_workspace_uri(server : LanguageServer, uri : String) -> Bool {
  let path = match file_uri_to_path(uri) {
    Some(path) => path
    None => return false
  }
  let text = @fs.read_file_to_string(path) catch {
    _ => {
      server.workspace_documents.remove(uri)
      server.index.remove(uri)
      server.analysis.release_parsed(uri)
      return false
    }
  }
  match server.workspace_documents.get(uri) {
    Some(existing) if existing.text == text => return true
    _ => ()
  }
  let doc = make_document(uri, text, 0, analysis=server.analysis)
  server.workspace_documents.set(uri, doc)
  ignore(doc.parsed())
  let symbols = doc.analysis.symbols(doc)
  server.index.update(uri, symbols)
  true
}
