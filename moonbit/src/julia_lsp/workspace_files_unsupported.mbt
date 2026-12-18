///|
/// Browser and JS builds use documents opened by the editor; they do not get
/// ambient filesystem access or a native package-depot scan.
fn load_workspace_roots(
  _server : LanguageServer,
  roots : Array[String],
) -> WorkspaceLoadReport {
  { roots, files_loaded: 0, files_skipped: 0, cache_hits: 0, cache_misses: 0, }
}
