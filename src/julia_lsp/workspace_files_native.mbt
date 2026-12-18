///|
/// Native workspace enumeration. All filesystem failures are non-fatal: the
/// LSP remains usable with explicitly opened documents when a root cannot be
/// read or the file budget is reached.
fn load_workspace_roots(
  server : LanguageServer,
  roots : Array[String],
) -> WorkspaceLoadReport {
  let report : WorkspaceLoadReport = {
    roots: [],
    files_loaded: 0,
    files_skipped: 0,
    cache_hits: 0,
    cache_misses: 0,
  }
  let cache_root = if roots.is_empty() {
    ""
  } else {
    match file_uri_to_path(roots[0]) {
      Some(path) => path
      None => ""
    }
  }
  let queue : Array[String] = []
  for uri in roots {
    match file_uri_to_path(uri) {
      Some(path) => {
        queue.push(path)
        report.roots.push(uri)
      }
      None => ()
    }
  }
  let visited_dirs : Map[String, Bool] = Map([])
  let visited_files : Map[String, Bool] = Map([])
  let max_files = 4000
  let max_file_bytes = 2L * 1024L * 1024L
  while !queue.is_empty() && report.files_loaded < max_files {
    let path = queue.pop().unwrap()
    if visited_dirs.contains(path) || visited_files.contains(path) {
      continue
    }
    let is_dir = @fs.is_dir(path) catch { _ => false }
    if is_dir {
      visited_dirs.set(path, true)
      if skipped_directory(path) {
        continue
      }
      collect_manifest_paths(path, queue)
      let entries = @fs.read_dir(path) catch { _ => [] }
      for name in entries {
        if name == "." || name == ".." {
          continue
        }
        queue.push(join_path(path, name.to_string()))
      }
      continue
    }
    visited_files.set(path, true)
    if !path.has_suffix(".jl") {
      continue
    }
    let size = @fs.file_size(path) catch { _ => -1L }
    if size < 0L || size > max_file_bytes {
      report.files_skipped += 1
      continue
    }
    let uri = path_to_file_uri(path)
    if server.workspace_documents.contains(uri) {
      report.cache_hits += 1
      continue
    }
    let text = @fs.read_file_to_string(path) catch {
      _ => {
        report.files_skipped += 1
        continue
      }
    }
    let hash = source_content_hash(text)
    let cached = if cache_root.is_empty() {
      None
    } else {
      read_cached_symbols(cache_root, hash, @utf8.encode(text).length())
    }
    let doc = make_document(uri, text, 0, analysis=server.analysis)
    server.workspace_documents.set(uri, doc)
    match cached {
      Some(symbols) => {
        doc.persisted_symbols = Some(symbols)
        server.index.update(uri, symbols)
        report.cache_hits += 1
      }
      None => {
        if !cache_root.is_empty() {
          write_cached_symbols(
            cache_root,
            hash,
            text,
            doc.analysis.symbols(doc),
          )
        }
        report.cache_misses += 1
      }
    }
    report.files_loaded += 1
  }
  report
}

///|
fn skipped_directory(path : String) -> Bool {
  let normalized = path.replace_all(old="\\", new="/")
  let name = normalized.split("/").last().unwrap_or("")
  name == ".git" ||
  name == "_build" ||
  name == "node_modules" ||
  name == ".mooncakes" ||
  name == "target" ||
  name == "depot"
}

///|
fn collect_manifest_paths(root : String, roots : Array[String]) -> Unit {
  let manifest = join_path(root, "Manifest.toml")
  if !@fs.path_exists(manifest) {
    return
  }
  let text = @fs.read_file_to_string(manifest) catch { _ => return }
  for line in text.split("\n") {
    let trimmed = line.trim()
    if !trimmed.has_prefix("path") || !trimmed.contains("=") {
      continue
    }
    let eq = trimmed.find("=").unwrap_or(0)
    let key = trimmed[0:eq].trim()
    if key != "path" {
      continue
    }
    let value = trimmed[eq + 1:].trim()
    if value.length() >= 2 && value.has_prefix("\"") && value.has_suffix("\"") {
      let relative = value[1:value.length() - 1].to_owned()
      if relative.contains("://") {
        continue
      }
      let candidate = if is_absolute_path(relative) {
        relative
      } else {
        join_path(root, relative)
      }
      if @fs.path_exists(candidate) {
        roots.push(candidate)
      }
    }
  }
}

///|
fn is_absolute_path(path : String) -> Bool {
  path.has_prefix("/") ||
  (path.length() >= 3 && path[1] == ':' && (path[2] == '\\' || path[2] == '/'))
}
