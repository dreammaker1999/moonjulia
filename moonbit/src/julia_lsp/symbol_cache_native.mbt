///|
/// Native content-addressed symbol cache. Failure to create/read/write a
/// snapshot is always a cache miss, never an LSP error.
fn symbol_cache_directory(root : String) -> String {
  join_path(join_path(root, ".julia-syntax"), symbol_cache_dir_name())
}

///|
fn read_cached_symbols(
  root : String,
  hash : String,
  source_length : Int32,
) -> DocumentSymbols? {
  let cached = read_symbol_cache_file(
    join_path(symbol_cache_directory(root), hash + ".json"),
    hash,
    source_length,
  )
  match cached {
    Some(_) => cached
    None =>
      match shared_symbol_cache_directory() {
        Some(directory) =>
          read_symbol_cache_file(
            join_path(directory, hash + ".json"),
            hash,
            source_length,
          )
        None => None
      }
  }
}

///|
fn read_symbol_cache_file(
  path : String,
  hash : String,
  source_length : Int32,
) -> DocumentSymbols? {
  if !@fs.path_exists(path) {
    return None
  }
  let text = @fs.read_file_to_string(path) catch { _ => return None }
  let json = @json.parse(text) catch { _ => return None }
  symbols_from_json(json, hash, source_length)
}

///|
/// User-wide content-addressed shards make identical source text reusable by
/// different checkouts and projects. JULIA_SYNTAX_CACHE_DIR is an explicit
/// test/embedder override; otherwise the platform cache convention is used.
fn shared_symbol_cache_directory() -> String? {
  match @env.get_env_var("JULIA_SYNTAX_CACHE_DIR") {
    Some(path) if !path.is_empty() => Some(path)
    _ =>
      match @env.get_env_var("LOCALAPPDATA") {
        Some(path) if !path.is_empty() =>
          Some(
            join_path(join_path(path, "julia-syntax"), symbol_cache_dir_name()),
          )
        _ =>
          match @env.get_env_var("XDG_CACHE_HOME") {
            Some(path) if !path.is_empty() =>
              Some(
                join_path(
                  join_path(path, "julia-syntax"),
                  symbol_cache_dir_name(),
                ),
              )
            _ =>
              match @env.get_env_var("HOME") {
                Some(path) if !path.is_empty() =>
                  Some(
                    join_path(
                      join_path(join_path(path, ".cache"), "julia-syntax"),
                      symbol_cache_dir_name(),
                    ),
                  )
                _ => None
              }
          }
      }
  }
}

///|
fn write_cached_symbols(
  root : String,
  hash : String,
  text : String,
  symbols : DocumentSymbols,
) -> Unit {
  let encoded = symbols_to_json(text, symbols).stringify()
  write_symbol_cache_file(symbol_cache_directory(root), hash, encoded)
  match shared_symbol_cache_directory() {
    Some(directory) => write_symbol_cache_file(directory, hash, encoded)
    None => ()
  }
}

///|
fn write_symbol_cache_file(
  directory : String,
  hash : String,
  encoded : String,
) -> Unit {
  match directory.parent_directory() {
    Some(parent) if !@fs.path_exists(parent) =>
      @fs.create_dir(parent) catch {
        _ => return
      }
    _ => ()
  }
  if !@fs.path_exists(directory) {
    @fs.create_dir(directory) catch {
      _ => return
    }
  }
  @fs.write_string_to_file(join_path(directory, hash + ".json"), encoded) catch {
    _ => ()
  }
}

///|
fn String::parent_directory(self : String) -> String? {
  let normalized = self.replace_all(old="\\", new="/")
  let trimmed = normalized.trim_end(chars="/").to_owned()
  let n = trimmed.length()
  let mut i = n - 1
  while i >= 0 {
    if trimmed[i] == '/' {
      if i > 0 {
        return Some(trimmed[0:i].to_owned())
      }
      return None
    }
    i -= 1
  }
  None
}
