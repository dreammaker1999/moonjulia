///|
/// Native-only discovery tests for Manifest path entries and malformed cache
/// recovery. The Manifest support is intentionally limited to local `path =`
/// lines, not full TOML/package-graph resolution.
test "workspace follows manifest local paths and rejects corrupt shards" {
  let nonce = env_test_nonce()
  let temp = @env.get_env_var("TEMP").unwrap_or(".")
  let root = join_path(temp, "julia-syntax-manifest-\{nonce}")
  let dependency = join_path(temp, "julia-syntax-manifest-dep-\{nonce}")
  @fs.create_dir(root) catch {
    _ => ()
  }
  @fs.create_dir(dependency) catch {
    _ => ()
  }
  let manifest = "[[deps.LocalPkg]]\n" +
    "path = \"../julia-syntax-manifest-dep-\{nonce}\"\n"
  @fs.write_string_to_file(join_path(root, "Manifest.toml"), manifest) catch {
    _ => ()
  }
  let dep_source = join_path(dependency, "LocalPkg.jl")
  @fs.write_string_to_file(
    dep_source, "function manifest_local_symbol(x)\n  return x\nend\n",
  ) catch {
    _ => ()
  }
  let server = LanguageServer::new()
  let report = load_workspace_roots(server, [path_to_file_uri(root)])
  let dep_uri = path_to_file_uri(dep_source)
  assert_true(server.workspace_documents.contains(dep_uri))
  ignore(refresh_workspace_index(server))
  assert_eq(server.index.definitions_named("manifest_local_symbol").length(), 1)
  assert_true(report.files_loaded >= 1)

  let text = "function corrupt_cache_symbol\nend\n"
  let hash = source_content_hash(text)
  let cache_dir = symbol_cache_directory(root)
  match shared_symbol_cache_directory() {
    Some(directory) =>
      @fs.remove_file(join_path(directory, hash + ".json")) catch {
        _ => ()
      }
    None => ()
  }
  let cache_path = join_path(cache_dir, hash + ".json")
  @fs.create_dir(join_path(root, ".julia-syntax")) catch {
    _ => ()
  }
  @fs.create_dir(cache_dir) catch {
    _ => ()
  }
  @fs.write_string_to_file(cache_path, "{not valid json") catch {
    _ => ()
  }
  assert_true(
    read_cached_symbols(root, hash, @utf8.encode(text).length()) is None,
  )
  @fs.write_string_to_file(
    cache_path,
    symbols_to_json(text + "\n# different source", {
      definitions: [],
      references: [],
    }).stringify(),
  ) catch {
    _ => ()
  }
  // A structurally valid shard with a different source hash is also rejected.
  assert_true(
    read_cached_symbols(root, hash, @utf8.encode(text).length()) is None,
  )

  @fs.remove_file(dep_source) catch {
    _ => ()
  }
  @fs.remove_file(join_path(root, "Manifest.toml")) catch {
    _ => ()
  }
  @fs.remove_file(cache_path) catch {
    _ => ()
  }
  @fs.remove_dir(cache_dir) catch {
    _ => ()
  }
  @fs.remove_dir(join_path(root, ".julia-syntax")) catch {
    _ => ()
  }
  @fs.remove_dir(dependency) catch {
    _ => ()
  }
  @fs.remove_dir(root) catch {
    _ => ()
  }
}
