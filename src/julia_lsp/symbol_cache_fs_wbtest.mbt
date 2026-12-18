///|
test "native workspace scan persists and reloads content symbols" {
  let root = join_path(
    @env.get_env_var("TEMP").unwrap_or("."),
    "julia-syntax-cache-test-\{env_test_nonce()}",
  )
  let source_path = join_path(root, "sample.jl")
  let text = "function persistent_name(x)\n  return x\nend\n"
  let hash = source_content_hash(text)
  @fs.remove_file(source_path) catch {
    _ => ()
  }
  @fs.remove_file(join_path(symbol_cache_directory(root), hash + ".json")) catch {
    _ => ()
  }
  match shared_symbol_cache_directory() {
    Some(directory) =>
      @fs.remove_file(join_path(directory, hash + ".json")) catch {
        _ => ()
      }
    None => ()
  }
  @fs.remove_dir(symbol_cache_directory(root)) catch {
    _ => ()
  }
  @fs.remove_dir(join_path(root, ".julia-syntax")) catch {
    _ => ()
  }
  @fs.create_dir(root) catch {
    _ => ()
  }
  @fs.write_string_to_file(source_path, text) catch {
    _ => ()
  }
  let uri = path_to_file_uri(source_path)

  let first = LanguageServer::new()
  let first_report = load_workspace_roots(first, [path_to_file_uri(root)])
  assert_true(first_report.files_loaded >= 1)
  let loaded = first.workspace_documents.get(uri).unwrap()
  assert_eq(first.analysis.symbols(loaded).definitions.length(), 1)
  assert_eq(first.analysis.symbol_count(uri), 1)
  ignore(refresh_workspace_index(first))
  assert_eq(first.index.definitions_named("persistent_name").length(), 1)

  let second = LanguageServer::new()
  let second_report = load_workspace_roots(second, [path_to_file_uri(root)])
  assert_true(second_report.files_loaded >= 1)
  assert_true(second_report.cache_hits >= 1)
  let second_doc = second.workspace_documents.get(uri).unwrap()
  ignore(second.analysis.symbols(second_doc))
  assert_eq(second.analysis.symbol_count(uri), 0)
  ignore(refresh_workspace_index(second))
  assert_eq(second.index.definitions_named("persistent_name").length(), 1)

  // A different project has no local shard for this source hash and must be
  // able to reuse the user-wide content-addressed snapshot.
  let other_root = root + "-other-project"
  let other_path = join_path(other_root, "copy.jl")
  @fs.create_dir(other_root) catch {
    _ => ()
  }
  @fs.write_string_to_file(other_path, text) catch {
    _ => ()
  }
  let third = LanguageServer::new()
  let third_report = load_workspace_roots(third, [path_to_file_uri(other_root)])
  assert_true(third_report.cache_hits >= 1)
  let third_uri = path_to_file_uri(other_path)
  let third_doc = third.workspace_documents.get(third_uri).unwrap()
  ignore(third.analysis.symbols(third_doc))
  assert_eq(third.analysis.symbol_count(third_uri), 0)
  @fs.remove_file(other_path) catch {
    _ => ()
  }
  @fs.remove_dir(other_root) catch {
    _ => ()
  }

  second_doc.replace(9, 24, "renamed", 2)
  assert_true(second_doc.persisted_symbols is None)
  let edited = second.analysis.symbols(second_doc)
  assert_true(edited.definitions.any(fn(d) { d.name == "renamed" }))

  @fs.remove_file(source_path) catch {
    _ => ()
  }
  @fs.remove_file(join_path(symbol_cache_directory(root), hash + ".json")) catch {
    _ => ()
  }
  match shared_symbol_cache_directory() {
    Some(directory) =>
      @fs.remove_file(join_path(directory, hash + ".json")) catch {
        _ => ()
      }
    None => ()
  }
  @fs.remove_dir(symbol_cache_directory(root)) catch {
    _ => ()
  }
  @fs.remove_dir(join_path(root, ".julia-syntax")) catch {
    _ => ()
  }
  @fs.remove_dir(root) catch {
    _ => ()
  }
}

///|
let fs_test_counter : Ref[Int32] = Ref(0)

///|
fn env_test_nonce() -> String {
  fs_test_counter.val += 1
  fs_test_counter.val.to_string()
}
