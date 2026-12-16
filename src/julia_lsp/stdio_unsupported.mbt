///|
/// WASM/JS embedders use the structured `LanguageServer::handle_json` API.
/// The blocking stdio transport is only available in the native CLI.
fn stdin_read_some() -> Bytes? {
  None
}

///|
fn stdout_write_all(_bytes : Bytes) -> Unit {
  ()
}
