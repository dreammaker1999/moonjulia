///|
pub fn run_stdio_server(server : LanguageServer) -> Unit {
  let mut pending : Bytes = Bytes::make(0, 0)
  while !server.shutdown_requested {
    let header_end = find_header_end(pending)
    let (body_start, length) = match header_end {
      Some(value) => value
      None => {
        match stdin_read_some() {
          Some(chunk) => pending = pending + chunk
          None => return
        }
        continue
      }
    }
    if pending.length() < body_start + length {
      match stdin_read_some() {
        Some(chunk) => pending = pending + chunk
        None => return
      }
      continue
    }
    let body = @utf8.decode_lossy(pending[body_start:body_start + length])
    pending = pending[body_start + length:pending.length()].to_bytes()
    let parsed = Some(@json.parse(body)) catch { _ => None }
    let message = match parsed {
      Some(message) => message
      None => continue
    }
    for response in server.handle_json(message) {
      stdout_write_all(encode_message(response))
    }
  }
}

///|
fn find_header_end(buffer : Bytes) -> (Int32, Int32)? {
  match split_header(buffer) {
    Some(value) => Some(value)
    None => None
  }
}
