///|
/// JSON-RPC/LSP 的小型传输与 JSON 构造工具。协议层不依赖 stdio，便于单测。
pub fn encode_message(payload : @json.Json) -> Bytes {
  let body = @utf8.encode(payload.stringify())
  let header = "Content-Length: \{body.length()}\r\n\r\n"
  @utf8.encode(header) + body
}

///|
pub fn split_header(buffer : Bytes) -> (Int32, Int32)? {
  let mut i = 0
  while i + 3 < buffer.length() {
    if buffer[i] == 13 &&
      buffer[i + 1] == 10 &&
      buffer[i + 2] == 13 &&
      buffer[i + 3] == 10 {
      let header = @utf8.decode_lossy(buffer[0:i])
      let mut length = -1
      for line in header.split("\r\n") {
        if line.to_owned().trim().has_prefix("Content-Length:") {
          let value = line.to_owned()
          let colon = value.find(":").unwrap_or(0)
          length = @string.parse_int(
            value[colon + 1:].to_owned().trim().to_owned(),
          ) catch {
            _ => -1
          }
        }
      }
      if length >= 0 {
        return Some((i + 4, length))
      }
      return None
    }
    i += 1
  }
  None
}

///|
fn json_string(value : String) -> @json.Json {
  @json.Json::string(value)
}

///|
fn json_number(value : Int32) -> @json.Json {
  @json.Json::number(value.to_double(), repr=value.to_string())
}

///|
fn object(fields : Array[(String, @json.Json)]) -> @json.Json {
  let map : Map[String, @json.Json] = Map([])
  for (key, value) in fields {
    map.set(key, value)
  }
  @json.Json::object(map)
}

///|
fn request_id(value : @json.Json?) -> @json.Json {
  value.unwrap_or(@json.Json::null())
}

///|
fn response_result(id : @json.Json?, result : @json.Json) -> @json.Json {
  object([
    ("jsonrpc", json_string("2.0")),
    ("id", request_id(id)),
    ("result", result),
  ])
}

///|
fn response_error(
  id : @json.Json?,
  code : Int32,
  message : String,
) -> @json.Json {
  object([
    ("jsonrpc", json_string("2.0")),
    ("id", request_id(id)),
    (
      "error",
      object([("code", json_number(code)), ("message", json_string(message))]),
    ),
  ])
}

///|
fn notification(kw_method : String, params : @json.Json) -> @json.Json {
  object([
    ("jsonrpc", json_string("2.0")),
    ("method", json_string(kw_method)),
    ("params", params),
  ])
}

///|
fn as_object(value : @json.Json?) -> Map[String, @json.Json]? {
  match value {
    Some(@json.Json::Object(obj)) => Some(obj)
    _ => None
  }
}

///|
fn field(value : @json.Json?, key : String) -> @json.Json? {
  match as_object(value) {
    Some(obj) => obj.get(key)
    None => None
  }
}

///|
fn string_field(value : @json.Json?, key : String) -> String? {
  match field(value, key) {
    Some(@json.Json::String(text)) => Some(text)
    _ => None
  }
}

///|
fn int_field(value : @json.Json?, key : String) -> Int32? {
  match field(value, key) {
    Some(@json.Json::Number(number, repr~)) =>
      match repr {
        Some(text) =>
          Some(@string.parse_int(text) catch { _ => number.to_int() })
        None => Some(number.to_int())
      }
    _ => None
  }
}

///|
fn array_field(value : @json.Json?, key : String) -> Array[@json.Json] {
  match field(value, key) {
    Some(@json.Json::Array(items)) => items
    _ => []
  }
}
