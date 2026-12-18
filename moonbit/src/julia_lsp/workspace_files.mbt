///|
/// Platform-independent workspace file loading. Implementations enumerate
/// local files on native and return no roots on platforms without filesystem
/// access. The resulting documents use the same CST/symbol pipeline as open
/// editors, so cache entries never bypass parser validation.
/// The load statistics are consumed by the native cache tests.
#warnings("-unused_field")
priv struct WorkspaceLoadReport {
  roots : Array[String]
  mut files_loaded : Int32
  mut files_skipped : Int32
  mut cache_hits : Int32
  mut cache_misses : Int32
}

///|
fn workspace_root_uris(params : @json.Json?) -> Array[String] {
  let roots : Array[String] = []
  match field(params, "workspaceFolders") {
    Some(@json.Json::Array(folders)) =>
      for folder in folders {
        match string_field(Some(folder), "uri") {
          Some(uri) if uri.has_prefix("file://") => roots.push(uri)
          _ => ()
        }
      }
    _ => ()
  }
  if roots.is_empty() {
    match string_field(params, "rootUri") {
      Some(uri) if uri.has_prefix("file://") => roots.push(uri)
      _ => ()
    }
  }
  if roots.is_empty() {
    match string_field(params, "rootPath") {
      Some(path) if !path.is_empty() => roots.push(path_to_file_uri(path))
      _ => ()
    }
  }
  roots
}

///|
fn path_to_file_uri(path : String) -> String {
  let mut normalized = normalize_filesystem_path(path)
  if !normalized.has_prefix("/") && !normalized.has_prefix("file:") {
    normalized = "/" + normalized
  }
  "file://" + encode_uri_path(normalized)
}

///|
fn encode_uri_path(path : String) -> String {
  let bytes = @utf8.encode(path)
  let output : Array[Byte] = []
  let hex = [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]
  for b in bytes {
    let code = b.to_int()
    let safe = (code >= 48 && code <= 57) ||
      (code >= 65 && code <= 90) ||
      (code >= 97 && code <= 122) ||
      code == 47 ||
      code == 58 ||
      code == 45 ||
      code == 95 ||
      code == 46 ||
      code == 126
    if safe {
      output.push(b)
    } else {
      output.push(37)
      output.push(hex[code >> 4].to_byte())
      output.push(hex[code & 15].to_byte())
    }
  }
  @utf8.decode_lossy(Bytes::from_array(output))
}

///|
#cfg(target="native")
fn join_path(base : String, name : String) -> String {
  let separator = if base.contains("\\") { "\\" } else { "/" }
  let joined = if base.has_suffix("\\") || base.has_suffix("/") {
    base + name
  } else {
    base + separator + name
  }
  normalize_filesystem_path(joined)
}

///|
/// Lexically collapse "." and ".." for discovered paths. This is deliberately
/// independent of the current directory: workspace roots and Manifest entries
/// are absolute. Prefixes (Windows drive and UNC roots) are preserved.
fn normalize_filesystem_path(path : String) -> String {
  let normalized = path.replace_all(old="\\", new="/")
  let drive_rooted = normalized.length() >= 3 &&
    normalized[1] == ':' &&
    normalized[2] == '/'
  let absolute = normalized.has_prefix("/") || drive_rooted
  let prefix = if normalized.length() >= 2 && normalized[1] == ':' {
    normalized[0:2].to_owned()
  } else if normalized.has_prefix("//") {
    "//"
  } else {
    ""
  }
  let body = if prefix.length() == 2 && prefix[1] == ':' {
    normalized[2:].to_owned()
  } else if prefix == "//" {
    normalized[2:].to_owned()
  } else {
    normalized
  }
  let parts : Array[String] = []
  for part in body.split("/") {
    let segment = part.to_owned()
    if segment.is_empty() || segment == "." {
      continue
    }
    if segment == ".." &&
      !parts.is_empty() &&
      parts.last().unwrap_or("") != ".." {
      parts.pop() |> ignore
    } else if segment != ".." || prefix.is_empty() {
      parts.push(segment)
    }
  }
  let mut result = prefix
  if absolute && !result.has_prefix("/") {
    result += "/"
  } else if prefix == "//" {
    result = "//"
  }
  result += parts.join("/")
  if result.is_empty() {
    "."
  } else {
    result
  }
}

///|
fn normalize_document_uri(uri : String) -> String {
  match file_uri_to_path(uri) {
    Some(path) => path_to_file_uri(path)
    None => uri
  }
}

///|
fn file_uri_to_path(uri : String) -> String? {
  if !uri.has_prefix("file://") {
    return None
  }
  let mut raw = uri[7:].to_owned()
  if raw.has_prefix("localhost/") {
    raw = raw[10:].to_owned()
  }
  let decoded = normalize_filesystem_path(decode_uri_component(raw))
  if decoded.has_prefix("/") && decoded.length() >= 3 && decoded[2] == ':' {
    // file:///C:/project -> C:\project
    Some(decoded[1:].to_owned().replace_all(old="/", new="\\"))
  } else if decoded.length() >= 2 && decoded[1] == ':' {
    Some(decoded.replace_all(old="/", new="\\"))
  } else if decoded.has_prefix("/") {
    // POSIX file URI: file:///home/user/project.
    Some(decoded)
  } else {
    // file://server/share is a UNC path on Windows.
    Some("\\\\" + decoded.replace_all(old="/", new="\\"))
  }
}

///|
fn decode_uri_component(value : String) -> String {
  let bytes = @utf8.encode(value)
  let output : Array[Byte] = []
  let hex = fn(b : Byte) -> Int32 {
    let code = b.to_int()
    if code >= 48 && code <= 57 {
      code - 48
    } else if code >= 65 && code <= 70 {
      code - 55
    } else if code >= 97 && code <= 102 {
      code - 87
    } else {
      -1
    }
  }
  let mut i = 0
  while i < bytes.length() {
    if bytes[i].to_int() == 37 && i + 2 < bytes.length() {
      let high = hex(bytes[i + 1])
      let low = hex(bytes[i + 2])
      if high >= 0 && low >= 0 {
        output.push((high * 16 + low).to_byte())
        i += 3
        continue
      }
    }
    output.push(bytes[i])
    i += 1
  }
  @utf8.decode_lossy(Bytes::from_array(output))
}
