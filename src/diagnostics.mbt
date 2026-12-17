///|
#derive(Eq, Debug)
#warnings("-unused_constructor")
pub enum DiagnosticLevel {
  Error
  Warning
  Note
  Info
}

///|
#derive(Eq, Debug)
pub struct Diagnostic {
  first_byte : Int32
  last_byte : Int32
  level : DiagnosticLevel
  message : String
}

///|
pub fn Diagnostic::error(
  first : Int32,
  last : Int32,
  message : String,
) -> Diagnostic {
  { first_byte: first, last_byte: last, level: Error, message, }
}

///|
pub fn Diagnostic::warning(
  first : Int32,
  last : Int32,
  message : String,
) -> Diagnostic {
  { first_byte: first, last_byte: last, level: Warning, message, }
}

///|
pub fn Diagnostic::first_byte(self : Diagnostic) -> Int32 {
  self.first_byte
}

///|
pub fn Diagnostic::last_byte(self : Diagnostic) -> Int32 {
  self.last_byte
}

///|
pub fn Diagnostic::message(self : Diagnostic) -> String {
  self.message
}

///|
pub fn Diagnostic::is_error(self : Diagnostic) -> Bool {
  self.level == Error
}

///|
pub fn any_error(diagnostics : Array[Diagnostic]) -> Bool {
  diagnostics.any(fn(d) { d.is_error() })
}

///|
/// JuliaSyntax `_file_url(filename)`: turn a (possibly relative) path into a
/// `file://` URL, normalizing Windows backslashes. Returns the relative path
/// unchanged if the working directory is unavailable.
pub fn file_url(filename : String) -> String {
  let absolute = if filename.has_prefix("/") ||
    (filename.length() >= 2 && filename[1:2].to_owned() == ":") {
    filename
  } else {
    match @env.current_dir() {
      Some(cwd) => cwd.trim_end(chars="/\\").to_owned() + "/" + filename
      None => filename
    }
  }
  "file://" + absolute.replace(old="\\", new="/")
}

///|
pub fn show_diagnostic(
  source : SourceFile,
  diagnostic : Diagnostic,
  color~ : Bool = false,
) -> String {
  // Diagnostic byte ranges are zero-based with inclusive last byte; the
  // SourceFile query/slicing API follows Julia's 1-based convention.
  let p = diagnostic.first_byte + 1
  let q0 = diagnostic.last_byte + 1
  let (line, column) = source.source_location(p)
  let prefix = match diagnostic.level {
    Error => "Error"
    Warning => "Warning"
    Note => "Note"
    Info => "Info"
  }
  let location = match source.filename {
    Some(name) if !name.is_empty() => "\{name}:\{line}:\{column}"
    _ => "line \{line}:\{column}"
  }
  let _ = color
  let (a, _) = source.source_line_range(
    p,
    context_lines_before=1,
    context_lines_after=0,
  )
  let (line_start, line_end) = source.source_line_range(p)
  let mut out = "# \{prefix} @ \{location}\n"
  out += source.byte_slice(a, line_start - 1)
  let q = if q0 >= p { q0 } else { p - 1 }
  let q = if q > line_end { line_end } else { q }
  let q = if q < p - 1 { p - 1 } else { q }
  out += source.byte_slice(line_start, p - 1)
  let hitext = source.byte_slice(p, q)
  out += hitext
  out += source.byte_slice(q + 1, line_end)
  if !out.has_suffix("\n") {
    out += "\n"
  }
  let prefix_text = source.byte_slice(line_start, p - 1)
  let marker = print_marker_line(
    prefix_text,
    hitext,
    true,
    true,
    Some(diagnostic.message),
  )
  out += marker + "\n"
  out
}

///|
pub fn show_diagnostics(
  source : SourceFile,
  diagnostics : Array[Diagnostic],
) -> String {
  diagnostics.map(fn(d) { show_diagnostic(source, d) }).join("\n")
}
