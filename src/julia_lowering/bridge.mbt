///|
/// Bridge from the JuliaSyntax port's lossless syntax tree to the Value
/// representation consumed by lowering.  Parsing and literal decoding stay in
/// the parser package; this module only changes the shape and preserves the
/// old Value model's byte-level string/Char conventions.

///|
priv struct CharToken {
  raw : String
  decoded : String
  mut used : Bool
}

///|
priv struct StringToken {
  decoded : String
  value : String
  mut used : Bool
}

///|
priv struct LiteralTokens {
  chars : Array[CharToken]
  strings : Array[StringToken]
}

///|
/// Convert one Expr-level tree without source-token recovery.  This is useful
/// for synthetic Expr trees; parsed source should use `parse_source_value`.
pub fn value_from_jexpr(expr : @julia_syntax.JExpr) -> @expr.Value {
  value_from_jexpr_with_tokens(expr, None)
}

///|
fn value_from_jexpr_with_tokens(
  expr : @julia_syntax.JExpr,
  tokens : LiteralTokens?,
) -> @expr.Value {
  match expr {
    @julia_syntax.JExpr::ESymbol(name) => @expr.Value::Sym(name)
    @julia_syntax.JExpr::EString(text) =>
      @expr.Value::Str(take_string_token(tokens, text))
    @julia_syntax.JExpr::EBool(value) => @expr.Value::Bool(value)
    @julia_syntax.JExpr::ENothing => @expr.Value::Nothing
    @julia_syntax.JExpr::EInt(text, ty) => integer_value(text, ty)
    @julia_syntax.JExpr::EFloat(text, ty) => float_value(text, ty)
    @julia_syntax.JExpr::EChar(text) =>
      @expr.Value::Char(
        char_bits_from_text(text, take_char_token(tokens, text)),
      )
    @julia_syntax.JExpr::EQuote(inner) =>
      @expr.Value::Quote(value_from_jexpr_with_tokens(inner, tokens))
    @julia_syntax.JExpr::ELine(line, file) =>
      @expr.Value::Line(
        line~,
        file=match file {
          Some(name) => @expr.Value::Sym(name)
          // The legacy expr.Value model represents the default source as
          // `:none`; Julia displays LineNumberNode file `nothing` as none.
          None => @expr.Value::Sym("none")
        },
      )
    @julia_syntax.JExpr::EGlobalRef(mod_name, name) =>
      @expr.Value::Global(mod=mod_name, name~)
    @julia_syntax.JExpr::EExpr(head, args) => {
      let values = []
      for arg in args {
        values.push(value_from_jexpr_with_tokens(arg, tokens))
      }
      @expr.Value::Expr(head~, args=values)
    }
    // Error nodes are diagnosed by the parser before lowering is invoked.
    @julia_syntax.JExpr::EUnknown(text) => @expr.Value::Sym(text)
  }
}

///|
fn integer_value(text : String, ty : String) -> @expr.Value {
  match ty {
    "Int8" => @expr.Value::Int8(parse_i32(text))
    "Int16" => @expr.Value::Int16(parse_i16(text))
    "Int32" => @expr.Value::Int32(parse_i32(text))
    "UInt8" => @expr.Value::UInt8(parse_u32(text).to_byte())
    "UInt16" => @expr.Value::UInt16(parse_u32(text).to_uint16())
    "UInt32" => @expr.Value::UInt32(parse_u32(text))
    "UInt64" => @expr.Value::UInt64(parse_u64(text))
    // Int128/UInt128/BigInt are normally represented by macro calls after
    // Expr conversion.  Keep them as tagged values if they reach here.
    "Int128" | "UInt128" | "BigInt" => @expr.Value::Tagged(ty~, text~)
    _ => @expr.Value::Int64(parse_i64(text))
  }
}

///|
fn float_value(text : String, ty : String) -> @expr.Value {
  let is_float32 = ty == "Float32"
  let (value, _) = @julia_syntax.parse_float_literal(text, is_float32)
  if is_float32 {
    @expr.Value::Float32(Float::from_double(value))
  } else {
    @expr.Value::Float64(value)
  }
}

///|
fn parse_i32(text : String) -> Int32 {
  @string.parse_int(text) catch {
    _ => 0
  }
}

///|
fn parse_i16(text : String) -> Int16 {
  Int16::from_int(parse_i32(text))
}

///|
fn parse_i64(text : String) -> Int64 {
  @string.parse_int64(text) catch {
    _ => 0L
  }
}

///|
fn parse_u32(text : String) -> UInt32 {
  @string.parse_uint(text) catch {
    _ => 0U
  }
}

///|
fn parse_u64(text : String) -> UInt64 {
  @string.parse_uint64(text) catch {
    _ => 0UL
  }
}

///|
fn take_char_token(tokens : LiteralTokens?, decoded : String) -> String {
  match tokens {
    Some(items) =>
      for token in items.chars {
        if !token.used && token.decoded == decoded {
          token.used = true
          return token.raw
        }
      }
    None => ()
  }
  ""
}

///|
/// Reassemble merged adjacent string chunks.  Expr conversion merges literal
/// chunks in `string` nodes, so one EString can consume several source tokens.
fn take_string_token(tokens : LiteralTokens?, text : String) -> String {
  let items = match tokens {
    Some(value) => value.strings
    None => return text
  }
  for start in 0..<items.length() {
    if items[start].used {
      continue
    }
    let mut decoded = ""
    let mut value = ""
    let mut last = start
    let mut found = false
    for i in start..<items.length() {
      if items[i].used {
        break
      }
      decoded += items[i].decoded
      value += items[i].value
      last = i
      if decoded == text {
        found = true
        break
      }
      if !text.has_prefix(decoded) {
        break
      }
    }
    if found {
      for i in start..<=last {
        items[i].used = true
      }
      return value
    }
  }
  text
}

///|
/// Collect literal interior tokens in source order.
fn collect_literal_tokens(
  node : @julia_syntax.SyntaxNode,
  source : @julia_syntax.SourceBytes,
  output : LiteralTokens,
) -> Unit {
  if node.is_leaf() {
    let kind = node.kind()
    let (first, last) = node.byte_range()
    if last < first {
      return
    }
    let start = first - 1
    let raw = source.slice(start, last)
    if kind == @julia_syntax.k_char {
      let decoded = @julia_syntax.unescape_julia_bytes(source, start, last).text
      output.chars.push({ raw, decoded, used: false, })
    } else if kind == @julia_syntax.k_string ||
      kind == @julia_syntax.k_cmd_string {
      let is_cmd = kind == @julia_syntax.k_cmd_string
      let is_raw = is_cmd ||
        @julia_syntax.has_flags(
          node.head().flags(),
          @julia_syntax.RAW_STRING_FLAG,
        )
      if is_raw {
        let decoded = @julia_syntax.decode_julia_escapes(
          raw,
          raw=true,
          cmd=is_cmd,
        )
        output.strings.push({ decoded, value: decoded, used: false, })
      } else {
        let literal = @julia_syntax.unescape_julia_bytes(source, start, last)
        let value = expr_string_from_bytes(literal.bytes)
        output.strings.push({ decoded: literal.text, value, used: false, })
      }
    }
    return
  }
  match node.children() {
    Some(children) =>
      for child in children {
        collect_literal_tokens(child, source, output)
      }
    None => ()
  }
}

///|
/// Convert decoded bytes to the old expr.Value string representation: valid
/// UTF-8 sequences become normal characters; isolated/invalid bytes use the
/// U+F0000..U+F00FF private-use marker understood by `expr.serialize`.
fn expr_string_from_bytes(bytes : Bytes) -> String {
  let out = StringBuilder()
  let mut i = 0
  while i < bytes.length() {
    let b0 = bytes[i].to_int() & 0xFF
    let mut width = 0
    let mut cp = 0
    if b0 < 0x80 {
      width = 1
      cp = b0
    } else if b0 >= 0xC2 && b0 <= 0xDF && i + 1 < bytes.length() {
      let b1 = bytes[i + 1].to_int() & 0xFF
      if b1 >= 0x80 && b1 <= 0xBF {
        width = 2
        cp = ((b0 & 0x1F) << 6) | (b1 & 0x3F)
      }
    } else if b0 >= 0xE0 && b0 <= 0xEF && i + 2 < bytes.length() {
      let b1 = bytes[i + 1].to_int() & 0xFF
      let b2 = bytes[i + 2].to_int() & 0xFF
      if b1 >= 0x80 && b1 <= 0xBF && b2 >= 0x80 && b2 <= 0xBF {
        let candidate = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
        if candidate >= 0x800 && !(candidate >= 0xD800 && candidate <= 0xDFFF) {
          width = 3
          cp = candidate
        }
      }
    } else if b0 >= 0xF0 && b0 <= 0xF4 && i + 3 < bytes.length() {
      let b1 = bytes[i + 1].to_int() & 0xFF
      let b2 = bytes[i + 2].to_int() & 0xFF
      let b3 = bytes[i + 3].to_int() & 0xFF
      if b1 >= 0x80 &&
        b1 <= 0xBF &&
        b2 >= 0x80 &&
        b2 <= 0xBF &&
        b3 >= 0x80 &&
        b3 <= 0xBF {
        let candidate = ((b0 & 0x07) << 18) |
          ((b1 & 0x3F) << 12) |
          ((b2 & 0x3F) << 6) |
          (b3 & 0x3F)
        if candidate >= 0x10000 && candidate <= 0x10FFFF {
          width = 4
          cp = candidate
        }
      }
    }
    if width > 0 {
      out.write_char(cp.unsafe_to_char())
      i += width
    } else {
      out.write_char((0xF0000 + b0).unsafe_to_char())
      i += 1
    }
  }
  out.to_string()
}

///|
/// Recover Julia's left-aligned UTF-8 Char bits from a decoded Char string.
/// `source` is the original interior token when available; using it preserves
/// malformed/overlong byte sequences that lossy decoding cannot represent.
fn char_bits_from_text(text : String, source : String) -> UInt32 {
  if source.length() > 0 {
    let decoded = @julia_syntax.unescape_julia_bytes(
      @julia_syntax.SourceBytes::new(source),
      0,
      source.length(),
    )
    let bytes = decoded.bytes
    if bytes.length() > 0 && bytes.length() <= 4 {
      let mut bits : UInt32 = 0U
      let mut shift = 24
      for i in 0..<bytes.length() {
        bits = bits | (bytes[i].to_int() << shift).reinterpret_as_uint()
        shift -= 8
      }
      return bits
    }
  }
  let chars = text.to_array()
  if chars.is_empty() {
    return 0U
  }
  let cp = chars[0].to_int()
  if cp < 0x80 {
    return (cp << 24).reinterpret_as_uint()
  }
  if cp < 0x800 {
    return (((0xC0 | (cp >> 6)) << 24) | ((0x80 | (cp & 0x3F)) << 16)).reinterpret_as_uint()
  }
  if cp < 0x10000 {
    return (((0xE0 | (cp >> 12)) << 24) |
    ((0x80 | ((cp >> 6) & 0x3F)) << 16) |
    ((0x80 | (cp & 0x3F)) << 8)).reinterpret_as_uint()
  }
  return (((0xF0 | ((cp >> 18) & 7)) << 24) |
  ((0x80 | ((cp >> 12) & 0x3F)) << 16) |
  ((0x80 | ((cp >> 6) & 0x3F)) << 8) |
  (0x80 | (cp & 0x3F))).reinterpret_as_uint()
}

///|
/// Parse a complete Julia source file and convert its Expr representation.
/// Returns None when the parser emitted an error diagnostic.  The returned
/// value is normally `(toplevel ...)`; line-number nodes are preserved.
pub fn parse_source_value(
  text : String,
  filename~ : String = "",
  first_line~ : Int32 = 1,
  version~ : (Int32, Int32) = (1, 15),
) -> @expr.Value? {
  let stream = @julia_syntax.ParseStream::new(text, version~)
  ignore(@julia_syntax.parse_bang(stream, rule="all"))
  @julia_syntax.validate_tokens(stream)
  if @julia_syntax.any_error(stream.diagnostics()) {
    return None
  }
  let node = @julia_syntax.build_expr_syntax_tree(stream)
  // build_expr_syntax_tree performs literal validation (numeric overflow,
  // over-long characters, etc.), so check diagnostics once more afterwards.
  if @julia_syntax.any_error(stream.diagnostics()) {
    return None
  }
  let context = @julia_syntax.ExprContext::new(
    filename=if filename.is_empty() { None } else { Some(filename) },
    first_line~,
  )
  let source_bytes = @julia_syntax.SourceBytes::new(text)
  let expr = @julia_syntax.syntax_node_to_expr(node, source_bytes, context~)
  let literals = { chars: [], strings: [], }
  collect_literal_tokens(node, source_bytes, literals)
  Some(value_from_jexpr_with_tokens(expr, Some(literals)))
}

///|
/// Return the last non-line statement of a parsed toplevel value.
pub fn last_statement(value : @expr.Value) -> @expr.Value {
  match value {
    @expr.Value::Expr(head="toplevel", args~) => {
      let mut result = @expr.Value::Nothing
      for child in args {
        match child {
          @expr.Value::Line(..) => ()
          _ => result = child
        }
      }
      result
    }
    other => other
  }
}
