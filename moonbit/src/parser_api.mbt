///|
/// A token produced by JuliaSyntax's public `tokenize()` API: final head kind,
/// flags and a 1-based inclusive byte range.
pub(all) struct Token {
  head : SyntaxHead
  first_byte : Int32
  last_byte : Int32
}

///|
pub fn Token::kind(self : Token) -> Kind {
  self.head.kind
}

///|
pub fn Token::flags(self : Token) -> Int32 {
  self.head.flags
}

///|
pub fn Token::range(self : Token) -> (Int32, Int32) {
  (self.first_byte, self.last_byte)
}

///|
pub fn Token::untokenize(self : Token, source : SourceBytes) -> String {
  source.slice(self.first_byte - 1, self.last_byte)
}

///|
/// JuliaSyntax `tokenize(text; operators_as_identifiers=true)`: run the parser
/// for rule `:all` and return the non-trivia output terminals (trivia such as
/// whitespace is retained; nonterminals/TOMBSTONE are skipped).
pub fn output_tokens(
  text : String,
  operators_as_identifiers~ : Bool = true,
) -> Array[Token] {
  let stream = ParseStream::new(text)
  ignore(parse_bang(stream, rule="all"))
  let nodes = stream.output_nodes()
  let mut byte_start = 1
  let result : Array[Token] = []
  // The first output node is the TOMBSTONE sentinel; Julia starts at i=2.
  for i in 1..<nodes.length() {
    let node = nodes[i]
    if node.kind() == k_tombstone || !node.is_terminal() {
      continue
    }
    let last = byte_start + node.byte_span - 1
    let mut k = node.kind()
    if k == k_identifier && !operators_as_identifiers {
      let orig_k = node.orig_kind()
      if is_operator_kind(orig_k) && !is_word_operator_kind(orig_k) {
        k = orig_k
      }
    }
    result.push({
      head: SyntaxHead::new(k, flags=node.flags()),
      first_byte: byte_start,
      last_byte: last,
    })
    byte_start = last + 1
  }
  result
}

///|
pub fn parse_bang(stream : ParseStream, rule~ : String = "all") -> ParseStream {
  let ps = ParseState::new(stream)
  match rule {
    "all" => parse_toplevel(ps)
    "statement" => parse_stmts(ps)
    "atom" => parse_atom(ps)
    _ => abort("Unknown grammar rule \{rule}")
  }
  validate_tokens(stream)
  stream
}

///|
pub fn parse_all_stream(text : String) -> ParseStream {
  let stream = ParseStream::new(text)
  ignore(parse_bang(stream, rule="all"))
  stream
}

///|
pub fn parse_statement_stream(text : String) -> ParseStream {
  let stream = ParseStream::new(text)
  stream.bump_trivia() |> ignore
  ignore(parse_bang(stream, rule="statement"))
  stream
}

///|
pub fn parse_atom_stream(text : String) -> ParseStream {
  let stream = ParseStream::new(text)
  stream.bump_trivia() |> ignore
  ignore(parse_bang(stream, rule="atom"))
  stream
}

///|

///|
/// Run one of the production-level entries used by JuliaSyntax's parser tests.
pub fn parse_production_syntax(
  text : String,
  production : String,
  version~ : (Int32, Int32) = (1, 15),
) -> SyntaxNode {
  let stream = ParseStream::new(text, version~)
  let ps = ParseState::new(stream)
  if production == "parse_toplevel" {
    parse_toplevel(ps)
  } else if production == "parse_block" {
    ignore(parse_block(ps))
  } else if production == "parse_block_inner" {
    ignore(parse_block_inner(ps, down=parse_eq))
  } else if production == "parse_stmts" {
    parse_stmts(ps)
  } else if production == "parse_public" {
    parse_public(ps)
  } else if production == "parse_docstring" {
    parse_docstring(ps)
  } else if production == "parse_eq" {
    parse_eq(ps)
  } else if production == "parse_eq_star" {
    parse_eq_star(ps)
  } else if production == "parse_comma" {
    ignore(parse_comma(ps))
  } else if production == "parse_pair" {
    parse_pair(ps)
  } else if production == "parse_cond" {
    parse_cond(ps)
  } else if production == "parse_arrow" {
    parse_arrow(ps)
  } else if production == "parse_or" {
    parse_or(ps)
  } else if production == "parse_and" {
    parse_and(ps)
  } else if production == "parse_comparison" {
    parse_comparison(ps)
  } else if production == "parse_pipe_lt" {
    parse_pipe_lt(ps)
  } else if production == "parse_pipe_gt" {
    parse_pipe_gt(ps)
  } else if production == "parse_range" {
    parse_range(ps)
  } else if production == "parse_invalid_ops" {
    parse_invalid_ops(ps)
  } else if production == "parse_expr" {
    parse_expr(ps)
  } else if production == "parse_term" {
    parse_term(ps)
  } else if production == "parse_rational" {
    parse_rational(ps)
  } else if production == "parse_shift" {
    parse_shift(ps)
  } else if production == "parse_unary_subtype" {
    parse_unary_subtype(ps)
  } else if production == "parse_where" {
    parse_where(ps, parse_juxtapose)
  } else if production == "parse_juxtapose" {
    parse_juxtapose(ps)
  } else if production == "parse_unary" {
    parse_unary(ps)
  } else if production == "parse_factor" {
    parse_factor(ps)
  } else if production == "parse_call" {
    parse_call(ps)
  } else if production == "parse_atom" {
    parse_atom(ps)
  } else if production == "parse_unary_prefix" {
    parse_unary_prefix(ps)
  } else if production == "parse_resword" {
    parse_resword(ps)
  } else if production == "parse_docstring" {
    parse_docstring(ps)
  } else if production == "parse_paren" {
    parse_paren(ps)
  } else if production == "parse_if_elseif" {
    parse_if_elseif(ps)
  } else if production == "parse_try" {
    parse_try(ps, stream.position())
  } else if production == "parse_iteration_specs" {
    parse_iteration_specs(ps)
  } else if production == "parse_imports" {
    let word = ps.peek()
    parse_imports(ps, stream.position(), word)
  } else {
    abort("unknown parser production \{production}")
  }
  validate_tokens(stream)
  build_syntax_tree(stream, keep_parens=true)
}

///|
pub fn parse_all_green(text : String) -> GreenNode {
  build_green_tree(parse_all_stream(text))
}

///|
pub fn parse_statement_green(text : String) -> GreenNode {
  build_green_tree(parse_statement_stream(text))
}

///|
pub fn parse_atom_green(text : String) -> GreenNode {
  build_green_tree(parse_atom_stream(text))
}

///|
pub fn parse_all_sexpr(text : String) -> String {
  parse_all_green(text).to_sexpr()
}

///|
pub fn validate_tokens(stream : ParseStream) -> Unit {
  let source = stream.text_bytes()
  let nodes = stream.output_nodes()
  // The sentinel node occupies byte 0 in Julia's 1-based accounting; our
  // offsets are already 0-based, so the first real token starts at 0.
  let mut fbyte = stream.first_byte()
  for i in 1..<nodes.length() {
    let node = nodes[i]
    if !node.is_terminal() || node.kind() == k_tombstone {
      // Nonterminals cover their children's bytes; they do not contribute
      // additional source span, and fbyte is advanced by the terminal
      // children in postorder.  TOMBSTONE terminals may be invisible (span 0)
      // but can also carry stolen bytes, so account for them too.
      if node.kind() == k_tombstone && node.is_terminal() {
        fbyte += node.byte_span
      }
      continue
    }
    let nbyte = fbyte + node.byte_span
    let k = node.kind()
    if k == k_float || k == k_float32 {
      let text = source.slice(fbyte, nbyte)
      let normalized = normalize_float_literal(text, k == k_float32)
      if float_overflows(normalized, k == k_float32) {
        stream.diagnostics.push(
          Diagnostic::error(
            fbyte,
            nbyte - 1,
            "overflow in floating point literal",
          ),
        )
        stream.reset_node(
          { byte_index: nbyte, node_index: i + 1, },
          kind=Some(k_error_numeric_overflow),
          flags=Some(EMPTY_FLAGS),
        )
      } else if float_underflows_zero(normalized, k == k_float32) {
        stream.diagnostics.push(
          Diagnostic::warning(
            fbyte,
            nbyte - 1,
            "underflow to zero in floating point literal",
          ),
        )
      }
    } else if k == k_char {
      // K"Char" covers only the interior token; the surrounding quote
      // tokens are separate trivia nodes and have already advanced fbyte.
      let decoded = unescape_julia_bytes(source, fbyte, nbyte)
      for e in decoded.errors {
        stream.diagnostics.push(Diagnostic::error(e.first, e.last, e.message))
      }
      if decoded.error_kind is Some(_) {
        stream.reset_node(
          { byte_index: nbyte, node_index: i + 1, },
          kind=Some(k_error_invalid_escape_sequence),
          flags=Some(EMPTY_FLAGS),
        )
      } else {
        let b = decoded.bytes
        if b.length() > 0 {
          let (_, next) = julia_iterate_char_bits(b, 0)
          if next < b.length() {
            stream.diagnostics.push(
              Diagnostic::error(
                fbyte,
                nbyte - 1,
                "character literal contains multiple characters",
              ),
            )
          }
        }
      }
    } else if k == k_string && !has_flags(node.flags(), RAW_STRING_FLAG) {
      let decoded = unescape_julia_bytes(source, fbyte, nbyte)
      for e in decoded.errors {
        stream.diagnostics.push(Diagnostic::error(e.first, e.last, e.message))
      }
      if decoded.error_kind is Some(_) {
        stream.reset_node(
          { byte_index: nbyte, node_index: i + 1, },
          kind=Some(k_error_invalid_escape_sequence),
          flags=Some(EMPTY_FLAGS),
        )
      }
    } else if is_error_kind(k) && k != k_error {
      let message = token_error_description(source, k, fbyte, nbyte)
      if !message.is_empty() {
        stream.diagnostics.push(Diagnostic::error(fbyte, nbyte - 1, message))
      }
    }
    fbyte = nbyte
  }
  stream.diagnostics.sort_by(fn(a, b) { a.first_byte.compare(b.first_byte) })
}

///|
/// Julia `Base.show(io, c::AbstractChar)` (base/char.jl): C escapes for the
/// controls below `\` (0x5c), verbatim printable characters, and `\x`/`\u`/`\U`
/// with at least two hex digits for everything else.
fn julia_repr_char(c : Char) -> String {
  let cp = c.to_int()
  if c == '\'' {
    return "'\\''"
  } else if c == '\\' {
    return "'\\\\'"
  } else if c == '\u0000' {
    return "'\\0'"
  } else if c == '\u0007' {
    return "'\\a'"
  } else if c == '\u0008' {
    return "'\\b'"
  } else if c == '\t' {
    return "'\\t'"
  } else if c == '\n' {
    return "'\\n'"
  } else if c == '\u000B' {
    return "'\\v'"
  } else if c == '\u000C' {
    return "'\\f'"
  } else if c == '\r' {
    return "'\\r'"
  } else if c == '\u001B' {
    return "'\\e'"
  } else if is_julia_printable_codepoint(cp) {
    return "'" + c.to_string() + "'"
  }
  let prefix = if cp <= 0x7f {
    "\\x"
  } else if cp <= 0xffff {
    "\\u"
  } else {
    "\\U"
  }
  let hex = hex_digits_min2(cp)
  "'" + prefix + hex + "'"
}

///|
/// Hexadecimal digits without leading zeros, but at least two digits, matching
/// `d = max(2, 8 - (leading_zeros(u) >> 2))` in Base.show(Char).
fn hex_digits_min2(value : Int32) -> String {
  let digits = "0123456789abcdef".to_array()
  let mut hex = ""
  let mut v = value
  if v == 0 {
    hex = "0"
  }
  while v > 0 {
    hex = digits[v & 15].to_string() + hex
    v = v >> 4
  }
  if hex.length() < 2 {
    hex = "0" + hex
  }
  hex
}

///|
/// Julia `Base.escape_string` used by `repr(String)`: `\0` when unambiguous,
/// named C escapes, verbatim printable characters, `\xNN` for ASCII controls,
/// and `\u`/`\U` with zero-padding to 4/8 digits when the next character is a
/// hex digit (to avoid shortening the escape).
fn julia_repr_string(text : String) -> String {
  let chars = text.to_array()
  let cps : Array[Int32] = []
  for c in chars {
    cps.push(c.to_int())
  }
  julia_repr_string_codepoints(cps)
}

///|
/// Julia's lenient string iteration (base/strings/string.jl `iterate`):
/// decode one character starting at `start`. Leads 0x80-0xf7 consume
/// continuation bytes 0x80-0xbf with no range validation; the Char keeps the
/// raw encoding bytes big-endian in the top of a 32-bit word. Returns the
/// bits and the index of the next byte.
fn julia_iterate_char_bits(bytes : Bytes, start : Int32) -> (Int64, Int32) {
  let n = bytes.length()
  let b = bytes[start].to_int() & 0xFF
  let mut u : Int64 = (b.to_int64() << 24) & 0xFFFFFFFFL
  let mut i = start + 1
  if b >= 0x80 && b <= 0xf7 && u >= 0xC0000000L {
    if i < n {
      let b1 = bytes[i].to_int() & 0xFF
      if (b1 & 0xC0) == 0x80 {
        u = u | (b1.to_int64() << 16)
        i += 1
        if u >= 0xE0000000L {
          if i < n {
            let b2 = bytes[i].to_int() & 0xFF
            if (b2 & 0xC0) == 0x80 {
              u = u | (b2.to_int64() << 8)
              i += 1
              if u >= 0xF0000000L && i < n {
                let b3 = bytes[i].to_int() & 0xFF
                if (b3 & 0xC0) == 0x80 {
                  u = u | b3.to_int64()
                  i += 1
                }
              }
            }
          }
        }
      }
    }
  }
  (u, i)
}

///|
fn julia_leading_ones32(u : Int64) -> Int32 {
  let mut n = 0
  while n < 32 && ((u >> (31 - n)) & 1L) == 1L {
    n += 1
  }
  n
}

///|
fn julia_trailing_zeros32(u : Int64) -> Int32 {
  let mut n = 0
  let mut v = u
  while n < 32 && (v & 1L) == 0L {
    n += 1
    v = v >> 1
  }
  n
}

///|
/// `Base.ismalformed(c::Char)` applied to raw Char bits (base/char.jl).
fn julia_bits_ismalformed(u : Int64) -> Bool {
  let l1 = julia_leading_ones32(u) << 3
  let t0 = julia_trailing_zeros32(u) & 56
  l1 == 8 || l1 + t0 > 32 || ((u & 0x00C0C0C0L) ^ 0x00808080L) >> t0 != 0L
}

///|
/// `Base.is_overlong_enc` applied to raw Char bits (base/char.jl).
fn julia_bits_isoverlong(u : Int64) -> Bool {
  u >> 25 == 0x60L || u >> 21 == 0x0704L || u >> 20 == 0x0F08L
}

///|
/// Codepoint of a well-formed Char's raw bits (`UInt32(c::Char)`).
fn julia_bits_codepoint(u : Int64) -> Int32 {
  if u < 0x80000000L {
    return (u >> 24).to_int()
  }
  let l1 = julia_leading_ones32(u)
  let t0 = julia_trailing_zeros32(u) & 56
  let uu = (u & (0xFFFFFFFFL >> l1)) >> t0
  let cp = ((uu & 0x7FL) |
  ((uu & 0x7F00L) >> 2) |
  ((uu & 0x7F0000L) >> 4) |
  ((uu & 0x7F000000L) >> 6)).to_int()
  cp
}

///|
fn julia_bswap32(u : Int64) -> Int64 {
  (
    ((u & 0xFFL) << 24) |
    ((u & 0xFF00L) << 8) |
    ((u >> 8) & 0xFF00L) |
    ((u >> 24) & 0xFFL)
  ) &
  0xFFFFFFFFL
}

///|
/// Escape one iterated character given its raw Char bits, mirroring
/// `Base.escape_string` (base/strings/io.jl) with the `repr` defaults
/// `esc = ('"', '$')`. `next` is the following iterated character's bits.
fn julia_escape_char_bits(u : Int64, next : Int64?) -> String {
  if u == 0x22L << 24 {
    return "\\\""
  }
  if u == 0x24L << 24 {
    return "\\$"
  }
  if u < 0x80000000L {
    let c = (u >> 24).to_int()
    if c == 0 {
      let next_octal = match next {
        Some(v) => {
          let d = (v >> 24).to_int()
          d >= 0x30 && d <= 0x37
        }
        None => false
      }
      return if next_octal { "\\x00" } else { "\\0" }
    }
    if c == 0x1B {
      return "\\e"
    }
    if c == 0x5C {
      return "\\\\"
    }
    if c >= 0x07 && c <= 0x0D {
      let name = ["\\a", "\\b", "\\t", "\\n", "\\v", "\\f", "\\r"]
      return name[c - 7]
    }
    if is_julia_printable_codepoint(c) {
      return Int32::unsafe_to_char(c).to_string()
    }
    return "\\x" + hex2(c)
  }
  if !julia_bits_isoverlong(u) && !julia_bits_ismalformed(u) {
    let cp = julia_bits_codepoint(u)
    if is_julia_printable_codepoint(cp) {
      return Int32::unsafe_to_char(cp).to_string()
    }
    let next_hex = match next {
      Some(v) =>
        v < 0x80000000L &&
        ({
          let d = (v >> 24).to_int()
          (d >= 0x30 && d <= 0x39) ||
          (d >= 0x61 && d <= 0x66) ||
          (d >= 0x41 && d <= 0x46)
        })
      None => false
    }
    if cp <= 0xffff {
      let mut hex = hex_digits_min2(cp)
      if next_hex && hex.length() < 4 {
        while hex.length() < 4 {
          hex = "0" + hex
        }
      }
      return "\\u" + hex
    }
    let mut hex = hex_digits_min2(cp)
    if next_hex && hex.length() < 8 {
      while hex.length() < 8 {
        hex = "0" + hex
      }
    }
    return "\\U" + hex
  }
  // Malformed or overlong: escape the raw encoding bytes, low byte first.
  let mut v = julia_bswap32(u)
  let mut s = ""
  while true {
    s = s + "\\x" + hex2((v & 0xFFL).to_int())
    v = v >> 8
    if v == 0L {
      break
    }
  }
  s
}

///|
/// Byte-level `repr(::String)`: valid UTF-8 sequences render per character,
/// invalid bytes render as `\xNN` (Julia strings may hold arbitrary bytes).
pub fn julia_repr_string_from_bytes(bytes : Bytes) -> String {
  let n = bytes.length()
  let items : Array[Int64] = []
  let mut i = 0
  while i < n {
    let (u, next) = julia_iterate_char_bits(bytes, i)
    items.push(u)
    i = next
  }
  let m = items.length()
  let mut out = "\""
  for idx in 0..<m {
    let next : Int64? = if idx + 1 < m { Some(items[idx + 1]) } else { None }
    out += julia_escape_char_bits(items[idx], next)
  }
  out + "\""
}

///|
fn julia_repr_string_codepoints(cps : Array[Int32]) -> String {
  let mut out = "\""
  for i in 0..<cps.length() {
    let cp = cps[i]
    let next_is_hex = i + 1 < cps.length() &&
      cps[i + 1] >= 0 &&
      is_hex_codepoint(cps[i + 1])
    if cp < 0 {
      out += "\\x" + hex2(-cp)
    } else if cp == 92 {
      out += "\\\\"
    } else if cp == 34 {
      out += "\\\""
    } else if cp == 36 {
      out += "\\$"
    } else if cp == 0 {
      // escape_nul: \0 is only unambiguous if the next char is not [0-7].
      let next_octal = i + 1 < cps.length() &&
        cps[i + 1] >= 48 &&
        cps[i + 1] <= 55
      out += if next_octal { "\\x00" } else { "\\0" }
    } else if cp == 0x1B {
      out += "\\e"
    } else if cp == 0x07 {
      out += "\\a"
    } else if cp == 0x08 {
      out += "\\b"
    } else if cp == 9 {
      out += "\\t"
    } else if cp == 10 {
      out += "\\n"
    } else if cp == 0x0B {
      out += "\\v"
    } else if cp == 0x0C {
      out += "\\f"
    } else if cp == 13 {
      out += "\\r"
    } else if is_julia_printable_codepoint(cp) {
      out += Int32::unsafe_to_char(cp).to_string()
    } else if cp <= 0x7f {
      out += "\\x" + hex2(cp)
    } else if cp <= 0xffff {
      let mut hex = hex_digits_min2(cp)
      if next_is_hex && hex.length() < 4 {
        while hex.length() < 4 {
          hex = "0" + hex
        }
      }
      out += "\\u" + hex
    } else {
      let mut hex = hex_digits_min2(cp)
      if next_is_hex && hex.length() < 8 {
        while hex.length() < 8 {
          hex = "0" + hex
        }
      }
      out += "\\U" + hex
    }
  }
  out + "\""
}

///|
fn _is_hex_char(c : Char) -> Bool {
  (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F')
}

///|
fn token_error_description(
  source : SourceBytes,
  k : Kind,
  fbyte : Int32,
  nbyte : Int32,
) -> String {
  let base = if k == k_error_eof_multi_comment {
    "unterminated multi-line comment #= ... =#"
  } else if k == k_error_invalid_numeric_constant {
    "invalid numeric constant"
  } else if k == k_error_hex_float_must_contain_p {
    "hex float literal must contain `p` or `P`"
  } else if k == k_error_ambiguous_numeric_constant {
    "ambiguous `.` syntax; add whitespace to clarify (eg `1.+2` might be `1.0+2` or `1 .+ 2`)"
  } else if k == k_error_ambiguous_numeric_dot_multiply {
    "numeric constant cannot be implicitly multiplied because it ends with `.`"
  } else if k == k_error_invalid_interpolation_terminator {
    "interpolated variable ends with invalid character; use `$(...)` instead"
  } else if k == k_error_numeric_overflow {
    "overflow in numeric literal"
  } else if k == k_error_invalid_escape_sequence {
    "invalid string escape sequence"
  } else if k == k_error_over_long_character {
    "character literal contains multiple characters"
  } else if k == k_error_invalid_utf8 {
    "invalid UTF-8 sequence"
  } else if k == k_error_invisible_char {
    "invisible character"
  } else if k == k_error_identifier_start {
    "identifier cannot begin with character"
  } else if k == k_error_unknown_character {
    "unknown unicode character"
  } else if k == k_error_bidi_formatting {
    "unbalanced bidirectional unicode formatting"
  } else if k == k_error_invalid_operator {
    "invalid operator"
  } else if k == k_sym_e_r_r_o_r_u2a_u2a {
    "use `x^y` instead of `x**y` for exponentiation, and `x...` instead of `**x` for splatting"
  } else {
    ""
  }
  if k == k_error_invisible_char ||
    k == k_error_unknown_character ||
    k == k_error_identifier_start {
    let text = source.slice(fbyte, nbyte)
    let first_char = text.get_char(0)
    match first_char {
      Some(c) => base + " " + julia_repr_char(c)
      None => base
    }
  } else if k == k_error_invalid_utf8 || k == k_error_bidi_formatting {
    base + " " + julia_repr_string(source.slice(fbyte, nbyte))
  } else {
    base
  }
}
