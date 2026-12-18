///|
/// A CST/token-based Julia formatter. It works from the raw token stream, so it
/// never needs a successful parse (half-written files still format) and it
/// preserves comments, strings and every literal byte. Whitespace is rebuilt
/// from Julia conventions: block indentation, spaces around binary operators
/// and after commas, none inside calls or around `::`/`.`.
///
/// The formatter is intentionally conservative: it only rewrites whitespace
/// between tokens. If anything looks unsafe (unbalanced block keywords), it
/// falls back to the original source so formatting can never corrupt code.

priv struct FmtToken {
  text : String
  kind : @julia_syntax.Kind
  // True when a newline (or a comment ending a line) separated this token
  // from the previous one in the original source.
  newline_before : Bool
  // True when a line comment occupied the tail of the previous line.
  is_line_comment : Bool
}

///|
fn fmt_token_text(src : @julia_syntax.SourceBytes, start : Int32, end : Int32) -> String {
  src.slice(start, end)
}

///|
/// Tokenize `source` into a formatting-oriented token stream. Pure horizontal
/// whitespace is dropped; newlines and comments are recorded as flags/text.
/// String literals — including interpolation and nested strings — are merged
/// into a single token whose text is the verbatim source slice, so formatting
/// never rewrites `$name`, escapes or `#` inside a string.
fn fmt_tokens(source : String) -> Array[FmtToken] {
  let src = @julia_syntax.SourceBytes::new(source)
  let raw = @julia_syntax.tokenize(source)
  let out : Array[FmtToken] = []
  let mut newline_before = false
  let mut i = 0
  while i < raw.length() {
    let tok = raw[i]
    let k = tok.kind
    if k == @julia_syntax.k_end_marker {
      break
    }
    if k == @julia_syntax.k_whitespace {
      i += 1
      continue
    }
    if k == @julia_syntax.k_newline_ws {
      newline_before = true
      i += 1
      continue
    }
    if @julia_syntax.is_string_delim_kind(k) {
      // Consume through the matching closing delimiter. Quotes inside `$()`
      // interpolations (including nested strings) live inside parentheses, so
      // only a delimiter at paren depth 0 closes the outer string.
      let start = tok.start
      let mut end = tok.end
      let mut paren = 0
      i += 1
      while i < raw.length() {
        let t = raw[i]
        if t.kind == @julia_syntax.k_sym_u28 {
          paren += 1
          end = t.end
          i += 1
          continue
        }
        if t.kind == @julia_syntax.k_sym_u29 {
          paren = Int32::max(0, paren - 1)
          end = t.end
          i += 1
          continue
        }
        if @julia_syntax.is_string_delim_kind(t.kind) && paren == 0 {
          end = t.end
          i += 1
          break
        }
        end = t.end
        i += 1
      }
      let text = fmt_token_text(src, start, end)
      out.push({
        text,
        kind: @julia_syntax.k_string,
        newline_before,
        is_line_comment: false,
      })
      newline_before = false
      continue
    }
    let text = fmt_token_text(src, tok.start, tok.end)
    let is_comment = k == @julia_syntax.k_comment
    out.push({
      text,
      kind: k,
      newline_before,
      is_line_comment: is_comment,
    })
    // A comment always terminates the logical line in Julia. Even if the raw
    // token stream has no explicit NewlineWs (e.g. trailing comment at EOF),
    // the next token must start on a fresh line.
    newline_before = is_comment
    i += 1
  }
  out
}

///|
fn fmt_is_open_block(kind : @julia_syntax.Kind) -> Bool {
  kind == @julia_syntax.k_function ||
  kind == @julia_syntax.k_macro ||
  kind == @julia_syntax.k_if ||
  kind == @julia_syntax.k_for ||
  kind == @julia_syntax.k_while ||
  kind == @julia_syntax.k_begin ||
  kind == @julia_syntax.k_let ||
  kind == @julia_syntax.k_struct ||
  kind == @julia_syntax.k_module ||
  kind == @julia_syntax.k_baremodule ||
  kind == @julia_syntax.k_quote ||
  kind == @julia_syntax.k_try ||
  kind == @julia_syntax.k_do
}

///|
fn fmt_is_block_continuation(kind : @julia_syntax.Kind) -> Bool {
  kind == @julia_syntax.k_else ||
  kind == @julia_syntax.k_elseif ||
  kind == @julia_syntax.k_catch ||
  kind == @julia_syntax.k_finally
}

///|
fn fmt_is_closer(kind : @julia_syntax.Kind) -> Bool {
  kind == @julia_syntax.k_end
}

///|
fn fmt_is_open_delim(text : String) -> Bool {
  text == "(" || text == "[" || text == "{"
}

///|
fn fmt_is_close_delim(text : String) -> Bool {
  text == ")" || text == "]" || text == "}"
}

///|
fn fmt_is_no_space_before(text : String) -> Bool {
  text == "," ||
  text == ";" ||
  text == ")" ||
  text == "]" ||
  text == "}" ||
  text == "." ||
  text == "::" ||
  text == "'"
}

///|
/// Decide the separator between two adjacent (non-newline) tokens.
/// Returns " " for one space and "" for no space.
fn fmt_inline_sep(prev : FmtToken, cur : FmtToken) -> String {
  if cur.text == "," || cur.text == ";" {
    return ""
  }
  if cur.text == ")" || cur.text == "]" || cur.text == "}" {
    return ""
  }
  // Call / definition parens hug the preceding name: `foo(x)`, `Base.show(...)`.
  // Keyword conditions keep a space: `if (x)`, `while (x)`.
  if cur.text == "(" && !@julia_syntax.is_keyword_kind(prev.kind) {
    return ""
  }
  // Indexing brackets hug the preceding value: `a[1:3]`, `f(x)[end]`.
  // This is distinct from a call/definition `(` and from array literals
  // (where `[` starts a line/expression, handled by the general rules).
  if cur.text == "[" &&
    (@julia_syntax.is_identifier_kind(prev.kind) ||
      @julia_syntax.is_number_kind(prev.kind) ||
      prev.text == ")" || prev.text == "]" || prev.text == "}") {
    return ""
  }
  // Curly type parameters hug the name: `Vector{UInt8}`, `Dict{K,V}`.
  if cur.text == "{" && !@julia_syntax.is_keyword_kind(prev.kind) {
    return ""
  }
  // Dotted access / `::` annotation hug both sides. But a keyword followed by
  // `.` (as in `using ..Nom`) needs a space after the keyword.
  if cur.text == "." || cur.text == "::" {
    if @julia_syntax.is_keyword_kind(prev.kind) {
      return " "
    }
    return ""
  }
  // A `'` after a value is a transpose (`x'`, `f(x)'`) and hugs it. A `'` after
  // `=`/keyword/comma starts a char literal and needs a normal leading space.
  if cur.text == "'" &&
    (@julia_syntax.is_identifier_kind(prev.kind) ||
      @julia_syntax.is_number_kind(prev.kind) ||
      prev.text == ")" || prev.text == "]") {
    return ""
  }
  // String delimiters hug their contents: `"` `a # b` `"` must not get spaces
  // inserted around the literal body. Same for char literals `'a'` (the Char
  // token and its closing quote hug the opening quote).
  if @julia_syntax.is_string_delim_kind(cur.kind) ||
    @julia_syntax.is_string_delim_kind(prev.kind) ||
    cur.kind == @julia_syntax.k_char ||
    prev.kind == @julia_syntax.k_char {
    return ""
  }
  if prev.text == "(" || prev.text == "[" || prev.text == "{" {
    return ""
  }
  if prev.text == "." || prev.text == "::" {
    return ""
  }
  if prev.text == "@" {
    return ""
  }
  // A colon used for ranges / keyword args has no surrounding spaces.
  if cur.text == ":" || prev.text == ":" {
    return ""
  }
  // The tokenizer splits compound assignments (`+=`, `-=`, `*=`, `/=`, `^=`,
  // `//=`, `\=`, `%=`, ... ) into an operator token followed by `=`. Keep the
  // two halves glued: `x *= 2`, never `x * = 2`. A plain `=` following an
  // operator is always the second half of such an assignment.
  if cur.text == "=" && @julia_syntax.is_operator_kind(prev.kind) {
    return ""
  }
  // Unary `!`/`¬` hug their operand: `!isempty(x)`, `¬p`.
  if prev.text == "!" || prev.text == "¬" {
    return ""
  }
  // Unary-looking operators after an opener or another operator/assignment get
  // no leading space is handled by the caller; here we space binary operators.
  if @julia_syntax.is_operator_kind(cur.kind) ||
    @julia_syntax.is_operator_kind(prev.kind) {
    return " "
  }
  // Keyword then value: `function foo`, `if x`, `return z`, `const x`.
  if @julia_syntax.is_keyword_kind(prev.kind) {
    return " "
  }
  // Everything else: a single space keeps identifiers/numbers apart.
  " "
}

///|
fn fmt_is_sign(text : String) -> Bool {
  text == "+" || text == "-"
}

///|
/// A `+`/`-` is unary when it follows a keyword, an opener, a comma, an
/// assignment or another operator (or starts the line). In those positions it
/// hugs its operand: `return -z`, `(-z)`, `x = -1`, `a + -b`.
fn fmt_is_unary_context(prev : FmtToken?) -> Bool {
  match prev {
    None => true
    Some(p) =>
      @julia_syntax.is_keyword_kind(p.kind) ||
      fmt_is_open_delim(p.text) ||
      p.text == "," || p.text == "=" ||
      @julia_syntax.is_operator_kind(p.kind)
  }
}

///|
/// Format Julia source. See module comment for guarantees.
pub fn format_source_full(source : String) -> String {
  // Normalize CRLF/CR at the byte level first (see format_source_minimal).
  let bytes = @utf8.encode(source)
  let normalized : Array[Byte] = []
  let mut i = 0
  while i < bytes.length() {
    let b = bytes[i]
    if b == b'\r' {
      normalized.push(b'\n')
      if i + 1 < bytes.length() && bytes[i + 1] == b'\n' {
        i += 1
      }
    } else {
      normalized.push(b)
    }
    i += 1
  }
  let text = @utf8.decode_lossy(Bytes::from_array(normalized))
  let toks = fmt_tokens(text)
  if toks.is_empty() {
    return ""
  }

  let out = StringBuilder::new()
  let mut indent : Int32 = 0
  let mut prev : FmtToken? = None
  let mut prev_unary = false
  let mut depth : Int32 = 0
  let mut first = true
  let mut ternary_pending = false
  let mut after_ternary_colon = false
  let mut import_context = false
  let mut after_import_colon = false

  for tok in toks {
    let is_cont = fmt_is_block_continuation(tok.kind)
    let is_close = fmt_is_closer(tok.kind)

    // Continuation keywords (`else`, `catch`, ...) dedent for their own line.
    if is_cont && tok.newline_before {
      indent = Int32::max(0, indent - 1)
    }
    // `end` dedents before it is emitted.
    if is_close {
      indent = Int32::max(0, indent - 1)
    }

    let cur_unary = fmt_is_sign(tok.text) && fmt_is_unary_context(prev)
    // A ternary `cond ? a : b` needs spaces around its colon, unlike ranges
    // (`1:10`) and keyword args. Track a pending `?` to tell them apart.
    let is_ternary_colon = tok.text == ":" && ternary_pending
    let is_import_colon = tok.text == ":" && import_context
    if first || tok.newline_before {
      if !first {
        out.write_string("\n")
      }
      out.write_string("    ".repeat(indent))
      first = false
      import_context = false
    } else if is_ternary_colon || after_ternary_colon {
      out.write_string(" ")
    } else if after_import_colon {
      // `using Mod: Name` — a space after the import colon.
      out.write_string(" ")
    } else if prev_unary && !ternary_pending {
      // Previous token was a unary sign: hug its operand (`-z`, `+x`).
      // Exception: after a ternary `?`/`:`, the operand keeps a space.
    } else if cur_unary {
      // Unary sign after a keyword needs a space (`return -z`); after an
      // opener/comma/assignment/operator it hugs (`(-z)`, `x = -1`).
      let p = prev.unwrap()
      if @julia_syntax.is_keyword_kind(p.kind) || ternary_pending {
        out.write_string(" ")
      }
    } else {
      let p = prev.unwrap()
      out.write_string(fmt_inline_sep(p, tok))
    }

    out.write_string(tok.text)

    // Update ternary state: `?` opens a ternary; its matching `:` closes it.
    if tok.text == "?" {
      ternary_pending = true
      after_ternary_colon = false
    } else if is_ternary_colon {
      ternary_pending = false
      after_ternary_colon = true
    } else {
      after_ternary_colon = false
    }

    // Track `using`/`import` lines so their `:` gets a following space.
    if tok.kind == @julia_syntax.k_using || tok.kind == @julia_syntax.k_import {
      import_context = true
    }
    if is_import_colon {
      after_import_colon = true
    } else if tok.text != ":" {
      after_import_colon = false
    }

    // Track block depth for a safety check. Delimiters do not affect indent.
    if fmt_is_open_delim(tok.text) {
      depth += 1
    } else if fmt_is_close_delim(tok.text) {
      depth = Int32::max(0, depth - 1)
    }

    // A `for` inside an open bracket/paren/curly is a comprehension/generator
    // (`[f(x) for x in xs]`, `(i for i in 1:n)`), not a block: it is closed by
    // the delimiter, not by an `end`. Counting it as a block would leave the
    // safety `indent` check unbalanced and make the whole document fall back
    // to the unformatted source. Block `for` statements never appear inside a
    // delimiter, so `depth > 0` reliably distinguishes the two.
    let bracket_for = tok.kind == @julia_syntax.k_for && depth > 0
    if fmt_is_open_block(tok.kind) && !bracket_for {
      indent += 1
    } else if is_cont {
      indent += 1
    }

    prev_unary = cur_unary
    prev = Some(tok)
  }

  let result = out.to_string()
  // Safety: unbalanced block keywords would produce a broken indent. Fall back.
  if indent != 0 || depth != 0 {
    return text
  }
  if !result.is_empty() && !result.has_suffix("\n") {
    return result + "\n"
  }
  result
}
