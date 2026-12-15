///|
fn Lexer::lex_greater(self : Lexer) -> RawToken {
  if self.accept_cp('>'.to_int()) {
    self.accept_cp('>'.to_int()) |> ignore
    self.emit_operator_or_compound_assign(k_operator, PREC_BITSHIFT)
  } else if self.accept_cp('='.to_int()) {
    self.emit_operator(k_operator, PREC_COMPARISON)
  } else if self.accept_cp(':'.to_int()) {
    self.emit(k_sym_u3e_u3a)
  } else {
    self.emit_operator(k_sym_u3e, PREC_COMPARISON)
  }
}

///|
fn Lexer::lex_less(self : Lexer) -> RawToken {
  if self.accept_cp('<'.to_int()) {
    self.emit_operator_or_compound_assign(k_operator, PREC_BITSHIFT)
  } else if self.accept_cp('='.to_int()) {
    self.emit_operator(k_operator, PREC_COMPARISON)
  } else if self.accept_cp(':'.to_int()) {
    self.emit(k_sym_u3c_u3a)
  } else if self.accept_cp('|'.to_int()) {
    self.emit_operator(k_operator, PREC_PIPE_LT)
  } else if self.c2 == '-'.to_int() && self.c3 == '-'.to_int() {
    self.readchar() |> ignore
    self.readchar() |> ignore
    if self.accept_cp('-'.to_int()) {
      self.emit(k_error_invalid_operator)
    } else if self.accept_cp('>'.to_int()) {
      self.emit_operator(k_operator, PREC_ARROW)
    } else if self.accept_cp('-'.to_int()) {
      self.emit(k_error_invalid_operator)
    } else {
      self.emit_operator(k_operator, PREC_ARROW)
    }
  } else {
    self.emit_operator(k_sym_u3c, PREC_COMPARISON)
  }
}

///|
fn Lexer::lex_equal(self : Lexer) -> RawToken {
  if self.accept_cp('='.to_int()) {
    self.accept_cp('='.to_int()) |> ignore
    self.emit_operator(k_operator, PREC_COMPARISON)
  } else if self.accept_cp('>'.to_int()) {
    self.emit_operator(k_operator, PREC_PAIRARROW)
  } else {
    self.emit(k_sym_u3d)
  }
}

///|
fn Lexer::lex_colon(self : Lexer) -> RawToken {
  if self.accept_cp(':'.to_int()) {
    self.emit(k_sym_u3a_u3a)
  } else if self.accept_cp('='.to_int()) {
    self.emit(k_sym_u3a_u3d)
  } else {
    self.emit_operator(k_sym_u3a, PREC_COLON)
  }
}

///|
fn Lexer::lex_exclaim(self : Lexer) -> RawToken {
  if self.accept_cp('='.to_int()) {
    self.accept_cp('='.to_int()) |> ignore
    self.emit_operator(k_operator, PREC_COMPARISON)
  } else {
    self.emit(k_sym_u21)
  }
}

///|
fn Lexer::lex_percent(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_operator, PREC_TIMES)
}

///|
fn Lexer::lex_bar(self : Lexer) -> RawToken {
  if self.accept_cp('>'.to_int()) {
    self.emit_operator(k_operator, PREC_PIPE_GT)
  } else if self.accept_cp('|'.to_int()) {
    self.emit(k_sym_u7c_u7c)
  } else {
    self.emit_operator_or_compound_assign(k_operator, PREC_PLUS)
  }
}

///|
fn Lexer::lex_plus(self : Lexer) -> RawToken {
  if self.accept_cp('+'.to_int()) {
    self.emit_operator(k_sym_u2b_u2b, PREC_PLUS)
  } else if self.accept_cp('%'.to_int()) {
    self.emit_wrapping_or_compound(k_sym_u2b_u25, PREC_PLUS)
  } else {
    self.emit_operator_or_compound_assign(k_sym_u2b, PREC_PLUS)
  }
}

///|
fn Lexer::lex_minus(self : Lexer) -> RawToken {
  if self.accept_cp('-'.to_int()) {
    if self.accept_cp('>'.to_int()) {
      self.emit_operator(k_sym_u2d_u2d_u3e, PREC_ARROW)
    } else {
      self.emit(k_error_invalid_operator)
    }
  } else if self.last_token != k_sym_u2e && self.accept_cp('>'.to_int()) {
    self.emit_operator(k_sym_u2d_u3e, PREC_ARROW)
  } else if self.accept_cp('%'.to_int()) {
    self.emit_wrapping_or_compound(k_sym_u2d_u25, PREC_PLUS)
  } else {
    self.emit_operator_or_compound_assign(k_sym_u2d, PREC_PLUS)
  }
}

///|
fn Lexer::lex_star(self : Lexer) -> RawToken {
  if self.accept_cp('*'.to_int()) {
    self.emit(k_sym_e_r_r_o_r_u2a_u2a)
  } else if self.accept_cp('%'.to_int()) {
    self.emit_wrapping_or_compound(k_sym_u2a_u25, PREC_TIMES)
  } else {
    self.emit_operator_or_compound_assign(k_sym_u2a, PREC_TIMES)
  }
}

///|
fn Lexer::lex_circumflex(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_operator, PREC_POWER)
}

///|
fn Lexer::lex_division(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_operator, PREC_TIMES)
}

///|
fn Lexer::lex_dollar(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_sym_u24, PREC_PLUS)
}

///|
fn Lexer::lex_xor(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_operator, PREC_PLUS)
}

///|
fn Lexer::accept_number(self : Lexer, pred : (Int32) -> Bool) -> Bool {
  let mut lexed = false
  let mut done = false
  while !done {
    let (pc, ppc) = self.dpeekchar()
    if pc == '_'.to_int() && !pred(ppc) {
      done = true
    } else if pred(pc) || pc == '_'.to_int() {
      self.readchar() |> ignore
      lexed = true
    } else {
      done = true
    }
  }
  lexed
}

///|
fn is_binary_cp(c : Int32) -> Bool {
  c == '0'.to_int() || c == '1'.to_int()
}

///|
fn is_octal_cp(c : Int32) -> Bool {
  c >= '0'.to_int() && c <= '7'.to_int()
}

///|
fn is_exponent_sign(c : Int32) -> Bool {
  c == '+'.to_int() || c == '-'.to_int() || c == 0x2212
}

///|
fn Lexer::lex_digit(self : Lexer, initial_kind : Kind) -> RawToken {
  let mut kind = initial_kind
  self.accept_number(is_ascii_digit_codepoint) |> ignore
  let pair0 = self.dpeekchar()
  let mut pc = pair0.0
  let mut ppc = pair0.1
  let mut had_digits = false
  if pc == '.'.to_int() {
    if ppc == '.'.to_int() {
      return self.emit(kind)
    } else if kind == k_float {
      self.readchar() |> ignore
      return self.emit(k_error_invalid_numeric_constant)
    } else if is_julia_operator_start_codepoint(ppc) &&
      ppc != '?'.to_int() &&
      ppc != '$'.to_int() &&
      ppc != ':'.to_int() &&
      ppc != '\''.to_int() &&
      ppc != '#'.to_int() &&
      ppc != '@'.to_int() {
      self.readchar() |> ignore
      return self.emit(k_error_ambiguous_numeric_constant)
    }
    self.readchar() |> ignore
    kind = k_float
    if self.accept_cp('_'.to_int()) {
      return self.emit(k_error_invalid_numeric_constant)
    }
    let had_fraction_digs = self.accept_number(is_ascii_digit_codepoint)
    let pair = self.dpeekchar()
    pc = pair.0
    ppc = pair.1
    if (pc == 'e'.to_int() || pc == 'E'.to_int() || pc == 'f'.to_int()) &&
      (is_ascii_digit_codepoint(ppc) || is_exponent_sign(ppc)) {
      kind = if pc == 'f'.to_int() { k_float32 } else { k_float }
      self.readchar() |> ignore
      self.accept_if(is_exponent_sign) |> ignore
      if self.accept_batch_if(is_ascii_digit_codepoint) {
        let (pc2, ppc2) = self.dpeekchar()
        if pc2 == '.'.to_int() &&
          ppc2 != '.'.to_int() &&
          !is_dottable_operator_start(ppc2) {
          self.readchar() |> ignore
          return self.emit(k_error_invalid_numeric_constant)
        }
      } else {
        return self.emit(k_error_invalid_numeric_constant)
      }
    } else if pc == '.'.to_int() &&
      ppc != '.'.to_int() &&
      !is_dottable_operator_start(ppc) {
      self.readchar() |> ignore
      return self.emit(k_error_invalid_numeric_constant)
    } else if !had_fraction_digs &&
      (
        is_julia_id_start_codepoint(pc) ||
        pc == '('.to_int() ||
        pc == '['.to_int() ||
        pc == '{'.to_int() ||
        pc == '@'.to_int() ||
        pc == '`'.to_int() ||
        pc == '"'.to_int()
      ) {
      return self.emit(k_error_ambiguous_numeric_dot_multiply)
    }
  } else if (pc == 'e'.to_int() || pc == 'E'.to_int() || pc == 'f'.to_int()) &&
    (is_ascii_digit_codepoint(ppc) || is_exponent_sign(ppc)) {
    kind = if pc == 'f'.to_int() { k_float32 } else { k_float }
    self.readchar() |> ignore
    self.accept_if(is_exponent_sign) |> ignore
    if self.accept_batch_if(is_ascii_digit_codepoint) {
      let (pc2, ppc2) = self.dpeekchar()
      if pc2 == '.'.to_int() &&
        ppc2 != '.'.to_int() &&
        !is_dottable_operator_start(ppc2) {
        self.accept_cp('.'.to_int()) |> ignore
        return self.emit(k_error_invalid_numeric_constant)
      }
    } else {
      return self.emit(k_error_invalid_numeric_constant)
    }
  } else if self.position() - self.token_start == 1 && self.c1 == '0'.to_int() {
    let mut is_bin_oct_hex = false
    let mut isfloat = false
    if pc == 'x'.to_int() {
      kind = k_hex_int
      self.readchar() |> ignore
      had_digits = self.accept_number(is_hex_codepoint)
      let (pc2, ppc2) = self.dpeekchar()
      if pc2 == '.'.to_int() && ppc2 != '.'.to_int() {
        self.readchar() |> ignore
        let more = self.accept_number(is_hex_codepoint)
        had_digits = had_digits || more
        isfloat = true
      }
      if self.accept_one_of("pP") {
        kind = k_float
        self.accept_if(is_exponent_sign) |> ignore
        if !self.accept_number(is_ascii_digit_codepoint) || !had_digits {
          return self.emit(k_error_invalid_numeric_constant)
        }
        let (pc2, ppc2) = self.dpeekchar()
        if pc2 == '.'.to_int() &&
          ppc2 != '.'.to_int() &&
          !is_dottable_operator_start(ppc2) {
          self.accept_batch_if(fn(c) {
            c == '.'.to_int() || is_ascii_digit_codepoint(c)
          })
          |> ignore
          return self.emit(k_error_invalid_numeric_constant)
        }
      } else if isfloat {
        return self.emit(k_error_hex_float_must_contain_p)
      }
      is_bin_oct_hex = !isfloat
    } else if pc == 'b'.to_int() {
      self.readchar() |> ignore
      had_digits = self.accept_number(is_binary_cp)
      kind = k_bin_int
      is_bin_oct_hex = true
    } else if pc == 'o'.to_int() {
      self.readchar() |> ignore
      had_digits = self.accept_number(is_octal_cp)
      kind = k_oct_int
      is_bin_oct_hex = true
    }
    if is_bin_oct_hex {
      pc = self.c2
      if !had_digits ||
        is_ascii_digit_codepoint(pc) ||
        is_julia_id_start_codepoint(pc) {
        self.accept_batch_if(fn(c) {
          is_ascii_digit_codepoint(c) || is_julia_id_start_codepoint(c)
        })
        |> ignore
        return self.emit(k_error_invalid_numeric_constant)
      }
    }
  }
  self.emit(kind)
}

///|
fn is_dottable_operator_start(c : Int32) -> Bool {
  is_dottable_operator_start_char(c)
}

///|
fn Lexer::lex_prime(self : Lexer) -> RawToken {
  let last = self.last_token
  if (is_identifier_kind(last) && last != k_operator) ||
    is_contextual_keyword_kind(last) ||
    is_word_operator_kind(last) ||
    last == k_sym_u2e ||
    last == k_sym_u29 ||
    last == k_sym_u5d ||
    last == k_sym_u7d ||
    last == k_sym_u27 ||
    last == k_end ||
    last == k_sym_u22_u22_u22 ||
    is_literal_kind(last) {
    self.emit_operator(k_sym_u27, PREC_QUOTE)
  } else {
    self.string_states.push(StringState::{
      triplestr: false,
      raw: true,
      delim: 39,
      paren_depth: 0,
    })
    self.emit(k_sym_u27)
  }
}

///|
fn Lexer::lex_amper(self : Lexer) -> RawToken {
  if self.accept_cp('&'.to_int()) {
    self.emit(k_sym_u26_u26)
  } else {
    self.emit_operator_or_compound_assign(k_sym_u26, PREC_TIMES)
  }
}

///|
fn Lexer::lex_quote(self : Lexer) -> RawToken {
  // Julia compares `l.last_token == K"Identifier"` exactly: K"Operator" also
  // lives inside the identifiers value range, but `x="..."` is not a raw
  // string while `x"..."` is.
  let raw = self.last_token == k_identifier ||
    is_contextual_keyword_kind(self.last_token) ||
    is_word_operator_kind(self.last_token)
  let (pc, dpc) = self.dpeekchar()
  let triple = pc == '"'.to_int() && dpc == '"'.to_int()
  self.string_states.push(StringState::{
    triplestr: triple,
    raw,
    delim: 34,
    paren_depth: 0,
  })
  if triple {
    self.readchar() |> ignore
    self.readchar() |> ignore
    self.emit(k_sym_u22_u22_u22)
  } else {
    self.emit(k_sym_u22)
  }
}

///|
fn Lexer::lex_forwardslash(self : Lexer) -> RawToken {
  let prec = if self.accept_cp('/'.to_int()) {
    PREC_RATIONAL
  } else {
    PREC_TIMES
  }
  self.emit_operator_or_compound_assign(k_operator, prec)
}

///|
fn Lexer::lex_backslash(self : Lexer) -> RawToken {
  self.emit_operator_or_compound_assign(k_operator, PREC_TIMES)
}

///|
fn Lexer::lex_dot(self : Lexer) -> RawToken {
  if self.last_token == k_sym_u40 {
    if self.accept_cp('.'.to_int()) &&
      !self.accept_cp('.'.to_int()) &&
      is_dottable_operator_start(self.c2) {
      self.readchar() |> ignore
      return self.emit(k_error_invalid_operator)
    }
    self.emit(k_identifier)
  } else if self.last_token != k_sym_u2e && is_ascii_digit_codepoint(self.c2) {
    self.lex_digit(k_float)
  } else {
    self.emit(k_sym_u2e)
  }
}

///|
fn Lexer::lex_backtick(self : Lexer) -> RawToken {
  let (pc, dpc) = self.dpeekchar()
  let triple = pc == '`'.to_int() && dpc == '`'.to_int()
  self.string_states.push(StringState::{
    triplestr: triple,
    raw: true,
    delim: 96,
    paren_depth: 0,
  })
  if triple {
    self.readchar() |> ignore
    self.readchar() |> ignore
    self.emit(k_sym_u60_u60_u60)
  } else {
    self.emit(k_sym_u60)
  }
}

///|
fn keyword_kind(text : String) -> Kind? {
  match text {
    "baremodule" => Some(k_baremodule)
    "begin" => Some(k_begin)
    "break" => Some(k_break)
    "catch" => Some(k_catch)
    "const" => Some(k_const)
    "continue" => Some(k_continue)
    "do" => Some(k_do)
    "else" => Some(k_else)
    "elseif" => Some(k_elseif)
    "end" => Some(k_end)
    "export" => Some(k_export)
    "finally" => Some(k_finally)
    "for" => Some(k_for)
    "function" => Some(k_function)
    "global" => Some(k_global)
    "if" => Some(k_if)
    "import" => Some(k_import)
    "let" => Some(k_let)
    "local" => Some(k_local)
    "macro" => Some(k_macro)
    "module" => Some(k_module)
    "public" => Some(k_public)
    "quote" => Some(k_quote)
    "return" => Some(k_return)
    "struct" => Some(k_struct)
    "try" => Some(k_try)
    "typegroup" => Some(k_typegroup)
    "using" => Some(k_using)
    "while" => Some(k_while)
    "in" => Some(k_in)
    "isa" => Some(k_isa)
    "where" => Some(k_where)
    "abstract" => Some(k_abstract)
    "as" => Some(k_as)
    "doc" => Some(k_doc)
    "mutable" => Some(k_mutable)
    "outer" => Some(k_outer)
    "primitive" => Some(k_primitive)
    "type" => Some(k_type)
    "var" => Some(k_var)
    _ => None
  }
}

///|
fn Lexer::lex_identifier(self : Lexer, first : Int32) -> RawToken {
  let mut n = 1
  // Grapheme clustering state approximating utf8proc's extended grapheme
  // break table.  Julia keeps non-id codepoints such as ZWJ when they occur
  // inside a grapheme sequence (e.g. emoji ZWJ sequences).
  let mut prev_zwj = false
  let mut zwj_emoji = false
  let mut prev_pictographic = is_extended_pictographic_codepoint(first)
  while true {
    let (pc, ppc) = self.dpeekchar()
    if pc == -2 {
      break
    }
    let mut absorb = is_julia_id_codepoint(pc)
    if !absorb {
      // Extend: variation selectors, combining marks, emoji modifiers and
      // keycap sequences attach to the preceding grapheme.
      absorb = is_grapheme_extend_codepoint(pc)
    }
    if !absorb && prev_zwj && zwj_emoji {
      // Extended_Pictographic ZWJ sequence: the following emoji belongs to
      // the same grapheme cluster even when it is not an id character.
      absorb = true
    }
    if pc == 0x200d || pc == 0x200c {
      // ZWNJ/ZWJ are only retained when the grapheme cluster continues after
      // them.  GB11: ZWJ x Extended_Pictographic after an emoji sequence.
      let continues = if pc == 0x200d {
        prev_pictographic && is_extended_pictographic_codepoint(ppc)
      } else {
        ppc == 0x200c || ppc == 0x200d || is_grapheme_extend_codepoint(ppc)
      }
      absorb = ppc != -2 && continues
    }
    if (pc == '!'.to_int() && ppc == '='.to_int()) || !absorb {
      break
    }
    self.readchar() |> ignore
    n += 1
    if pc == 0x200d {
      prev_zwj = true
      zwj_emoji = prev_pictographic
    } else {
      prev_zwj = false
      if pc != 0x200c && !is_grapheme_extend_codepoint(pc) {
        prev_pictographic = is_extended_pictographic_codepoint(pc)
      }
    }
  }
  let text = self.source.slice(self.token_start, self.position())
  let kind = if n > 10 {
    k_identifier
  } else if text == "true" || text == "false" {
    k_bool
  } else {
    match keyword_kind(text) {
      Some(k) => k
      None => k_identifier
    }
  }
  self.emit(kind)
}
