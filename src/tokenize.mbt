///|
/// A raw lexer token. `start` and `end` are UTF-8 byte offsets; `end` is
/// exclusive. This corresponds to JuliaSyntax's RawToken.startbyte and
/// endbyte+1 respectively.
pub(all) struct RawToken {
  kind : Kind
  start : Int32
  end : Int32
  precedence : Int32
  mut preceding_whitespace : Bool
}

///|
pub struct StringState {
  triplestr : Bool
  raw : Bool
  delim : Int32
  paren_depth : Int32
}

///|
pub struct Lexer {
  source : SourceBytes
  mut token_start : Int32
  mut last_token : Kind
  string_states : Array[StringState]
  mut c1 : Int32
  mut c2 : Int32
  mut c3 : Int32
  mut c4 : Int32
  mut p1 : Int32
  mut p2 : Int32
  mut p3 : Int32
  mut p4 : Int32
}

///|
pub fn Lexer::new(source : SourceBytes) -> Lexer {
  Lexer::new_at(source, 0)
}

///|
pub fn Lexer::new_at(source : SourceBytes, start : Int32) -> Lexer {
  let mut c2 = -1
  let mut c3 = -1
  let mut c4 = -1
  let mut p2 = start
  let mut p3 = start
  let mut p4 = start
  let (ch2, w2) = source.decode_at(start)
  if w2 > 0 {
    c2 = ch2
    p2 = start + w2
    let (ch3, w3) = source.decode_at(p2)
    if w3 > 0 {
      c3 = ch3
      p3 = p2 + w3
      let (ch4, w4) = source.decode_at(p3)
      if w4 > 0 {
        c4 = ch4
        p4 = p3 + w4
      } else {
        p4 = p3
      }
    } else {
      p3 = p2
      p4 = p2
    }
  }
  {
    source,
    token_start: start,
    last_token: k_error,
    string_states: [],
    c1: 32,
    c2,
    c3,
    c4,
    p1: start,
    p2,
    p3,
    p4,
  }
}

///|
pub fn tokenize(text : String) -> Array[RawToken] {
  tokenize_bytes(SourceBytes::new(text))
}

///|
pub fn tokenize_bytes(source : SourceBytes) -> Array[RawToken] {
  let lexer = Lexer::new(source)
  let result : Array[RawToken] = []
  while true {
    let token = lexer.next_token()
    let done = token.kind == k_end_marker
    result.push(token)
    if done {
      break
    }
  }
  result
}

///|
fn Lexer::position(self : Lexer) -> Int32 {
  self.p1
}

///|
fn Lexer::_peekchar(self : Lexer) -> Int32 {
  self.c2
}

///|
fn Lexer::dpeekchar(self : Lexer) -> (Int32, Int32) {
  (self.c2, self.c3)
}

///|
fn Lexer::peekchar3(self : Lexer) -> (Int32, Int32, Int32) {
  (self.c2, self.c3, self.c4)
}

///|
fn Lexer::readchar(self : Lexer) -> Int32 {
  let result = self.c2
  self.c1 = self.c2
  self.c2 = self.c3
  self.c3 = self.c4
  self.p1 = self.p2
  self.p2 = self.p3
  self.p3 = self.p4
  let (c, width) = self.source.decode_at(self.p4)
  if width == 0 {
    self.c4 = -1
  } else {
    self.c4 = c
  }
  self.p4 = self.p4 + width
  result
}

///|
fn Lexer::accept_cp(self : Lexer, c : Int32) -> Bool {
  if self.c2 == c {
    self.readchar() |> ignore
    true
  } else {
    false
  }
}

///|
fn Lexer::accept_if(self : Lexer, pred : (Int32) -> Bool) -> Bool {
  if self.c2 >= 0 && pred(self.c2) {
    self.readchar() |> ignore
    true
  } else {
    false
  }
}

///|
fn Lexer::accept_one_of(self : Lexer, chars : String) -> Bool {
  let cp = self.c2
  if cp < 0 {
    return false
  }
  for c in chars {
    if c.to_uint() == cp.reinterpret_as_uint() {
      self.readchar() |> ignore
      return true
    }
  }
  false
}

///|
fn Lexer::accept_batch_if(self : Lexer, pred : (Int32) -> Bool) -> Bool {
  let mut ok = false
  while self.c2 >= 0 && pred(self.c2) {
    self.readchar() |> ignore
    ok = true
  }
  ok
}

///|
fn Lexer::start_token(self : Lexer) -> Unit {
  self.token_start = self.p1
}

///|
fn Lexer::emit(
  self : Lexer,
  kind : Kind,
  precedence~ : Int32 = PREC_NONE,
) -> RawToken {
  let token = RawToken::{
    kind,
    start: self.token_start,
    end: self.position(),
    precedence,
    preceding_whitespace: false,
  }
  self.last_token = kind
  token
}

///|
/// Julia `is_identifier_char(c)` / `is_identifier_start_char(c)` /
/// `is_never_id_char(c)` / `is_operator_start_char(c)` / `isopsuffix(c)` are
/// Unicode predicates generated into range tables.
pub fn is_identifier_char(cp : Int32) -> Bool {
  is_julia_id_codepoint(cp)
}

///|
pub fn is_identifier_start_char(cp : Int32) -> Bool {
  is_julia_id_start_codepoint(cp)
}

///|
pub fn is_invisible_char(cp : Int32) -> Bool {
  is_julia_invisible_codepoint(cp)
}

///|
pub fn is_never_id_char(cp : Int32) -> Bool {
  is_julia_never_id_codepoint(cp)
}

///|
pub fn is_operator_start_char(cp : Int32) -> Bool {
  is_julia_operator_start_codepoint(cp)
}

///|
pub fn isopsuffix(cp : Int32) -> Bool {
  is_julia_opsuffix_codepoint(cp)
}

///|
/// Julia `is_dottable_operator_start_char(c)`.
pub fn is_dottable_operator_start_char(cp : Int32) -> Bool {
  cp != '?'.to_int() &&
  cp != '$'.to_int() &&
  cp != ':'.to_int() &&
  cp != '\''.to_int() &&
  cp != '#'.to_int() &&
  cp != '@'.to_int() &&
  is_operator_start_char(cp)
}

///|
fn optakesuffix(k : Kind) -> Bool {
  is_operator_kind(k) &&
  !((k.value >= k_begin_assignments.value && k.value <= k_end_assignments.value) ||
  k == k_sym_u3f ||
  k == k_sym_u3c_u3a ||
  k == k_sym_u3e_u3a ||
  k == k_sym_u26_u26 ||
  k == k_sym_u7c_u7c ||
  k == k_in ||
  k == k_isa ||
  k == k_sym_u3a ||
  k == k_sym_u24 ||
  k == k_sym_u3a_u3a ||
  k == k_where ||
  k == k_sym_u2e ||
  k == k_sym_u21 ||
  k == k_sym_u2e_u27 ||
  k == k_sym_u2d_u3e ||
  (k.value >= k_sym_uac.value && k.value <= k_sym_u221c.value))
}

///|
fn Lexer::emit_operator(
  self : Lexer,
  kind : Kind,
  precedence : Int32,
  take_suffix~ : Bool = optakesuffix(kind),
) -> RawToken {
  let mut outkind = kind
  if take_suffix {
    while is_julia_opsuffix_codepoint(self.c2) {
      self.readchar() |> ignore
      outkind = k_operator
    }
  }
  self.emit(outkind, precedence~)
}

///|
fn Lexer::compound_assign_follows(self : Lexer) -> Bool {
  let (pc, ppc) = self.dpeekchar()
  pc == '='.to_int() && ppc != '='.to_int() && ppc != '>'.to_int()
}

///|
fn Lexer::emit_operator_or_compound_assign(
  self : Lexer,
  kind : Kind,
  precedence : Int32,
) -> RawToken {
  if self.compound_assign_follows() {
    self.emit_operator(k_operator, PREC_COMPOUND_ASSIGN)
  } else {
    self.emit_operator(kind, precedence)
  }
}

///|
fn Lexer::emit_wrapping_or_compound(
  self : Lexer,
  kind : Kind,
  precedence : Int32,
) -> RawToken {
  self.emit_wrapping_operator_or_compound_assign(kind, precedence)
}

///|
/// Julia `emit_wrapping_operator_or_compound_assign(l, kind, prec)`.
fn Lexer::emit_wrapping_operator_or_compound_assign(
  self : Lexer,
  kind : Kind,
  precedence : Int32,
) -> RawToken {
  if self.compound_assign_follows() {
    self.emit_operator(kind, PREC_COMPOUND_ASSIGN)
  } else {
    self.emit_operator(kind, precedence)
  }
}

///|
fn Lexer::next_token(self : Lexer, start~ : Bool = true) -> RawToken {
  if start {
    self.start_token()
  }
  if self.string_states.length() != 0 {
    self.lex_string_chunk()
  } else {
    let c = self.readchar()
    self.next_token_char(c)
  }
}

///|
fn Lexer::next_token_char(self : Lexer, c : Int32) -> RawToken {
  if c == -1 {
    self.emit(k_end_marker)
  } else if is_julia_whitespace_codepoint(c) {
    self.lex_whitespace(c)
  } else if c == '['.to_int() {
    self.emit(k_sym_u5b)
  } else if c == ']'.to_int() {
    self.emit(k_sym_u5d)
  } else if c == '{'.to_int() {
    self.emit(k_sym_u7b)
  } else if c == ';'.to_int() {
    self.emit(k_sym_u3b)
  } else if c == '}'.to_int() {
    self.emit(k_sym_u7d)
  } else if c == '('.to_int() {
    self.emit(k_sym_u28)
  } else if c == ')'.to_int() {
    self.emit(k_sym_u29)
  } else if c == ','.to_int() {
    self.emit(k_sym_u2c)
  } else if c == '*'.to_int() {
    self.lex_star()
  } else if c == '^'.to_int() {
    self.lex_circumflex()
  } else if c == '@'.to_int() {
    self.emit(k_sym_u40)
  } else if c == '?'.to_int() {
    self.emit(k_sym_u3f)
  } else if c == '$'.to_int() {
    self.lex_dollar()
  } else if c == 0x22BB {
    self.lex_xor()
  } else if c == '~'.to_int() {
    self.emit(k_sym_u7e)
  } else if c == '#'.to_int() {
    self.lex_comment()
  } else if c == '='.to_int() {
    self.lex_equal()
  } else if c == '!'.to_int() {
    self.lex_exclaim()
  } else if c == '>'.to_int() {
    self.lex_greater()
  } else if c == '<'.to_int() {
    self.lex_less()
  } else if c == ':'.to_int() {
    self.lex_colon()
  } else if c == '|'.to_int() {
    self.lex_bar()
  } else if c == '&'.to_int() {
    self.lex_amper()
  } else if c == '\''.to_int() {
    self.lex_prime()
  } else if c == 0x00F7 {
    self.lex_division()
  } else if c == '"'.to_int() {
    self.lex_quote()
  } else if c == '%'.to_int() {
    self.lex_percent()
  } else if c == '/'.to_int() {
    self.lex_forwardslash()
  } else if c == '\\'.to_int() {
    self.lex_backslash()
  } else if c == '.'.to_int() {
    self.lex_dot()
  } else if c == '+'.to_int() {
    self.lex_plus()
  } else if c == '-'.to_int() {
    self.lex_minus()
  } else if c == '`'.to_int() {
    self.lex_backtick()
  } else if c == 0x2212 {
    self.emit_operator_or_compound_assign(k_sym_u2d, PREC_PLUS)
  } else if c == 0x2208 {
    self.emit_operator(k_sym_u2208, PREC_COMPARISON)
  } else if c == 0x22C6 {
    self.emit_operator(k_sym_u22c6, PREC_TIMES)
  } else if c == 0x00B1 {
    self.emit_operator(k_sym_ub1, PREC_PLUS)
  } else if c == 0x2213 {
    self.emit_operator(k_sym_u2213, PREC_PLUS)
  } else if c == 0x00AC {
    self.emit(k_sym_uac)
  } else if c == 0x221A {
    self.emit(k_sym_u221a)
  } else if c == 0x221B {
    self.emit(k_sym_u221b)
  } else if c == 0x221C {
    self.emit(k_sym_u221c)
  } else if c == 0x2254 {
    self.emit_operator(k_sym_u2254, PREC_ASSIGNMENT)
  } else if c == 0x2A74 {
    self.emit_operator(k_sym_u2a74, PREC_ASSIGNMENT)
  } else if c == 0x2255 {
    self.emit_operator(k_sym_u2255, PREC_ASSIGNMENT)
  } else if generic_operator_precedence(c) != PREC_NONE {
    let prec = generic_operator_precedence(c)
    // Julia tokenizer uses emit_operator here: Unicode operators such as `⋅`
    // never form compound assignments (`⋅=5` parses as `⋅ = 5`).
    self.emit_operator(k_operator, prec)
  } else if is_julia_id_start_codepoint(c) {
    self.lex_identifier(c)
  } else if is_ascii_digit_codepoint(c) {
    self.lex_digit(k_integer)
  } else {
    let kind = if c == -2 {
      k_error_invalid_utf8
    } else if is_julia_invisible_codepoint(c) {
      k_error_invisible_char
    } else if is_julia_id_codepoint(c) {
      k_error_identifier_start
    } else {
      k_error_unknown_character
    }
    self.emit(kind)
  }
}

///|
fn update_bidi_state(state : (Int32, Int32), c : Int32) -> (Int32, Int32) {
  let (embedding0, isolate0) = state
  let mut embedding = embedding0
  let mut isolate = isolate0
  if c == '\n'.to_int() {
    embedding = 0
    isolate = 0
  } else if c == 0x202A || c == 0x202B || c == 0x202D || c == 0x202E {
    embedding += 1
  } else if c == 0x202C {
    embedding -= 1
  } else if c == 0x2066 || c == 0x2067 || c == 0x2068 {
    isolate += 1
  } else if c == 0x2069 {
    isolate -= 1
  }
  (embedding, isolate)
}

///|
fn Lexer::string_terminates(self : Lexer, delim : Int32, triple : Bool) -> Bool {
  if triple {
    let (c1, c2, c3) = self.peekchar3()
    c1 == delim && c2 == delim && c3 == delim
  } else {
    self.c2 == delim
  }
}

///|
fn Lexer::replace_last_string_state(self : Lexer, state : StringState) -> Unit {
  self.string_states[self.string_states.length() - 1] = state
}

///|
fn Lexer::lex_string_chunk(self : Lexer) -> RawToken {
  let index = self.string_states.length() - 1
  let state = self.string_states[index]
  if state.paren_depth > 0 {
    let c = self.readchar()
    if c == '('.to_int() {
      self.replace_last_string_state({
        ..state,
        paren_depth: state.paren_depth + 1,
      })
      return self.emit(k_sym_u28)
    } else if c == ')'.to_int() {
      self.replace_last_string_state({
        ..state,
        paren_depth: state.paren_depth - 1,
      })
      return self.emit(k_sym_u29)
    } else {
      return self.next_token_char(c)
    }
  }
  let pc = self.c2
  if self.last_token == k_sym_u24 {
    if pc == '('.to_int() {
      self.readchar() |> ignore
      self.replace_last_string_state({
        ..state,
        paren_depth: state.paren_depth + 1,
      })
      return self.emit(k_sym_u28)
    } else if is_julia_id_start_codepoint(pc) {
      let c = self.readchar()
      return self.lex_identifier(c)
    }
  } else if self.last_token == k_identifier &&
    !(pc == -1 ||
    is_julia_operator_start_codepoint(pc) ||
    is_julia_never_id_codepoint(pc)) {
    self.readchar() |> ignore
    return self.emit(k_error_invalid_interpolation_terminator)
  }
  if pc == -1 {
    return self.emit(k_end_marker)
  } else if !state.raw && pc == '$'.to_int() {
    self.readchar() |> ignore
    return self.emit(k_sym_u24)
  } else if !state.raw && pc == '\\'.to_int() {
    let (_, pc2) = self.dpeekchar()
    if pc2 == '\r'.to_int() || pc2 == '\n'.to_int() {
      self.readchar() |> ignore
      self.readchar() |> ignore
      if pc2 == '\r'.to_int() && self.c2 == '\n'.to_int() {
        self.readchar() |> ignore
      }
      while self.c2 == ' '.to_int() || self.c2 == '\t'.to_int() {
        self.readchar() |> ignore
      }
      return self.emit(k_whitespace)
    }
  } else if pc == state.delim &&
    self.string_terminates(state.delim, state.triplestr) {
    if state.delim == '\''.to_int() &&
      self.last_token == k_sym_u27 &&
      self.c3 == '\''.to_int() {
      self.readchar() |> ignore
      return self.emit(k_char)
    }
    self.string_states.pop() |> ignore
    self.readchar() |> ignore
    if state.triplestr {
      self.readchar() |> ignore
      self.readchar() |> ignore
      return self.emit(
        if state.delim == '"'.to_int() {
          k_sym_u22_u22_u22
        } else {
          k_sym_u60_u60_u60
        },
      )
    } else {
      return self.emit(
        if state.delim == '"'.to_int() {
          k_sym_u22
        } else if state.delim == '`'.to_int() {
          k_sym_u60
        } else {
          k_sym_u27
        },
      )
    }
  }
  let mut bidi_state = (0, 0)
  let mut valid = true
  if state.raw {
    while true {
      let pc = self.c2
      if self.string_terminates(state.delim, state.triplestr) || pc == -1 {
        break
      } else if state.triplestr && (pc == '\n'.to_int() || pc == '\r'.to_int()) {
        self.readchar() |> ignore
        if pc == '\n'.to_int() {
          bidi_state = (0, 0)
        } else if pc == '\r'.to_int() && self.c2 == '\n'.to_int() {
          bidi_state = (0, 0)
          self.readchar() |> ignore
        }
        break
      }
      let c = self.readchar()
      if c == '\\'.to_int() {
        let mut n = 1
        while self.c2 == '\\'.to_int() {
          self.readchar() |> ignore
          n += 1
        }
        if self.c2 == state.delim && n % 2 == 1 {
          self.readchar() |> ignore
        }
      }
      bidi_state = update_bidi_state(bidi_state, c)
      valid = valid && c != -2
    }
  } else {
    while true {
      let pc = self.c2
      if pc == '$'.to_int() || pc == -1 {
        break
      } else if state.triplestr && (pc == '\n'.to_int() || pc == '\r'.to_int()) {
        self.readchar() |> ignore
        if pc == '\n'.to_int() {
          bidi_state = (0, 0)
        } else if pc == '\r'.to_int() && self.c2 == '\n'.to_int() {
          self.readchar() |> ignore
          bidi_state = (0, 0)
        }
        break
      } else if pc == state.delim &&
        self.string_terminates(state.delim, state.triplestr) {
        break
      } else if pc == '\\'.to_int() {
        let (_, pc2, pc3) = self.peekchar3()
        if pc2 == '\r'.to_int() || pc2 == '\n'.to_int() {
          if pc2 == '\n'.to_int() || pc3 == '\n'.to_int() {
            bidi_state = (0, 0)
          }
          break
        }
      }
      let mut c = self.readchar()
      if c == '\\'.to_int() {
        c = self.readchar()
        if c == -1 {
          break
        }
      }
      bidi_state = update_bidi_state(bidi_state, c)
      valid = valid && c != -2
    }
  }
  let outkind = if !valid {
    k_error_invalid_utf8
  } else if state.delim == '\''.to_int() {
    k_char
  } else if bidi_state != (0, 0) {
    k_error_bidi_formatting
  } else if state.delim == '"'.to_int() {
    k_string
  } else if state.delim == '`'.to_int() {
    k_cmd_string
  } else {
    k_error
  }
  self.emit(outkind)
}

///|
/// Julia `emit_trivia(l, kind)`: build a trivia token without consuming more
/// input and record it as the last lexer token.
fn Lexer::emit_trivia(self : Lexer, kind : Kind) -> RawToken {
  let tok : RawToken = {
    kind,
    start: self.token_start,
    end: self.position(),
    precedence: PREC_NONE,
    preceding_whitespace: false,
  }
  self.last_token = kind
  tok
}

///|
fn Lexer::lex_whitespace(self : Lexer, first : Int32) -> RawToken {
  let mut kind = k_whitespace
  let mut c = first
  while true {
    if c == '\n'.to_int() {
      kind = k_newline_ws
    }
    let (pc, ppc) = self.dpeekchar()
    if !is_julia_whitespace_codepoint(pc) ||
      (
        kind == k_newline_ws &&
        (pc == '\n'.to_int() || (pc == '\r'.to_int() && ppc == '\n'.to_int()))
      ) {
      break
    }
    c = self.readchar()
  }
  self.emit_trivia(kind)
}

///|
fn Lexer::lex_comment(self : Lexer) -> RawToken {
  if self.c2 != '='.to_int() {
    let mut valid = true
    let mut finished = false
    while !finished {
      let (pc, ppc) = self.dpeekchar()
      if pc == '\n'.to_int() ||
        (pc == '\r'.to_int() && ppc == '\n'.to_int()) ||
        pc == -1 {
        finished = true
        return if valid {
          self.emit_trivia(k_comment)
        } else {
          self.emit(k_error_invalid_utf8)
        }
      } else {
        valid = valid && pc != -2
        self.readchar() |> ignore
      }
    }
    return self.emit_trivia(k_comment)
  }
  let mut c = self.readchar()
  let mut bidi_state = (0, 0)
  let mut skip = true
  let mut nesting = 1
  let mut valid = true
  let mut finished = false
  let mut result = k_comment
  while !finished {
    if c == -1 {
      result = k_error_eof_multi_comment
      finished = true
    } else {
      let nc = self.readchar()
      bidi_state = update_bidi_state(bidi_state, nc)
      valid = valid && nc != -2
      if skip {
        skip = false
      } else if c == '#'.to_int() && nc == '='.to_int() {
        nesting += 1
        skip = true
      } else if c == '='.to_int() && nc == '#'.to_int() {
        nesting -= 1
        skip = true
        if nesting == 0 {
          result = if !valid {
            k_error_invalid_utf8
          } else if bidi_state != (0, 0) {
            k_error_bidi_formatting
          } else {
            k_comment
          }
          finished = true
        }
      }
      c = nc
    }
  }
  self.emit(result)
}
