///|
/// Lightweight CST builder for the lint fast path.
///
/// Assembles a SyntaxNode skeleton from the fast lexer's token stream,
/// avoiding the full Pratt parser, diagnostics and literal validation.
/// Node kinds/flags mirror `build_expr_syntax_tree`; structure is driven by
/// sexpr-diffing against the reference parser on a syntax corpus. `ok=false`
/// signals the caller to fall back to the full parser.

///|
priv struct FTok {
  kind : Kind
  text : String
  start : Int32
  end : Int32
  prec : Int32
  spaced : Bool
  nl : Bool
}

///|
priv struct FastBuilder {
  toks : Array[FTok]
  mut i : Int32
  mut ok : Bool
  mut stop_colon : Int32
  mut no_juxtapose : Int32
  mut no_where : Int32
  mut allow_gen : Int32
  // true while parsing inside `[...]`: `end`/`begin` are identifiers there
  mut end_symbol : Bool
  mut paren_depth : Int32
  mut macro_stop_colon_depth : Int32
  mut in_colon_quote : Int32
  mut no_postfix : Int32
  mut space_sensitive : Int32
  mut whitespace_newline : Int32
  mut no_gen : Int32
}

///|
pub(all) struct FastTreeResult {
  root : SyntaxNode?
  ok : Bool
}

///|
const F_PREC_WHERE : Int32 = 17

///|

///|
const F_PREC_OR : Int32 = 5

///|
const F_PREC_TERNARY : Int32 = 3

///|
const F_PREC_AND : Int32 = 6

///|
const F_PREC_CMP : Int32 = 7

///|
const F_PREC_TYPE : Int32 = 16

///|
fn ftext(b : FastBuilder) -> String {
  if b.i < b.toks.length() {
    b.toks[b.i].text
  } else {
    ""
  }
}

///|
fn fkind(b : FastBuilder) -> Kind {
  if b.i < b.toks.length() {
    b.toks[b.i].kind
  } else {
    k_end_marker
  }
}

///|
fn fkind_at(b : FastBuilder, idx : Int32) -> Kind {
  if idx >= 0 && idx < b.toks.length() {
    b.toks[idx].kind
  } else {
    k_end_marker
  }
}

///|
fn fprec(b : FastBuilder) -> Int32 {
  if b.i < b.toks.length() {
    b.toks[b.i].prec
  } else {
    -1
  }
}

///|
fn f_at_end(b : FastBuilder) -> Bool {
  b.i >= b.toks.length() || b.toks[b.i].kind == k_end_marker
}

///|
fn f_is_ws(k : Kind) -> Bool {
  is_whitespace_kind(k) && k != k_newline_ws
}

///|
fn f_is_text(b : FastBuilder, s : String) -> Bool {
  ftext(b) == s
}

///|
/// Build the FTok stream from source using the fast lexer. Newline tokens are
/// kept as statement boundaries; other whitespace is dropped.
fn f_tokens(source : String) -> Array[FTok] {
  let src = SourceBytes::new(source)
  let raw = tokenize_bytes(src)
  let out : Array[FTok] = []
  let mut prev_nl = false
  // raw tokens from tokenize_bytes do not carry preceding_whitespace (that is
  // filled in by ParseStream buffering), so track it here
  let mut prev_ws = false
  for tok in raw {
    if tok.kind == k_end_marker {
      break
    }
    if tok.kind == k_newline_ws {
      prev_nl = true
      prev_ws = true
      out.push({
        kind: tok.kind,
        text: "\\n",
        start: tok.start,
        end: tok.end,
        prec: 0,
        spaced: false,
        nl: true,
      })
      continue
    }
    if f_is_ws(tok.kind) {
      prev_ws = true
      continue
    }
    let text = src.slice(tok.start, tok.end)
    out.push({
      kind: tok.kind,
      text,
      start: tok.start,
      end: tok.end,
      prec: tok.precedence,
      spaced: prev_ws,
      nl: prev_nl,
    })
    prev_ws = false
    prev_nl = false
  }
  out
}

///|
fn f_leaf(t : FTok) -> SyntaxNode {
  // The reference parser remaps non-syntactic operator atoms to Identifier
  // leaves (parse_operator_atom's remap_kind=k_identifier). Lint rules rely
  // on this kind when matching imported operator names against usages.
  let k = if is_operator_kind(t.kind) &&
    !is_syntactic_operator_kind(t.kind) &&
    t.kind != k_sym_u3f &&
    t.kind != k_sym_u2e_u27 &&
    t.kind != k_sym_u3a &&
    t.kind != k_sym_u3c_u3a &&
    t.kind != k_sym_u3e_u3a {
    k_identifier
  } else {
    t.kind
  }
  SyntaxNode::{
    head: SyntaxHead::new(k),
    start: t.start,
    span: t.end - t.start,
    orig_kind: t.kind,
    val: Some(t.text),
    children: None,
  }
}

///|
fn f_consume_leaf(b : FastBuilder) -> SyntaxNode {
  let t = b.toks[b.i]
  b.i += 1
  f_leaf(t)
}

///|
/// Consume the current token as an identifier leaf. Keywords and word
/// operators (in/isa/where) are remapped to `Identifier`, mirroring the
/// reference parser's `bump(remap_kind=k_identifier)` in atom positions
/// (after `.`, inside quotes, inside `[...]` index brackets).
fn f_ident_leaf(b : FastBuilder) -> SyntaxNode {
  let t = b.toks[b.i]
  b.i += 1
  if is_keyword_kind(t.kind) || is_word_operator_kind(t.kind) {
    SyntaxNode::{
      head: SyntaxHead::new(k_identifier),
      start: t.start,
      span: t.end - t.start,
      orig_kind: t.kind,
      val: Some(t.text),
      children: None,
    }
  } else {
    f_leaf(t)
  }
}

///|
/// Keywords that start a statement when in atom position (reference
/// `is_initial_reserved_word` plus the contextual struct/type combos).
fn f_is_stmt_start_kw(b : FastBuilder, k : Kind) -> Bool {
  if (
      k == k_mutable &&
      b.i + 1 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_struct
    ) ||
    (
      k == k_primitive &&
      b.i + 1 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_type
    ) ||
    (
      k == k_abstract &&
      b.i + 1 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_type
    ) {
    return true
  }
  // `begin` inside brackets is an identifier, not a block starter
  if k == k_begin && b.end_symbol {
    return false
  }
  k == k_begin ||
  k == k_while ||
  k == k_if ||
  k == k_for ||
  k == k_try ||
  k == k_return ||
  k == k_break ||
  k == k_continue ||
  k == k_function ||
  k == k_macro ||
  k == k_quote ||
  k == k_let ||
  k == k_local ||
  k == k_global ||
  k == k_const ||
  k == k_do ||
  k == k_struct ||
  k == k_module ||
  k == k_baremodule ||
  k == k_using ||
  k == k_import ||
  k == k_export
}

///|
fn f_is_empty_error_node(n : SyntaxNode) -> Bool {
  if n.kind() != k_error {
    return false
  }
  match n.children() {
    Some(cs) => cs.is_empty()
    None => false
  }
}

///|
fn f_expand_wrapping_kids(kids : Array[SyntaxNode]) -> Array[SyntaxNode] {
  let mut has_wrap = false
  for k in kids {
    if f_is_bare_wrapping_leaf(k) {
      has_wrap = true
      break
    }
  }
  if !has_wrap {
    return kids
  }
  let out : Array[SyntaxNode] = []
  for k in kids {
    if f_is_bare_wrapping_leaf(k) &&
      (out.is_empty() || !f_is_empty_error_node(out[out.length() - 1])) {
      out.push(f_node(k_error, NON_TERMINAL_FLAG, []))
    }
    out.push(k)
  }
  out
}

///|
fn f_node(kind : Kind, flags : Int32, kids : Array[SyntaxNode]) -> SyntaxNode {
  let start = if kids.is_empty() { 0 } else { kids[0].start() }
  let end = if kids.is_empty() {
    0
  } else {
    let last = kids[kids.length() - 1]
    last.start() + last.span()
  }
  f_node_span(kind, flags, kids, start, end)
}

///|
fn f_node_span(
  kind : Kind,
  flags : Int32,
  kids : Array[SyntaxNode],
  start : Int32,
  end : Int32,
) -> SyntaxNode {
  let ks = f_expand_wrapping_kids(kids)
  SyntaxNode::{
    head: SyntaxHead::new(kind, flags~),
    start,
    span: end - start,
    orig_kind: k_none,
    val: None,
    children: Some(ks),
  }
}

///|
fn f_error_node(b : FastBuilder) -> SyntaxNode {
  b.ok = false
  f_node(k_error, NON_TERMINAL_FLAG, [])
}

///|
/// Error-trivia leaf displayed as `(error-t)` in sexpr.
fn f_error_t_leaf(b : FastBuilder) -> SyntaxNode {
  let pos = if f_at_end(b) { 0 } else { b.toks[b.i].start }
  SyntaxNode::{
    head: SyntaxHead::new(k_error, flags=TRIVIA_FLAG),
    start: pos,
    span: 0,
    orig_kind: k_error,
    val: None,
    children: None,
  }
}

///|
/// Invisible placeholder leaf (shown as `□` in sexpr), span 0.
fn f_placeholder_node(b : FastBuilder) -> SyntaxNode {
  let start = if f_at_end(b) { 0 } else { b.toks[b.i].start }
  SyntaxNode::{
    head: SyntaxHead::new(k_placeholder),
    start,
    span: 0,
    orig_kind: k_none,
    val: None,
    children: None,
  }
}

///|
fn f_is_comma(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u2c
}

///|
fn f_is_semi(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u3b
}

///|
fn f_is_newline(b : FastBuilder) -> Bool {
  fkind(b) == k_newline_ws
}

///|
fn f_skip_newlines(b : FastBuilder) -> Unit {
  let mut cnt = 0
  while f_is_newline(b) && cnt < 100000 {
    b.i += 1
    cnt += 1
  }
}

///|
fn f_tok_continues_expr(t : FTok) -> Bool {
  let k = t.kind
  t.prec > 0 ||
  k == k_sym_u3f ||
  k == k_sym_u3a ||
  k == k_sym_u3d ||
  k == k_sym_u3a_u3a ||
  k == k_sym_u2d_u3e ||
  k == k_sym_u2e ||
  k == k_sym_u26_u26 ||
  k == k_sym_u7c_u7c ||
  k == k_in ||
  k == k_isa ||
  k == k_where ||
  k == k_sym_u2208
}

///|
fn f_skip_continuation_newlines(b : FastBuilder) -> Bool {
  if b.paren_depth <= 0 || !f_is_newline(b) {
    return false
  }
  let mut j = b.i
  while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
    j += 1
  }
  if j < b.toks.length() && f_tok_continues_expr(b.toks[j]) {
    b.i = j
    return true
  }
  false
}

///|
fn f_is_lparen(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u28
}

///|
fn f_is_lbracket(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u5b
}

///|
fn f_is_lbrace(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u7b
}

///|
fn f_is_closer(b : FastBuilder) -> Bool {
  let t = fkind(b)
  t == k_sym_u29 || t == k_sym_u5d || t == k_sym_u7d
}

///|
fn f_is_terminator_kw(k : Kind) -> Bool {
  k == k_end ||
  k == k_else ||
  k == k_elseif ||
  k == k_catch ||
  k == k_finally ||
  k == k_do
}

///|
/// Statement boundary inside expression parsing.
fn f_is_stmt_boundary(b : FastBuilder) -> Bool {
  if f_at_end(b) {
    return true
  }
  let k = fkind(b)
  k == k_newline_ws || f_is_semi(b) || f_is_closer(b) || f_is_terminator_kw(k)
}

///|
/// Chain comparison op check: 0 = no, 1 = plain (`<`), 2 = dotted (`. <`).
fn f_cmp_chain_op(b : FastBuilder) -> Int32 {
  if fkind(b) == k_sym_u2e &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced {
    let save = b.i
    b.i += 1
    let plain = f_is_plain_cmp_op(b)
    b.i = save
    if plain == 1 {
      return 2
    }
    return 0
  }
  if f_is_plain_cmp_op(b) == 1 {
    return 1
  }
  0
}

///|
fn f_tok_is_cmp(t : FTok) -> Bool {
  let k = t.kind
  k == k_sym_u3c_u3a ||
  k == k_sym_u3e_u3a ||
  k == k_in ||
  k == k_isa ||
  k == k_sym_u3c ||
  k == k_sym_u3e ||
  k == k_sym_u2208 ||
  t.prec == PREC_COMPARISON
}

///|
fn f_is_plain_cmp_op(b : FastBuilder) -> Int32 {
  if b.i < b.toks.length() && f_tok_is_cmp(b.toks[b.i]) {
    return 1
  }
  0
}

///|
fn f_is_plain_cmp_op_at(b : FastBuilder, idx : Int32) -> Bool {
  idx < b.toks.length() && f_tok_is_cmp(b.toks[idx])
}

///|
fn f_is_wrapping_kind(k : Kind) -> Bool {
  k == k_sym_u2b_u25 || k == k_sym_u2d_u25 || k == k_sym_u2a_u25
}

///|
fn f_is_signed_literal_kind(k : Kind, allow_radix : Bool) -> Bool {
  k == k_integer ||
  k == k_float ||
  k == k_float32 ||
  (allow_radix && (k == k_bin_int || k == k_hex_int || k == k_oct_int))
}

///|
fn f_is_prefix_op(b : FastBuilder) -> Bool {
  let k = fkind(b)
  if k == k_sym_u21 ||
    k == k_sym_u2d ||
    k == k_sym_u2b ||
    k == k_sym_u7e ||
    k == k_sym_u2b_u25 ||
    k == k_sym_u2d_u25 ||
    k == k_sym_uac ||
    k == k_sym_u221a ||
    k == k_sym_u221b ||
    k == k_sym_u221c ||
    k == k_sym_u22c6 ||
    k == k_sym_ub1 ||
    k == k_sym_u2213 ||
    k == k_sym_u24 {
    return true
  }
  if k == k_operator {
    let t = ftext(b)
    return t == "!" || t == "~" || t == "-" || t == "+" || t == "$" || t == "&"
  }
  false
}

///|
fn f_is_both_unary_binary_kind(k : Kind, dotted : Bool) -> Bool {
  k == k_sym_u2b ||
  k == k_sym_u2b_u25 ||
  k == k_sym_u2d ||
  k == k_sym_u2d_u25 ||
  k == k_sym_u22c6 ||
  k == k_sym_ub1 ||
  k == k_sym_u2213 ||
  ((k == k_sym_u24 || k == k_sym_u26 || k == k_sym_u7e) && !dotted)
}

///|
fn f_macro_first_is_doc(first : SyntaxNode) -> Bool {
  if first.kind() != k_macro_name {
    return false
  }
  let mut cur = first
  // descend through dotted macro names to the rightmost leaf
  let mut gcnt = 0
  while gcnt < 100 {
    gcnt += 1
    match cur.children() {
      Some(cs) => {
        if cs.is_empty() {
          return false
        }
        if cur.kind() == k_macro_name || cur.kind() == k_sym_u2e {
          cur = cs[cs.length() - 1]
        } else {
          return cur.val.unwrap_or("") == "doc"
        }
      }
      None => return cur.val.unwrap_or("") == "doc"
    }
  }
  false
}

///|
fn f_is_invalid_identifier_op_kind(k : Kind) -> Bool {
  is_syntactic_operator_kind(k) || k == k_sym_u3f || k == k_sym_u2e_u27
}

///|
fn f_operator_ident_leaf(t : FTok) -> SyntaxNode {
  SyntaxNode::{
    head: SyntaxHead::new(k_identifier),
    start: t.start,
    span: t.end - t.start,
    orig_kind: t.kind,
    val: Some(t.text),
    children: None,
  }
}

///|
fn f_is_unary_operator_kind(k : Kind, isdot : Bool) -> Bool {
  ((k == k_sym_u3c_u3a || k == k_sym_u3e_u3a) && !isdot) ||
  k == k_sym_u21 ||
  k == k_sym_u2b ||
  k == k_sym_u2b_u25 ||
  k == k_sym_u2d ||
  k == k_sym_u2d_u25 ||
  k == k_sym_u7e ||
  k == k_sym_uac ||
  k == k_sym_u221a ||
  k == k_sym_u221b ||
  k == k_sym_u221c ||
  k == k_sym_u22c6 ||
  k == k_sym_ub1 ||
  k == k_sym_u2213
}

///|
fn f_tok_absent_operand(t : FTok) -> Bool {
  let nk = t.kind
  t.nl ||
  nk == k_newline_ws ||
  nk == k_sym_u2c ||
  nk == k_sym_u3b ||
  nk == k_sym_u29 ||
  nk == k_sym_u5d ||
  nk == k_sym_u7d ||
  nk == k_sym_u3d ||
  nk == k_end ||
  nk == k_else ||
  nk == k_elseif ||
  nk == k_catch ||
  nk == k_finally ||
  nk == k_end_marker
}

///|
fn f_dotted_operator_atom(
  b : FastBuilder,
  op_tok : FTok,
  op_k : Kind,
) -> SyntaxNode {
  let dot_tok = b.toks[b.i]
  b.i += 2
  let is_assign = op_tok.prec == PREC_COMPOUND_ASSIGN
  let compound = !is_prec_assignment_kind(op_k) && is_assign
  let keep_self = op_k == k_sym_u26_u26 ||
    op_k == k_sym_u7c_u7c ||
    op_k == k_sym_u2e ||
    op_k == k_sym_u2d_u3e ||
    is_prec_assignment_kind(op_k)
  let op_leaf = if keep_self {
    f_leaf(op_tok)
  } else {
    f_operator_ident_leaf(op_tok)
  }
  if compound {
    if b.i < b.toks.length() && b.toks[b.i].kind == k_sym_u3d {
      b.i += 1
    }
    let end = if b.i > 0 { b.toks[b.i - 1].end } else { op_tok.end }
    let node = f_node_span(
      k_sym_u2e_o_p_u3d,
      NON_TERMINAL_FLAG,
      [op_leaf],
      dot_tok.start,
      end,
    )
    if b.in_colon_quote > 0 {
      return node
    }
    b.ok = false
    return f_node(k_error, NON_TERMINAL_FLAG, [node])
  }
  let dot_kids : Array[SyntaxNode] = []
  if f_is_wrapping_kind(op_k) {
    dot_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
  }
  dot_kids.push(op_leaf)
  let dot_node = f_node_span(
    k_sym_u2e,
    NON_TERMINAL_FLAG,
    dot_kids,
    dot_tok.start,
    op_tok.end,
  )
  if f_is_invalid_identifier_op_kind(op_k) && b.in_colon_quote == 0 {
    b.ok = false
    return f_node(k_error, NON_TERMINAL_FLAG, [dot_node])
  }
  dot_node
}

///|
/// True when a prefix operator has no following operand (closing token,
/// newline, comma/semicolon or `=`): the reference parser then emits a plain
/// operator leaf instead of a prefix call.
fn f_next_absent_operand(b : FastBuilder) -> Bool {
  if b.i + 1 >= b.toks.length() {
    return true
  }
  let n = b.toks[b.i + 1]
  let nk = n.kind
  n.nl ||
  nk == k_newline_ws ||
  nk == k_sym_u2c ||
  nk == k_sym_u3b ||
  nk == k_sym_u29 ||
  nk == k_sym_u5d ||
  nk == k_sym_u7d ||
  nk == k_sym_u3d ||
  nk == k_end ||
  nk == k_else ||
  nk == k_elseif ||
  nk == k_catch ||
  nk == k_finally ||
  nk == k_end_marker
}

///|
/// Look ahead over a parenthesized argument list after an operator to decide
/// whether the reference parser would treat `op(...)` as a call (comma,
/// splat, empty parens, or leading semicolon) instead of a prefix operator.
fn f_paren_arglist_ahead(b : FastBuilder) -> Bool {
  f_paren_arglist_ahead_at(b, b.i + 1)
}

///|
fn f_paren_arglist_ahead_at(b : FastBuilder, open_idx : Int32) -> Bool {
  if open_idx >= b.toks.length() || b.toks[open_idx].kind != k_sym_u28 {
    return false
  }
  let mut j = open_idx + 1
  let mut depth = 1
  let mut first = true
  let mut had_comma = false
  let mut had_splat = false
  let mut initial_semi = false
  let mut empty = true
  let mut cnt = 0
  while j < b.toks.length() && cnt < 100000 {
    cnt += 1
    let t = b.toks[j]
    let k = t.kind
    if k == k_newline_ws {
      j += 1
      continue
    }
    if k == k_sym_u28 || k == k_sym_u5b || k == k_sym_u7b {
      depth += 1
      empty = false
      first = false
      j += 1
      continue
    }
    if k == k_sym_u29 || k == k_sym_u5d || k == k_sym_u7d {
      depth -= 1
      if depth == 0 {
        break
      }
      j += 1
      continue
    }
    if depth == 1 {
      if k == k_sym_u2c {
        had_comma = true
        j += 1
        continue
      }
      if k == k_sym_u3b {
        if first {
          initial_semi = true
        }
        first = false
        empty = false
        j += 1
        continue
      }
      if k == k_sym_u2e &&
        j + 2 < b.toks.length() &&
        !t.spaced &&
        !b.toks[j + 1].spaced &&
        !b.toks[j + 2].spaced &&
        b.toks[j + 1].kind == k_sym_u2e &&
        b.toks[j + 2].kind == k_sym_u2e {
        had_splat = true
        first = false
        empty = false
        j += 3
        continue
      }
    }
    empty = false
    first = false
    j += 1
  }
  empty || had_comma || had_splat || initial_semi
}

///|
fn f_is_numeric(k : Kind) -> Bool {
  k == k_integer ||
  k == k_bin_int ||
  k == k_hex_int ||
  k == k_oct_int ||
  k == k_float ||
  k == k_float32
}

///|
fn f_is_operand_start(b : FastBuilder) -> Bool {
  if f_at_end(b) {
    return false
  }
  let k = fkind(b)
  if f_is_newline(b) || f_is_semi(b) || f_is_comma(b) || f_is_closer(b) {
    return false
  }
  if is_keyword_kind(k) {
    return true
  }
  if f_is_prefix_op(b) ||
    k == k_sym_u26 ||
    k == k_sym_u3a_u3a ||
    k == k_sym_u3c_u3a ||
    k == k_sym_u3e_u3a {
    return true
  }
  is_word_operator_kind(k) ||
  k == k_identifier ||
  is_operator_kind(k) ||
  k == k_bool ||
  f_is_numeric(k) ||
  k == k_string ||
  k == k_char ||
  k == k_cmd_string ||
  f_is_lparen(b) ||
  f_is_lbracket(b) ||
  f_is_lbrace(b) ||
  k == k_sym_u40 ||
  k == k_sym_u3a ||
  k == k_sym_u22 ||
  k == k_sym_u22_u22_u22 ||
  k == k_sym_u60 ||
  k == k_sym_u60_u60_u60
}

// ===== strings =====

///|
/// Parse an interpolated string literal. Children are k_string part leaves
/// and interpolated expressions; the opening/closing quote tokens are dropped.
fn f_consume_string_leaf(b : FastBuilder, raw : Bool) -> SyntaxNode {
  let t = b.toks[b.i]
  b.i += 1
  if raw {
    SyntaxNode::{
      head: SyntaxHead::new(t.kind, flags=RAW_STRING_FLAG),
      start: t.start,
      span: t.end - t.start,
      orig_kind: t.kind,
      val: Some(t.text),
      children: None,
    }
  } else {
    f_leaf(t)
  }
}

///|
fn f_parse_string_parts(
  b : FastBuilder,
  parts : Array[SyntaxNode],
  closing : Kind,
  raw : Bool,
) -> Bool {
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt = cnt + 1
    let k = fkind(b)
    if k == closing {
      b.i += 1
      return true
    }
    if k == k_string || k == k_cmd_string {
      parts.push(f_consume_string_leaf(b, raw))
      continue
    }
    if k == k_sym_u24 && !raw {
      b.i += 1 // $
      if f_is_lparen(b) {
        let paren = f_parse_paren(b)
        // the linter's CST keeps grouping parens: `$(v)` has a parens child
        parts.push(
          if paren.kind() == k_parens {
            paren
          } else {
            f_node(k_parens, NON_TERMINAL_FLAG, [paren])
          },
        )
      } else if fkind(b) == k_identifier {
        parts.push(f_consume_leaf(b))
      } else {
        b.ok = false
      }
      continue
    }
    if f_is_newline(b) {
      b.ok = false
      return false
    }
    // recovery: swallow unexpected token
    parts.push(f_consume_leaf(b))
  }
  b.ok = false
  false
}

///|
/// Triple string preprocessing: drop the newline-only first line and strip
/// the common indentation of subsequent lines, mirroring parse_string's
/// indentation reference tracking.
fn f_trim_triple_parts(
  parts : Array[SyntaxNode],
  had_end : Bool,
) -> Array[SyntaxNode] {
  let out : Array[SyntaxNode] = []
  let marked : Array[Int32] = []
  let mut first = true
  let mut prev_nl = false
  let mut ref_text : String? = None
  let mut ref_len = 0
  for p in parts {
    let k = p.kind()
    if k == k_string || k == k_cmd_string {
      let text = p.val.unwrap_or("")
      let sb = SourceBytes::new(text)
      let len = sb.length()
      let first_b = if len > 0 { sb.byte(0) } else { -1 }
      let last_b = if len > 0 { sb.byte(len - 1) } else { -1 }
      if first &&
        (
          (len == 2 && first_b == 13 && last_b == 10) ||
          (len == 1 && (last_b == 10 || last_b == 13))
        ) {
        first = false
        prev_nl = true
        continue
      }
      if prev_nl && first_b != 10 && first_b != 13 {
        let mut i = 0
        while i < len && (sb.byte(i) == 32 || sb.byte(i) == 9) {
          i += 1
        }
        match ref_text {
          None => {
            ref_len = i
            ref_text = Some(sb.slice(0, i))
          }
          Some(rs) => {
            let rb = SourceBytes::new(rs)
            let mut j = 0
            while j < len && j < ref_len && sb.byte(j) == rb.byte(j) {
              j += 1
            }
            if j < ref_len {
              ref_len = j
            }
          }
        }
        marked.push(out.length())
        out.push(p)
      } else {
        out.push(p)
      }
      prev_nl = last_b == 10 || last_b == 13
    } else {
      out.push(p)
      prev_nl = false
    }
    first = false
  }
  if had_end && prev_nl {
    ref_len = 0
  }
  if ref_len > 0 && !marked.is_empty() {
    let result : Array[SyntaxNode] = []
    let mut mi = 0
    for idx, p in out {
      if mi < marked.length() && marked[mi] == idx {
        mi += 1
        let text = p.val.unwrap_or("")
        let sb = SourceBytes::new(text)
        let len = sb.length()
        let cut = if ref_len < len { ref_len } else { len }
        if cut < len {
          result.push(SyntaxNode::{
            head: p.head(),
            start: p.start() + cut,
            span: p.span() - cut,
            orig_kind: p.orig_kind,
            val: Some(sb.slice(cut, len)),
            children: None,
          })
        }
      } else {
        result.push(p)
      }
    }
    return result
  }
  out
}

///|
fn f_parse_string(b : FastBuilder, triple : Bool, raw : Bool) -> SyntaxNode {
  let mut flags = NON_TERMINAL_FLAG | (if raw { RAW_STRING_FLAG } else { 0 })
  let start = b.toks[b.i].start
  let closing = if triple {
    flags = flags | TRIPLE_STRING_FLAG
    b.i += 1 // opening """
    k_sym_u22_u22_u22
  } else {
    b.i += 1 // opening "
    k_sym_u22
  }
  let parts : Array[SyntaxNode] = []
  let had_end = f_parse_string_parts(b, parts, closing, raw)
  let parts2 = if triple { f_trim_triple_parts(parts, had_end) } else { parts }
  if parts2.is_empty() && had_end {
    parts2.push(SyntaxNode::{
      head: SyntaxHead::new(
        k_string,
        flags=if raw { RAW_STRING_FLAG } else { 0 },
      ),
      start,
      span: 0,
      orig_kind: k_string,
      val: Some(""),
      children: None,
    })
  }
  let end = if b.i > 0 && b.i <= b.toks.length() {
    b.toks[b.i - 1].end
  } else {
    start
  }
  f_node_span(k_string_2, flags, parts2, start, end)
}

///|
fn f_parse_cmdstring(b : FastBuilder, triple : Bool) -> SyntaxNode {
  let mut flags = NON_TERMINAL_FLAG | RAW_STRING_FLAG
  let start = b.toks[b.i].start
  let closing = if triple {
    flags = flags | TRIPLE_STRING_FLAG
    b.i += 1 // opening ```
    k_sym_u60_u60_u60
  } else {
    b.i += 1 // opening `
    k_sym_u60
  }
  let parts : Array[SyntaxNode] = []
  let had_end = f_parse_string_parts(b, parts, closing, true)
  let parts2 = if triple { f_trim_triple_parts(parts, had_end) } else { parts }
  if parts2.is_empty() && had_end {
    parts2.push(SyntaxNode::{
      head: SyntaxHead::new(k_cmd_string, flags=RAW_STRING_FLAG),
      start,
      span: 0,
      orig_kind: k_cmd_string,
      val: Some(""),
      children: None,
    })
  }
  let end = if b.i > 0 && b.i <= b.toks.length() {
    b.toks[b.i - 1].end
  } else {
    start
  }
  f_node_span(k_cmdstring, flags, parts2, start, end)
}

///|
/// Parse a character literal `'x'` -> k_char_2 node with a k_char leaf child.
fn f_parse_char(b : FastBuilder) -> SyntaxNode {
  let start = b.toks[b.i].start
  let kids : Array[SyntaxNode] = []
  b.i += 1 // opening '
  if fkind(b) == k_char {
    kids.push(f_consume_leaf(b))
  } else if f_at_end(b) {
    b.ok = false
  } else if f_is_text(b, "'") {
    // empty char literal: error in the reference parser too
    kids.push(f_placeholder_node(b))
  } else {
    kids.push(f_consume_leaf(b))
  }
  if f_is_text(b, "'") {
    b.i += 1
  } else {
    b.ok = false
  }
  let end = if b.i > 0 && b.i <= b.toks.length() {
    b.toks[b.i - 1].end
  } else {
    start
  }
  f_node_span(k_char_2, NON_TERMINAL_FLAG, kids, start, end)
}

///|
/// String/command macro: `r"..."` / `c`cmd`` -> macrocall with @name_str /
/// @name_cmd leaf and a raw string/cmdstring node.
fn f_parse_string_macro(
  b : FastBuilder,
  name : FTok,
  is_cmd : Bool,
) -> SyntaxNode {
  b.i += 1 // consume the macro identifier
  let k = fkind(b)
  let triple = k == k_sym_u22_u22_u22 || k == k_sym_u60_u60_u60
  let s = if k == k_sym_u22 || k == k_sym_u22_u22_u22 {
    f_parse_string(b, triple, true)
  } else {
    f_parse_cmdstring(b, triple)
  }
  let mk = if is_cmd { k_cmd_macro_name } else { k_str_macro_name }
  // display_leaf renders k_str_macro_name leaves as `@<val>_str`, so the
  // stored value is the bare macro name
  let macro_leaf = SyntaxNode::{
    head: SyntaxHead::new(mk),
    start: name.start,
    span: name.end - name.start,
    orig_kind: mk,
    val: Some(name.text),
    children: None,
  }
  let kids : Array[SyntaxNode] = [macro_leaf, s]
  // suffix immediately after the closing delimiter: `r"..."m`, `raw"""..."""i`
  if !f_at_end(b) && !b.toks[b.i].spaced {
    let st = b.toks[b.i]
    let sk = st.kind
    let is_suffix = is_identifier_kind(sk) ||
      is_keyword_kind(sk) ||
      is_word_operator_kind(sk) ||
      is_literal_kind(sk) ||
      sk == k_integer ||
      sk == k_float ||
      sk == k_float32
    if is_suffix {
      b.i += 1
      let suffix_kind = if sk == k_identifier ||
        is_keyword_kind(sk) ||
        is_word_operator_kind(sk) {
        k_string
      } else {
        sk
      }
      kids.push(SyntaxNode::{
        head: SyntaxHead::new(suffix_kind),
        start: st.start,
        span: st.end - st.start,
        orig_kind: sk,
        val: Some(st.text),
        children: None,
      })
    }
  }
  f_node(k_macrocall, NON_TERMINAL_FLAG, kids)
}

// ===== groups =====

///|
fn f_parse_paren(b : FastBuilder) -> SyntaxNode {
  b.paren_depth += 1
  let saved_ng = b.no_gen
  b.no_gen = 0
  let saved_nj = b.no_juxtapose
  b.no_juxtapose = 0
  let saved_nw = b.no_where
  b.no_where = 0
  let r = f_parse_paren_impl(b)
  b.no_where = saved_nw
  b.no_juxtapose = saved_nj
  b.no_gen = saved_ng
  b.paren_depth -= 1
  r
}

///|

///|
/// Look ahead from the current position to the matching `)` and report whether
/// an arrow token follows it (used for arrow-tuple parameter recovery).
fn f_paren_followed_by_arrow(b : FastBuilder) -> Bool {
  let mut j = b.i
  let mut depth = 0
  while j < b.toks.length() {
    let k = b.toks[j].kind
    if k == k_sym_u28 || k == k_sym_u5b || k == k_sym_u7b {
      depth += 1
    } else if k == k_sym_u29 || k == k_sym_u5d || k == k_sym_u7d {
      if depth == 0 {
        if k != k_sym_u29 {
          return false
        }
        j += 1
        while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
          j += 1
        }
        return j < b.toks.length() && b.toks[j].kind == k_sym_u2d_u3e
      }
      depth -= 1
    }
    j += 1
  }
  false
}

///|
/// Parse the `;`-delimited parameter groups of a parenthesized tuple after
/// the leading positional items, consuming the closing `)`. Returns the
/// parameter nodes and whether a trailing comma was seen.
fn f_parse_paren_params_rest(b : FastBuilder) -> (Array[SyntaxNode], Bool) {
  let kids : Array[SyntaxNode] = []
  let mut trailing = false
  let mut cnt = 0
  while !f_at_end(b) && f_is_semi(b) && cnt < 10000 {
    cnt += 1
    b.i += 1
    f_skip_newlines(b)
    let items : Array[SyntaxNode] = []
    let mut c2 = 0
    while !f_at_end(b) && c2 < 100000 {
      c2 += 1
      if f_is_text(b, ")") || f_is_semi(b) {
        break
      }
      if f_is_newline(b) {
        b.i += 1
        continue
      }
      let item = f_parse_expr(b, 0, true)
      items.push(item)
      if f_is_comma(b) {
        b.i += 1
        f_skip_newlines(b)
        if f_is_text(b, ")") {
          trailing = true
          break
        }
        continue
      }
      break
    }
    kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, items))
  }
  if f_is_text(b, ")") {
    b.i += 1
  }
  (kids, trailing)
}

///|
fn f_is_bare_wrapping_leaf(n : SyntaxNode) -> Bool {
  if !f_is_wrapping_kind(n.kind()) {
    return false
  }
  match n.children() {
    None => true
    Some(_) => false
  }
}

///|
fn f_matching_close_index(b : FastBuilder, open_idx : Int32) -> Int32 {
  let mut j = open_idx
  let mut depth = 0
  while j < b.toks.length() {
    let k = b.toks[j].kind
    if k == k_sym_u28 || k == k_sym_u5b || k == k_sym_u7b {
      depth += 1
    } else if k == k_sym_u29 || k == k_sym_u5d || k == k_sym_u7d {
      depth -= 1
      if depth == 0 {
        return j
      }
    }
    j += 1
  }
  -1
}

///|
/// Number of leading parentheses wrapping the whole expression that ends just
/// before `close_idx`.
fn f_leading_wrap_depth(
  b : FastBuilder,
  first_idx : Int32,
  close_idx : Int32,
) -> Int32 {
  let mut depth = 0
  let mut j = first_idx
  let mut trailing = close_idx - 1
  let mut cnt = 0
  while j < trailing && cnt < 1000 {
    cnt += 1
    if b.toks[j].kind == k_newline_ws {
      j += 1
      continue
    }
    if b.toks[trailing].kind == k_newline_ws {
      trailing -= 1
      continue
    }
    if b.toks[j].kind != k_sym_u28 {
      break
    }
    let mc = f_matching_close_index(b, j)
    if mc == trailing {
      depth += 1
      j += 1
      trailing -= 1
    } else {
      break
    }
  }
  depth
}

///|
/// Reference `parse_paren` special branch: leading syntactic operator or
/// compound-assignment operator is parsed as a single atom, then leftovers
/// are recovered as error trivia.
fn f_paren_special_leading(b : FastBuilder) -> Bool {
  if f_at_end(b) {
    return false
  }
  let mut eff = b.toks[b.i]
  if eff.kind == k_sym_u2e {
    let mut isdot = true
    if b.i + 1 >= b.toks.length() ||
      b.toks[b.i + 1].spaced ||
      !is_operator_kind(b.toks[b.i + 1].kind) {
      isdot = false
    } else if b.toks[b.i + 1].kind == k_sym_u2e &&
      b.i + 2 < b.toks.length() &&
      b.toks[b.i + 2].kind == k_sym_u2e {
      isdot = false
    }
    if isdot {
      eff = b.toks[b.i + 1]
    }
  }
  is_syntactic_operator_kind(eff.kind) || eff.prec == PREC_COMPOUND_ASSIGN
}

///|
/// Reference `bump_closing_token`: consume raw tokens until a closing token
/// (excluding `,` and `;`) and wrap them in error trivia.
fn f_paren_collect_error_t(b : FastBuilder) -> SyntaxNode {
  b.ok = false
  let kids : Array[SyntaxNode] = []
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt += 1
    let k = fkind(b)
    if k == k_sym_u29 ||
      k == k_sym_u5d ||
      k == k_sym_u7d ||
      (k == k_end && !b.end_symbol) ||
      k == k_else ||
      k == k_elseif ||
      k == k_catch ||
      k == k_finally {
      break
    }
    if k == k_newline_ws {
      b.i += 1
      continue
    }
    kids.push(f_consume_leaf(b))
  }
  f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, kids)
}

///|
fn f_parse_paren_impl(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // (
  let saved_sc = b.stop_colon
  b.stop_colon = 0
  f_skip_newlines(b)
  if f_is_text(b, ")") {
    let close = b.toks[b.i].end
    let open = b.toks[b.i - 1].start
    b.i += 1
    b.stop_colon = saved_sc
    return f_node_span(
      k_tuple,
      NON_TERMINAL_FLAG | PARENS_FLAG,
      [],
      open,
      close,
    )
  }
  if f_paren_special_leading(b) {
    b.no_postfix += 1
    let first = f_parse_operand(b)
    b.no_postfix -= 1
    if f_is_text(b, ")") {
      b.i += 1
      b.stop_colon = saved_sc
      return first
    }
    let kids : Array[SyntaxNode] = [first, f_paren_collect_error_t(b)]
    if f_is_text(b, ")") {
      b.i += 1
    }
    b.stop_colon = saved_sc
    return f_node(k_parens, NON_TERMINAL_FLAG, kids)
  }
  if f_is_semi(b) {
    let res = f_parse_paren_params_rest(b)
    let mut flags = NON_TERMINAL_FLAG | PARENS_FLAG
    if res.1 {
      flags = flags | TRAILING_COMMA_FLAG
    }
    b.stop_colon = saved_sc
    return f_node(k_tuple, flags, res.0)
  }
  let content_start = b.i
  b.allow_gen += 1
  let first = f_parse_expr(b, 0, true)
  b.allow_gen -= 1
  // generator: (x for x in y)
  if fkind(b) == k_for {
    let gens = f_parse_comprehension_tail(b, first, false)
    if f_is_text(b, ")") {
      b.i += 1
    }
    b.stop_colon = saved_sc
    return gens
  }
  if f_is_newline(b) {
    let mut j = b.i
    while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
      j += 1
    }
    if j >= b.toks.length() ||
      b.toks[j].kind == k_sym_u29 ||
      b.toks[j].kind == k_sym_u2c ||
      b.toks[j].kind == k_sym_u3b {
      b.i = j
    } else {
      b.i = j
      let kids : Array[SyntaxNode] = [first, f_paren_collect_error_t(b)]
      if f_is_text(b, ")") {
        b.i += 1
      }
      b.stop_colon = saved_sc
      return f_node(k_parens, NON_TERMINAL_FLAG, kids)
    }
  }
  // block form: (a; b) -> block with PARENS flag, unless this is an arrow
  // tuple (or a splat-leading tuple) whose `;` introduces parameter groups.
  if f_is_semi(b) {
    let arrow_follows = f_paren_followed_by_arrow(b)
    if arrow_follows || first.kind() == k_sym_u2e_u2e_u2e {
      let res = f_parse_paren_params_rest(b)
      let kids : Array[SyntaxNode] = [first]
      for p in res.0 {
        kids.push(p)
      }
      let mut flags = NON_TERMINAL_FLAG | PARENS_FLAG
      if res.1 {
        flags = flags | TRAILING_COMMA_FLAG
      }
      b.stop_colon = saved_sc
      return f_node(k_tuple, flags, kids)
    }
    let stmts : Array[SyntaxNode] = [first]
    let mut cnt = 0
    while !f_at_end(b) && cnt < 100000 {
      cnt = cnt + 1
      if f_is_text(b, ")") {
        b.i += 1
        break
      }
      if f_is_semi(b) || f_is_newline(b) {
        b.i += 1
        continue
      }
      stmts.push(f_parse_stmt(b))
    }
    b.stop_colon = saved_sc
    return f_node(k_block, NON_TERMINAL_FLAG | PARENS_FLAG, stmts)
  }
  if f_is_comma(b) {
    let items = [first]
    let mut trailing = false
    let mut comma_before_semi = false
    while f_is_comma(b) {
      b.i += 1
      f_skip_newlines(b)
      if f_is_text(b, ")") {
        trailing = true
        break
      }
      if f_is_semi(b) {
        comma_before_semi = true
        break
      }
      items.push(f_parse_expr(b, 0, true))
      if f_is_newline(b) {
        let mut j = b.i
        while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
          j += 1
        }
        if j < b.toks.length() && b.toks[j].kind == k_sym_u29 {
          b.i = j
        }
      }
    }
    let mut closed = false
    if f_is_semi(b) {
      let res = f_parse_paren_params_rest(b)
      for p in res.0 {
        items.push(p)
      }
      if res.1 {
        trailing = true
      }
      if comma_before_semi && res.0.length() > 0 {
        let mut all_empty = true
        for p in res.0 {
          match p.children() {
            Some(cs) => if cs.length() > 0 { all_empty = false }
            None => all_empty = false
          }
        }
        if all_empty {
          trailing = true
        }
      }
      closed = true
    }
    if !closed && f_is_text(b, ")") {
      b.i += 1
    }
    let mut flags = NON_TERMINAL_FLAG | PARENS_FLAG
    if trailing {
      flags = flags | TRAILING_COMMA_FLAG
    }
    b.stop_colon = saved_sc
    return f_node(k_tuple, flags, items)
  }
  if f_is_text(b, ")") {
    let close_idx = b.i
    b.i += 1
    b.stop_colon = saved_sc
    if f_is_bare_wrapping_leaf(first) {
      return f_node(k_parens, NON_TERMINAL_FLAG, [
        f_node(k_error, NON_TERMINAL_FLAG, []),
        first,
      ])
    }
    if fkind(b) == k_sym_u2d_u3e {
      if first.kind() == k_where {
        let depth = f_leading_wrap_depth(b, content_start, close_idx)
        if depth == 0 {
          return first
        } else if depth == 1 {
          return f_node(k_tuple, NON_TERMINAL_FLAG, [first])
        } else {
          return f_node(k_tuple, NON_TERMINAL_FLAG | PARENS_FLAG, [first])
        }
      }
      return f_node(k_tuple, NON_TERMINAL_FLAG | PARENS_FLAG, [first])
    }
    // The fast tree feeds the linter, which uses the keep_parens=true CST:
    // a single grouped expression must retain its `parens` node.
    return f_node(k_parens, NON_TERMINAL_FLAG, [first])
  }
  // malformed: recover unexpected tokens as error trivia inside parens
  let kids : Array[SyntaxNode] = [first, f_paren_collect_error_t(b)]
  if f_is_text(b, ")") {
    b.i += 1
  }
  b.stop_colon = saved_sc
  f_node(k_parens, NON_TERMINAL_FLAG, kids)
}

///|
priv struct FCatRows {
  rows : Array[Array[SyntaxNode]]
  saw_comma : Bool
  trailing : Bool
  row_sep : Bool
  n_dims : Int32
  blocks : Array[SyntaxNode]
}

///|
fn f_cat_copy_rows(
  rows : Array[Array[SyntaxNode]],
  start : Int32,
  end_ : Int32,
) -> Array[Array[SyntaxNode]] {
  let out : Array[Array[SyntaxNode]] = []
  let mut i = start
  while i < end_ {
    out.push(rows[i])
    i += 1
  }
  out
}

///|
fn f_cat_copy_seps(
  seps : Array[Int32],
  start : Int32,
  end_ : Int32,
) -> Array[Int32] {
  let out : Array[Int32] = []
  let mut i = start
  while i < end_ {
    out.push(seps[i])
    i += 1
  }
  out
}

///|
fn f_cat_row_item(r : Array[SyntaxNode]) -> SyntaxNode {
  if r.length() > 1 {
    f_node(k_row, NON_TERMINAL_FLAG, r)
  } else if r.length() == 1 {
    r[0]
  } else {
    f_node(k_row, NON_TERMINAL_FLAG, r)
  }
}

///|
fn f_build_cat_group(
  rows : Array[Array[SyntaxNode]],
  seps : Array[Int32],
) -> SyntaxNode {
  if rows.length() == 1 {
    return f_cat_row_item(rows[0])
  }
  let mut maxd : Int32 = 1
  for d in seps {
    if d > maxd {
      maxd = d
    }
  }
  if maxd <= 1 {
    let kids : Array[SyntaxNode] = []
    for r in rows {
      kids.push(f_cat_row_item(r))
    }
    return f_node(k_nrow, NON_TERMINAL_FLAG | set_numeric_flags(1), kids)
  }
  let kids : Array[SyntaxNode] = []
  let mut start = 0
  let mut k = 0
  while k < seps.length() {
    if seps[k] == maxd {
      kids.push(
        f_build_cat_group(
          f_cat_copy_rows(rows, start, k + 1),
          f_cat_copy_seps(seps, start, k),
        ),
      )
      start = k + 1
    }
    k += 1
  }
  kids.push(
    f_build_cat_group(
      f_cat_copy_rows(rows, start, rows.length()),
      f_cat_copy_seps(seps, start, seps.length()),
    ),
  )
  f_node(k_nrow, NON_TERMINAL_FLAG | set_numeric_flags(maxd), kids)
}

///|
fn f_build_cat_blocks(
  rows : Array[Array[SyntaxNode]],
  seps : Array[Int32],
  n_dims : Int32,
) -> Array[SyntaxNode] {
  let blocks : Array[SyntaxNode] = []
  if rows.length() == 0 {
    return blocks
  }
  let mut start = 0
  let mut k = 0
  while k < seps.length() {
    if seps[k] == n_dims {
      blocks.push(
        f_build_cat_group(
          f_cat_copy_rows(rows, start, k + 1),
          f_cat_copy_seps(seps, start, k),
        ),
      )
      start = k + 1
    }
    k += 1
  }
  blocks.push(
    f_build_cat_group(
      f_cat_copy_rows(rows, start, rows.length()),
      f_cat_copy_seps(seps, start, seps.length()),
    ),
  )
  blocks
}

///|
/// Parse bracket/brace cat contents after the first item. Handles commas,
/// whitespace-separated row items, `;`/newline row separators and `;;`
/// (multi-dimensional ncat/nrow) separators.
fn f_parse_cat_rows(
  b : FastBuilder,
  first : SyntaxNode,
  closing : String,
) -> FCatRows {
  let rows : Array[Array[SyntaxNode]] = []
  let seps : Array[Int32] = []
  let mut cur : Array[SyntaxNode] = [first]
  let mut saw_comma = false
  let mut trailing = false
  let mut row_sep = false
  let mut n_dims = 1
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt += 1
    if f_is_text(b, closing) {
      break
    }
    if f_is_comma(b) {
      saw_comma = true
      b.i += 1
      while f_is_newline(b) {
        b.i += 1
      }
      if f_is_text(b, closing) {
        trailing = true
        break
      }
      cur.push(f_parse_expr(b, 0, true))
      continue
    }
    if f_is_semi(b) {
      let mut run = 0
      while f_is_semi(b) && run < 1000 {
        run += 1
        b.i += 1
      }
      if cur.length() > 0 {
        rows.push(cur)
        cur = []
      }
      if run == 2 && rows.length() > 0 {
        let lr = rows[rows.length() - 1]
        if lr.length() > 1 {
          lr.push(f_error_t_leaf(b))
        }
      }
      row_sep = true
      if run > n_dims {
        n_dims = run
      }
      while f_is_newline(b) {
        b.i += 1
      }
      if f_is_text(b, closing) {
        break
      }
      if rows.length() > 0 {
        seps.push(run)
      }
      cur = [f_parse_expr(b, 0, true)]
      continue
    }
    if f_is_newline(b) {
      while f_is_newline(b) {
        b.i += 1
      }
      if f_is_text(b, closing) {
        break
      }
      if f_is_semi(b) {
        continue
      }
      if cur.length() > 0 {
        rows.push(cur)
        cur = []
      }
      if !f_at_end(b) && !f_is_text(b, closing) {
        row_sep = true
        if rows.length() > 0 {
          seps.push(1)
        }
        cur = [f_parse_expr(b, 0, true)]
      }
      continue
    }
    if f_is_operand_start(b) && b.toks[b.i].spaced {
      if saw_comma {
        b.ok = false
      }
      cur.push(f_parse_expr(b, 0, true))
      continue
    }
    break
  }
  if cur.length() > 0 {
    rows.push(cur)
  }
  let blocks = if n_dims > 1 {
    f_build_cat_blocks(rows, seps, n_dims)
  } else {
    []
  }
  { rows, saw_comma, trailing, row_sep, n_dims, blocks, }
}

///|
/// Parse `[...]`: vect (commas), hcat (spaces), vcat (semicolons/newlines),
/// or comprehension (contains `for`).
fn f_parse_bracket_group(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // [
  let saved_sc = b.stop_colon
  b.stop_colon = 0
  while f_is_newline(b) {
    b.i += 1
  }
  if f_is_text(b, "]") {
    b.i += 1
    b.stop_colon = saved_sc
    return f_node(k_vect, NON_TERMINAL_FLAG, [])
  }
  b.no_juxtapose += 1
  // `end`/`begin` are index identifiers only when inside a typed ref context
  let saved_es = b.end_symbol
  let first = f_parse_expr(b, 0, true)
  if first.kind() == k_comprehension {
    while f_is_newline(b) {
      b.i += 1
    }
    if f_is_text(b, "]") {
      b.i += 1
    }
    b.no_juxtapose -= 1
    b.end_symbol = saved_es
    b.stop_colon = saved_sc
    return first
  }
  let mut for_j = b.i
  while for_j < b.toks.length() && b.toks[for_j].kind == k_newline_ws {
    for_j += 1
  }
  if for_j < b.toks.length() && b.toks[for_j].kind == k_for {
    b.i = for_j
    let comp = f_parse_comprehension_tail(b, first, true)
    while f_is_newline(b) {
      b.i += 1
    }
    if f_is_text(b, "]") {
      b.i += 1
    }
    b.no_juxtapose -= 1
    b.end_symbol = saved_es
    b.stop_colon = saved_sc
    return comp
  }
  let cat = f_parse_cat_rows(b, first, "]")
  if f_is_text(b, "]") {
    b.i += 1
  }
  b.no_juxtapose -= 1
  b.end_symbol = saved_es
  b.stop_colon = saved_sc
  if cat.n_dims > 1 {
    let kids : Array[SyntaxNode] = []
    for blk in cat.blocks {
      kids.push(blk)
    }
    let ncat = f_node(
      k_ncat,
      NON_TERMINAL_FLAG | set_numeric_flags(cat.n_dims),
      kids,
    )
    return f_node(k_error, NON_TERMINAL_FLAG, [ncat])
  }
  let rows = cat.rows
  if rows.length() == 0 {
    return f_node(k_vect, NON_TERMINAL_FLAG, [])
  }
  if rows.length() > 1 || cat.row_sep {
    let row_nodes : Array[SyntaxNode] = []
    for r in rows {
      // hcat rows (multiple space-separated items) get a row node; single
      // items are pushed directly
      if r.length() > 1 {
        row_nodes.push(f_node(k_row, NON_TERMINAL_FLAG, r))
      } else {
        row_nodes.push(r[0])
      }
    }
    return f_node(k_vcat, NON_TERMINAL_FLAG, row_nodes)
  }
  let items = rows[0]
  if cat.saw_comma {
    let mut flags = NON_TERMINAL_FLAG
    if cat.trailing {
      flags = flags | TRAILING_COMMA_FLAG
    }
    return f_node(k_vect, flags, items)
  }
  if items.length() == 1 {
    return f_node(k_vect, NON_TERMINAL_FLAG, items)
  }
  f_node(k_hcat, NON_TERMINAL_FLAG, items)
}

///|
fn f_parse_bracket(b : FastBuilder) -> SyntaxNode {
  b.paren_depth += 1
  let saved_mc = b.macro_stop_colon_depth
  b.macro_stop_colon_depth = b.paren_depth
  let saved_ss = b.space_sensitive
  b.space_sensitive += 1
  let saved_ng = b.no_gen
  b.no_gen = 0
  let saved_nw = b.no_where
  b.no_where = 0
  let r = f_parse_bracket_group(b)
  b.no_where = saved_nw
  b.no_gen = saved_ng
  b.space_sensitive = saved_ss
  b.macro_stop_colon_depth = saved_mc
  b.paren_depth -= 1
  r
}

///|
/// Parse `{...}` standalone (braces node).
fn f_parse_brace(b : FastBuilder) -> SyntaxNode {
  b.paren_depth += 1
  let saved_mc = b.macro_stop_colon_depth
  b.macro_stop_colon_depth = b.paren_depth
  let saved_ss = b.space_sensitive
  b.space_sensitive += 1
  let saved_ng = b.no_gen
  b.no_gen = 0
  let saved_nw = b.no_where
  b.no_where = 0
  let r = f_parse_brace_impl(b)
  b.no_where = saved_nw
  b.no_gen = saved_ng
  b.space_sensitive = saved_ss
  b.macro_stop_colon_depth = saved_mc
  b.paren_depth -= 1
  r
}

///|
fn f_parse_brace_impl(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // {
  let saved_sc = b.stop_colon
  b.stop_colon = 0
  if f_is_text(b, "}") {
    b.i += 1
    b.stop_colon = saved_sc
    return f_node(k_braces, NON_TERMINAL_FLAG, [])
  }
  let first = f_parse_expr(b, 0, true)
  if f_is_text(b, "}") {
    b.i += 1
    b.stop_colon = saved_sc
    return f_node(k_braces, NON_TERMINAL_FLAG, [first])
  }
  if f_is_comma(b) {
    let items : Array[SyntaxNode] = [first]
    let params_groups : Array[Array[SyntaxNode]] = []
    let mut cur_params : Array[SyntaxNode] = []
    let mut in_params = false
    let mut trailing = false
    let mut cnt = 0
    while !f_at_end(b) && cnt < 100000 {
      cnt += 1
      if f_is_text(b, "}") {
        break
      }
      if f_is_comma(b) {
        b.i += 1
        f_skip_newlines(b)
        if f_is_text(b, "}") {
          trailing = true
          break
        }
        let e = f_parse_expr(b, 0, true)
        if in_params {
          cur_params.push(e)
        } else {
          items.push(e)
        }
        continue
      }
      if f_is_semi(b) {
        b.i += 1
        if in_params && cur_params.length() > 0 {
          params_groups.push(cur_params)
          cur_params = []
        }
        in_params = true
        f_skip_newlines(b)
        if f_is_text(b, "}") {
          break
        }
        cur_params.push(f_parse_expr(b, 0, true))
        continue
      }
      if f_is_newline(b) {
        f_skip_newlines(b)
        if f_is_text(b, "}") {
          break
        }
        let e = f_parse_expr(b, 0, true)
        items.push(f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, [e]))
        continue
      }
      break
    }
    if in_params && cur_params.length() > 0 {
      params_groups.push(cur_params)
    }
    if f_is_text(b, "}") {
      b.i += 1
    }
    b.stop_colon = saved_sc
    let kids : Array[SyntaxNode] = []
    for it in items {
      kids.push(it)
    }
    for grp in params_groups {
      kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, grp))
    }
    let flags = NON_TERMINAL_FLAG |
      (if trailing { TRAILING_COMMA_FLAG } else { 0 })
    return f_node(k_braces, flags, kids)
  }
  let cat = f_parse_cat_rows(b, first, "}")
  if f_is_text(b, "}") {
    b.i += 1
  }
  b.stop_colon = saved_sc
  if cat.n_dims > 1 {
    let blk_nodes : Array[SyntaxNode] = []
    for blk in cat.blocks {
      blk_nodes.push(blk)
    }
    let nrow = f_node(
      k_nrow,
      NON_TERMINAL_FLAG | set_numeric_flags(cat.n_dims),
      blk_nodes,
    )
    return f_node(k_bracescat, NON_TERMINAL_FLAG, [nrow])
  }
  let rows = cat.rows
  if rows.length() == 0 {
    return f_node(k_braces, NON_TERMINAL_FLAG, [])
  }
  let is_cat = cat.row_sep ||
    rows.length() > 1 ||
    (rows.length() == 1 && rows[0].length() > 1)
  if !is_cat {
    return f_node(k_braces, NON_TERMINAL_FLAG, rows[0])
  }
  let kids : Array[SyntaxNode] = []
  for r in rows {
    if r.length() > 1 {
      kids.push(f_node(k_row, NON_TERMINAL_FLAG, r))
    } else if r.length() == 1 {
      kids.push(r[0])
    }
  }
  f_node(k_bracescat, NON_TERMINAL_FLAG, kids)
}

///|
/// Parse generator/comprehension tail after the leading expression and the
/// `for` keyword: `for x in y, z in w if cond`.
fn f_parse_comprehension_tail(
  b : FastBuilder,
  first : SyntaxNode,
  wrap : Bool,
) -> SyntaxNode {
  let saved_ss = b.space_sensitive
  let saved_wn = b.whitespace_newline
  let saved_ng = b.no_gen
  b.space_sensitive = 0
  b.whitespace_newline += 1
  b.no_gen += 1
  let gen_kids : Array[SyntaxNode] = [first]
  let mut n_for = 0
  let mut done = false
  while !done && n_for < 1000 {
    if fkind(b) != k_for {
      done = true
    } else {
      n_for += 1
      b.i += 1 // for
      f_skip_newlines(b)
      let iters = f_parse_iteration_items(b)
      let iteration = f_node(k_iteration, NON_TERMINAL_FLAG, iters)
      f_skip_newlines(b)
      if fkind(b) == k_if {
        b.i += 1 // if
        f_skip_newlines(b)
        let cond = f_parse_expr(b, F_PREC_TERNARY, false)
        gen_kids.push(f_node(k_filter, NON_TERMINAL_FLAG, [iteration, cond]))
      } else {
        gen_kids.push(iteration)
      }
      f_skip_newlines(b)
    }
  }
  b.no_gen = saved_ng
  b.whitespace_newline = saved_wn
  b.space_sensitive = saved_ss
  let gen = f_node(k_generator, NON_TERMINAL_FLAG, gen_kids)
  if wrap {
    return f_node(k_comprehension, NON_TERMINAL_FLAG, [gen])
  }
  gen
}

///|
/// Parse one `lhs in rhs` iteration specification (`in`/`∈`/`=`).
fn f_parse_iteration_spec(b : FastBuilder) -> SyntaxNode {
  let saved_ss = b.space_sensitive
  b.space_sensitive += 1
  let mut lhs = f_parse_expr(b, F_PREC_CMP + 1, false)
  b.space_sensitive = saved_ss
  if b.whitespace_newline > 0 {
    f_skip_newlines(b)
  }
  let next_delim = f_is_assign(b) || fkind(b) == k_in || fkind(b) == k_sym_u2208
  if (lhs.kind() == k_outer || lhs.orig_kind == k_outer) &&
    lhs.kind() != k_outer &&
    !next_delim {
    // `for outer i = ...`: outer applies to the following lhs expression
    let inner = f_parse_expr(b, F_PREC_CMP + 1, false)
    lhs = f_node(k_outer, NON_TERMINAL_FLAG, [inner])
    if b.whitespace_newline > 0 {
      f_skip_newlines(b)
    }
  }
  if f_is_assign(b) || fkind(b) == k_in || fkind(b) == k_sym_u2208 {
    b.i += 1
    if b.whitespace_newline > 0 {
      f_skip_newlines(b)
    }
    let rhs = f_parse_expr(b, F_PREC_CMP + 1, false)
    return f_node(k_in, NON_TERMINAL_FLAG, [lhs, rhs])
  }
  // malformed iteration spec: recover raw tokens until `,`/newline/closer
  let ekids : Array[SyntaxNode] = []
  let mut done = false
  let mut gcnt = 0
  while !done && gcnt < 100000 {
    gcnt += 1
    if f_at_end(b) {
      ekids.push(f_error_t_leaf(b))
      done = true
    } else if f_is_newline(b) {
      if b.whitespace_newline > 0 {
        b.i += 1
      } else {
        done = true
      }
    } else if f_is_comma(b) || f_is_closing_token_kind(b, fkind(b)) {
      done = true
    } else {
      ekids.push(f_consume_leaf(b))
    }
  }
  b.ok = false
  let err = f_node(k_error, NON_TERMINAL_FLAG, ekids)
  f_node(k_in, NON_TERMINAL_FLAG, [lhs, err])
}

///|
/// Parse comma-separated iteration specifications (without `for`).
fn f_parse_iteration_items(b : FastBuilder) -> Array[SyntaxNode] {
  let items : Array[SyntaxNode] = []
  let mut cnt = 0
  let mut done = false
  while !done && !f_at_end(b) && cnt < 1000 {
    cnt = cnt + 1
    items.push(f_parse_iteration_spec(b))
    if b.whitespace_newline > 0 {
      f_skip_newlines(b)
    }
    if f_is_comma(b) {
      b.i += 1
      f_skip_newlines(b)
      continue
    }
    done = true
  }
  items
}

// ===== postfix =====

///|
fn f_parse_call_args(
  b : FastBuilder,
  kids : Array[SyntaxNode],
) -> (Bool, Int32) {
  b.paren_depth += 1
  let open = b.toks[b.i]
  b.i += 1 // (
  let mut close_end = open.end
  let saved_sc = b.stop_colon
  b.stop_colon = 0
  let saved_ng = b.no_gen
  b.no_gen = 0
  let saved_nj = b.no_juxtapose
  b.no_juxtapose = 0
  let saved_nw = b.no_where
  b.no_where = 0
  b.allow_gen += 1
  let params : Array[SyntaxNode] = []
  let mut positional = true
  let mut trailing = false
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt = cnt + 1
    if f_is_newline(b) {
      b.i += 1
      continue
    }
    if f_is_text(b, ")") {
      close_end = b.toks[b.i].end
      b.i += 1
      break
    }
    if f_is_semi(b) {
      b.i += 1
      positional = false
      continue
    }
    if f_is_comma(b) {
      b.i += 1
      continue
    }
    let arg = f_parse_expr(b, 1, true)
    if positional {
      kids.push(arg)
    } else {
      params.push(arg)
    }
    if f_is_comma(b) {
      b.i += 1
      let mut j = b.i
      while j < b.toks.length() &&
            b.toks[j].kind == k_newline_ws &&
            b.toks[j].kind != k_end_marker {
        j += 1
      }
      if j < b.toks.length() &&
        b.toks[j].kind == k_sym_u29 &&
        b.toks[j].kind != k_end_marker {
        trailing = true
      }
    } else if f_is_semi(b) {
      b.i += 1
      positional = false
    } else if f_is_text(b, ")") {
      close_end = b.toks[b.i].end
      b.i += 1
      break
    } else if f_is_newline(b) {
      let mut j = b.i
      while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
        j += 1
      }
      if j >= b.toks.length() ||
        b.toks[j].kind == k_sym_u29 ||
        b.toks[j].kind == k_sym_u2c ||
        b.toks[j].kind == k_sym_u3b {
        b.i = j
      } else {
        b.i = j
        kids.push(f_paren_collect_error_t(b))
        if f_is_text(b, ")") {
          close_end = b.toks[b.i].end
          b.i += 1
        }
        break
      }
    } else {
      // unexpected token: recover remaining tokens as error trivia
      kids.push(f_paren_collect_error_t(b))
      if f_is_text(b, ")") {
        close_end = b.toks[b.i].end
        b.i += 1
      }
      break
    }
  }
  if params.length() > 0 {
    kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, params))
  }
  b.allow_gen -= 1
  b.no_where = saved_nw
  b.no_juxtapose = saved_nj
  b.no_gen = saved_ng
  b.stop_colon = saved_sc
  b.paren_depth -= 1
  (trailing, close_end)
}

///|
/// Parse typed-curly contents after `Type{`: `Type{T,S}`, parameter groups
/// separated by `;`, and the error-trivia form used for space/newline
/// separated items.
fn f_parse_curly_args(
  b : FastBuilder,
  kids : Array[SyntaxNode],
) -> (Bool, Int32) {
  let open = b.toks[b.i]
  b.i += 1 // {
  let mut close_end = open.end
  let saved_sc = b.stop_colon
  b.stop_colon = 0
  let saved_ng = b.no_gen
  b.no_gen = 0
  let saved_nw = b.no_where
  b.no_where = 0
  b.paren_depth += 1
  let saved_mc = b.macro_stop_colon_depth
  b.macro_stop_colon_depth = b.paren_depth
  f_skip_newlines(b)
  let mut trailing = false
  let mut positional = true
  let mut pos_count = 0
  let mut sep_before = true
  let mut cur : Array[SyntaxNode] = []
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt += 1
    if f_is_text(b, "}") {
      break
    }
    if f_is_semi(b) {
      b.i += 1
      if positional {
        positional = false
      } else {
        kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, cur))
        cur = []
      }
      sep_before = true
      f_skip_newlines(b)
      continue
    }
    if f_is_comma(b) {
      b.i += 1
      sep_before = true
      f_skip_newlines(b)
      if f_is_text(b, "}") {
        trailing = true
        break
      }
      continue
    }
    if f_is_newline(b) {
      let mut j = b.i
      while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
        j += 1
      }
      if j < b.toks.length() && b.toks[j].kind == k_sym_u7d {
        b.i = j
        break
      }
      if positional && pos_count > 0 {
        b.i = j
        let err_kids : Array[SyntaxNode] = []
        let mut c2 = 0
        while !f_at_end(b) && c2 < 100000 && !f_is_text(b, "}") {
          c2 += 1
          if f_is_newline(b) {
            b.i += 1
            continue
          }
          if f_is_semi(b) {
            err_kids.push(f_consume_leaf(b))
            continue
          }
          if f_is_comma(b) {
            b.i += 1
            continue
          }
          if f_is_operand_start(b) {
            err_kids.push(f_parse_expr(b, 0, true))
            continue
          }
          b.i += 1
        }
        kids.push(f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, err_kids))
        break
      }
      b.i = j
      continue
    }
    // whitespace-separated items in positional position: error-trivia form
    if positional && pos_count > 0 && !sep_before && b.toks[b.i].spaced {
      let err_kids : Array[SyntaxNode] = []
      let mut c2 = 0
      while !f_at_end(b) && c2 < 100000 && !f_is_text(b, "}") {
        c2 += 1
        if f_is_newline(b) {
          b.i += 1
          continue
        }
        if f_is_semi(b) {
          err_kids.push(f_consume_leaf(b))
          continue
        }
        if f_is_comma(b) {
          b.i += 1
          continue
        }
        if f_is_operand_start(b) {
          err_kids.push(f_parse_expr(b, 0, true))
          continue
        }
        b.i += 1
      }
      kids.push(f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, err_kids))
      break
    }
    let e = f_parse_expr(b, 0, true)
    sep_before = false
    if positional {
      kids.push(e)
      pos_count += 1
    } else {
      cur.push(e)
    }
  }
  if f_is_text(b, "}") {
    close_end = b.toks[b.i].end
    b.i += 1
  }
  if !positional {
    kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, cur))
  }
  b.macro_stop_colon_depth = saved_mc
  b.paren_depth -= 1
  b.no_where = saved_nw
  b.no_gen = saved_ng
  b.stop_colon = saved_sc
  (trailing, close_end)
}

///|
/// Postfix chain: call(...), [...], {..}, .field, .op broadcast, ' adjoint,
/// do blocks, numeric juxtaposition.
fn f_parse_postfix(b : FastBuilder, base : SyntaxNode) -> SyntaxNode {
  if b.no_postfix > 0 {
    return base
  }
  let mut cur = base
  let mut cnt = 0
  while !f_at_end(b) && cnt < 10000 {
    cnt = cnt + 1
    let t = b.toks[b.i]
    if t.kind == k_newline_ws {
      break
    }
    let unspaced = !t.spaced
    // inside space-sensitive contexts (macro arguments, array rows) spaced
    // delimiters start a new expression rather than a postfix call/index
    if b.space_sensitive > 0 &&
      t.spaced &&
      (
        f_is_lparen(b) ||
        f_is_lbracket(b) ||
        f_is_lbrace(b) ||
        f_is_string_delim_or_cmd(t.kind)
      ) {
      break
    }
    // call f(...) — numeric bases never take spaced call parens
    if f_is_lparen(b) && !t.nl {
      if f_is_numeric(cur.kind()) {
        if unspaced {
          // numeric juxtaposition: 2(x+1)
          let arg = f_parse_paren(b)
          cur = f_node(k_juxtapose, NON_TERMINAL_FLAG, [cur, arg])
          continue
        }
        break
      }
      let kids = [cur]
      if t.spaced {
        kids.push(f_error_t_leaf(b))
      }
      let (trailing, close_end) = f_parse_call_args(b, kids)
      // do-block: f(x) do y ... end
      if fkind(b) == k_do && !b.toks[b.i].nl {
        let do_node = f_parse_do(b)
        kids.push(do_node)
      }
      let flags = NON_TERMINAL_FLAG |
        (if trailing { TRAILING_COMMA_FLAG } else { 0 })
      let start = kids[0].start()
      let end = if kids.length() > 1 && kids[kids.length() - 1].kind() == k_do {
        let last = kids[kids.length() - 1]
        last.start() + last.span()
      } else {
        close_end
      }
      cur = f_node_span(k_call, flags, kids, start, end)
      continue
    }
    // typed array / ref: x[i, j] — `end`/`begin` are identifiers inside
    if f_is_lbracket(b) && !t.nl {
      let kids = [cur]
      if t.spaced {
        kids.push(f_error_t_leaf(b))
      }
      b.i += 1 // [
      b.paren_depth += 1
      let saved_mc = b.macro_stop_colon_depth
      b.macro_stop_colon_depth = b.paren_depth
      let saved_ss = b.space_sensitive
      b.space_sensitive += 1
      let saved_es = b.end_symbol
      let saved_sc = b.stop_colon
      b.stop_colon = 0
      b.end_symbol = true
      b.no_juxtapose += 1
      while f_is_newline(b) {
        b.i += 1
      }
      if f_is_text(b, "]") {
        b.i += 1
        b.paren_depth -= 1
        b.macro_stop_colon_depth = saved_mc
        b.space_sensitive = saved_ss
        b.no_juxtapose -= 1
        b.end_symbol = saved_es
        b.stop_colon = saved_sc
        cur = f_node(k_ref, NON_TERMINAL_FLAG, kids)
        continue
      }
      let first = f_parse_expr(b, 0, true)
      if first.kind() == k_comprehension || first.kind() == k_generator {
        let gen = match first.children() {
          Some(cs) => if cs.length() > 0 { cs[0] } else { first }
          None => first
        }
        while f_is_newline(b) {
          b.i += 1
        }
        if f_is_text(b, "]") {
          b.i += 1
        }
        b.paren_depth -= 1
        b.macro_stop_colon_depth = saved_mc
        b.space_sensitive = saved_ss
        b.no_juxtapose -= 1
        b.end_symbol = saved_es
        b.stop_colon = saved_sc
        kids.push(gen)
        cur = f_node(k_typed_comprehension, NON_TERMINAL_FLAG, kids)
        continue
      }
      let mut tfor_j = b.i
      while tfor_j < b.toks.length() && b.toks[tfor_j].kind == k_newline_ws {
        tfor_j += 1
      }
      if tfor_j < b.toks.length() && b.toks[tfor_j].kind == k_for {
        b.i = tfor_j
        let gen = f_parse_comprehension_tail(b, first, false)
        while f_is_newline(b) {
          b.i += 1
        }
        if f_is_text(b, "]") {
          b.i += 1
        }
        b.paren_depth -= 1
        b.macro_stop_colon_depth = saved_mc
        b.space_sensitive = saved_ss
        b.no_juxtapose -= 1
        b.end_symbol = saved_es
        b.stop_colon = saved_sc
        kids.push(gen)
        cur = f_node(k_typed_comprehension, NON_TERMINAL_FLAG, kids)
        continue
      }
      let cat = f_parse_cat_rows(b, first, "]")
      if f_is_text(b, "]") {
        b.i += 1
      }
      b.paren_depth -= 1
      b.macro_stop_colon_depth = saved_mc
      b.space_sensitive = saved_ss
      b.no_juxtapose -= 1
      b.end_symbol = saved_es
      b.stop_colon = saved_sc
      if cat.n_dims > 1 {
        for blk in cat.blocks {
          kids.push(blk)
        }
        let tn = f_node(
          k_typed_ncat,
          NON_TERMINAL_FLAG | set_numeric_flags(cat.n_dims),
          kids,
        )
        cur = f_node(k_error, NON_TERMINAL_FLAG, [tn])
        continue
      }
      let rows = cat.rows
      if rows.length() == 0 {
        cur = f_node(k_ref, NON_TERMINAL_FLAG, kids)
      } else if rows.length() > 1 || cat.row_sep {
        for r in rows {
          if r.length() > 1 {
            kids.push(f_node(k_row, NON_TERMINAL_FLAG, r))
          } else {
            kids.push(r[0])
          }
        }
        cur = f_node(k_typed_vcat, NON_TERMINAL_FLAG, kids)
      } else {
        let items = rows[0]
        for it in items {
          kids.push(it)
        }
        if cat.saw_comma || items.length() == 1 {
          cur = f_node(k_ref, NON_TERMINAL_FLAG, kids)
        } else {
          cur = f_node(k_typed_hcat, NON_TERMINAL_FLAG, kids)
        }
      }
      continue
    }
    // type parameter curly: Vector{T}
    if f_is_lbrace(b) && !t.nl {
      let kids = [cur]
      if t.spaced {
        kids.push(f_error_t_leaf(b))
      }
      let (trailing, curly_end) = f_parse_curly_args(b, kids)
      let flags = NON_TERMINAL_FLAG |
        (if trailing { TRAILING_COMMA_FLAG } else { 0 })
      cur = f_node_span(k_curly, flags, kids, kids[0].start(), curly_end)
      continue
    }
    // .field / .op broadcast / .( call (dot may be spaced)
    if fkind(b) == k_sym_u2e && !t.nl {
      // `...` splat is handled by the Pratt loop, not field access
      if b.i + 2 < b.toks.length() &&
        b.toks[b.i + 1].kind == k_sym_u2e &&
        b.toks[b.i + 2].kind == k_sym_u2e &&
        !b.toks[b.i + 1].spaced &&
        !b.toks[b.i + 2].spaced {
        break
      }
      // `.=` / `.op=` are assignment-level; leave them for the Pratt loop
      if f_dot_assign_len(b) > 0 {
        break
      }
      // dotted macro call: Base.@foo args -> (macrocall (. Base (macro_name foo)) args)
      if b.i + 1 < b.toks.length() &&
        b.toks[b.i + 1].kind == k_sym_u40 &&
        !b.toks[b.i + 1].spaced &&
        !b.toks[b.i + 1].nl {
        b.i += 2 // . and @
        let mn = f_parse_macro_name_node(b)
        let dot_node = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [cur, mn])
        cur = f_parse_macro_rest(b, dot_node)
        continue
      }
      // dotted comparison ops (.< .<= .== .> .>=) are chain-handled by Pratt;
      // `.in`/`.isa` are not valid dotted ops — they are field names
      if b.i + 1 < b.toks.length() &&
        !b.toks[b.i + 1].spaced &&
        b.toks[b.i + 1].kind != k_in &&
        b.toks[b.i + 1].kind != k_isa &&
        f_is_plain_cmp_op_at(b, b.i + 1) {
        break
      }
      // `.in`/`.isa` are invalid syntax with divergent error recovery
      if b.i + 1 < b.toks.length() &&
        b.toks[b.i + 1].spaced &&
        (b.toks[b.i + 1].kind == k_in || b.toks[b.i + 1].kind == k_isa) {
        b.ok = false
      }
      // dotted infix operator: handled by the Pratt loop for correct
      // precedence/associativity (`a .* b .+ c`, `a .+ b .+ c`)
      if b.i + 1 < b.toks.length() &&
        !b.toks[b.i + 1].spaced &&
        b.toks[b.i + 1].kind != k_sym_u3a &&
        b.toks[b.i + 1].kind != k_in &&
        b.toks[b.i + 1].kind != k_isa &&
        b.toks[b.i + 1].kind != k_where &&
        b.toks[b.i + 1].kind != k_sym_u24 &&
        (b.toks[b.i + 1].kind == k_operator || b.toks[b.i + 1].prec > 0) {
        break
      }
      b.i += 1 // .
      f_skip_newlines(b)
      if f_at_end(b) {
        break
      }
      // dotted quote: Base.:+ / x.:y / Base.:(==)
      if f_can_colon_quote(b) {
        let q = f_parse_colon_quote(b)
        cur = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [cur, q])
        continue
      }
      // dotted interpolation field: Base.$f / Base.$(expr)
      if fkind(b) == k_sym_u24 {
        let ds = b.toks[b.i].start
        b.i += 1
        f_skip_newlines(b)
        let inner = if f_at_end(b) || f_is_stmt_boundary(b) {
          f_error_node(b)
        } else {
          f_parse_primary(b)
        }
        let end = inner.start() + inner.span()
        let dnode = f_node_span(k_sym_u24, NON_TERMINAL_FLAG, [inner], ds, end)
        cur = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [cur, dnode])
        continue
      }
      let nk = fkind(b)
      // word operators after `.` are field names (x.in), not broadcast ops
      if nk == k_operator ||
        (fprec(b) > 0 && !is_word_operator_kind(nk) && nk != k_where) {
        // broadcast operator: a .+ b (assignment forms handled above)
        let op_prec = fprec(b)
        let op = f_consume_leaf(b)
        f_skip_newlines(b)
        let rhs = f_parse_expr(b, op_prec + 1, false)
        cur = f_node(k_dotcall, NON_TERMINAL_FLAG | INFIX_FLAG, [cur, op, rhs])
        continue
      }
      if f_is_lparen(b) {
        let kids = [cur]
        let (trailing, call_end) = f_parse_call_args(b, kids)
        let flags = NON_TERMINAL_FLAG |
          (if trailing { TRAILING_COMMA_FLAG } else { 0 })
        cur = f_node_span(k_dotcall, flags, kids, kids[0].start(), call_end)
        continue
      }
      // plain .field (keywords after `.` become identifiers: x.end)
      if f_at_end(b) {
        break
      }
      // Base.var"@m": var-string field
      if fkind(b) == k_var &&
        b.i + 1 < b.toks.length() &&
        !b.toks[b.i + 1].spaced &&
        (
          b.toks[b.i + 1].kind == k_sym_u22 ||
          b.toks[b.i + 1].kind == k_sym_u22_u22_u22
        ) {
        let vs = f_parse_var_string(b)
        cur = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [cur, vs])
        continue
      }
      let rhs = f_ident_leaf(b)
      cur = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [cur, rhs])
      continue
    }
    // adjoint: a'
    if fkind(b) == k_sym_u27 && unspaced {
      let op = f_consume_leaf(b)
      cur = f_node(k_call, NON_TERMINAL_FLAG | POSTFIX_OP_FLAG, [cur, op])
      continue
    }
    // juxtaposition after adjoint: a'b and a' b
    if !t.nl &&
      cur.kind() == k_call &&
      (cur.head().flags() & 0b11000) == POSTFIX_OP_FLAG &&
      (fkind(b) == k_identifier || f_is_numeric(fkind(b))) {
      let rhs = f_consume_leaf(b)
      cur = f_node(k_juxtapose, NON_TERMINAL_FLAG, [cur, rhs])
      continue
    }
    // numeric juxtaposition: 2x / 8sizeof(UInt)
    if unspaced &&
      f_is_numeric(cur.kind()) &&
      (fkind(b) == k_identifier || f_is_numeric(fkind(b))) {
      let rhs_base = f_consume_leaf(b)
      let rhs = f_parse_postfix(b, rhs_base)
      cur = f_node(k_juxtapose, NON_TERMINAL_FLAG, [cur, rhs])
      continue
    }
    // juxtaposition after an error atom (e.g. `¹x`, `.x`, `->x`)
    if unspaced && !t.nl && is_error_kind(cur.kind()) {
      let nk = fkind(b)
      if nk == k_identifier ||
        nk == k_bool ||
        nk == k_string ||
        nk == k_cmd_string ||
        (is_keyword_kind(nk) && !f_is_stmt_start_kw(b, nk)) {
        let rhs = f_parse_expr(b, PREC_POWER, false)
        cur = f_node(k_juxtapose, NON_TERMINAL_FLAG, [cur, rhs])
        continue
      }
    }
    break
  }
  cur
}

///|
/// Parse `do vars... body end` (current token is `do`).
fn f_parse_do(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // do
  let kids : Array[SyntaxNode] = []
  // var tuple: exprs separated by commas until newline
  if f_is_newline(b) || f_is_semi(b) {
    b.i += 1
    kids.push(f_node(k_tuple, NON_TERMINAL_FLAG, []))
  } else if !f_at_end(b) {
    let vars : Array[SyntaxNode] = []
    let mut cnt = 0
    while !f_at_end(b) && cnt < 1000 {
      cnt = cnt + 1
      vars.push(f_parse_expr(b, 0, true))
      if f_is_comma(b) {
        b.i += 1
        continue
      }
      break
    }
    kids.push(f_node(k_tuple, NON_TERMINAL_FLAG, vars))
  } else {
    kids.push(f_node(k_tuple, NON_TERMINAL_FLAG, []))
  }
  let stmts = f_parse_block_inner(b)
  kids.push(f_node(k_block, NON_TERMINAL_FLAG, stmts))
  f_push_closing_recovery(b, k_end, kids)
  f_node(k_do, NON_TERMINAL_FLAG, kids)
}

// ===== Pratt expression parsing =====

///|
fn f_is_assign(b : FastBuilder) -> Bool {
  ftext(b) == "=" && fkind(b) == k_sym_u3d
}

///|
/// Assignment forms that start with a dot: `.=` (2 tokens: dot + `=`) and
/// dotted compound `.+=` (3 tokens: dot + operator(PREC_COMPOUND_ASSIGN)
/// + `=`). Returns 0 when the dot does not begin an assignment.
fn f_dot_assign_len(b : FastBuilder) -> Int32 {
  if b.i >= b.toks.length() || b.toks[b.i].kind != k_sym_u2e || b.toks[b.i].nl {
    return 0
  }
  if b.i + 1 >= b.toks.length() {
    return 0
  }
  let n = b.toks[b.i + 1]
  if n.kind == k_sym_u3d && n.text == "=" {
    return 2
  }
  if n.kind == k_operator && n.prec == PREC_COMPOUND_ASSIGN {
    return 3
  }
  0
}

///|
/// Consume one comparison-chain op token pair (dotted ops become a `.` node
/// wrapping the op leaf, matching the reference tree).
fn f_take_chain_op(b : FastBuilder, dotted : Int32) -> SyntaxNode {
  if dotted == 2 {
    ignore(f_consume_leaf(b)) // the `.`
    let op_leaf = f_consume_leaf(b)
    return f_node(k_sym_u2e, NON_TERMINAL_FLAG, [op_leaf])
  }
  f_consume_leaf(b)
}

///|
fn f_arrow_lhs_is_tuple(n : SyntaxNode) -> Bool {
  n.kind() == k_tuple || n.kind() == k_where
}

///|
/// Parse an expression via the Pratt loop.
fn f_parse_expr(
  b : FastBuilder,
  min_prec : Int32,
  allow_assign : Bool,
  comma~ : Bool = false,
) -> SyntaxNode {
  let start = f_parse_operand(b)
  f_parse_expr_tail(b, start, min_prec, allow_assign, comma~)
}

///|
/// Parse a nested expression where `for` after the expression belongs to an
/// enclosing bracket/generator, not to this subexpression.
fn f_parse_expr_no_gen(
  b : FastBuilder,
  min_prec : Int32,
  allow_assign : Bool,
  comma~ : Bool = false,
) -> SyntaxNode {
  let saved = b.no_gen
  b.no_gen += 1
  let r = f_parse_expr(b, min_prec, allow_assign, comma~)
  b.no_gen = saved
  r
}

///|
/// Continue parsing an expression from an already parsed left-hand side.
fn f_parse_expr_tail(
  b : FastBuilder,
  lhs0 : SyntaxNode,
  min_prec : Int32,
  allow_assign : Bool,
  comma~ : Bool = false,
) -> SyntaxNode {
  let mut lhs = lhs0
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100000 {
    cnt = cnt + 1
    if f_is_newline(b) {
      if f_skip_continuation_newlines(b) {
        continue
      }
      if b.no_gen == 0 &&
        min_prec <= 1 &&
        (b.no_juxtapose > 0 || b.allow_gen > 0) {
        let mut j = b.i
        while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
          j += 1
        }
        if j < b.toks.length() && b.toks[j].kind == k_for {
          b.i = j
          continue
        }
      }
    }
    if f_is_stmt_boundary(b) {
      break
    }
    if b.stop_colon > 0 && fkind(b) == k_sym_u3a {
      break
    }
    if b.space_sensitive > 0 &&
      b.toks[b.i].spaced &&
      f_is_both_unary_binary_kind(fkind(b), false) &&
      b.i + 1 < b.toks.length() &&
      !b.toks[b.i + 1].spaced {
      break
    }
    if b.space_sensitive > 0 &&
      fkind(b) == k_sym_u3a &&
      b.toks[b.i].spaced &&
      b.i + 1 < b.toks.length() &&
      !b.toks[b.i + 1].spaced {
      break
    }
    // generator continuation: sum(x for x in y); inside [...] brackets the
    // generator is wrapped in a comprehension node. Only fires at expression
    // top level (call args / bracket items), never inside binary rhs.
    if b.no_gen == 0 &&
      fkind(b) == k_for &&
      min_prec <= 1 &&
      (b.no_juxtapose > 0 || b.allow_gen > 0) {
      let gen = f_parse_comprehension_tail(b, lhs, b.no_juxtapose > 0)
      lhs = gen
      continue
    }
    // splat: xs...  (three unspaced dots after the parsed expression).
    // Like parse_range in the reference parser, it wraps the whole range /
    // additive expression, not just the operand directly before it.
    if min_prec <= PREC_COLON &&
      fkind(b) == k_sym_u2e &&
      b.i + 2 < b.toks.length() &&
      !b.toks[b.i].spaced &&
      !b.toks[b.i + 1].spaced &&
      !b.toks[b.i + 2].spaced &&
      b.toks[b.i + 1].kind == k_sym_u2e &&
      b.toks[b.i + 2].kind == k_sym_u2e {
      b.i += 3
      lhs = f_node(k_sym_u2e_u2e_u2e, NON_TERMINAL_FLAG, [lhs])
      continue
    }
    let txt = ftext(b)
    let k = fkind(b)
    let prec = fprec(b)

    // comma tuple: binds above assignment but below pair/cond (`=>`, `?`).
    // Every element is parsed at pair precedence without assignment or comma.
    if comma && k == k_sym_u2c && min_prec <= 1 {
      let items : Array[SyntaxNode] = [lhs]
      let mut cnt2 = 0
      while f_is_comma(b) && cnt2 < 100000 {
        cnt2 = cnt2 + 1
        b.i += 1
        f_skip_newlines(b)
        if f_is_assign(b) {
          break
        }
        items.push(f_parse_expr(b, PREC_PAIRARROW, false))
      }
      lhs = f_node(k_tuple, NON_TERMINAL_FLAG, items)
      continue
    }

    // && / ||
    if k == k_sym_u26_u26 || k == k_sym_u7c_u7c {
      let my = if k == k_sym_u26_u26 { F_PREC_AND } else { F_PREC_OR }
      if my < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      let rhs = f_parse_expr(b, my, false)
      lhs = f_node(k, NON_TERMINAL_FLAG, [lhs, rhs])
      continue
    }
    // -> at factor level: looser than `::`, tighter than power/binary
    if k == k_sym_u2d_u3e {
      if PREC_POWER < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      // arrow LHS is always wrapped in a tuple (unless already one)
      let lhs2 = if f_arrow_lhs_is_tuple(lhs) {
        lhs
      } else {
        f_node(k_tuple, NON_TERMINAL_FLAG, [lhs])
      }
      // reference: arrow body is parse_eq_star, so assignments bind inside
      let rhs = f_parse_expr_no_gen(b, 1, true)
      lhs = f_node(k_sym_u2d_u3e, NON_TERMINAL_FLAG, [lhs2, rhs])
      continue
    }
    // where
    if k == k_where {
      if b.no_where > 0 {
        break
      }
      if F_PREC_WHERE < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      let rhs = if f_is_lbrace(b) {
        f_parse_brace(b)
      } else {
        // reference: where rhs is a comparison-level expression, chained
        // left-associatively by the outer loop
        b.no_where += 1
        let r = f_parse_expr(b, F_PREC_CMP, false)
        b.no_where -= 1
        r
      }
      lhs = f_node(k_where, NON_TERMINAL_FLAG, [lhs, rhs])
      continue
    }
    // <:, >: are comparison-chain operators (single form emits <: node)
    // :: type annotation
    if k == k_sym_u3a_u3a {
      if F_PREC_TYPE < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      let rhs = f_parse_expr(b, F_PREC_TYPE + 1, false)
      lhs = f_node(k_sym_u3a_u3a, NON_TERMINAL_FLAG | INFIX_FLAG, [lhs, rhs])
      continue
    }
    // comparison chain (plain or dotted: x .< y .< z)
    let chain_kind = f_cmp_chain_op(b)
    if chain_kind > 0 {
      if F_PREC_CMP < min_prec {
        break
      }
      let ops : Array[SyntaxNode] = [f_take_chain_op(b, chain_kind)]
      f_skip_newlines(b)
      let mids : Array[SyntaxNode] = []
      let mut cnt2 = 0
      mids.push(f_parse_expr(b, F_PREC_CMP + 1, false))
      while cnt2 < 1000 {
        cnt2 = cnt2 + 1
        let nxt = f_cmp_chain_op(b)
        if nxt > 0 {
          ops.push(f_take_chain_op(b, nxt))
          f_skip_newlines(b)
          mids.push(f_parse_expr(b, F_PREC_CMP + 1, false))
        } else {
          break
        }
      }
      if ops.length() == 1 {
        if chain_kind == 2 {
          // single dotted comparison: dotcall-i with the plain op child
          let op_leaf = match ops[0].children() {
            Some(oks) => oks[0]
            None => ops[0]
          }
          lhs = f_node(k_dotcall, NON_TERMINAL_FLAG | INFIX_FLAG, [
            lhs,
            op_leaf,
            mids[0],
          ])
        } else if ops[0].kind() == k_sym_u3c_u3a ||
          ops[0].kind() == k_sym_u3e_u3a {
          lhs = f_node(ops[0].kind(), NON_TERMINAL_FLAG, [lhs, mids[0]])
        } else {
          lhs = f_node(k_call, NON_TERMINAL_FLAG | INFIX_FLAG, [
            lhs,
            ops[0],
            mids[0],
          ])
        }
      } else {
        let kids : Array[SyntaxNode] = [lhs]
        let n_ops = ops.length()
        for oi in 0..<n_ops {
          kids.push(ops[oi])
          kids.push(mids[oi])
        }
        lhs = f_node(k_comparison, NON_TERMINAL_FLAG, kids)
      }
      continue
    }
    // assignment =
    if txt == "=" && k == k_sym_u3d {
      if !allow_assign || min_prec > 1 {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      let rhs = f_parse_expr_no_gen(b, 1, true, comma~)
      lhs = f_maybe_short_function(
        f_node(k_sym_u3d, NON_TERMINAL_FLAG, [lhs, rhs]),
      )
      continue
    }
    // compound assignment op= (lexer marks op token prec 21). Juxtaposed with
    // all other assignments: only valid at a top eq/assignment level.
    if prec == PREC_COMPOUND_ASSIGN {
      if !allow_assign || min_prec > 1 {
        break
      }
      let op = f_consume_leaf(b)
      if f_is_assign(b) {
        b.i += 1
      }
      f_skip_newlines(b)
      let rhs = f_parse_expr_no_gen(b, 1, true, comma~)
      let kids = if f_is_wrapping_kind(op.kind()) {
        [lhs, f_node(k_error, NON_TERMINAL_FLAG, []), op, rhs]
      } else {
        [lhs, op, rhs]
      }
      lhs = f_node(k_sym_o_p_u3d, NON_TERMINAL_FLAG, kids)
      continue
    }
    // dotted assignment `.=` / `.op=`
    let dot_assign = if k == k_sym_u2e { f_dot_assign_len(b) } else { 0 }
    if dot_assign > 0 {
      if !allow_assign || min_prec > 1 {
        break
      }
      if dot_assign == 2 {
        b.i += 2
        f_skip_newlines(b)
        let rhs = f_parse_expr_no_gen(b, 1, true, comma~)
        lhs = f_node(k_sym_u2e_u3d, NON_TERMINAL_FLAG, [lhs, rhs])
      } else {
        b.i += 1 // .
        let op = f_consume_leaf(b)
        if f_is_assign(b) {
          b.i += 1
        }
        f_skip_newlines(b)
        let rhs = f_parse_expr_no_gen(b, 1, true, comma~)
        lhs = f_node(k_sym_u2e_o_p_u3d, NON_TERMINAL_FLAG, [lhs, op, rhs])
      }
      continue
    }
    // dotted infix operators: a .+ b, a .* b, a .^ b
    if k == k_sym_u2e && b.i + 1 < b.toks.length() && !b.toks[b.i + 1].spaced {
      let n1 = b.toks[b.i + 1]
      if f_dot_assign_len(b) == 0 &&
        f_cmp_chain_op(b) == 0 &&
        n1.kind != k_sym_u3a &&
        n1.kind != k_in &&
        n1.kind != k_isa &&
        n1.kind != k_where &&
        (n1.kind == k_operator || n1.prec > 0) {
        let oprec = n1.prec
        if oprec < min_prec {
          break
        }
        let ntxt = n1.text
        b.i += 1 // .
        let op = f_consume_leaf(b)
        f_skip_newlines(b)
        let right_dot = ntxt == "^" ||
          ntxt == "=>" ||
          ntxt == "-->" ||
          ntxt == "~~>"
        let rhs = f_parse_expr(
          b,
          if right_dot {
            oprec
          } else {
            oprec + 1
          },
          false,
        )
        let kids = if f_is_wrapping_kind(op.kind()) {
          [lhs, f_node(k_error, NON_TERMINAL_FLAG, []), op, rhs]
        } else {
          [lhs, op, rhs]
        }
        lhs = f_node(k_dotcall, NON_TERMINAL_FLAG | INFIX_FLAG, kids)
        continue
      }
    }
    // ternary ? :
    if k == k_sym_u3f {
      if F_PREC_TERNARY < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      b.stop_colon += 1
      let yes = f_parse_expr_no_gen(b, 1, true)
      b.stop_colon -= 1
      if fkind(b) == k_sym_u3a {
        b.i += 1
        f_skip_newlines(b)
        let no = f_parse_expr_no_gen(b, 1, true)
        lhs = f_node(k_sym_u3f, NON_TERMINAL_FLAG, [lhs, yes, no])
      } else {
        b.ok = false
        lhs = f_node(k_sym_u3f, NON_TERMINAL_FLAG, [lhs, yes])
      }
      continue
    }
    // : range chainer
    if k == k_sym_u3a {
      if b.macro_stop_colon_depth >= 0 &&
        b.paren_depth == b.macro_stop_colon_depth &&
        b.toks[b.i].spaced &&
        f_can_colon_quote(b) {
        break
      }
      if b.space_sensitive > 0 &&
        b.toks[b.i].spaced &&
        b.i + 1 < b.toks.length() &&
        !b.toks[b.i + 1].spaced {
        break
      }
      if prec < min_prec {
        break
      }
      let op = f_consume_leaf(b)
      let kids = [lhs, op]
      f_skip_newlines(b)
      let mut cnt2 = 0
      let mut last = f_parse_expr(b, prec + 1, false)
      while fkind(b) == k_sym_u3a &&
            cnt2 < 1000 &&
            !(b.space_sensitive > 0 &&
            b.toks[b.i].spaced &&
            b.i + 1 < b.toks.length() &&
            !b.toks[b.i + 1].spaced) {
        cnt2 = cnt2 + 1
        kids.push(last)
        b.i += 1 // next :
        f_skip_newlines(b)
        last = f_parse_expr(b, prec + 1, false)
      }
      kids.push(last)
      lhs = f_node(k_call, NON_TERMINAL_FLAG | INFIX_FLAG, kids)
      continue
    }
    // --> arrow: node kind is the operator itself, no op leaf child
    if k == k_sym_u2d_u2d_u3e {
      if prec < min_prec {
        break
      }
      b.i += 1
      f_skip_newlines(b)
      let rhs = f_parse_expr(b, prec, false)
      lhs = f_node(k_sym_u2d_u2d_u3e, NON_TERMINAL_FLAG | (prec << 8), [
        lhs, rhs,
      ])
      continue
    }
    // generic infix operator (kind may be k_operator or a specific sym kind
    // like + / * / ==, distinguished by its token precedence)
    if prec > 0 {
      if prec < min_prec {
        break
      }
      let op_kind = k
      let op = f_consume_leaf(b)
      f_skip_newlines(b)
      // right-associative operators: ^, =>, ~~>
      let right_assoc = txt == "^" || txt == "=>" || txt == "~~>"
      let rhs = f_parse_expr(
        b,
        if right_assoc {
          prec
        } else {
          prec + 1
        },
        false,
      )
      // same-operator + / +% / ++ / * / *% chains flatten into one infix node
      let is_chain = !right_assoc &&
        (
          op_kind == k_sym_u2b ||
          op_kind == k_sym_u2b_u25 ||
          op_kind == k_sym_u2b_u2b ||
          op_kind == k_sym_u2a ||
          op_kind == k_sym_u2a_u25
        )
      if is_chain {
        let kids : Array[SyntaxNode] = if f_is_wrapping_kind(op_kind) {
          [lhs, f_node(k_error, NON_TERMINAL_FLAG, []), op, rhs]
        } else {
          [lhs, op, rhs]
        }
        let mut cnt2 = 0
        while !f_at_end(b) &&
              cnt2 < 1000 &&
              !f_is_newline(b) &&
              fkind(b) == op_kind &&
              !(b.space_sensitive > 0 &&
              b.toks[b.i].spaced &&
              f_is_both_unary_binary_kind(fkind(b), false) &&
              b.i + 1 < b.toks.length() &&
              !b.toks[b.i + 1].spaced) {
          cnt2 += 1
          // reference flattens same-op chains without repeating op leaves
          b.i += 1
          f_skip_newlines(b)
          kids.push(f_parse_expr(b, prec + 1, false))
        }
        lhs = f_node(k_call, NON_TERMINAL_FLAG | INFIX_FLAG, kids)
      } else {
        let kids = if f_is_wrapping_kind(op_kind) {
          [lhs, f_node(k_error, NON_TERMINAL_FLAG, []), op, rhs]
        } else {
          [lhs, op, rhs]
        }
        lhs = f_node(k_call, NON_TERMINAL_FLAG | INFIX_FLAG, kids)
      }
      continue
    }
    break
  }
  lhs
}

// ===== statements / keyword blocks =====

///|
fn f_is_closing_token_kind(b : FastBuilder, k : Kind) -> Bool {
  k == k_sym_u29 ||
  k == k_else ||
  k == k_elseif ||
  k == k_catch ||
  k == k_finally ||
  k == k_sym_u2c ||
  k == k_sym_u5d ||
  k == k_sym_u7d ||
  k == k_sym_u3b ||
  k == k_end_marker ||
  (k == k_end && !b.end_symbol)
}

///|
/// Parse one statement with docstring attachment, mirroring parse_docstring.
fn f_parse_doc_statement(b : FastBuilder) -> SyntaxNode {
  let s = f_parse_stmt(b)
  if s.kind() == k_string_2 || s.kind() == k_cmdstring {
    let save = b.i
    let mut is_doc = true
    let k = fkind(b)
    if f_is_closing_token_kind(b, k) {
      is_doc = false
    } else if f_is_newline(b) {
      if b.i + 1 < b.toks.length() {
        let k2 = b.toks[b.i + 1].kind
        if f_is_closing_token_kind(b, k2) || k2 == k_newline_ws {
          is_doc = false
        } else {
          b.i += 1
        }
      } else {
        is_doc = false
      }
    }
    if is_doc {
      let def = f_parse_stmt(b)
      return f_node(k_doc, NON_TERMINAL_FLAG, [s, def])
    }
    b.i = save
  }
  s
}

///|
fn f_parse_block_inner(b : FastBuilder) -> Array[SyntaxNode] {
  let stmts : Array[SyntaxNode] = []
  let mut lead = 0
  while !f_at_end(b) && lead < 100000 {
    lead += 1
    if f_is_newline(b) || f_is_semi(b) {
      b.i += 1
      continue
    }
    break
  }
  if f_is_terminator_kw(fkind(b)) || (!b.end_symbol && fkind(b) == k_end) {
    return stmts
  }
  stmts.push(f_parse_doc_statement(b))
  let mut cnt = 0
  let mut done = false
  while !done && cnt < 1000000 {
    cnt = cnt + 1
    if f_is_newline(b) || f_is_semi(b) {
      b.i += 1
      let k2 = fkind(b)
      if f_at_end(b) || f_is_terminator_kw(k2) || (!b.end_symbol && k2 == k_end) {
        done = true
      } else if f_is_newline(b) || f_is_semi(b) {
        // ignore empty sections
      } else {
        stmts.push(f_parse_doc_statement(b))
      }
    } else {
      done = true
    }
  }
  stmts
}

///|
fn f_parse_block_node(b : FastBuilder) -> SyntaxNode {
  let stmts = f_parse_block_inner(b)
  f_node(k_block, NON_TERMINAL_FLAG, stmts)
}

///|
/// Emulate `bump_closing_token(end)`: consume the closing keyword if present;
/// otherwise consume raw tokens up to the next closing token and return an
/// error-trivia node containing them.
fn f_recover_closing_token(b : FastBuilder, closing_kind : Kind) -> SyntaxNode? {
  if fkind(b) == closing_kind {
    b.i += 1
    return None
  }
  b.ok = false
  let kids : Array[SyntaxNode] = []
  let mut cnt = 0
  while cnt < 1000000 {
    cnt += 1
    if b.i >= b.toks.length() || fkind(b) == k_end_marker {
      break
    }
    let k = fkind(b)
    if f_is_closing_token_kind(b, k) && k != k_sym_u2c && k != k_sym_u3b {
      break
    }
    if k == k_newline_ws {
      b.i += 1
      continue
    }
    kids.push(f_consume_leaf(b))
  }
  let err = f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, kids)
  if fkind(b) == closing_kind {
    b.i += 1
  }
  Some(err)
}

///|
fn f_push_closing_recovery(
  b : FastBuilder,
  closing_kind : Kind,
  kids : Array[SyntaxNode],
) -> Unit {
  match f_recover_closing_token(b, closing_kind) {
    Some(err) => kids.push(err)
    None => ()
  }
}

///|
fn f_parse_stmts_line(b : FastBuilder) -> Array[SyntaxNode] {
  let out : Array[SyntaxNode] = []
  let mut n_delims = 0
  if !f_at_end(b) && !f_is_newline(b) {
    if !f_is_semi(b) {
      out.push(f_parse_doc_statement(b))
    }
    let mut cnt = 0
    let mut done = false
    while !done && cnt < 1000000 {
      cnt += 1
      if !f_is_semi(b) {
        done = true
      } else {
        b.i += 1
        n_delims += 1
        if f_at_end(b) || f_is_newline(b) {
          done = true
        } else if f_is_semi(b) {
          // ignore empty sections
        } else {
          out.push(f_parse_doc_statement(b))
        }
      }
    }
  }
  let junk : Array[SyntaxNode] = []
  let mut jcnt = 0
  while !f_at_end(b) && !f_is_newline(b) && jcnt < 1000000 {
    jcnt += 1
    junk.push(f_consume_leaf(b))
  }
  if !junk.is_empty() {
    b.ok = false
    out.push(f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, junk))
  }
  if n_delims != 0 {
    let wrapped = f_node(
      k_toplevel,
      NON_TERMINAL_FLAG | TOPLEVEL_SEMICOLONS_FLAG,
      out,
    )
    let res : Array[SyntaxNode] = [wrapped]
    return res
  }
  out
}

///|
/// Parse the struct header: name or `name <: super`.
fn f_parse_struct_header(b : FastBuilder) -> SyntaxNode {
  let lhs = f_parse_operand(b)
  if fkind(b) == k_sym_u3c_u3a {
    b.i += 1
    let rhs = f_parse_operand(b)
    return f_node(k_sym_u3c_u3a, NON_TERMINAL_FLAG, [lhs, rhs])
  }
  lhs
}

///|
/// True when an operator kind cannot be an identifier atom in the reference
/// parser (`!is_valid_identifier`).
fn f_import_op_invalid_ident(k : Kind) -> Bool {
  is_syntactic_operator_kind(k) || k == k_sym_u3f || k == k_sym_u2e_u27
}

///|
/// Parse one restricted atom for import paths / export lists, mirroring
/// `parse_unary_prefix` + `parse_atom` without postfix call/dot chains.
fn f_parse_import_plain_atom(b : FastBuilder, check_ids : Bool) -> SyntaxNode {
  if f_at_end(b) {
    return f_error_node(b)
  }
  let k = fkind(b)
  if k == k_sym_u24 || k == k_sym_u26 || k == k_sym_u3a_u3a {
    if f_next_absent_operand(b) {
      return f_consume_leaf(b)
    }
    b.i += 1
    let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
      f_error_node(b)
    } else if k == k_sym_u24 {
      f_parse_import_plain_atom(b, check_ids)
    } else {
      f_parse_expr(b, PREC_POWER, false)
    }
    let flags = if k == k_sym_u3a_u3a {
      NON_TERMINAL_FLAG | PREFIX_OP_FLAG
    } else {
      NON_TERMINAL_FLAG
    }
    return f_node(k, flags, [operand])
  }
  if k == k_var &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    (
      b.toks[b.i + 1].kind == k_sym_u22 ||
      b.toks[b.i + 1].kind == k_sym_u22_u22_u22
    ) {
    return f_parse_var_string(b)
  }
  if is_keyword_kind(k) {
    if check_ids &&
      (
        k == k_end ||
        k == k_else ||
        k == k_elseif ||
        k == k_catch ||
        k == k_finally
      ) {
      let leaf = f_consume_leaf(b)
      b.ok = false
      return f_node(k_error, NON_TERMINAL_FLAG, [leaf])
    }
    return f_ident_leaf(b)
  }
  if is_word_operator_kind(k) || k == k_identifier {
    return f_ident_leaf(b)
  }
  if k == k_sym_u3a {
    if b.i + 1 >= b.toks.length() ||
      f_is_closing_token_kind(b, fkind_at(b, b.i + 1)) {
      return f_consume_leaf(b)
    }
    return f_parse_colon_quote(b)
  }
  if is_operator_kind(k) {
    // the reference remaps operator imports to Identifier leaves
    // (parse_operator_atom with check_identifiers=false)
    let tok = b.toks[b.i]
    b.i += 1
    let leaf = f_operator_ident_leaf(tok)
    if check_ids && f_import_op_invalid_ident(k) {
      b.ok = false
      return f_node(k_error, NON_TERMINAL_FLAG, [leaf])
    }
    return leaf
  }
  if k == k_sym_u28 {
    return f_parse_paren(b)
  }
  if k == k_sym_u5b {
    return f_parse_bracket(b)
  }
  if k == k_sym_u7b {
    return f_parse_brace(b)
  }
  if k == k_sym_u40 ||
    k == k_sym_u22 ||
    k == k_sym_u22_u22_u22 ||
    k == k_sym_u60 ||
    k == k_sym_u60_u60_u60 ||
    k == k_sym_u27 {
    return f_parse_primary(b)
  }
  if is_literal_kind(k) || is_contextual_keyword_kind(k) {
    return f_consume_leaf(b)
  }
  f_consume_leaf(b)
}

///|
fn f_import_atsym_valid(n : SyntaxNode) -> Bool {
  match n.children() {
    None => n.kind() == k_identifier || is_operator_kind(n.kind())
    Some(_) =>
      n.kind() == k_sym_u24 ||
      n.kind() == k_var ||
      n.kind() == k_dots_identifier
  }
}

///|
/// Parse one import path component (`@name`, `name`, operator, `$...`, var).
fn f_parse_import_atsym(b : FastBuilder, allow_quotes : Bool) -> SyntaxNode {
  f_skip_newlines(b)
  if fkind(b) == k_sym_u40 {
    b.i += 1 // @
    f_skip_newlines(b)
    let kids : Array[SyntaxNode] = []
    if !f_at_end(b) && b.toks[b.i].spaced {
      kids.push(f_error_t_leaf(b))
      b.ok = false
    }
    let nm = if f_at_end(b) {
      f_error_node(b)
    } else {
      f_parse_import_plain_atom(b, false)
    }
    let valid = nm.kind() != k_error &&
      (match nm.children() {
        None => true
        Some(_) => nm.kind() == k_var
      })
    if valid {
      kids.push(nm)
    } else {
      b.ok = false
      kids.push(f_node(k_error, NON_TERMINAL_FLAG, [nm]))
    }
    return f_node(k_macro_name, NON_TERMINAL_FLAG, kids)
  }
  let node = f_parse_import_plain_atom(b, true)
  let mut check = node
  if allow_quotes && check.kind() == k_quote {
    match check.children() {
      Some(cs) => if cs.length() > 0 { check = cs[0] }
      None => ()
    }
  }
  if !f_import_atsym_valid(check) {
    b.ok = false
    return f_node(k_error, NON_TERMINAL_FLAG, [node])
  }
  node
}

///|
/// Wrapping arithmetic ops (`+%`/`-%`/`*%`) are unsupported at the reference
/// parser's default version (1.6), which emits a sibling `error` node.
fn f_push_import_atsym(kids : Array[SyntaxNode], node : SyntaxNode) -> Unit {
  if node.kind() == k_identifier &&
    (
      node.val.unwrap_or("") == "+%" ||
      node.val.unwrap_or("") == "-%" ||
      node.val.unwrap_or("") == "*%"
    ) {
    kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
  }
  kids.push(node)
}

///|
/// Parse an import path: leading dots, first component, then separator dots
/// with spacing diagnostics matching `parse_import_path`.
fn f_parse_importpath(b : FastBuilder) -> SyntaxNode {
  f_skip_newlines(b)
  let kids : Array[SyntaxNode] = []
  while fkind(b) == k_sym_u2e {
    kids.push(f_consume_leaf(b))
  }
  f_push_import_atsym(kids, f_parse_import_atsym(b, false))
  let mut done = false
  let mut cnt = 0
  while !done && cnt < 1000 {
    cnt += 1
    let k = fkind(b)
    if k == k_sym_u2e {
      let t = b.toks[b.i]
      let nk = fkind_at(b, b.i + 1)
      let nn = fkind_at(b, b.i + 2)
      if is_operator_kind(nk) &&
        !(nk == k_sym_u2e && nn == k_sym_u2e) &&
        t.spaced {
        // only a warning
      } else if !is_operator_kind(nk) {
        if t.spaced {
          kids.push(f_error_t_leaf(b))
          b.ok = false
        }
      }
      b.i += 1 // separator dot
      f_push_import_atsym(kids, f_parse_import_atsym(b, true))
    } else if k == k_newline_ws ||
      k == k_sym_u3b ||
      k == k_sym_u2c ||
      k == k_sym_u3a ||
      k == k_end_marker {
      done = true
    } else {
      done = true
    }
  }
  if kids.is_empty() {
    kids.push(f_error_node(b))
  }
  f_node(k_importpath, NON_TERMINAL_FLAG, kids)
}

///|
/// Parse one import item (path plus optional `as` alias). Returns the node
/// and whether an `as` alias was present.
fn f_parse_import_item(
  b : FastBuilder,
  word : Kind,
  has_prefix : Bool,
) -> (SyntaxNode, Bool) {
  let path = f_parse_importpath(b)
  if fkind(b) == k_as {
    b.i += 1
    let rhs = f_parse_import_atsym(b, false)
    let as_node = f_node(k_as, NON_TERMINAL_FLAG, [path, rhs])
    let mut out = as_node
    if (word == k_using && !has_prefix) || false {
      b.ok = false
      out = f_node(k_error, NON_TERMINAL_FLAG, [as_node])
    }
    return (out, true)
  }
  (path, false)
}

///|
/// Parse the whole `import`/`using` statement after the keyword token.
fn f_parse_imports_node(b : FastBuilder, word : Kind) -> SyntaxNode {
  let pair = f_parse_import_item(b, word, false)
  let initial_as = pair.1
  let mut header = pair.0
  let tk = fkind(b)
  let mut has_prefix = false
  let mut has_comma = false
  if tk == k_sym_u3a && !b.toks[b.i].spaced {
    b.i += 1
    has_prefix = true
    if initial_as {
      b.ok = false
      header = f_node(k_error, NON_TERMINAL_FLAG, [header])
    }
  } else if tk == k_sym_u2c {
    b.i += 1
    has_comma = true
  }
  let rest : Array[SyntaxNode] = []
  if has_prefix || has_comma {
    let mut done = false
    let mut cnt = 0
    while !done && cnt < 10000 {
      cnt += 1
      let (n, _) = f_parse_import_item(b, word, has_prefix)
      rest.push(n)
      if fkind(b) == k_sym_u2c {
        b.i += 1
      } else {
        done = true
      }
    }
    if fkind(b) == k_sym_u3a {
      b.i += 1
      let mut more = true
      let mut c2 = 0
      let extra : Array[SyntaxNode] = []
      while more && c2 < 10000 {
        c2 += 1
        let (n, _) = f_parse_import_item(b, word, has_prefix)
        extra.push(n)
        if fkind(b) == k_sym_u2c {
          b.i += 1
        } else {
          more = false
        }
      }
      b.ok = false
      rest.push(f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, extra))
    }
  }
  if has_prefix {
    let ck : Array[SyntaxNode] = [header]
    for n in rest {
      ck.push(n)
    }
    let colon = f_node(k_sym_u3a, NON_TERMINAL_FLAG, ck)
    return f_node(word, NON_TERMINAL_FLAG, [colon])
  }
  let kids : Array[SyntaxNode] = [header]
  for n in rest {
    kids.push(n)
  }
  f_node(word, NON_TERMINAL_FLAG, kids)
}

///|
/// Module names mirror reference `parse_unary_prefix`: unary `$`/`&` chains
/// plus a single atom (no postfix call chain).
fn f_parse_module_name(b : FastBuilder) -> SyntaxNode {
  if f_at_end(b) {
    return f_error_node(b)
  }
  let k = fkind(b)
  if k == k_sym_u24 || k == k_sym_u26 || k == k_sym_u3a_u3a {
    if f_next_absent_operand(b) {
      return f_consume_leaf(b)
    }
    b.i += 1
    let inner = f_parse_module_name(b)
    let flags = NON_TERMINAL_FLAG |
      (if k == k_sym_u3a_u3a { PREFIX_OP_FLAG } else { 0 })
    return f_node(k, flags, [inner])
  }
  if is_keyword_kind(k) &&
    !is_contextual_keyword_kind(k) &&
    k != k_end &&
    k != k_begin &&
    k != k_else &&
    k != k_elseif &&
    k != k_catch &&
    k != k_finally &&
    k != k_if &&
    k != k_for &&
    k != k_while &&
    k != k_let &&
    k != k_function &&
    k != k_macro &&
    k != k_module &&
    k != k_baremodule &&
    k != k_struct &&
    k != k_try &&
    k != k_do &&
    k != k_quote &&
    k != k_return &&
    k != k_break &&
    k != k_continue {
    return f_error_node(b)
  }
  f_parse_primary(b)
}

///|

///|
fn f_parse_keyword_stmt(b : FastBuilder) -> SyntaxNode {
  let saved_es = b.end_symbol
  let saved_ss = b.space_sensitive
  let saved_wn = b.whitespace_newline
  let saved_nw = b.no_where
  b.end_symbol = false
  b.space_sensitive = 0
  b.whitespace_newline = 0
  b.no_where = 0
  let r = f_parse_keyword_stmt_impl(b)
  b.no_where = saved_nw
  b.whitespace_newline = saved_wn
  b.space_sensitive = saved_ss
  b.end_symbol = saved_es
  r
}

///|
fn f_parse_keyword_stmt_impl(b : FastBuilder) -> SyntaxNode {
  let kw = b.toks[b.i]
  let kk = kw.kind
  if kk == k_function || kk == k_macro {
    return f_parse_function_like(b, kk)
  }
  if kk == k_if {
    return f_parse_if(b)
  }
  if kk == k_for {
    b.i += 1
    let saved_wn = b.whitespace_newline
    b.whitespace_newline += 1
    let iters = f_parse_iteration_items(b)
    b.whitespace_newline = saved_wn
    let iteration = f_node(k_iteration, NON_TERMINAL_FLAG, iters)
    let body = f_parse_block_node(b)
    let kids : Array[SyntaxNode] = [iteration, body]
    f_push_closing_recovery(b, k_end, kids)
    return f_node(k_for, NON_TERMINAL_FLAG, kids)
  }
  if kk == k_while {
    b.i += 1
    let cond = f_parse_expr(b, 0, true)
    let body = f_parse_block_node(b)
    let kids : Array[SyntaxNode] = [cond, body]
    f_push_closing_recovery(b, k_end, kids)
    return f_node(k_while, NON_TERMINAL_FLAG, kids)
  }
  if kk == k_try {
    return f_parse_try(b)
  }
  if kk == k_let {
    return f_parse_let(b)
  }
  if kk == k_begin {
    b.i += 1
    let stmts = f_parse_block_inner(b)
    f_push_closing_recovery(b, k_end, stmts)
    return f_node(k_block, NON_TERMINAL_FLAG, stmts)
  }
  if kk == k_quote {
    b.i += 1
    let stmts = f_parse_block_inner(b)
    f_push_closing_recovery(b, k_end, stmts)
    let body = f_node(k_block, NON_TERMINAL_FLAG, stmts)
    return f_node(k_quote, NON_TERMINAL_FLAG, [body])
  }
  if kk == k_module || kk == k_baremodule {
    b.i += 1
    let flags = if kk == k_baremodule {
      NON_TERMINAL_FLAG | BARE_MODULE_FLAG
    } else {
      NON_TERMINAL_FLAG
    }
    let name = if f_at_end(b) {
      f_error_node(b)
    } else {
      f_skip_newlines(b)
      if f_at_end(b) {
        f_error_node(b)
      } else {
        f_parse_module_name(b)
      }
    }
    let body = f_parse_block_node(b)
    let kids : Array[SyntaxNode] = [name, body]
    f_push_closing_recovery(b, k_end, kids)
    return f_node(k_module, flags, kids)
  }
  if kk == k_struct {
    return f_parse_struct(b, false)
  }
  if kk == k_mutable {
    b.i += 1
    if fkind(b) == k_struct {
      return f_parse_struct(b, true)
    }
    b.ok = false
    return f_error_node(b)
  }
  if kk == k_abstract {
    b.i += 1
    if fkind(b) == k_type {
      b.i += 1
    }
    let header = f_parse_struct_header(b)
    let mut cnt = 0
    while cnt < 1000 && (f_is_semi(b) || f_is_newline(b)) {
      cnt += 1
      b.i += 1
    }
    let kids : Array[SyntaxNode] = [header]
    f_push_closing_recovery(b, k_end, kids)
    return f_node(k_abstract, NON_TERMINAL_FLAG, kids)
  }
  if kk == k_primitive {
    b.i += 1
    if fkind(b) == k_type {
      b.i += 1
    }
    let header = f_parse_struct_header(b)
    let size = f_parse_expr(b, 0, true)
    let mut cnt = 0
    while cnt < 1000 && (f_is_semi(b) || f_is_newline(b)) {
      cnt += 1
      b.i += 1
    }
    let kids : Array[SyntaxNode] = [header, size]
    f_push_closing_recovery(b, k_end, kids)
    return f_node(k_primitive, NON_TERMINAL_FLAG, kids)
  }
  if kk == k_import || kk == k_using {
    b.i += 1
    return f_parse_imports_node(b, kk)
  }
  if kk == k_export {
    b.i += 1
    let names : Array[SyntaxNode] = []
    let mut cnt = 0
    let mut done = false
    while !done && cnt < 10000 {
      cnt += 1
      names.push(f_parse_import_atsym(b, false))
      if fkind(b) == k_sym_u2c {
        b.i += 1
        f_skip_newlines(b)
      } else {
        done = true
      }
    }
    return f_node(k_export, NON_TERMINAL_FLAG, names)
  }
  if kk == k_const || kk == k_global || kk == k_local {
    b.i += 1
    let mut scope_code = 0
    let mut had_const = false
    if kk == k_const && (fkind(b) == k_global || fkind(b) == k_local) {
      scope_code = if fkind(b) == k_global { 1 } else { 2 }
      b.i += 1
    } else if (kk == k_global || kk == k_local) && fkind(b) == k_const {
      had_const = true
      b.i += 1
    }
    let lhs_items : Array[SyntaxNode] = []
    let mut n_commas = 0
    if !f_at_end(b) && !f_is_newline(b) && !f_is_semi(b) {
      lhs_items.push(f_parse_expr(b, PREC_PAIRARROW, false))
      let mut cnt = 0
      while f_is_comma(b) && cnt < 10000 {
        cnt += 1
        b.i += 1
        n_commas += 1
        f_skip_newlines(b)
        if f_is_assign(b) {
          break
        }
        lhs_items.push(f_parse_expr(b, PREC_PAIRARROW, false))
      }
    }
    let mut had_plain_eq = false
    let mut kids : Array[SyntaxNode] = lhs_items
    let is_assignment = f_is_assign(b) ||
      (b.i < b.toks.length() && b.toks[b.i].prec == PREC_COMPOUND_ASSIGN) ||
      f_dot_assign_len(b) > 0
    if is_assignment && lhs_items.length() > 0 {
      had_plain_eq = f_is_assign(b)
      let lhs_node = if n_commas >= 1 {
        f_node(k_tuple, NON_TERMINAL_FLAG, lhs_items)
      } else {
        lhs_items[0]
      }
      let assigned = f_parse_expr_tail(b, lhs_node, 1, true, comma=true)
      kids = [assigned]
    }
    if kk == k_const {
      let node = if scope_code == 1 {
        f_node(k_const, NON_TERMINAL_FLAG, [
          f_node(k_global, NON_TERMINAL_FLAG, kids),
        ])
      } else if scope_code == 2 {
        f_node(k_const, NON_TERMINAL_FLAG, [
          f_node(k_local, NON_TERMINAL_FLAG, kids),
        ])
      } else {
        f_node(k_const, NON_TERMINAL_FLAG, kids)
      }
      if !had_plain_eq {
        return f_node(k_error, NON_TERMINAL_FLAG, [node])
      }
      return node
    }
    if had_const {
      let mut inner = f_node(k_const, NON_TERMINAL_FLAG, kids)
      if !had_plain_eq {
        inner = f_node(k_error, NON_TERMINAL_FLAG, [inner])
      }
      return f_node(kk, NON_TERMINAL_FLAG, [inner])
    }
    return f_node(kk, NON_TERMINAL_FLAG, kids)
  }
  if kk == k_return {
    b.i += 1
    if f_is_stmt_boundary(b) {
      return f_node(k_return, NON_TERMINAL_FLAG, [])
    }
    let e = f_parse_expr(b, 0, true, comma=true)
    return f_node(k_return, NON_TERMINAL_FLAG, [e])
  }
  if kk == k_break || kk == k_continue {
    // break/continue are leaf-like nodes carrying the keyword's own span;
    // an empty-kids f_node would start at offset 0 and misreport 1:1.
    let kw_start = kw.start
    let kw_end = kw.end
    b.i += 1
    let k = fkind(b)
    if f_at_end(b) ||
      f_is_newline(b) ||
      k == k_sym_u3b ||
      k == k_sym_u29 ||
      k == k_sym_u3a ||
      k == k_end_marker ||
      (k == k_end && !b.end_symbol) {
      return f_node_span(kk, NON_TERMINAL_FLAG, [], kw_start, kw_end)
    }
    // Version < 1.14 recovery: collect rest of line as error trivia and wrap
    // identifier-labelled forms in an error node.
    let kids : Array[SyntaxNode] = []
    let mut cnt = 0
    while !f_at_end(b) &&
          cnt < 100000 &&
          !f_is_newline(b) &&
          !f_is_closing_token_kind(b, fkind(b)) {
      cnt += 1
      kids.push(f_consume_leaf(b))
    }
    if f_at_end(b) {
      kids.push(f_error_t_leaf(b))
    }
    let inner = f_node(k_error, NON_TERMINAL_FLAG | TRIVIA_FLAG, kids)
    let node = f_node_span(kk, NON_TERMINAL_FLAG, [inner], kw_start, kw_end)
    if k == k_identifier ||
      is_contextual_keyword_kind(k) ||
      k == k_sym_u24 ||
      k == k_var {
      return f_node(k_error, NON_TERMINAL_FLAG, [node])
    }
    return node
  }
  // stray keyword (else/elseif/catch/finally/outer/type/public/doc/...):
  // consume as a leaf-prefixed node to keep the stream moving.
  b.i += 1
  let kids : Array[SyntaxNode] = []
  while !f_at_end(b) && !f_is_stmt_boundary(b) {
    kids.push(f_parse_expr(b, 1, true))
  }
  f_node(kk, NON_TERMINAL_FLAG, kids)
}

///|
/// Parse a `where` suffix: `where {T,S}` or `where T`.
fn f_parse_where_suffix(b : FastBuilder, header : SyntaxNode) -> SyntaxNode {
  b.i += 1 // where
  f_skip_newlines(b)
  let rhs = if f_is_lbrace(b) {
    f_parse_brace(b)
  } else {
    // reference parse_where_chain_entry parses a comparison-level expression
    b.no_where += 1
    let r = f_parse_expr(b, F_PREC_CMP, false)
    b.no_where -= 1
    r
  }
  f_node(k_where, NON_TERMINAL_FLAG, [header, rhs])
}

///|
fn f_sig_has_macrocall(n : SyntaxNode) -> Bool {
  if n.kind() == k_macrocall {
    return true
  }
  if n.kind() == k_where || n.kind() == k_sym_u3a_u3a {
    match n.children() {
      Some(cs) => if cs.length() > 0 { return f_sig_has_macrocall(cs[0]) }
      None => ()
    }
  }
  false
}

///|
fn f_wrap_macrocall_sig(n : SyntaxNode) -> SyntaxNode {
  if n.kind() == k_macrocall {
    return f_node(k_error, NON_TERMINAL_FLAG, [n])
  }
  if (n.kind() == k_where || n.kind() == k_sym_u3a_u3a) &&
    f_sig_has_macrocall(n) {
    match n.children() {
      Some(cs) =>
        if cs.length() > 0 {
          let newkids : Array[SyntaxNode] = []
          let mut idx = 0
          for c in cs {
            if idx == 0 {
              newkids.push(f_wrap_macrocall_sig(c))
            } else {
              newkids.push(c)
            }
            idx += 1
          }
          return f_node(n.kind(), n.head().flags(), newkids)
        }
      None => ()
    }
  }
  n
}

///|
fn f_parse_function_like(b : FastBuilder, kk : Kind) -> SyntaxNode {
  b.i += 1 // function / macro
  // the `where` clause wraps the whole signature (incl. return type), so it
  // is excluded from the expression parse and handled afterwards
  b.no_where += 1
  let starts_paren = fkind(b) == k_sym_u28
  let header0 = f_parse_expr(b, 0, true)
  b.no_where -= 1
  let mut header = header0
  if starts_paren {
    let hk = header.kind()
    if hk == k_block && (header.head().flags() & PARENS_FLAG) != 0 {
      // function (x; y=1): paren signature with parameter section
      match header.children() {
        Some(cs) => {
          let kids : Array[SyntaxNode] = []
          let n = cs.length()
          if n > 0 {
            kids.push(cs[0])
            if n > 1 {
              let ps : Array[SyntaxNode] = []
              for i in 1..<n {
                ps.push(cs[i])
              }
              kids.push(f_node(k_parameters, NON_TERMINAL_FLAG, ps))
            }
          }
          header = f_node(k_tuple, NON_TERMINAL_FLAG | PARENS_FLAG, kids)
        }
        None => ()
      }
    } else if hk != k_call && hk != k_dotcall && hk != k_tuple {
      header = f_node(k_tuple, NON_TERMINAL_FLAG | PARENS_FLAG, [header])
    }
  } else if header.kind() == k_call &&
    (header.head().flags() & PREFIX_OP_FLAG) != 0 {
    // function ~(x): signature is a plain call, not a prefix-op call
    match header.children() {
      Some(cs) =>
        header = f_node_span(
          k_call,
          NON_TERMINAL_FLAG,
          cs,
          header.start(),
          header.start() + header.span(),
        )
      None => ()
    }
  }
  // invalid non-call signatures get an error wrapper before `where`
  let mut is_invalid_sig = false
  if !starts_paren {
    let hk = header.kind()
    let is_call_sig = hk == k_call ||
      hk == k_macrocall ||
      hk == k_sym_u3a_u3a ||
      hk == k_where
    if !is_call_sig {
      let leaf = match header.children() {
        None => true
        Some(_) => false
      }
      let bad_leaf = leaf &&
        (hk == k_sym_u7e || hk == k_sym_u26 || hk == k_sym_u3a)
      let save2 = b.i
      f_skip_newlines(b)
      let at_end_kw = fkind(b) == k_end
      b.i = save2
      let bare_ok = leaf && !bad_leaf && at_end_kw
      if !bare_ok {
        is_invalid_sig = true
      }
    }
  }
  if is_invalid_sig && header.kind() != k_error {
    header = f_node(k_error, NON_TERMINAL_FLAG, [header])
  }
  while fkind(b) == k_where {
    header = f_parse_where_suffix(b, header)
  }
  if kk == k_function || kk == k_macro {
    header = f_wrap_macrocall_sig(header)
  }
  let save = b.i
  f_skip_newlines(b)
  let header_is_leaf = match header.children() {
    None => header.kind() != k_error
    Some(_) => false
  }
  let bare_end = !f_at_end(b) &&
    fkind(b) == k_end &&
    (
      header.kind() == k_identifier ||
      header.kind() == k_var ||
      header.kind() == k_sym_u24 ||
      header_is_leaf
    )
  if bare_end {
    // function f end  ==>  (function f), no empty block child
    b.i += 1
    return f_node(kk, NON_TERMINAL_FLAG, [header])
  }
  b.i = save
  if f_is_assign(b) {
    // short form: function f() = body
    b.i += 1
    let body = f_parse_expr(b, 0, true)
    return f_node(kk, NON_TERMINAL_FLAG | SHORT_FORM_FUNCTION_FLAG, [
      header, body,
    ])
  }
  let body = f_parse_block_node(b)
  let kids : Array[SyntaxNode] = [header, body]
  f_push_closing_recovery(b, k_end, kids)
  f_node(kk, NON_TERMINAL_FLAG, kids)
}

///|
fn f_parse_if(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // if
  let cond = f_parse_expr(b, 0, true)
  let then_block = f_parse_block_node(b)
  let kids : Array[SyntaxNode] = [cond, then_block]
  let tail = f_parse_if_tail(b)
  match tail {
    Some(node) => kids.push(node)
    None => ()
  }
  f_push_closing_recovery(b, k_end, kids)
  f_node(k_if, NON_TERMINAL_FLAG, kids)
}

///|
/// Parse the elseif/else chain after an if/elseif body.
fn f_parse_if_tail(b : FastBuilder) -> SyntaxNode? {
  if f_at_end(b) {
    return None
  }
  let k = fkind(b)
  if k == k_elseif {
    b.i += 1
    let cond = f_parse_expr(b, 0, true)
    let block = f_parse_block_node(b)
    let kids : Array[SyntaxNode] = [cond, block]
    let tail = f_parse_if_tail(b)
    match tail {
      Some(node) => kids.push(node)
      None => ()
    }
    return Some(f_node(k_elseif, NON_TERMINAL_FLAG, kids))
  }
  if k == k_else {
    b.i += 1
    return Some(f_parse_block_node(b))
  }
  None
}

///|
fn f_parse_catch_clause(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // catch
  let ckids : Array[SyntaxNode] = []
  let k = fkind(b)
  if f_is_newline(b) || f_is_semi(b) || f_is_closing_token_kind(b, k) {
    // reference parser inserts an invisible placeholder for a missing
    // catch variable
    ckids.push(f_placeholder_node(b))
  } else if fkind(b) == k_identifier && !b.toks[b.i].nl {
    ckids.push(f_consume_leaf(b))
  } else {
    let v = f_parse_expr(b, 0, true)
    let ok = v.kind() == k_identifier ||
      v.kind() == k_var ||
      v.kind() == k_sym_u24
    if ok {
      ckids.push(v)
    } else {
      ckids.push(f_node(k_error, NON_TERMINAL_FLAG, [v]))
    }
  }
  ckids.push(f_parse_block_node(b))
  f_node(k_catch, NON_TERMINAL_FLAG, ckids)
}

///|
fn f_parse_try(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // try
  let body = f_parse_block_node(b)
  let kids : Array[SyntaxNode] = [body]
  let mut had_catch = false
  let mut had_finally = false
  if fkind(b) == k_catch {
    had_catch = true
    kids.push(f_parse_catch_clause(b))
  }
  if fkind(b) == k_else {
    b.i += 1
    let eblock = f_parse_block_node(b)
    if had_catch {
      let inner = f_node(k_error, NON_TERMINAL_FLAG, [eblock])
      kids.push(f_node(k_else, NON_TERMINAL_FLAG, [inner]))
    } else {
      let inner = f_node(k_error, NON_TERMINAL_FLAG, [
        f_node(k_error, NON_TERMINAL_FLAG, [eblock]),
      ])
      kids.push(f_node(k_else, NON_TERMINAL_FLAG, [inner]))
      kids.push(f_error_t_leaf(b))
    }
  }
  if fkind(b) == k_finally {
    had_finally = true
    b.i += 1
    let fblock = f_parse_block_node(b)
    kids.push(f_node(k_finally, NON_TERMINAL_FLAG, [fblock]))
  }
  if !had_catch && fkind(b) == k_catch {
    kids.push(f_parse_catch_clause(b))
  }
  let missing_recovery = !had_catch && !had_finally
  if missing_recovery {
    kids.push(f_error_t_leaf(b))
  }
  f_push_closing_recovery(b, k_end, kids)
  f_node(k_try, NON_TERMINAL_FLAG, kids)
}

///|
fn f_parse_let(b : FastBuilder) -> SyntaxNode {
  b.i += 1 // let
  let vars : Array[SyntaxNode] = []
  let mut cnt = 0
  while !f_at_end(b) && cnt < 10000 {
    cnt = cnt + 1
    if f_is_newline(b) || f_is_semi(b) {
      break
    }
    vars.push(f_parse_expr(b, 1, true))
    if f_is_comma(b) {
      b.i += 1
      f_skip_newlines(b)
      continue
    }
    break
  }
  let vars_block = f_node(k_block, NON_TERMINAL_FLAG, vars)
  if f_is_newline(b) || f_is_semi(b) {
    b.i += 1
  }
  let body = f_parse_block_node(b)
  let kids : Array[SyntaxNode] = [vars_block, body]
  f_push_closing_recovery(b, k_end, kids)
  f_node(k_let, NON_TERMINAL_FLAG, kids)
}

///|
fn f_parse_struct(b : FastBuilder, mutable : Bool) -> SyntaxNode {
  b.i += 1 // struct
  let flags = if mutable {
    NON_TERMINAL_FLAG | MUTABLE_FLAG
  } else {
    NON_TERMINAL_FLAG
  }
  let header = f_parse_struct_header(b)
  let body0 = f_parse_block_node(b)
  // `const` struct fields require Julia 1.8; the reference wraps them in error
  let body = match body0.children() {
    Some(cs) => {
      let out : Array[SyntaxNode] = []
      for c in cs {
        if c.kind() == k_const {
          out.push(f_node(k_error, NON_TERMINAL_FLAG, [c]))
        } else {
          out.push(c)
        }
      }
      f_node_span(
        k_block,
        body0.head().flags(),
        out,
        body0.start(),
        body0.start() + body0.span(),
      )
    }
    None => body0
  }
  let kids : Array[SyntaxNode] = [header, body]
  f_push_closing_recovery(b, k_end, kids)
  f_node(k_struct, flags, kids)
}

///|

///|
/// Whether an assignment LHS kind denotes a short-form function header.
fn f_is_fn_lhs_kind(n : SyntaxNode) -> Bool {
  let lk = n.kind()
  if lk == k_call || lk == k_where || lk == k_dotcall {
    return true
  }
  if lk == k_sym_u3a_u3a {
    if (n.head().flags() & INFIX_FLAG) == 0 {
      return false
    }
    match n.children() {
      Some(iks) => return iks.length() > 0 && iks[0].kind() == k_call
      None => return false
    }
  }
  false
}

///|
/// Convert `f(x) = body` assignments into short-form function nodes.
fn f_maybe_short_function(e : SyntaxNode) -> SyntaxNode {
  if e.kind() == k_sym_u3d {
    match e.children() {
      Some(cs) =>
        if cs.length() >= 2 && f_is_fn_lhs_kind(cs[0]) {
          let kids : Array[SyntaxNode] = []
          for c in cs {
            kids.push(c)
          }
          return f_node(
            k_function,
            NON_TERMINAL_FLAG | SHORT_FORM_FUNCTION_FLAG,
            kids,
          )
        }
      None => ()
    }
  }
  e
}

///|
/// Parse a statement; converts `f(x) = body` to a short-form function node.
fn f_parse_stmt(b : FastBuilder) -> SyntaxNode {
  if f_at_end(b) {
    return f_error_node(b)
  }
  let k = fkind(b)
  if is_keyword_kind(k) && f_is_stmt_start_kw(b, k) {
    let kw = f_parse_keyword_stmt(b)
    return f_parse_expr_tail(b, kw, 0, true, comma=true)
  }
  let e = f_parse_expr(b, 0, true, comma=true)
  f_maybe_short_function(e)
}

///|
/// Parse the operand of syntactic `$`: only an atom / nested prefix-unary,
/// without postfix bindings (postfix applies to the whole `$` node).
fn f_parse_dollar_operand(b : FastBuilder) -> SyntaxNode {
  if f_at_end(b) || f_is_stmt_boundary(b) {
    return f_error_node(b)
  }
  if fkind(b) == k_sym_u24 && !f_next_absent_operand(b) {
    b.i += 1
    let inner = f_parse_dollar_operand(b)
    return f_node(k_sym_u24, NON_TERMINAL_FLAG, [inner])
  }
  f_parse_primary(b)
}

///|
/// Parse a primary expression (atom with prefix ops and postfix chains).
fn f_parse_operand(b : FastBuilder) -> SyntaxNode {
  if f_at_end(b) {
    return f_error_node(b)
  }
  let k0 = fkind(b)
  if k0 == k_sym_u29 ||
    k0 == k_sym_u2c ||
    k0 == k_sym_u5d ||
    k0 == k_sym_u7d ||
    k0 == k_sym_u3b {
    return f_error_node(b)
  }
  // signed numeric literal gluing: -1, +1.5, +0x10 (but not -1^2 / -1[1])
  let sign_txt = ftext(b)
  if (sign_txt == "-" || sign_txt == "+") &&
    k0 != k_sym_u28 &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    f_is_signed_literal_kind(b.toks[b.i + 1].kind, sign_txt == "+") {
    let mut can_glue = true
    if b.i + 2 < b.toks.length() {
      let t3 = b.toks[b.i + 2]
      if t3.prec == PREC_POWER || t3.kind == k_sym_u5b || t3.kind == k_sym_u7b {
        can_glue = false
      }
    }
    if can_glue {
      let op = b.toks[b.i]
      let num = b.toks[b.i + 1]
      b.i += 2
      let combined = op.text + num.text
      let leaf = SyntaxNode::{
        head: SyntaxHead::new(num.kind),
        start: op.start,
        span: num.end - op.start,
        orig_kind: num.kind,
        val: Some(combined),
        children: None,
      }
      return f_parse_postfix(b, leaf)
    }
  }
  // leading dots: `...`, `..`, and dotted operators `.op`
  if k0 == k_sym_u2e {
    if b.i + 2 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_sym_u2e &&
      b.toks[b.i + 2].kind == k_sym_u2e {
      let start = b.toks[b.i].start
      b.i += 3
      let end = b.toks[b.i - 1].end
      let dots = f_node_span(
        k_dots_identifier,
        set_numeric_flags(3),
        [],
        start,
        end,
      )
      if b.in_colon_quote > 0 {
        return f_parse_postfix(b, dots)
      }
      b.ok = false
      return f_parse_postfix(b, f_node(k_error, NON_TERMINAL_FLAG, [dots]))
    }
    if b.i + 1 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_sym_u2e &&
      !b.toks[b.i + 1].spaced {
      let start = b.toks[b.i].start
      b.i += 2
      let end = b.toks[b.i - 1].end
      let dots = f_node_span(
        k_dots_identifier,
        set_numeric_flags(2),
        [],
        start,
        end,
      )
      return f_parse_postfix(b, dots)
    }
    if b.i + 1 < b.toks.length() &&
      !b.toks[b.i + 1].spaced &&
      b.toks[b.i + 1].kind != k_sym_u2e &&
      is_operator_kind(b.toks[b.i + 1].kind) {
      let op_tok = b.toks[b.i + 1]
      let op_k = op_tok.kind
      let atom_op = !is_operator_kind(op_k) ||
        is_word_operator_kind(op_k) ||
        op_k == k_sym_u3a ||
        op_k == k_sym_u27 ||
        op_k == k_sym_u2e_u27 ||
        is_syntactic_operator_kind(op_k)
      let next_idx = b.i + 2
      let absent = next_idx >= b.toks.length() ||
        f_tok_absent_operand(b.toks[next_idx])
      let next_k = if next_idx < b.toks.length() {
        b.toks[next_idx].kind
      } else {
        k_end_marker
      }
      let is_unary = f_is_unary_operator_kind(op_k, true)
      if is_unary &&
        next_k == k_sym_u28 &&
        f_paren_arglist_ahead_at(b, next_idx) {
        let dot_tok = b.toks[b.i]
        b.i += 2
        let op_leaf = f_operator_ident_leaf(op_tok)
        let dot_kids : Array[SyntaxNode] = []
        if f_is_wrapping_kind(op_k) {
          dot_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
        }
        dot_kids.push(op_leaf)
        let dot_node = f_node_span(
          k_sym_u2e,
          NON_TERMINAL_FLAG,
          dot_kids,
          dot_tok.start,
          op_tok.end,
        )
        let kids = [dot_node]
        if b.toks[b.i].spaced {
          kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
        }
        let (trailing, call_end) = f_parse_call_args(b, kids)
        let flags = NON_TERMINAL_FLAG |
          (if trailing { TRAILING_COMMA_FLAG } else { 0 })
        return f_parse_postfix(
          b,
          f_node_span(k_call, flags, kids, kids[0].start(), call_end),
        )
      }
      if atom_op ||
        absent ||
        next_k == k_sym_u7b ||
        (!is_unary && next_k == k_sym_u28) {
        let atom = f_dotted_operator_atom(b, op_tok, op_k)
        return f_parse_postfix(b, atom)
      }
      let dot_tok = b.toks[b.i]
      b.i += 2
      let op_leaf = f_operator_ident_leaf(op_tok)
      if is_unary {
        let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
          f_error_node(b)
        } else {
          f_parse_expr(b, PREC_POWER, false)
        }
        let kids : Array[SyntaxNode] = []
        if f_is_wrapping_kind(op_k) {
          kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
        }
        kids.push(op_leaf)
        kids.push(operand)
        return f_node(k_dotcall, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, kids)
      }
      let dot_kids : Array[SyntaxNode] = []
      if f_is_wrapping_kind(op_k) {
        dot_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
      }
      dot_kids.push(op_leaf)
      let dot_node = f_node_span(
        k_sym_u2e,
        NON_TERMINAL_FLAG,
        dot_kids,
        dot_tok.start,
        op_tok.end,
      )
      let err_node = f_node(k_error, NON_TERMINAL_FLAG, [dot_node])
      b.ok = false
      let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
        f_error_node(b)
      } else {
        f_parse_expr(b, PREC_POWER, false)
      }
      return f_node(k_dotcall, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, [
        err_node, operand,
      ])
    }
  }
  // subtype operators: `<:T` / `>:T` prefix -> (<:-pre T); bare leaf before
  // closing/newline/`=`; `{` and `(` fall through to normal prefix/call paths
  if k0 == k_sym_u3c_u3a || k0 == k_sym_u3e_u3a {
    let n_absent = f_next_absent_operand(b)
    if n_absent {
      return f_parse_postfix(b, f_ident_leaf(b))
    }
    let nk = fkind_at(b, b.i + 1)
    if nk == k_sym_u7b {
      // `{` falls through to existing operator/curly handling
    } else if nk == k_sym_u28 {
      b.i += 1
      if f_paren_arglist_ahead_at(b, b.i) {
        let kids : Array[SyntaxNode] = []
        let (trailing, call_end) = f_parse_call_args(b, kids)
        let flags = NON_TERMINAL_FLAG |
          (if trailing { TRAILING_COMMA_FLAG } else { 0 })
        return f_parse_postfix(
          b,
          f_node_span(
            k0,
            flags,
            kids,
            if kids.is_empty() {
              call_end
            } else {
              kids[0].start()
            },
            call_end,
          ),
        )
      }
      let inner = f_parse_paren(b)
      return f_node(k0, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, [inner])
    } else {
      b.i += 1
      let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
        f_error_node(b)
      } else {
        f_parse_expr(b, PREC_POWER, false)
      }
      return f_node(k0, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, [operand])
    }
  }
  // syntactic unary operators: `$`, `&`, `::` emit the operator kind as the
  // node kind (the operator token itself is trivia, not a child leaf)
  if k0 == k_sym_u24 || k0 == k_sym_u26 || k0 == k_sym_u3a_u3a {
    if f_next_absent_operand(b) {
      // operator used as a bare atom: fall through to a plain leaf
    } else {
      b.i += 1
      let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
        f_error_node(b)
      } else if k0 == k_sym_u24 {
        f_parse_dollar_operand(b)
      } else {
        f_parse_expr(b, PREC_POWER, false)
      }
      let flags = if k0 == k_sym_u3a_u3a {
        NON_TERMINAL_FLAG | PREFIX_OP_FLAG
      } else {
        NON_TERMINAL_FLAG
      }
      let node = f_node(k0, flags, [operand])
      if k0 == k_sym_u24 {
        return f_parse_postfix(b, node)
      }
      return node
    }
  }
  // compound assignment operator atom: `op=`
  if is_operator_kind(k0) &&
    !is_word_operator_kind(k0) &&
    k0 != k_sym_u3a &&
    k0 != k_sym_u27 &&
    k0 != k_sym_u2e_u27 &&
    b.toks[b.i].prec == PREC_COMPOUND_ASSIGN {
    let op_t = b.toks[b.i]
    let op_kids : Array[SyntaxNode] = []
    if f_is_wrapping_kind(k0) {
      op_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
    }
    op_kids.push(f_operator_ident_leaf(op_t))
    b.i += 1
    if b.i < b.toks.length() && b.toks[b.i].kind == k_sym_u3d {
      b.i += 1
    }
    let op_node = f_node(k_sym_o_p_u3d, NON_TERMINAL_FLAG, op_kids)
    if b.in_colon_quote > 0 {
      return f_parse_postfix(b, op_node)
    }
    b.ok = false
    return f_parse_postfix(b, f_node(k_error, NON_TERMINAL_FLAG, [op_node]))
  }
  // operator atoms that are syntactic operators (`->`, `&&`, `||`, `=`, `.`)
  // are not valid identifiers: the reference wraps them in an error node.
  if is_operator_kind(k0) &&
    !is_word_operator_kind(k0) &&
    k0 != k_sym_u3a &&
    k0 != k_sym_u27 &&
    k0 != k_sym_u2e_u27 &&
    !is_syntactic_unary_op(k0) &&
    is_syntactic_operator_kind(k0) &&
    !(k0 == k_sym_u2e &&
    b.i + 2 < b.toks.length() &&
    b.toks[b.i + 1].kind == k_sym_u2e &&
    b.toks[b.i + 2].kind == k_sym_u2e &&
    !b.toks[b.i + 1].spaced &&
    !b.toks[b.i + 2].spaced) {
    let leaf = f_consume_leaf(b)
    if b.in_colon_quote > 0 {
      return f_parse_postfix(b, leaf)
    }
    let wrapped = f_node(k_error, NON_TERMINAL_FLAG, [leaf])
    b.ok = false
    return f_parse_postfix(b, wrapped)
  }
  // other non-unary operators in operand position
  if is_operator_kind(k0) &&
    !is_word_operator_kind(k0) &&
    k0 != k_sym_u3a &&
    k0 != k_sym_u27 &&
    k0 != k_sym_u2e_u27 &&
    !is_syntactic_unary_op(k0) &&
    !is_syntactic_operator_kind(k0) &&
    !f_is_prefix_op(b) {
    let op_t = b.toks[b.i]
    if f_next_absent_operand(b) {
      let leaf = f_consume_leaf(b)
      let base = if f_is_invalid_identifier_op_kind(k0) {
        f_node(k_error, NON_TERMINAL_FLAG, [leaf])
      } else {
        leaf
      }
      return f_parse_postfix(b, base)
    }
    let next_k = b.toks[b.i + 1].kind
    if next_k == k_sym_u7b || next_k == k_sym_u28 {
      let leaf = f_consume_leaf(b)
      let base = if f_is_invalid_identifier_op_kind(k0) && b.in_colon_quote == 0 {
        b.ok = false
        f_node(k_error, NON_TERMINAL_FLAG, [leaf])
      } else {
        leaf
      }
      if b.toks[b.i].spaced {
        if next_k == k_sym_u28 {
          let kids = [base, f_error_t_leaf(b)]
          let (trailing, call_end) = f_parse_call_args(b, kids)
          let flags = NON_TERMINAL_FLAG |
            (if trailing { TRAILING_COMMA_FLAG } else { 0 })
          return f_parse_postfix(
            b,
            f_node_span(k_call, flags, kids, kids[0].start(), call_end),
          )
        } else {
          let kids = [base, f_error_t_leaf(b)]
          let (trailing, curly_end) = f_parse_curly_args(b, kids)
          let flags = NON_TERMINAL_FLAG |
            (if trailing { TRAILING_COMMA_FLAG } else { 0 })
          return f_parse_postfix(
            b,
            f_node_span(k_curly, flags, kids, kids[0].start(), curly_end),
          )
        }
      }
      return f_parse_postfix(b, base)
    }
    let op_leaf = f_operator_ident_leaf(op_t)
    b.i += 1
    let err_kids : Array[SyntaxNode] = []
    if f_is_wrapping_kind(k0) {
      err_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
    }
    err_kids.push(op_leaf)
    let err_node = f_node(k_error, NON_TERMINAL_FLAG, err_kids)
    b.ok = false
    let operand = if f_at_end(b) || f_is_stmt_boundary(b) {
      f_error_node(b)
    } else {
      f_parse_expr(b, PREC_POWER, false)
    }
    return f_node(k_call, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, [
      err_node, operand,
    ])
  }
  // prefix operators (plain leaf when followed by a closing token)
  if f_is_prefix_op(b) && !f_next_absent_operand(b) {
    let op_kind = fkind(b)
    // operator followed by parenthesized arg list chosen as a call by the
    // reference (empty / comma / splat / initial semicolon)
    if b.i + 1 < b.toks.length() &&
      b.toks[b.i + 1].kind == k_sym_u28 &&
      f_paren_arglist_ahead(b) {
      let op = f_consume_leaf(b)
      let kids : Array[SyntaxNode] = []
      if f_is_wrapping_kind(op_kind) {
        kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
      }
      kids.push(op)
      if b.toks[b.i].spaced {
        kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
      }
      let (trailing, call_end) = f_parse_call_args(b, kids)
      let flags = NON_TERMINAL_FLAG |
        (if trailing { TRAILING_COMMA_FLAG } else { 0 })
      let node = f_node_span(k_call, flags, kids, kids[0].start(), call_end)
      return f_parse_postfix(b, node)
    }
    let op = f_consume_leaf(b)
    // the operand extends through power expressions: -x^2 == -(x^2)
    b.no_where += 1
    let operand = f_parse_expr(b, PREC_POWER, false)
    b.no_where -= 1
    let kids = if f_is_wrapping_kind(op_kind) {
      [f_node(k_error, NON_TERMINAL_FLAG, []), op, operand]
    } else {
      [op, operand]
    }
    return f_node(k_call, NON_TERMINAL_FLAG | PREFIX_OP_FLAG, kids)
  }
  let first = f_parse_primary(b)
  f_parse_postfix(b, first)
}

///|
/// Parse a macro name after `@`, including dotted paths (`@foo.bar`), wrapped
/// in a `macro_name` node.
fn f_parse_macro_name_node(
  b : FastBuilder,
  check_space~ : Bool = false,
) -> SyntaxNode {
  if f_at_end(b) {
    return f_node(k_macro_name, NON_TERMINAL_FLAG, [f_error_node(b)])
  }
  let name = b.toks[b.i]
  let spaced_name = check_space && (name.spaced || name.nl)
  b.i += 1
  let mut name_node = f_leaf(name)
  let mut cnt = 0
  while !f_at_end(b) && cnt < 100 {
    cnt += 1
    let t = b.toks[b.i]
    if t.kind != k_sym_u2e || t.spaced || t.nl {
      break
    }
    if b.i + 1 >= b.toks.length() {
      break
    }
    let n = b.toks[b.i + 1]
    if n.nl ||
      !(n.kind == k_identifier ||
      is_keyword_kind(n.kind) ||
      is_contextual_keyword_kind(n.kind) ||
      is_word_operator_kind(n.kind)) {
      break
    }
    b.i += 1 // .
    let field = f_ident_leaf(b)
    name_node = f_node(k_sym_u2e, NON_TERMINAL_FLAG, [name_node, field])
  }
  if spaced_name {
    return f_node(k_macro_name, NON_TERMINAL_FLAG, [
      f_error_t_leaf(b),
      name_node,
    ])
  }
  f_node(k_macro_name, NON_TERMINAL_FLAG, [name_node])
}

///|
/// Finish a macro call after its first child: immediate `(...)` paren form or
/// space-separated arguments.
fn f_parse_macro_rest(b : FastBuilder, first : SyntaxNode) -> SyntaxNode {
  let kids : Array[SyntaxNode] = [first]
  if f_is_lparen(b) && !b.toks[b.i].spaced && !b.toks[b.i].nl {
    let (trailing, call_end) = f_parse_call_args(b, kids)
    let flags = NON_TERMINAL_FLAG |
      PARENS_FLAG |
      (if trailing { TRAILING_COMMA_FLAG } else { 0 })
    return f_node_span(k_macrocall, flags, kids, kids[0].start(), call_end)
  }
  if f_is_lbrace(b) && !b.toks[b.i].spaced && !b.toks[b.i].nl {
    kids.push(f_parse_brace(b))
    return f_node(k_macrocall, NON_TERMINAL_FLAG, kids)
  }
  // macro arguments: space-separated expressions until a statement boundary
  let mut arg_cnt = 0
  while !f_at_end(b) &&
        arg_cnt < 100 &&
        !f_is_stmt_boundary(b) &&
        fkind(b) != k_do &&
        !(fkind(b) == k_for && (b.allow_gen > 0 || b.no_juxtapose > 0)) &&
        f_is_operand_start(b) &&
        !b.toks[b.i].nl {
    arg_cnt += 1
    // macro argument: full expression (incl. short-form definitions like
    // @inline f(x) = x); `for` here starts a new macro argument or outer
    // comprehension, never a generator inside the argument
    let saved_nj = b.no_juxtapose
    let saved_ag = b.allow_gen
    b.no_juxtapose = 0
    b.allow_gen = 0
    let saved_mc = b.macro_stop_colon_depth
    b.macro_stop_colon_depth = b.paren_depth
    let saved_ss = b.space_sensitive
    b.space_sensitive += 1
    let arg = f_parse_expr(b, 0, true, comma=true)
    b.space_sensitive = saved_ss
    b.macro_stop_colon_depth = saved_mc
    b.no_juxtapose = saved_nj
    b.allow_gen = saved_ag
    kids.push(f_maybe_short_function(arg))
  }
  // @doc string followed by an expression on the next line becomes a
  // second macro argument
  if arg_cnt == 1 &&
    f_macro_first_is_doc(first) &&
    f_is_newline(b) &&
    b.i + 1 < b.toks.length() &&
    b.toks[b.i + 1].kind != k_newline_ws &&
    !f_is_closing_token_kind(b, b.toks[b.i + 1].kind) {
    b.i += 1 // newline
    let saved_nj = b.no_juxtapose
    let saved_ag = b.allow_gen
    b.no_juxtapose = 0
    b.allow_gen = 0
    let saved_mc = b.macro_stop_colon_depth
    b.macro_stop_colon_depth = b.paren_depth
    let saved_ss = b.space_sensitive
    b.space_sensitive += 1
    let arg = f_parse_expr(b, 0, true, comma=true)
    b.space_sensitive = saved_ss
    b.macro_stop_colon_depth = saved_mc
    b.no_juxtapose = saved_nj
    b.allow_gen = saved_ag
    kids.push(f_maybe_short_function(arg))
  }
  f_node(k_macrocall, NON_TERMINAL_FLAG, kids)
}

///|
fn f_parse_var_string(b : FastBuilder) -> SyntaxNode {
  let start = b.toks[b.i].start
  b.i += 1 // var
  let triple = fkind(b) == k_sym_u22_u22_u22
  let closing = if triple { k_sym_u22_u22_u22 } else { k_sym_u22 }
  b.i += 1 // opening quote
  let kids : Array[SyntaxNode] = []
  if !f_at_end(b) && fkind(b) == k_string {
    let st = b.toks[b.i]
    b.i += 1
    kids.push(SyntaxNode::{
      head: SyntaxHead::new(k_identifier, flags=RAW_STRING_FLAG),
      start: st.start,
      span: st.end - st.start,
      orig_kind: k_string,
      val: Some(st.text),
      children: None,
    })
  } else {
    let pos = if b.i < b.toks.length() { b.toks[b.i].start } else { start }
    kids.push(SyntaxNode::{
      head: SyntaxHead::new(k_identifier, flags=RAW_STRING_FLAG),
      start: pos,
      span: 0,
      orig_kind: k_string,
      val: Some(""),
      children: None,
    })
  }
  if fkind(b) == closing {
    b.i += 1
  } else {
    b.ok = false
  }
  let end = if b.i > 0 && b.i <= b.toks.length() {
    b.toks[b.i - 1].end
  } else {
    start
  }
  f_node_span(k_var, NON_TERMINAL_FLAG, kids, start, end)
}

///|
fn f_is_string_delim_or_cmd(k : Kind) -> Bool {
  k == k_sym_u22 ||
  k == k_sym_u22_u22_u22 ||
  k == k_sym_u60 ||
  k == k_sym_u60_u60_u60
}

///|
fn f_can_colon_quote(b : FastBuilder) -> Bool {
  fkind(b) == k_sym_u3a &&
  b.i + 1 < b.toks.length() &&
  !b.toks[b.i + 1].spaced &&
  b.toks[b.i + 1].kind != k_sym_u29 &&
  b.toks[b.i + 1].kind != k_sym_u5d &&
  b.toks[b.i + 1].kind != k_sym_u7d &&
  b.toks[b.i + 1].kind != k_sym_u2c &&
  b.toks[b.i + 1].kind != k_sym_u3b
}

///|
fn f_parse_colon_quote(b : FastBuilder) -> SyntaxNode {
  let start = b.toks[b.i].start
  b.i += 1
  let saved_quote = b.in_colon_quote
  b.in_colon_quote += 1
  let inner = if f_is_lparen(b) {
    f_parse_paren(b)
  } else if f_is_lbracket(b) {
    f_parse_bracket(b)
  } else if f_is_lbrace(b) {
    f_parse_brace(b)
  } else if fkind(b) == k_var &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    (
      b.toks[b.i + 1].kind == k_sym_u22 ||
      b.toks[b.i + 1].kind == k_sym_u22_u22_u22
    ) {
    f_parse_var_string(b)
  } else if fkind(b) == k_sym_u2e &&
    b.i + 2 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    !b.toks[b.i + 2].spaced &&
    b.toks[b.i + 1].kind == k_sym_u2e &&
    b.toks[b.i + 2].kind == k_sym_u2e {
    let ds = b.toks[b.i].start
    b.i += 3
    let de = b.toks[b.i - 1].end
    f_node_span(k_dots_identifier, set_numeric_flags(3), [], ds, de)
  } else if fkind(b) == k_sym_u2e &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    b.toks[b.i + 1].kind == k_sym_u2e {
    let ds = b.toks[b.i].start
    b.i += 2
    let de = b.toks[b.i - 1].end
    f_node_span(k_dots_identifier, set_numeric_flags(2), [], ds, de)
  } else if fkind(b) == k_sym_u40 {
    b.i += 1
    let mn = f_parse_macro_name_node(b)
    f_node(k_macrocall, NON_TERMINAL_FLAG, [mn])
  } else if fkind(b) == k_sym_u2e &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    b.toks[b.i + 1].kind != k_sym_u2e &&
    is_operator_kind(b.toks[b.i + 1].kind) {
    let op_tok = b.toks[b.i + 1]
    f_dotted_operator_atom(b, op_tok, op_tok.kind)
  } else if is_operator_kind(fkind(b)) &&
    fkind(b) != k_sym_u3d &&
    b.toks[b.i].prec == PREC_COMPOUND_ASSIGN {
    let op_t = b.toks[b.i]
    let op_kids : Array[SyntaxNode] = []
    if f_is_wrapping_kind(fkind(b)) {
      op_kids.push(f_node(k_error, NON_TERMINAL_FLAG, []))
    }
    op_kids.push(f_operator_ident_leaf(op_t))
    b.i += 1
    if b.i < b.toks.length() && b.toks[b.i].kind == k_sym_u3d {
      b.i += 1
    }
    f_node(k_sym_o_p_u3d, NON_TERMINAL_FLAG, op_kids)
  } else {
    // quote atom: ALL keywords/word ops become identifiers here
    // (reference parse_quote uses check_identifiers=false)
    f_ident_leaf(b)
  }
  b.in_colon_quote = saved_quote
  let end = inner.start() + inner.span()
  f_node_span(k_quote, NON_TERMINAL_FLAG | COLON_QUOTE, [inner], start, end)
}

///|
fn f_parse_primary(b : FastBuilder) -> SyntaxNode {
  if f_at_end(b) {
    return f_error_node(b)
  }
  let t = b.toks[b.i]
  let k = t.kind
  // macro call: @name ...
  if k == k_sym_u40 {
    b.i += 1
    if f_at_end(b) {
      return f_error_node(b)
    }
    if fkind(b) == k_sym_u3a {
      let spaced_at = b.toks[b.i].spaced || b.toks[b.i].nl
      let q = f_parse_colon_quote(b)
      let err_node = f_node(k_error, NON_TERMINAL_FLAG, [q])
      let mn_kids : Array[SyntaxNode] = if spaced_at {
        [f_error_t_leaf(b), err_node]
      } else {
        [err_node]
      }
      let mn = f_node(k_macro_name, NON_TERMINAL_FLAG, mn_kids)
      return f_parse_macro_rest(b, mn)
    }
    let mn = f_parse_macro_name_node(b, check_space=true)
    return f_parse_macro_rest(b, mn)
  }
  // var"..." identifier literal (must come before string-macro handling)
  if k == k_var &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    (
      b.toks[b.i + 1].kind == k_sym_u22 ||
      b.toks[b.i + 1].kind == k_sym_u22_u22_u22
    ) {
    return f_parse_var_string(b)
  }
  // string macro: identifier/keyword-like immediately followed by a string
  if (
      k == k_identifier ||
      is_contextual_keyword_kind(k) ||
      is_word_operator_kind(k)
    ) &&
    b.i + 1 < b.toks.length() &&
    !b.toks[b.i + 1].spaced &&
    f_is_string_delim_or_cmd(b.toks[b.i + 1].kind) {
    let nk = b.toks[b.i + 1].kind
    let is_cmd = nk == k_sym_u60 || nk == k_sym_u60_u60_u60
    return f_parse_string_macro(b, t, is_cmd)
  }
  // symbol literal / quoted expr: :foo, :("x"), :(a + b)
  if f_can_colon_quote(b) {
    return f_parse_colon_quote(b)
  }
  if k == k_sym_u22 {
    return f_parse_string(b, false, false)
  }
  if k == k_sym_u22_u22_u22 {
    return f_parse_string(b, true, false)
  }
  if k == k_sym_u27 {
    return f_parse_char(b)
  }
  if k == k_sym_u60 {
    return f_parse_cmdstring(b, false)
  }
  if k == k_sym_u60_u60_u60 {
    return f_parse_cmdstring(b, true)
  }
  if k == k_sym_u28 {
    return f_parse_paren(b)
  }
  if k == k_sym_u5b {
    return f_parse_bracket(b)
  }
  if k == k_sym_u7b {
    return f_parse_brace(b)
  }
  // bare `...` atom (invalid in the reference parser too, except in quotes)
  if k == k_sym_u2e &&
    b.i + 2 < b.toks.length() &&
    !b.toks[b.i].spaced &&
    !b.toks[b.i + 1].spaced &&
    !b.toks[b.i + 2].spaced &&
    b.toks[b.i + 1].kind == k_sym_u2e &&
    b.toks[b.i + 2].kind == k_sym_u2e {
    b.i += 3
    let dots = f_node(k_dots_identifier, set_numeric_flags(3), [])
    if b.in_colon_quote > 0 {
      return dots
    }
    return f_node(k_error, NON_TERMINAL_FLAG, [dots])
  }
  if is_keyword_kind(k) {
    // statement starters (incl. contextual combos like `mutable struct`)
    if f_is_stmt_start_kw(b, k) {
      return f_parse_keyword_stmt(b)
    }
    // closing keywords in a non-bracket atom position are errors; the
    // reference uses complex tombstone recovery here, so fall back
    if !b.end_symbol &&
      (
        k == k_end ||
        k == k_else ||
        k == k_elseif ||
        k == k_catch ||
        k == k_finally
      ) {
      b.ok = false
      let leaf = f_consume_leaf(b)
      return f_node(k_error, NON_TERMINAL_FLAG, [leaf])
    }
    return f_ident_leaf(b)
  }
  // word operators (in/isa/where) in atom position are identifiers
  if is_word_operator_kind(k) {
    return f_ident_leaf(b)
  }
  b.i += 1
  f_leaf(t)
}

///|
/// Public entry point: build a lint-oriented CST from source.
pub fn build_fast_tree(source : String) -> FastTreeResult {
  let toks = f_tokens(source)
  let b : FastBuilder = {
    toks,
    i: 0,
    ok: true,
    stop_colon: 0,
    no_where: 0,
    no_juxtapose: 0,
    allow_gen: 0,
    end_symbol: false,
    paren_depth: 0,
    macro_stop_colon_depth: -1,
    in_colon_quote: 0,
    no_postfix: 0,
    space_sensitive: 0,
    whitespace_newline: 0,
    no_gen: 0,
  }
  let stmts : Array[SyntaxNode] = []
  let mut tcnt = 0
  while tcnt < 1000000 {
    tcnt += 1
    let mut j = b.i
    while j < b.toks.length() && b.toks[j].kind == k_newline_ws {
      j += 1
    }
    if j >= b.toks.length() {
      b.i = j
      break
    }
    b.i = j
    let before = b.i
    let line = f_parse_stmts_line(b)
    for x in line {
      stmts.push(x)
    }
    if b.i == before {
      b.i += 1
    }
  }
  let root = f_node(k_toplevel, NON_TERMINAL_FLAG, stmts)
  { root: Some(root), ok: b.ok, }
}

///|
fn f_count_nodes(n : SyntaxNode) -> Int32 {
  match n.children() {
    Some(cs) => {
      let mut t = 1
      for c in cs {
        t = t + f_count_nodes(c)
      }
      t
    }
    None => 1
  }
}

///|
pub fn fast_tree_node_count(source : String) -> Int32 {
  match build_fast_tree(source).root {
    Some(r) => f_count_nodes(r)
    None => 0
  }
}
