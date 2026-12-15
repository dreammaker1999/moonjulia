///|
pub const EMPTY_FLAGS : Int32 = 0

///|
pub const TRIVIA_FLAG : Int32 = 1 << 0

///|
pub const NON_TERMINAL_FLAG : Int32 = 1 << 7

///|
pub const PREFIX_CALL_FLAG : Int32 = 0 << 3

///|
pub const INFIX_FLAG : Int32 = 1 << 3

///|
pub const PREFIX_OP_FLAG : Int32 = 2 << 3

///|
pub const POSTFIX_OP_FLAG : Int32 = 3 << 3

///|
pub const TRIPLE_STRING_FLAG : Int32 = 1 << 8

///|
pub const RAW_STRING_FLAG : Int32 = 1 << 9

///|
pub const PARENS_FLAG : Int32 = 1 << 8

///|
pub const TRAILING_COMMA_FLAG : Int32 = 1 << 9

///|
pub const COLON_QUOTE : Int32 = 1 << 8

///|
pub const TOPLEVEL_SEMICOLONS_FLAG : Int32 = 1 << 8

///|
pub const SHORT_FORM_FUNCTION_FLAG : Int32 = 1 << 8

///|
pub const MUTABLE_FLAG : Int32 = 1 << 8

///|
pub const BARE_MODULE_FLAG : Int32 = 1 << 8

///|
pub const NUMERIC_FLAGS : Int32 = 0xFF << 8

///|
pub fn has_flags(flags : Int32, test_flags : Int32) -> Bool {
  (flags & test_flags) != 0
}

///|
pub fn set_numeric_flags(n : Int32) -> Int32 {
  (n << 8) & NUMERIC_FLAGS
}

///|
pub fn numeric_flags(flags : Int32) -> Int32 {
  (flags >> 8) & 0xFF
}

///|
pub fn call_type_flags(flags : Int32) -> Int32 {
  flags & 0b11000
}

///|
pub fn is_trivia_flags(flags : Int32) -> Bool {
  has_flags(flags, TRIVIA_FLAG)
}

///|
pub fn is_prefix_call_flags(flags : Int32) -> Bool {
  call_type_flags(flags) == PREFIX_CALL_FLAG
}

///|
pub fn is_infix_op_call_flags(flags : Int32) -> Bool {
  call_type_flags(flags) == INFIX_FLAG
}

///|
pub fn is_prefix_op_call_flags(flags : Int32) -> Bool {
  call_type_flags(flags) == PREFIX_OP_FLAG
}

///|
pub fn is_postfix_op_call_flags(flags : Int32) -> Bool {
  call_type_flags(flags) == POSTFIX_OP_FLAG
}

///|
pub fn is_identifier_kind(k : Kind) -> Bool {
  k.value >= k_begin_identifiers.value && k.value <= k_end_identifiers.value
}

///|
pub fn is_contextual_keyword_kind(k : Kind) -> Bool {
  k.value >= k_begin_contextual_keywords.value &&
  k.value <= k_end_contextual_keywords.value
}

///|
pub fn is_error_kind(k : Kind) -> Bool {
  (k.value >= k_begin_errors.value && k.value <= k_end_errors.value) ||
  k == k_error_invalid_operator ||
  k == k_sym_e_r_r_o_r_u2a_u2a
}

///|
pub fn is_keyword_kind(k : Kind) -> Bool {
  k.value >= k_begin_keywords.value && k.value <= k_end_keywords.value
}

///|
pub fn is_block_continuation_keyword_kind(k : Kind) -> Bool {
  k.value >= k_begin_block_continuation_keywords.value &&
  k.value <= k_end_block_continuation_keywords.value
}

///|
pub fn is_literal_kind(k : Kind) -> Bool {
  k.value >= k_begin_literal.value && k.value <= k_end_literal.value
}

///|
pub fn is_number_kind(k : Kind) -> Bool {
  k.value >= k_begin_numbers.value && k.value <= k_end_numbers.value
}

///|
pub fn is_operator_kind(k : Kind) -> Bool {
  k == k_operator ||
  (k.value >= k_begin_ops.value && k.value <= k_end_ops.value)
}

///|
pub fn is_word_operator_kind(k : Kind) -> Bool {
  k == k_in || k == k_isa || k == k_where
}

///|
pub fn is_whitespace_kind(k : Kind) -> Bool {
  k == k_comment || k == k_whitespace || k == k_newline_ws
}

///|
pub fn is_string_delim_kind(k : Kind) -> Bool {
  k == k_sym_u22 || k == k_sym_u22_u22_u22
}

///|
pub fn is_radical_op_kind(k : Kind) -> Bool {
  k == k_sym_u221a || k == k_sym_u221b || k == k_sym_u221c
}

///|
pub fn is_prec_assignment_kind(k : Kind) -> Bool {
  k.value >= k_begin_assignments.value &&
  k.value <= k_end_assignments.value &&
  k != k_sym_u2254 &&
  k != k_sym_u2a74 &&
  k != k_sym_u2255
}

///|
pub fn is_syntax_kind(k : Kind) -> Bool {
  k.value >= k_begin_syntax_kinds.value && k.value <= k_end_syntax_kinds.value
}

///|
pub fn is_prec_compound_assign(k : Kind, flags : Int32) -> Bool {
  is_operator_kind(k) && numeric_flags(flags) == 22
}

///|
pub const PREC_NONE : Int32 = 0

///|
pub const PREC_ASSIGNMENT : Int32 = 1

///|
pub const PREC_PAIRARROW : Int32 = 2

///|
pub const PREC_CONDITIONAL : Int32 = 3

///|
pub const PREC_ARROW : Int32 = 4

///|
pub const PREC_LAZYOR : Int32 = 5

///|
pub const PREC_LAZYAND : Int32 = 6

///|
pub const PREC_COMPARISON : Int32 = 7

///|
pub const PREC_PIPE_LT : Int32 = 8

///|
pub const PREC_PIPE_GT : Int32 = 9

///|
pub const PREC_COLON : Int32 = 10

///|
pub const PREC_PLUS : Int32 = 11

///|
pub const PREC_TIMES : Int32 = 12

///|
pub const PREC_RATIONAL : Int32 = 13

///|
pub const PREC_BITSHIFT : Int32 = 14

///|
pub const PREC_POWER : Int32 = 15

///|
pub const PREC_DECL : Int32 = 16

///|
pub const PREC_WHERE : Int32 = 17

///|
pub const PREC_DOT : Int32 = 18

///|
pub const PREC_QUOTE : Int32 = 19

///|
pub const PREC_UNICODE_OPS : Int32 = 20

///|
pub const PREC_COMPOUND_ASSIGN : Int32 = 21
