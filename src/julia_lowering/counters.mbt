///|
/// Reset module-scoped unique counters.  JuliaLowering runs each test file
/// in a fresh module, so generated names (`#1#2`, `#f#kw_body#1`, ...)
/// restart per file.  The batch diff driver calls this at file boundaries.
pub fn reset_lowering_counters() -> Unit {
  generator_closure_counter.val = 0
  keyword_body_counter.val = 0
  struct_closure_counter.val = 0
  local_closure_counts.clear()
  generated_function_counts.clear()
}
