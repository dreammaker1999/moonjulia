///|
/// Rule checker extension point. Every catalog id has a registration entry;
/// `None` means that the checker has not been ported yet. New rules should be
/// added here without changing selection, parsing or suppression plumbing.
priv struct RuleHandler {
  id : String
  check : (LintCtx, @julia_syntax.SyntaxNode) -> Unit
}

///|
fn unsupported_rule(_ctx : LintCtx, _root : @julia_syntax.SyntaxNode) -> Unit {
  ()
}

///|
fn rule_handlers() -> Array[RuleHandler] {
  [
    { id: "assignment-in-condition", check: check_assignment_in_condition, },
    { id: "blanket-suppression", check: unsupported_rule, },
    { id: "break-outside-loop", check: check_break_outside_loop, },
    { id: "comparison-negation", check: check_comparison_negation, },
    { id: "const-local", check: check_const_local, },
    { id: "constant-condition", check: check_constant_condition, },
    { id: "discouraged-function", check: check_discouraged_function, },
    { id: "duplicate-argument", check: check_duplicate_arguments, },
    {
      id: "duplicate-keyword-argument",
      check: check_duplicate_keyword_arguments,
    },
    { id: "duplicate-method", check: check_duplicate_method, },
    { id: "eager-broadcast", check: check_eager_broadcast, },
    { id: "global-const-in-function", check: check_global_const_in_function, },
    { id: "index-from-length", check: check_index_from_length, },
    { id: "kwarg-default-mismatch", check: check_kwarg_default_mismatch, },
    { id: "length-findall", check: check_length_findall, },
    { id: "length-zero", check: check_length_zero, },
    { id: "local-const", check: check_local_const, },
    { id: "loop-variable-shadow", check: check_loop_variable_shadow, },
    { id: "misnamed-suppression", check: unsupported_rule, },
    {
      id: "missing-comparison",
      check: fn(ctx, root) {
        check_special_comparisons(
          ctx,
          root,
          want_nothing=false,
          want_missing=true,
        )
      },
    },
    { id: "module-shadows-parent", check: check_module_shadows_parent, },
    { id: "noteq-definition", check: check_noteq_definition, },
    {
      id: "nothing-comparison",
      check: fn(ctx, root) {
        check_special_comparisons(
          ctx,
          root,
          want_nothing=true,
          want_missing=false,
        )
      },
    },
    { id: "outdated-suppression", check: unsupported_rule, },
    { id: "redundant-boolean", check: check_redundant_boolean, },
    { id: "sorted-extremum", check: check_sorted_extremum, },
    { id: "typeof-comparison", check: check_typeof_comparison, },
    { id: "unexplained-suppression", check: unsupported_rule, },
    { id: "unreachable-code", check: check_unreachable_code, },
    { id: "unused-binding", check: check_unused_bindings, },
    { id: "unused-import", check: check_unused_import, },
    { id: "unused-type-parameter", check: check_unused_type_parameter, },
  ]
}

///|
fn run_rules(ctx : LintCtx, root : @julia_syntax.SyntaxNode) -> Unit {
  for handler in rule_handlers() {
    if ctx.enabled(handler.id) {
      (handler.check)(ctx, root)
    }
  }
}
