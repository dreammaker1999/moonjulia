///|
test "SSA use-def tracks assignments branches and ignores quotes" {
  let ci = CodeInfo::new("Main")
  ci.code = [
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(1))),
    test_assign(1, IRValue::SSA({ id: 1, })),
    IRStatement::GotoIfNot(cond=IRValue::SSA({ id: 2, }), dest=5),
    IRStatement::Return(Some(IRValue::SSA({ id: 2, }))),
    IRStatement::Return(Some(IRValue::Quote(IRValue::SSA({ id: 1, })))),
  ]
  ci.ssavaluetypes = 5
  let du = scan_ssa_def_use(ci)
  assert_eq(du.uses_at(1), [2])
  assert_eq(du.uses_at(2), [3, 4])
  assert_eq(du.definition(4), 4)
}

///|
test "dominators and dominance frontier for diamond and loop" {
  let ci = CodeInfo::new("Main")
  ci.code = [
    IRStatement::GotoIfNot(cond=IRValue::Literal(IRLiteral::Bool(true)), dest=4),
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Goto(label=5),
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(2))),
    IRStatement::Nothing,
    IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 6
  let cfg = compute_cfg(ci)
  let dt = compute_dominators(cfg)
  assert_true(dt.dominates(1, 4))
  assert_true(!dt.dominates(2, 3))
  assert_eq(dt.idom(4), 1)
  assert_eq(dt.frontier(2), [4])
  assert_eq(dt.frontier(3), [4])

  let loop_ci = CodeInfo::new("Main")
  loop_ci.code = [
    IRStatement::Goto(label=2),
    IRStatement::GotoIfNot(cond=IRValue::Literal(IRLiteral::Bool(true)), dest=5),
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Goto(label=2),
    IRStatement::Return(None),
  ]
  loop_ci.ssavaluetypes = 5
  let loop_cfg = compute_cfg(loop_ci)
  let loop_dt = compute_dominators(loop_cfg)
  assert_true(loop_dt.dominates(2, 2))
  assert_true(!loop_dt.dominates(3, 2))
  assert_true(loop_dt.frontier(2).contains(2))
}

///|
test "unreachable predecessors do not remove entry domination at joins" {
  let ci = CodeInfo::new("Main")
  ci.code = [
    IRStatement::Enter(catch_dest=5, scope=None),
    IRStatement::Goto(label=7),
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Goto(label=7),
    IRStatement::Other(IRValue::Literal(IRLiteral::Int64(2))),
    IRStatement::Goto(label=7),
    IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  ]
  ci.ssavaluetypes = 7
  let cfg = compute_cfg(ci)
  let dt = compute_dominators(cfg)
  assert_true(dt.is_reachable(1))
  assert_true(!dt.is_reachable(3))
  assert_true(dt.is_reachable(4))
  assert_true(dt.is_reachable(5))
  assert_true(dt.dominates(1, 5))
  let issues = validate_ssa_dominance(ci, cfg, dt)
  assert_true(issues.is_empty())
}
