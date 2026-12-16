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
test "slot2ssa promotes arguments and straight-line locals" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "y"]
  ci.nargs = 2
  ci.code = [
    test_assign(3, IRValue::Slot({ id: 2, })),
    IRStatement::Return(Some(IRValue::Slot({ id: 3, }))),
  ]
  ci.ssavaluetypes = 2
  let ir = convert_slot_to_ssa(ci, compute_cfg(ci)).unwrap()
  assert_eq(ir.arg_count(), 2)
  assert_true(ir.statements[0] is IRStatement::Other(IRValue::Argument(2)))
  assert_true(
    ir.statements[1] is IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  )
}

///|
test "slot2ssa places phi nodes in new nodes at acyclic joins" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "z"]
  ci.nargs = 2
  ci.code = [
    IRStatement::GotoIfNot(cond=IRValue::Slot({ id: 2, }), dest=4),
    test_assign(3, IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Goto(label=5),
    test_assign(3, IRValue::Literal(IRLiteral::Int64(2))),
    IRStatement::Return(Some(IRValue::Slot({ id: 3, }))),
  ]
  ci.ssavaluetypes = 5
  let ir = convert_slot_to_ssa(ci, compute_cfg(ci)).unwrap()
  assert_eq(ir.new_nodes.length(), 1)
  assert_true(ir.new_nodes[0] is IRStatement::Phi(edges=[2, 3], ..))
  assert_true(
    ir.statements[4] is IRStatement::Return(Some(IRValue::SSA({ id: 6, }))),
  )
}

///|
test "slot2ssa fills loop header phis from back edges" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "s"]
  ci.nargs = 2
  ci.code = [
    test_assign(3, IRValue::Literal(IRLiteral::Int64(0))),
    IRStatement::GotoIfNot(cond=IRValue::Slot({ id: 2, }), dest=6),
    test_assign(
      3,
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          global_ref("+"),
          IRValue::Slot({ id: 3, }),
          IRValue::Slot({ id: 2, }),
        ],
      }),
    ),
    test_assign(
      2,
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          global_ref("-"),
          IRValue::Slot({ id: 2, }),
          IRValue::Literal(IRLiteral::Int64(1)),
        ],
      }),
    ),
    IRStatement::Goto(label=2),
    IRStatement::Return(Some(IRValue::Slot({ id: 3, }))),
  ]
  ci.ssavaluetypes = 6
  let ir = convert_slot_to_ssa(ci, compute_cfg(ci)).unwrap()
  assert_true(ir.new_nodes.length() >= 2)
  let mut saw_s = false
  let mut saw_x = false
  for node in ir.new_nodes {
    match node {
      IRStatement::Phi(edges~, values~) => {
        assert_eq(edges.length(), 2)
        assert_eq(values.length(), 2)
        saw_s = saw_s || values[1] is IRValue::SSA({ id: 3, })
        saw_x = saw_x || values[1] is IRValue::SSA({ id: 4, })
      }
      _ => ()
    }
  }
  assert_true(saw_s)
  assert_true(saw_x)
}

///|
test "slot2ssa emits PhiC and initial Upsilon for live-in catch slots" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "s"]
  ci.nargs = 2
  ci.code = [
    IRStatement::Other(IRValue::Slot({ id: 2, })),
    test_assign(3, IRValue::SSA({ id: 1, })),
    IRStatement::Enter(catch_dest=7, scope=None),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("error"), IRValue::Literal(IRLiteral::String("x"))],
      }),
    ),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{ head: "leave", args: [IRValue::SSA({ id: 3, })], }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 5, }))),
    IRStatement::Other(IRValue::Slot({ id: 3, })),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "pop_exception",
        args: [IRValue::SSA({ id: 3, })],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 7, }))),
  ]
  ci.ssavaluetypes = 10
  let cfg = compute_cfg(ci)
  let inference = infer_code_info_with_arguments(ci, cfg, [IRType::Int64])
  let ir = convert_slot_to_ssa_with_inference(ci, cfg, Some(inference)).unwrap()
  let mut saw_phic = false
  let mut saw_upsilon = false
  for node in ir.new_nodes {
    match node {
      IRStatement::PhiC(values~) => {
        assert_eq(values.length(), 1)
        saw_phic = true
      }
      IRStatement::Upsilon(Some(IRValue::SSA({ id: 2, }))) => saw_upsilon = true
      _ => ()
    }
  }
  assert_true(saw_phic)
  assert_true(saw_upsilon)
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
