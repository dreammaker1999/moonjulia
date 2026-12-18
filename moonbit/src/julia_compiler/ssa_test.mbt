///|
test "SSA use-def tracks assignments branches and ignores quotes" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    test_assign(1, @julia_compiler.IRValue::SSA({ id: 1, })),
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::SSA({ id: 2, }),
      dest=5,
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 2, })),
    ),
    @julia_compiler.IRStatement::Return(
      Some(
        @julia_compiler.IRValue::Quote(@julia_compiler.IRValue::SSA({ id: 1, })),
      ),
    ),
  ]
  ci.ssavaluetypes = 5
  let du = @julia_compiler.scan_ssa_def_use(ci)
  assert_eq(du.uses_at(1), [2])
  assert_eq(du.uses_at(2), [3, 4])
  assert_eq(du.definition(4), 4)
}

///|
test "dominators and dominance frontier for diamond and loop" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.code = [
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::Literal(
        @julia_compiler.IRLiteral::Bool(true),
      ),
      dest=4,
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    @julia_compiler.IRStatement::Goto(label=5),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(2)),
    ),
    @julia_compiler.IRStatement::Nothing,
    @julia_compiler.IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 6
  let cfg = @julia_compiler.compute_cfg(ci)
  let dt = @julia_compiler.compute_dominators(cfg)
  assert_true(dt.dominates(1, 4))
  assert_true(!dt.dominates(2, 3))
  assert_eq(dt.idom(4), 1)
  assert_eq(dt.frontier(2), [4])
  assert_eq(dt.frontier(3), [4])

  let loop_ci = @julia_compiler.CodeInfo::new("Main")
  loop_ci.code = [
    @julia_compiler.IRStatement::Goto(label=2),
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::Literal(
        @julia_compiler.IRLiteral::Bool(true),
      ),
      dest=5,
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    @julia_compiler.IRStatement::Goto(label=2),
    @julia_compiler.IRStatement::Return(None),
  ]
  loop_ci.ssavaluetypes = 5
  let loop_cfg = @julia_compiler.compute_cfg(loop_ci)
  let loop_dt = @julia_compiler.compute_dominators(loop_cfg)
  assert_true(loop_dt.dominates(2, 2))
  assert_true(!loop_dt.dominates(3, 2))
  assert_true(loop_dt.frontier(2).contains(2))
}

///|
test "slot2ssa promotes arguments and straight-line locals" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "y"]
  ci.nargs = 2
  ci.code = [
    test_assign(3, @julia_compiler.IRValue::Slot({ id: 2, })),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::Slot({ id: 3, })),
    ),
  ]
  ci.ssavaluetypes = 2
  let ir = @julia_compiler.convert_slot_to_ssa(
    ci,
    @julia_compiler.compute_cfg(ci),
  ).unwrap()
  assert_eq(ir.arg_count(), 2)
  assert_true(
    ir.statements[0]
    is @julia_compiler.IRStatement::Other(@julia_compiler.IRValue::Argument(2)),
  )
  assert_true(
    ir.statements[1]
    is @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  )
}

///|
test "slot2ssa supports top-level thunk with no arguments" {
  let source = "x = [10, 20, 30]"
  let statement = @julia_lowering.last_statement(
    @julia_lowering.parse_source_value(source).unwrap(),
  )
  let linear = @julia_lowering.lower_expr(statement)
  let ci = @julia_compiler.code_info_from_linear(linear)
  assert_eq(ci.nargs(), 0)
  let ir = @julia_compiler.convert_slot_to_ssa(
    ci,
    @julia_compiler.compute_cfg(ci),
  ).unwrap()
  assert_eq(ir.arg_count(), 0)
  assert_true(ir.statements.length() >= 2)
}

///|
test "slot2ssa places phi nodes in new nodes at acyclic joins" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "z"]
  ci.nargs = 2
  ci.code = [
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::Slot({ id: 2, }),
      dest=4,
    ),
    test_assign(
      3,
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    @julia_compiler.IRStatement::Goto(label=5),
    test_assign(
      3,
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(2)),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::Slot({ id: 3, })),
    ),
  ]
  ci.ssavaluetypes = 5
  let ir = @julia_compiler.convert_slot_to_ssa(
    ci,
    @julia_compiler.compute_cfg(ci),
  ).unwrap()
  assert_eq(ir.new_nodes.length(), 1)
  assert_true(
    ir.new_nodes[0] is @julia_compiler.IRStatement::Phi(edges=[2, 3], ..),
  )
  assert_true(
    ir.statements[4]
    is @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 6, })),
    ),
  )
}

///|
test "slot2ssa fills loop header phis from back edges" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "s"]
  ci.nargs = 2
  ci.code = [
    test_assign(
      3,
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(0)),
    ),
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::Slot({ id: 2, }),
      dest=6,
    ),
    test_assign(
      3,
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("+"),
          @julia_compiler.IRValue::Slot({ id: 3, }),
          @julia_compiler.IRValue::Slot({ id: 2, }),
        ],
      }),
    ),
    test_assign(
      2,
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("-"),
          @julia_compiler.IRValue::Slot({ id: 2, }),
          @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Goto(label=2),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::Slot({ id: 3, })),
    ),
  ]
  ci.ssavaluetypes = 6
  let ir = @julia_compiler.convert_slot_to_ssa(
    ci,
    @julia_compiler.compute_cfg(ci),
  ).unwrap()
  assert_true(ir.new_nodes.length() >= 2)
  let mut saw_s = false
  let mut saw_x = false
  for node in ir.new_nodes {
    match node {
      @julia_compiler.IRStatement::Phi(edges~, values~) => {
        assert_eq(edges.length(), 2)
        assert_eq(values.length(), 2)
        saw_s = saw_s || values[1] is @julia_compiler.IRValue::SSA({ id: 3, })
        saw_x = saw_x || values[1] is @julia_compiler.IRValue::SSA({ id: 4, })
      }
      _ => ()
    }
  }
  assert_true(saw_s)
  assert_true(saw_x)
}

///|
test "slot2ssa emits PhiC and initial Upsilon for live-in catch slots" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x", "s"]
  ci.nargs = 2
  ci.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Slot({ id: 2, }),
    ),
    test_assign(3, @julia_compiler.IRValue::SSA({ id: 1, })),
    @julia_compiler.IRStatement::Enter(catch_dest=7, scope=None),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("error"),
          @julia_compiler.IRValue::Literal(
            @julia_compiler.IRLiteral::String("x"),
          ),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "leave",
        args: [@julia_compiler.IRValue::SSA({ id: 3, })],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 5, })),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Slot({ id: 3, }),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "pop_exception",
        args: [@julia_compiler.IRValue::SSA({ id: 3, })],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 7, })),
    ),
  ]
  ci.ssavaluetypes = 10
  let cfg = @julia_compiler.compute_cfg(ci)
  let inference = @julia_compiler.infer_code_info_with_arguments(ci, cfg, [
    @julia_compiler.IRType::Int64,
  ])
  let ir = @julia_compiler.convert_slot_to_ssa_with_inference(
    ci,
    cfg,
    Some(inference),
  ).unwrap()
  let mut saw_phic = false
  let mut saw_upsilon = false
  for node in ir.new_nodes {
    match node {
      @julia_compiler.IRStatement::PhiC(values~) => {
        assert_eq(values.length(), 1)
        saw_phic = true
      }
      @julia_compiler.IRStatement::Upsilon(
        Some(@julia_compiler.IRValue::SSA({ id: 2, })),
      ) => saw_upsilon = true
      _ => ()
    }
  }
  assert_true(saw_phic)
  assert_true(saw_upsilon)
}

///|
test "unreachable predecessors do not remove entry domination at joins" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.code = [
    @julia_compiler.IRStatement::Enter(catch_dest=5, scope=None),
    @julia_compiler.IRStatement::Goto(label=7),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    @julia_compiler.IRStatement::Goto(label=7),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(2)),
    ),
    @julia_compiler.IRStatement::Goto(label=7),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  ]
  ci.ssavaluetypes = 7
  let cfg = @julia_compiler.compute_cfg(ci)
  let dt = @julia_compiler.compute_dominators(cfg)
  assert_true(dt.is_reachable(1))
  assert_true(!dt.is_reachable(3))
  assert_true(dt.is_reachable(4))
  assert_true(dt.is_reachable(5))
  assert_true(dt.dominates(1, 5))
  let issues = @julia_compiler.validate_ssa_dominance(ci, cfg, dt)
  assert_true(issues.is_empty())
}
