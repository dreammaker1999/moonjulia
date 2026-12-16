///|
fn global_ref(name : String) -> IRValue {
  IRValue::Global(GlobalRef::{ module_name: "Core", name, })
}

///|
test "infer literal assignment typeassert and conservative calls" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x"]
  ci.slotflags = [0, 8]
  ci.nargs = 2
  ci.code = [
    test_assign(2, IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          global_ref("typeassert"),
          IRValue::Slot({ id: 2, }),
          global_ref("String"),
        ],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 2, }))),
  ]
  ci.ssavaluetypes = 3
  let cfg = compute_cfg(ci)
  let result = infer_code_info(ci, cfg)
  assert_eq(result.slot_type(2), IRType::Int64)
  assert_eq(result.ssa_type(2), IRType::String)
  assert_eq(result.return_type(), IRType::String)

  let unknown = CodeInfo::new("Main")
  unknown.slotnames = ["#self#", "x"]
  unknown.nargs = 2
  unknown.code = [
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("unknown"), IRValue::Slot({ id: 2, })],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  ]
  unknown.ssavaluetypes = 2
  let unknown_result = infer_code_info(unknown, compute_cfg(unknown))
  assert_eq(unknown_result.ssa_type(1), IRType::Any)
  assert_eq(unknown_result.return_type(), IRType::Any)
}

///|
test "infer joins return types across branches" {
  let ci = CodeInfo::new("Main")
  ci.code = [
    IRStatement::GotoIfNot(cond=IRValue::Literal(IRLiteral::Bool(true)), dest=4),
    IRStatement::Return(Some(IRValue::Literal(IRLiteral::Int64(1)))),
    IRStatement::Goto(label=5),
    IRStatement::Return(Some(IRValue::Literal(IRLiteral::String("s")))),
    IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 5
  let result = infer_code_info(ci, compute_cfg(ci))
  assert_eq(result.return_type(), IRType::Any)
  assert_true(result.iterations() >= 1)
}
