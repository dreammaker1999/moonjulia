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
  assert_eq(result.slot_type(2), IRType::Const("1", "Int64"))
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
  assert_eq(
    result.return_type(),
    IRType::Union([IRType::Int64, IRType::String]),
  )
  assert_true(result.iterations() >= 1)
}

///|
test "infer user call through method environment" {
  let g = CodeInfo::new("Main")
  g.slotnames = ["#self#", "x"]
  g.nargs = 2
  g.code = [
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("unknown_builtin"), IRValue::Slot({ id: 2, })],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  ]
  g.ssavaluetypes = 2
  let f = CodeInfo::new("Main")
  f.slotnames = ["#self#", "x"]
  f.nargs = 2
  f.code = [
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("g"), IRValue::Slot({ id: 2, })],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  ]
  f.ssavaluetypes = 2
  let env = MethodEnvironment::new()
  env.register("g", g)
  let result = infer_code_info_with_environment(
    f,
    compute_cfg(f),
    [IRType::Int64],
    env,
  )
  assert_eq(result.return_type(), IRType::Any)

  let arithmetic = CodeInfo::new("Main")
  arithmetic.slotnames = ["#self#", "x"]
  arithmetic.nargs = 2
  arithmetic.code = [
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          global_ref("+"),
          IRValue::Slot({ id: 2, }),
          IRValue::Literal(IRLiteral::Int64(1)),
        ],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 1, }))),
  ]
  arithmetic.ssavaluetypes = 2
  let env2 = MethodEnvironment::new()
  env2.register("g", arithmetic)
  let result2 = infer_code_info_with_environment(
    f,
    compute_cfg(f),
    [IRType::Int64],
    env2,
  )
  assert_eq(result2.return_type(), IRType::Int64)
}
