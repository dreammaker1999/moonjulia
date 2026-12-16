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
  let result = infer_code_info_with_arguments(ci, cfg, [IRType::Int64])
  assert_eq(result.slot_type(2), IRType::Const("1", "Int64"))
  assert_eq(result.storage_type(2), IRType::Int64)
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
  ci.slotnames = ["#self#", "cond"]
  ci.nargs = 2
  ci.code = [
    IRStatement::GotoIfNot(cond=IRValue::Slot({ id: 2, }), dest=4),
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
test "infer unit range and iterate tuple types" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "n"]
  ci.nargs = 2
  ci.code = [
    IRStatement::Other(global_ref(":")),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          IRValue::SSA({ id: 1, }),
          IRValue::Literal(IRLiteral::Int64(1)),
          IRValue::Slot({ id: 2, }),
        ],
      }),
    ),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("iterate"), IRValue::SSA({ id: 2, })],
      }),
    ),
    IRStatement::Return(Some(IRValue::SSA({ id: 3, }))),
  ]
  ci.ssavaluetypes = 4
  let result = infer_code_info_with_arguments(ci, compute_cfg(ci), [
    IRType::Int64,
  ])
  assert_eq(result.ssa_type(2), IRType::UnitRange(IRType::Int64))
  assert_eq(
    result.ssa_type(3),
    IRType::Union([
      IRType::Nothing,
      IRType::Tuple([IRType::Int64, IRType::Int64]),
    ]),
  )
}

///|
test "infer nothing refinement through slot alias and not_int" {
  let ci = CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x"]
  ci.nargs = 2
  let tuple = IRType::Tuple([IRType::Int64, IRType::Int64])
  let iterate = IRType::Union([IRType::Nothing, tuple])
  ci.code = [
    IRStatement::Other(IRValue::Slot({ id: 2, })),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [
          global_ref("==="),
          IRValue::SSA({ id: 1, }),
          IRValue::Literal(IRLiteral::Nothing),
        ],
      }),
    ),
    IRStatement::Other(
      IRValue::Expr(IRExpr::{
        head: "call",
        args: [global_ref("not_int"), IRValue::SSA({ id: 2, })],
      }),
    ),
    IRStatement::GotoIfNot(cond=IRValue::SSA({ id: 3, }), dest=6),
    IRStatement::Return(Some(IRValue::Slot({ id: 2, }))),
    IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 6
  let result = infer_code_info_with_arguments(ci, compute_cfg(ci), [iterate])
  assert_eq(result.block_input_type(2, 2), Some(tuple))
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
