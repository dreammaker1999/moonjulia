///|
fn test_slot(id : Int32) -> IRValue {
  IRValue::Slot(SlotNumber::{ id, })
}

///|
fn test_ssa(id : Int32) -> IRValue {
  IRValue::SSA(SSAValue::{ id, })
}

///|
fn test_global(name : String) -> IRValue {
  IRValue::Global(GlobalRef::{ module_name: "Main", name, })
}

///|
fn test_call(args : Array[IRValue]) -> IRValue {
  IRValue::Expr(IRExpr::{ head: "call", args, })
}

///|
fn test_assign(slot : Int32, rhs : IRValue) -> IRStatement {
  IRStatement::Other(
    IRValue::Expr(IRExpr::{ head: "=", args: [test_slot(slot), rhs], }),
  )
}

///|
/// Julia `code_lowered` 的 f(n) while 循环样本：
/// index=[3,7,15,17]，slot 4 defs=[1,13] uses=[4,9,12]。
fn loop_codeinfo() -> CodeInfo {
  let ci = CodeInfo::new("Main")
  ci.nargs = 2
  ci.slotnames = ["#self#", "n", "s", "n′"]
  ci.slotflags = [0, 8, 16, 8]
  ci.code = [
    test_assign(4, test_slot(2)),
    test_assign(3, IRValue::Literal(IRLiteral::Int64(0))),
    IRStatement::Other(test_global(">")),
    IRStatement::Other(test_slot(4)),
    IRStatement::Other(
      test_call([
        test_ssa(3),
        test_ssa(4),
        IRValue::Literal(IRLiteral::Int64(0)),
      ]),
    ),
    IRStatement::GotoIfNot(cond=test_ssa(5), dest=15),
    IRStatement::Other(test_global("+")),
    IRStatement::Other(test_slot(3)),
    IRStatement::Other(test_slot(4)),
    test_assign(3, test_call([test_ssa(7), test_ssa(8), test_ssa(9)])),
    IRStatement::Other(test_global("-")),
    IRStatement::Other(test_slot(4)),
    test_assign(
      4,
      test_call([
        test_ssa(11),
        test_ssa(12),
        IRValue::Literal(IRLiteral::Int64(1)),
      ]),
    ),
    IRStatement::Goto(label=3),
    IRStatement::Other(test_slot(3)),
    IRStatement::Return(Some(test_ssa(15))),
  ]
  ci.ssavaluetypes = ci.code.length()
  ci.ssaflags = Array::make(ci.code.length(), 0U)
  ci
}

///|
test "CFG matches Julia while-loop block ranges and edges" {
  let ci = loop_codeinfo()
  let cfg = compute_cfg(ci)
  assert_eq(cfg.index, [3, 7, 15, 17])
  assert_eq(
    cfg.blocks.map(fn(b) {
      "\{b.range.first}:\{b.range.last} p=\{b.preds} s=\{b.succs}"
    }),
    [
      "1:2 p=[0] s=[2]", "3:6 p=[1, 3] s=[4, 3]", "7:14 p=[2] s=[2]", "15:16 p=[2] s=[]",
    ],
  )
  inspect(validate_code_info(ci).length(), content="0")
}

///|
test "slot def-use matches scan_slot_def_use" {
  let du = scan_slot_def_use(loop_codeinfo())
  assert_eq(du.map(fn(s) { "\{s.slot}:\{s.defs}:\{s.uses}" }), [
    "1:[0]:[]", "2:[0]:[1]", "3:[2, 10]:[8, 15]", "4:[1, 13]:[4, 9, 12]",
  ])
}

///|
test "metadata expressions do not count as slot uses" {
  let ci = CodeInfo::new("Main")
  ci.nargs = 1
  ci.slotnames = ["#self#", "x"]
  ci.slotflags = [0, 8]
  ci.code = [
    IRStatement::Expr(IRExpr::{
      head: "meta",
      args: [IRValue::Symbol("nospecialize"), test_slot(2)],
    }),
    IRStatement::Return(Some(IRValue::Literal(IRLiteral::Nothing))),
  ]
  ci.ssavaluetypes = 2
  let du = scan_slot_def_use(ci)
  assert_eq(du[1].uses, [])
}

///|
test "newvar kills a slot without counting as a use" {
  let ci = CodeInfo::new("Main")
  ci.nargs = 1
  ci.slotnames = ["#self#", "x"]
  ci.slotflags = [0, 8]
  ci.code = [
    IRStatement::Newvar(SlotNumber::{ id: 2, }),
    test_assign(2, IRValue::Literal(IRLiteral::Int64(1))),
    IRStatement::Return(Some(test_slot(2))),
  ]
  ci.ssavaluetypes = 3
  ci.ssaflags = [0U, 0U, 0U]
  let du = scan_slot_def_use(ci)
  assert_eq(du[1].defs, [1, 2])
  assert_eq(du[1].newvar_defs, [1])
  assert_eq(du[1].uses, [3])
}

///|
test "liveness keeps upward-exposed use before later definition" {
  let ci = CodeInfo::new("Main")
  ci.nargs = 0
  ci.slotnames = ["x"]
  ci.slotflags = [16]
  ci.code = [
    IRStatement::Return(Some(test_slot(1))),
    test_assign(1, IRValue::Literal(IRLiteral::Int64(1))),
  ]
  ci.ssavaluetypes = 2
  ci.ssaflags = [0U, 0U]
  let cfg = compute_cfg(ci)
  let live = compute_slot_liveness(ci, cfg)
  assert_eq(live.live_in[0].contains(1), true)
}

///|
test "quoted slots are not definition-use references" {
  let ci = CodeInfo::new("Main")
  ci.nargs = 1
  ci.slotnames = ["#self#", "x"]
  ci.slotflags = [0, 8]
  ci.code = [
    IRStatement::Other(IRValue::Quote(test_slot(2))),
    IRStatement::Return(Some(IRValue::Quote(test_slot(2)))),
  ]
  ci.ssavaluetypes = 2
  ci.ssaflags = [0U, 0U]
  let du = scan_slot_def_use(ci)
  assert_eq(du[1].uses, [])
}

///|
test "verifier rejects bad SSA and branch targets" {
  let ci = CodeInfo::new("Main")
  ci.nargs = 0
  ci.slotnames = []
  ci.slotflags = []
  ci.code = [
    IRStatement::Goto(label=99),
    IRStatement::Return(Some(test_ssa(42))),
  ]
  ci.ssavaluetypes = 2
  ci.ssaflags = [0U, 0U]
  let issues = validate_code_info(ci)
  assert_eq(issues.map(fn(i) { i.code }), ["invalid-label", "invalid-ssa"])
}
