///|
fn global_ref(name : String) -> @julia_compiler.IRValue {
  @julia_compiler.IRValue::Global(@julia_compiler.GlobalRef::{
    module_name: "Core",
    name,
  })
}

///|
test "infer literal assignment typeassert and conservative calls" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x"]
  ci.slotflags = [0, 8]
  ci.nargs = 2
  ci.code = [
    test_assign(
      2,
      @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("typeassert"),
          @julia_compiler.IRValue::Slot({ id: 2, }),
          global_ref("String"),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 2, })),
    ),
  ]
  ci.ssavaluetypes = 3
  let cfg = @julia_compiler.compute_cfg(ci)
  let result = @julia_compiler.infer_code_info_with_arguments(ci, cfg, [
    @julia_compiler.IRType::Int64,
  ])
  assert_eq(result.slot_type(2), @julia_compiler.IRType::Const("1", "Int64"))
  assert_eq(result.storage_type(2), @julia_compiler.IRType::Int64)
  assert_eq(result.ssa_type(2), @julia_compiler.IRType::String)
  assert_eq(result.return_type(), @julia_compiler.IRType::String)

  let unknown = @julia_compiler.CodeInfo::new("Main")
  unknown.slotnames = ["#self#", "x"]
  unknown.nargs = 2
  unknown.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [global_ref("unknown"), @julia_compiler.IRValue::Slot({ id: 2, })],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  ]
  unknown.ssavaluetypes = 2
  let unknown_result = @julia_compiler.infer_code_info(
    unknown,
    @julia_compiler.compute_cfg(unknown),
  )
  assert_eq(unknown_result.ssa_type(1), @julia_compiler.IRType::Any)
  assert_eq(unknown_result.return_type(), @julia_compiler.IRType::Any)
}

///|
test "infer joins return types across branches" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "cond"]
  ci.nargs = 2
  ci.code = [
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::Slot({ id: 2, }),
      dest=4,
    ),
    @julia_compiler.IRStatement::Return(
      Some(
        @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
      ),
    ),
    @julia_compiler.IRStatement::Goto(label=5),
    @julia_compiler.IRStatement::Return(
      Some(
        @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::String("s")),
      ),
    ),
    @julia_compiler.IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 5
  let result = @julia_compiler.infer_code_info(
    ci,
    @julia_compiler.compute_cfg(ci),
  )
  assert_eq(
    result.return_type(),
    @julia_compiler.IRType::Union([
      @julia_compiler.IRType::Int64,
      @julia_compiler.IRType::String,
    ]),
  )
  assert_true(result.iterations() >= 1)
}

///|
test "infer unit range and iterate tuple types" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "n"]
  ci.nargs = 2
  ci.code = [
    @julia_compiler.IRStatement::Other(global_ref(":")),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          @julia_compiler.IRValue::SSA({ id: 1, }),
          @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
          @julia_compiler.IRValue::Slot({ id: 2, }),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [global_ref("iterate"), @julia_compiler.IRValue::SSA({ id: 2, })],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 3, })),
    ),
  ]
  ci.ssavaluetypes = 4
  let result = @julia_compiler.infer_code_info_with_arguments(
    ci,
    @julia_compiler.compute_cfg(ci),
    [@julia_compiler.IRType::Int64],
  )
  assert_eq(
    result.ssa_type(2),
    @julia_compiler.IRType::UnitRange(@julia_compiler.IRType::Int64),
  )
  assert_eq(
    result.ssa_type(3),
    @julia_compiler.IRType::Union([
      @julia_compiler.IRType::Nothing,
      @julia_compiler.IRType::Tuple([
        @julia_compiler.IRType::Int64,
        @julia_compiler.IRType::Int64,
      ]),
    ]),
  )
}

///|
test "infer nothing refinement through slot alias and not_int" {
  let ci = @julia_compiler.CodeInfo::new("Main")
  ci.slotnames = ["#self#", "x"]
  ci.nargs = 2
  let tuple = @julia_compiler.IRType::Tuple([
    @julia_compiler.IRType::Int64,
    @julia_compiler.IRType::Int64,
  ])
  let iterate = @julia_compiler.IRType::Union([
    @julia_compiler.IRType::Nothing,
    tuple,
  ])
  ci.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Slot({ id: 2, }),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("==="),
          @julia_compiler.IRValue::SSA({ id: 1, }),
          @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Nothing),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [global_ref("not_int"), @julia_compiler.IRValue::SSA({ id: 2, })],
      }),
    ),
    @julia_compiler.IRStatement::GotoIfNot(
      cond=@julia_compiler.IRValue::SSA({ id: 3, }),
      dest=6,
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::Slot({ id: 2, })),
    ),
    @julia_compiler.IRStatement::Return(None),
  ]
  ci.ssavaluetypes = 6
  let result = @julia_compiler.infer_code_info_with_arguments(
    ci,
    @julia_compiler.compute_cfg(ci),
    [iterate],
  )
  assert_eq(result.block_input_type(2, 2), Some(tuple))
}

///|
test "infer user call through method environment" {
  let g = @julia_compiler.CodeInfo::new("Main")
  g.slotnames = ["#self#", "x"]
  g.nargs = 2
  g.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("unknown_builtin"),
          @julia_compiler.IRValue::Slot({ id: 2, }),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  ]
  g.ssavaluetypes = 2
  let f = @julia_compiler.CodeInfo::new("Main")
  f.slotnames = ["#self#", "x"]
  f.nargs = 2
  f.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [global_ref("g"), @julia_compiler.IRValue::Slot({ id: 2, })],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  ]
  f.ssavaluetypes = 2
  let env = @julia_compiler.MethodEnvironment::new()
  env.register("g", g)
  let result = @julia_compiler.infer_code_info_with_environment(
    f,
    @julia_compiler.compute_cfg(f),
    [@julia_compiler.IRType::Int64],
    env,
  )
  assert_eq(result.return_type(), @julia_compiler.IRType::Any)

  let arithmetic = @julia_compiler.CodeInfo::new("Main")
  arithmetic.slotnames = ["#self#", "x"]
  arithmetic.nargs = 2
  arithmetic.code = [
    @julia_compiler.IRStatement::Other(
      @julia_compiler.IRValue::Expr(@julia_compiler.IRExpr::{
        head: "call",
        args: [
          global_ref("+"),
          @julia_compiler.IRValue::Slot({ id: 2, }),
          @julia_compiler.IRValue::Literal(@julia_compiler.IRLiteral::Int64(1)),
        ],
      }),
    ),
    @julia_compiler.IRStatement::Return(
      Some(@julia_compiler.IRValue::SSA({ id: 1, })),
    ),
  ]
  arithmetic.ssavaluetypes = 2
  let env2 = @julia_compiler.MethodEnvironment::new()
  env2.register("g", arithmetic)
  let result2 = @julia_compiler.infer_code_info_with_environment(
    f,
    @julia_compiler.compute_cfg(f),
    [@julia_compiler.IRType::Int64],
    env2,
  )
  assert_eq(result2.return_type(), @julia_compiler.IRType::Int64)
}
