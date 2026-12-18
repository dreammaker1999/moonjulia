///|
/// image reader 的往返不变性：serialize → deserialize → serialize 必须恒等。
fn rt(v : @expr.Value) -> String {
  let text = @expr.serialize(v)
  match @expr.deserialize(text) {
    Ok(back) => {
      let again = @expr.serialize(back)
      if again != text {
        "ROUNDTRIP MISMATCH\n  orig: \{text}\n  back: \{again}"
      } else {
        "ok"
      }
    }
    Err(e) => "DESERIALIZE ERROR: \{e} for \{text}"
  }
}

///|
test "deserialize roundtrip scalars" {
  assert_eq(rt(@expr.Value::Int64(-42)), "ok")
  assert_eq(rt(@expr.Value::Int64(0)), "ok")
  assert_eq(rt(@expr.Value::Bool(true)), "ok")
  assert_eq(rt(@expr.Value::Bool(false)), "ok")
  assert_eq(rt(@expr.Value::Nothing), "ok")
  assert_eq(rt(@expr.Value::Str("hello \"world\"\n\t\u{01}")), "ok")
  assert_eq(rt(@expr.Value::Sym("plain")), "ok")
  assert_eq(rt(@expr.Value::Sym("weird sym!@#")), "ok")
  assert_eq(rt(@expr.Value::Int8(-3)), "ok")
  assert_eq(rt(@expr.Value::Int16(-300)), "ok")
  assert_eq(rt(@expr.Value::Int32(70000)), "ok")
  assert_eq(rt(@expr.Value::UInt8((255).to_byte())), "ok")
  assert_eq(rt(@expr.Value::UInt16(65535)), "ok")
  assert_eq(rt(@expr.Value::UInt32(4000000000U)), "ok")
  assert_eq(rt(@expr.Value::UInt64(18000000000000000000UL)), "ok")
  assert_eq(rt(@expr.Value::Float64(3.14)), "ok")
  assert_eq(rt(@expr.Value::Float64(-0.0)), "ok")
  assert_eq(rt(@expr.Value::Float64(1.0 / 0.0)), "ok")
  assert_eq(rt(@expr.Value::Float64(-1.0 / 0.0)), "ok")
  assert_eq(rt(@expr.Value::Float64(0.0 / 0.0)), "ok")
  assert_eq(rt(@expr.Value::Float32(2.5)), "ok")
  assert_eq(rt(@expr.Value::Float32(-0.0)), "ok")
  assert_eq(rt(@expr.Value::Float32(1.0 / 0.0)), "ok")
  assert_eq(rt(@expr.Value::Char(97U)), "ok")
  assert_eq(rt(@expr.Value::Char(0x1F600U)), "ok")
}

///|
test "deserialize roundtrip structural" {
  assert_eq(rt(@expr.Value::Line(line=7, file=@expr.Value::Sym("none"))), "ok")
  assert_eq(rt(@expr.Value::Quote(@expr.Value::Sym("x"))), "ok")
  assert_eq(rt(@expr.Value::Global(mod="Core", name="boot")), "ok")
  assert_eq(rt(@expr.Value::ParseError("bad\nstuff")), "ok")
  assert_eq(rt(@expr.Value::SSA(3)), "ok")
  assert_eq(rt(@expr.Value::Slot(9)), "ok")
  assert_eq(rt(@expr.Value::Arg(1)), "ok")
  assert_eq(rt(@expr.Value::Goto(12)), "ok")
  assert_eq(
    rt(@expr.Value::GotoIfNot(cond=@expr.Value::Bool(true), dest=5)),
    "ok",
  )
  assert_eq(rt(@expr.Value::Return(@expr.Value::Int64(1))), "ok")
  assert_eq(rt(@expr.Value::Unreachable), "ok")
  assert_eq(rt(@expr.Value::Newvar(@expr.Value::Slot(2))), "ok")
  assert_eq(rt(@expr.Value::Enter(catch_dest=4, scope=None)), "ok")
  assert_eq(
    rt(@expr.Value::Enter(catch_dest=4, scope=Some(@expr.Value::Sym("x")))),
    "ok",
  )
  assert_eq(rt(@expr.Value::Module(["Main", "Sub"])), "ok")
  assert_eq(rt(@expr.Value::Vector([])), "ok")
  assert_eq(
    rt(@expr.Value::Vector([@expr.Value::Int64(1), @expr.Value::Str("a")])),
    "ok",
  )
  assert_eq(
    rt(
      @expr.Value::CodeInfo({
        fields: [@expr.Value::Int64(1), @expr.Value::Unreachable],
      }),
    ),
    "ok",
  )
  assert_eq(
    rt(
      @expr.Value::DebugInfo({
        def: @expr.Value::Sym("f"),
        linetable: @expr.Value::Vector([]),
        edges: [],
        codelocs: "\u{01}\u{02}",
      }),
    ),
    "ok",
  )
  assert_eq(rt(@expr.Value::Opaque(ty="SomeType", repr="repr!(x)")), "ok")
  assert_eq(
    rt(
      @expr.Value::Tagged(
        ty="Int128",
        text="340282366920938463463374607431768211455",
      ),
    ),
    "ok",
  )
}

///|
test "deserialize roundtrip expr trees" {
  // (:toplevel {L 1 :none} (:"=" :x 1))
  let v : @expr.Value = @expr.Value::Expr(head="toplevel", args=[
    @expr.Value::Line(line=1, file=@expr.Value::Sym("none")),
    @expr.Value::Expr(head="=", args=[
      @expr.Value::Sym("x"),
      @expr.Value::Int64(1),
    ]),
  ])
  assert_eq(@expr.serialize(v), "(:toplevel {L 1 :none} (:\"=\" :x 1))")
  assert_eq(rt(v), "ok")
}

///|
test "deserialize rejects malformed input" {
  // 尾随内容
  match @expr.deserialize("( :a ) ( :b )") {
    Err(_) => ()
    Ok(_) => fail("expected error for trailing content")
  }
  // 未闭合
  match @expr.deserialize("( :a ") {
    Err(_) => ()
    Ok(_) => fail("expected error for unterminated expr")
  }
  // 非法标签内容
  match @expr.deserialize("{Float64 zz}") {
    Err(_) => ()
    Ok(_) => fail("expected error for bad hex")
  }
  // 空输入
  match @expr.deserialize("") {
    Err(_) => ()
    Ok(_) => fail("expected error for empty input")
  }
}

///|
test "deserialize known serialized forms" {
  // 直接反序列化手写文本，与 serialize 输出逐字一致
  match @expr.deserialize("(:toplevel {L 1 :none} (:\"=\" :x 1))") {
    Ok(v) =>
      assert_eq(@expr.serialize(v), "(:toplevel {L 1 :none} (:\"=\" :x 1))")
    Err(e) => fail(e)
  }
  match @expr.deserialize("{Float64 0x3ff0000000000000}") {
    Ok(@expr.Value::Float64(f)) => assert_eq(f, 1.0)
    Ok(_) => fail("expected Float64")
    Err(e) => fail(e)
  }
  match @expr.deserialize("{Char 0x00000061}") {
    Ok(@expr.Value::Char(c)) => assert_eq(c, 97U)
    Ok(_) => fail("expected Char")
    Err(e) => fail(e)
  }
}
