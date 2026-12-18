///|
fn llvm_for_source(source : String) -> Result[String, String] {
  let value = match
    @julia_lowering.parse_source_value(source, version=(1, 15)) {
    Some(value) => value
    None => return Err("parse")
  }
  let lowered = @julia_lowering.lower_expr_with_source_info(
    value,
    source,
    flisp_compat=false,
  )
  let children : Array[@julia_lowering.LinearIR] = []
  for statement in lowered.statements() {
    for child in collect_llvm_test_codeinfos(statement) {
      children.push(child)
    }
  }
  if children.length() != 1 {
    return Err("expected one method")
  }
  let ci = @julia_compiler.code_info_from_linear(children[0])
  let cfg = @julia_compiler.compute_cfg(ci)
  let inference = @julia_compiler.infer_code_info_with_arguments(ci, cfg, [
    @julia_compiler.IRType::Int64,
    @julia_compiler.IRType::Int64,
  ])
  let ir = match
    @julia_compiler.convert_slot_to_ssa_with_inference(ci, cfg, Some(inference)) {
    Some(ir) => ir
    None => return Err("IRCode")
  }
  @julia_compiler.ircode_to_llvm(ir, function_name="test")
}

///|
fn collect_llvm_test_codeinfos(
  tree : @julia_lowering.SyntaxTree,
) -> Array[@julia_lowering.LinearIR] {
  let result : Array[@julia_lowering.LinearIR] = []
  fn visit(node : @julia_lowering.SyntaxTree) -> Unit {
    match node.code_info_value() {
      Some(ir) => {
        result.push(ir)
        return
      }
      None => ()
    }
    for child in node.children() {
      visit(child)
    }
  }
  visit(tree)
  result
}

///|
test "LLVM scalar arithmetic uses argument and SSA values" {
  let source = "function add(x::Int64, y::Int64)\n x + y * 2\nend\n"
  let llvm = llvm_for_source(source).unwrap()
  assert_true(llvm.contains("define i64 @test(i64 %arg0, i64 %arg1)"))
  assert_true(llvm.contains("mul i64 %arg1, 2"))
  assert_true(llvm.contains("add i64 %arg0"))
  assert_true(llvm.contains("ret i64 %s"))
}

///|
test "LLVM branch lowers comparison and mapped CFG targets" {
  let source = "function select_value(x::Int64)\n if x > 0\n x + 1\n else\n x - 1\n end\nend\n"
  let llvm = llvm_for_source(source).unwrap()
  assert_true(llvm.contains("icmp sgt i64"))
  assert_true(llvm.contains("br i1"))
  let labels = llvm.split("\n").filter(fn(line) { line.has_prefix("bb") })
  assert_eq(labels.count(), 3)
  assert_true(llvm.contains("ret i64"))
}

///|
test "LLVM rejects unsupported dynamic calls explicitly" {
  let source = "function show_value(x::Int64)\n println(x)\nend\n"
  let result = llvm_for_source(source)
  match result {
    Err(message) => assert_true(message.contains("unsupported runtime call"))
    Ok(_) => fail("dynamic call must not be presented as supported LLVM")
  }
}
