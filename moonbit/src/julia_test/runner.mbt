///|
/// 测试运行器：逐条解释 toplevel 语句，处理赋值 / 函数定义 / @test / @testset。
fn Interp::run_test(self : Interp, call : @jl.SyntaxNode) -> Unit {
  let cs = children(call)
  if cs.length() < 2 {
    return
  }
  let label = cs[1:cs.length()].map(fn(n) { node_text(n) }).join(" ")
  let expr = cs[1]
  match self.eval(expr) {
    Ok(v) =>
      if rval_truthy(v) {
        self.passed += 1
      } else {
        self.failed += 1
        let ctx = if self.testset == "" {
          ""
        } else {
          " [" + self.testset + "]"
        }
        self.failures.push("@test failed: " + label + ctx)
      }
    Err(e) => {
      self.failed += 1
      self.failures.push(e)
    }
  }
}

///|
fn Interp::run_testset(self : Interp, call : @jl.SyntaxNode) -> Unit {
  let cs = children(call)
  if cs.length() < 2 {
    return
  }
  let mut body_idx = 1
  let mut name = ""
  let cs1k = cs[1].kind()
  if @jl.k_string == cs1k || @jl.k_string_2 == cs1k {
    name = node_text(cs[1])
    body_idx = 2
  }
  let prev = self.testset
  self.testset = if name == "" { prev } else { name }
  if body_idx < cs.length() {
    self.run_statements(cs[body_idx])
  }
  self.testset = prev
}

///|
fn Interp::run_function(self : Interp, n : @jl.SyntaxNode) -> Unit {
  let cs = children(n)
  if cs.length() < 2 {
    return
  }
  let sig = children(cs[0])
  if sig.length() < 1 {
    return
  }
  let name = node_text(sig[0])
  let params : Array[String] = []
  for i in 1..<sig.length() {
    params.push(node_text(sig[i]))
  }
  self.env.set(name, RFunc(name, params, cs[1]))
}

///|
fn Interp::run_assign(self : Interp, n : @jl.SyntaxNode) -> Unit {
  let cs = children(n)
  if cs.length() < 2 {
    return
  }
  let name = node_text(cs[0])
  match self.eval(cs[1]) {
    Ok(v) => self.env.set(name, v)
    Err(_) => ()
  }
}

///|
fn Interp::run_macrocall(self : Interp, n : @jl.SyntaxNode) -> Unit {
  let cs = children(n)
  if cs.length() < 1 {
    return
  }
  let mcs = children(cs[0])
  let name = if mcs.length() >= 1 {
    node_text(mcs[0])
  } else {
    node_text(cs[0])
  }
  if name == "test" {
    self.run_test(n)
  } else if name == "testset" {
    self.run_testset(n)
  }
}

///|
fn Interp::run_statements(self : Interp, n : @jl.SyntaxNode) -> Unit {
  let cs = children(n)
  for c in cs {
    let k = c.kind()
    if @jl.k_macrocall == k {
      self.run_macrocall(c)
    } else if @jl.k_function == k {
      self.run_function(c)
    } else if @jl.k_toplevel == k || @jl.k_block == k {
      self.run_statements(c)
    } else if @jl.k_if == k || @jl.k_for == k {
      ignore(self.eval(c))
    } else {
      let ccs = children(c)
      let is_assign = match c.val {
        Some("=") => true
        _ => @jl.k_sym_u3d == k
      }
      if is_assign && ccs.length() >= 2 {
        self.run_assign(c)
      } else {
        ignore(self.eval(c))
      }
    }
  }
}

///|
pub struct RunResult {
  passed : Int32
  failed : Int32
  failures : Array[String]
}

///|
pub fn run_source(source : String) -> RunResult {
  let tree = @jl.parse_all_syntax(source)
  let interp = Interp::new()
  interp.run_statements(tree)
  RunResult::{
    passed: interp.passed,
    failed: interp.failed,
    failures: interp.failures,
  }
}
