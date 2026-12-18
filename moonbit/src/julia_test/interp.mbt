///|
/// Julia 测试子集解释器 —— 证明「MoonBit AOT 直接执行测试」的可行性。
///
/// 不经过 Julia JIT，直接解释 Julia 测试子集的 AST。启动 ~20ms vs Julia ~7.5s。
/// 子集：整数/浮点/布尔/字符串、算术与比较、赋值、函数调用（内置 + 用户）、
/// if/else、for 循环、@test / @testset 断言。
pub enum RVal {
  RInt(Int64)
  RFloat(Double)
  RBool(Bool)
  RStr(String)
  RNothing
  RFunc(String, Array[String], @jl.SyntaxNode)
  RBuiltin(String)
  RRange(Int64, Int64)
}

///|
pub struct Interp {
  env : Map[String, RVal]
  mut passed : Int32
  mut failed : Int32
  failures : Array[String]
  mut testset : String
}

///|
fn Interp::new() -> Interp {
  Interp::{ env: Map([]), passed: 0, failed: 0, failures: [], testset: "", }
}

///|
pub fn RVal::to_string(self : RVal) -> String {
  match self {
    RInt(v) => v.to_string()
    RFloat(v) => v.to_string()
    RBool(v) => if v { "true" } else { "false" }
    RStr(v) => v
    RNothing => "nothing"
    RFunc(name, _, _) => "function " + name
    RBuiltin(name) => name
    RRange(a, b) => "\{a}:\{b}"
  }
}

///|
fn rval_truthy(v : RVal) -> Bool {
  match v {
    RBool(b) => b
    RNothing => false
    _ => true
  }
}

///|
fn rval_eq(a : RVal, b : RVal) -> Bool {
  match (a, b) {
    (RInt(x), RInt(y)) => x == y
    (RFloat(x), RFloat(y)) => x == y
    (RInt(x), RFloat(y)) => x.to_double() == y
    (RFloat(x), RInt(y)) => x == y.to_double()
    (RBool(x), RBool(y)) => x == y
    (RStr(x), RStr(y)) => x == y
    (RNothing, RNothing) => true
    _ => false
  }
}

///|
pub fn children(n : @jl.SyntaxNode) -> Array[@jl.SyntaxNode] {
  match n.children {
    Some(cs) => cs
    None => []
  }
}

///|
fn node_text(n : @jl.SyntaxNode) -> String {
  match n.val {
    Some(v) => v
    None => n.kind().name()
  }
}

///|
fn parse_i64(txt : String) -> Int64? {
  Some(@string.parse_int64(txt, radix=10)) catch {
    _ => None
  }
}

///|
fn parse_f64(txt : String) -> Double? {
  Some(@string.parse_double(txt)) catch {
    _ => None
  }
}

///|
fn is_call(n : @jl.SyntaxNode) -> Bool {
  let k = n.kind()
  @jl.k_call == k || @jl.k_dotcall == k
}

///|
/// 判断一个节点的文本是否为二元运算符。
/// Julia 里 == < > <= >= 等被解析成 Identifier（带 flag），不是 operator kind，
/// 所以要按文本判断。
fn is_op_text(n : @jl.SyntaxNode) -> Bool {
  if @jl.is_operator_kind(n.kind()) {
    return true
  }
  let t = node_text(n)
  t == "==" ||
  t == "!=" ||
  t == "<" ||
  t == "<=" ||
  t == ">" ||
  t == ">=" ||
  t == "===" ||
  t == "!==" ||
  t == "&&" ||
  t == "||" ||
  t == "+" ||
  t == "-" ||
  t == "*" ||
  t == "/" ||
  t == "%" ||
  t == "^" ||
  t == "\\" ||
  t == "//" ||
  t == "÷" ||
  t == ":" ||
  t == "in" ||
  t == "isa" ||
  t == "->"
}

///|
fn Interp::eval_atom(self : Interp, n : @jl.SyntaxNode) -> RVal? {
  let k = n.kind()
  if @jl.k_integer == k {
    match parse_i64(node_text(n)) {
      Some(v) => return Some(RInt(v))
      None => ()
    }
  }
  if @jl.k_float == k {
    match parse_f64(node_text(n)) {
      Some(v) => return Some(RFloat(v))
      None => ()
    }
  }
  if @jl.k_string == k || @jl.k_string_2 == k {
    let txt = node_text(n)
    let inner = if txt.length() >= 2 {
      txt[1:txt.length() - 1].to_owned()
    } else {
      txt
    }
    return Some(RStr(inner))
  }
  if @jl.k_identifier == k {
    let name = node_text(n)
    match self.env.get(name) {
      Some(v) => return Some(v)
      None => if is_known_builtin(name) { return Some(RBuiltin(name)) }
    }
  }
  None
}

///|
/// 解释器实际实现的内置函数白名单。未在此列出的名字一律视为未知，
/// 不再回退成返回 `nothing` 的“万能调用”。
fn is_known_builtin(name : String) -> Bool {
  name == "println" ||
  name == "print" ||
  name == "length" ||
  name == "abs" ||
  name == "sum"
}

///|
fn num_of(v : RVal) -> Double {
  match v {
    RInt(x) => x.to_double()
    RFloat(x) => x
    _ => 0.0
  }
}

///|
fn binary(op : String, a : RVal, b : RVal) -> RVal? {
  if op == "+" || op == "-" || op == "*" || op == "/" || op == "%" {
    match (a, b) {
      (RInt(x), RInt(y)) => {
        if op == "+" {
          return Some(RInt(x + y))
        }
        if op == "-" {
          return Some(RInt(x - y))
        }
        if op == "*" {
          return Some(RInt(x * y))
        }
        if op == "%" {
          return Some(RInt(x % y))
        }
        if y != 0L {
          return Some(RInt(x / y))
        }
        return None
      }
      _ => {
        let x = num_of(a)
        let y = num_of(b)
        if op == "+" {
          return Some(RFloat(x + y))
        }
        if op == "-" {
          return Some(RFloat(x - y))
        }
        if op == "*" {
          return Some(RFloat(x * y))
        }
        if op == "/" {
          return Some(RFloat(x / y))
        }
        return None
      }
    }
  }
  if op == "==" ||
    op == "!=" ||
    op == "<" ||
    op == "<=" ||
    op == ">" ||
    op == ">=" {
    let eq = rval_eq(a, b)
    if op == "==" {
      return Some(RBool(eq))
    }
    if op == "!=" {
      return Some(RBool(!eq))
    }
    let numbers = match (a, b) {
      (RInt(x), RInt(y)) => Some((x.to_double(), y.to_double()))
      (RFloat(x), RFloat(y)) => Some((x, y))
      (RInt(x), RFloat(y)) => Some((x.to_double(), y))
      (RFloat(x), RInt(y)) => Some((x, y.to_double()))
      _ => None
    }
    match numbers {
      Some((x, y)) => {
        if op == "<" {
          return Some(RBool(x < y))
        }
        if op == "<=" {
          return Some(RBool(x <= y))
        }
        if op == ">" {
          return Some(RBool(x > y))
        }
        if op == ">=" {
          return Some(RBool(x >= y))
        }
      }
      None => return None
    }
  }
  if op == ":" {
    match (a, b) {
      (RInt(x), RInt(y)) => return Some(RRange(x, y))
      _ => ()
    }
  }
  None
}

///|
fn Interp::call_builtin(
  _self : Interp,
  name : String,
  args : Array[RVal],
) -> Result[RVal, String] {
  if name == "println" || name == "print" {
    let parts = args.map(fn(v) { v.to_string() })
    println(parts.join(" "))
    return Ok(RNothing)
  }
  if name == "length" && args.length() >= 1 {
    match args[0] {
      RStr(s) => return Ok(RInt(s.length().to_int64()))
      RRange(a, b) => {
        let n = b - a + 1L
        return Ok(RInt(if n > 0L { n } else { 0L }))
      }
      _ => ()
    }
  }
  if name == "abs" && args.length() >= 1 {
    match args[0] {
      RInt(v) => return Ok(RInt(v.abs()))
      RFloat(v) => return Ok(RFloat(v.abs()))
      _ => ()
    }
  }
  if name == "sum" && args.length() >= 1 {
    match args[0] {
      RRange(a, b) => {
        let mut s = 0L
        let mut i = a
        while i <= b {
          s += i
          i += 1L
        }
        return Ok(RInt(s))
      }
      _ => ()
    }
  }
  Err("unsupported call to builtin \{name}")
}

///|
/// 求值任意节点。
pub fn Interp::eval(self : Interp, n : @jl.SyntaxNode) -> Result[RVal, String] {
  match self.eval_atom(n) {
    Some(v) => return Ok(v)
    None => ()
  }
  let cs = children(n)
  let k = n.kind()

  // 赋值：= lhs rhs（lhs 为标识符）
  if @jl.k_sym_u3d == k && cs.length() >= 2 {
    let name = node_text(cs[0])
    match self.eval(cs[1]) {
      Ok(v) => {
        self.env.set(name, v)
        return Ok(v)
      }
      Err(e) => return Err(e)
    }
  }

  if is_call(n) && cs.length() >= 1 {
    // 前缀调用：f(a, b)        children = [f, a, b]
    // 中缀调用：a + b / a == b  children = [a, +, b]（运算符在中间）
    let mut op = ""
    let arg_nodes : Array[@jl.SyntaxNode] = []
    let infix = cs.length() >= 3 && is_op_text(cs[1])
    if infix {
      op = node_text(cs[1])
      arg_nodes.push(cs[0])
      for i in 2..<cs.length() {
        arg_nodes.push(cs[i])
      }
    } else {
      op = node_text(cs[0])
      for i in 1..<cs.length() {
        arg_nodes.push(cs[i])
      }
    }
    let args : Array[RVal] = []
    for an in arg_nodes {
      match self.eval(an) {
        Ok(v) => args.push(v)
        Err(e) => return Err(e)
      }
    }
    if args.length() == 2 {
      match binary(op, args[0], args[1]) {
        Some(r) => return Ok(r)
        None => ()
      }
    }
    if op == "-" && args.length() == 1 {
      match args[0] {
        RInt(v) => return Ok(RInt(-v))
        RFloat(v) => return Ok(RFloat(-v))
        _ => ()
      }
    }
    match self.env.get(op) {
      Some(RFunc(_, params, body)) => {
        let saved : Array[(String, RVal?)] = []
        for i in 0..<params.length() {
          let p = params[i]
          saved.push((p, self.env.get(p)))
          if i < args.length() {
            self.env.set(p, args[i])
          }
        }
        let res = match self.eval_block_return(body) {
          Ok(v) => Ok(v)
          Err(e) => Err(e)
        }
        for (p, old) in saved {
          match old {
            Some(v) => self.env.set(p, v)
            None => ignore(self.env.remove(p))
          }
        }
        return res
      }
      Some(RBuiltin(bn)) => return self.call_builtin(bn, args)
      Some(_) => return Err("not callable: " + op)
      None => {
        if is_known_builtin(op) {
          return self.call_builtin(op, args)
        }
        if infix {
          return Err("unsupported operation: " + op)
        }
        return Err("unknown function: " + op)
      }
    }
  }

  if @jl.k_block == k || @jl.k_toplevel == k {
    return self.eval_block_return(n)
  }

  if @jl.k_if == k && cs.length() >= 2 {
    let cond = self.eval(cs[0])
    let truth = match cond {
      Ok(v) => rval_truthy(v)
      Err(e) => return Err(e)
    }
    if truth {
      return self.eval(cs[1])
    }
    if cs.length() >= 3 {
      return self.eval(cs[2])
    }
    return Ok(RNothing)
  }

  if @jl.k_for == k && cs.length() >= 2 {
    let iter = children(cs[0])
    let body = cs[1]
    if iter.length() >= 1 {
      let incon = children(iter[0])
      if incon.length() >= 2 {
        let vname = node_text(incon[0])
        match self.eval(incon[1]) {
          Ok(RRange(a, b)) => {
            let mut i = a
            while i <= b {
              self.env.set(vname, RInt(i))
              match self.eval(body) {
                Ok(_) => ()
                Err(e) => return Err(e)
              }
              i += 1L
            }
            return Ok(RNothing)
          }
          Ok(_) => return Err("unsupported for-loop iterator")
          Err(e) => return Err(e)
        }
      }
    }
    return Err("unsupported for-loop syntax")
  }

  Err("unsupported syntax: " + k.name())
}

///|
pub fn Interp::eval_block_return(
  self : Interp,
  n : @jl.SyntaxNode,
) -> Result[RVal, String] {
  let cs = children(n)
  let mut last = RNothing
  for c in cs {
    if @jl.k_return == c.kind() {
      let rcs = children(c)
      if rcs.length() >= 1 {
        match self.eval(rcs[0]) {
          Ok(v) => last = v
          Err(e) => return Err(e)
        }
      }
      return Ok(last)
    }
    match self.eval(c) {
      Ok(v) => last = v
      Err(e) => return Err(e)
    }
  }
  Ok(last)
}
