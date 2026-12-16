///|
/// 未推断 CodeInfo 的 ssaflags 目前只携带 lowering 的区间标记。
/// JuliaLowering 用 pair 表达式表示区间起点和终点：
///   $(Expr(:inbounds, true|false|:pop))
///   $(Expr(:inline, true|false))
fn compute_ssaflags(
  statements : Array[@julia_lowering.SyntaxTree],
) -> Array[UInt32] {
  let flags : Array[UInt32] = Array::make(statements.length(), 0)
  let mut inbounds_depth = 0
  for i, tree in statements {
    let mut flag : UInt32 = 0U
    if inbounds_depth > 0 {
      flag = flag | (1U << 0)
    }
    match lowering_meta_command(tree) {
      Some(("inbounds", action)) =>
        if action == "pop" {
          if inbounds_depth > 0 {
            inbounds_depth -= 1
          }
        } else if action == "true" || action == "on" {
          inbounds_depth += 1
        } else if action == "false" || action == "off" {
          inbounds_depth = 0
        }
      Some(("inline", action)) =>
        if action == "true" {
          flag = flag | (1U << 1)
        } else if action == "false" {
          flag = flag | (1U << 2)
        }
      _ => ()
    }
    flags[i] = flag
  }
  flags
}

///|
fn lowering_meta_command(
  tree : @julia_lowering.SyntaxTree,
) -> (String, String)? {
  let value = tree.value_option()
  if tree.head() == "expr" && !tree.children().is_empty() {
    let head = tree.children()[0]
    let name = if head.head() == "symbol" || head.head() == "syntaxsymbol" {
      trim_leading_colon(head.value_option())
    } else {
      ""
    }
    if name == "inbounds" || name == "inline" {
      let args = tree.children()
      if args.length() >= 2 {
        return Some((name, args[1].value_option()))
      }
    }
  } else if value.has_prefix("inbounds:") || value.has_prefix("inline:") {
    let parts = value.split(":").to_array()
    if parts.length() >= 2 {
      return Some((parts[0].to_string(), parts[1].to_string()))
    }
  }
  None
}

///|
fn statement_has_fcall(statement : IRStatement) -> Bool {
  match statement {
    IRStatement::Other(value) => value_is_fcall(value)
    _ => false
  }
}

///|
fn value_is_fcall(value : IRValue) -> Bool {
  match value {
    IRValue::Expr(expr) =>
      if expr.head == "=" && expr.args.length() >= 2 {
        value_is_fcall(expr.args[1])
      } else {
        expr.head == "foreigncall" ||
        expr.head == "foreignglobal" ||
        expr.head == "cfunction"
      }
    _ => false
  }
}

///|
fn statement_has_image_globalref(statement : IRStatement) -> Bool {
  match statement {
    IRStatement::Other(value) => value_is_image_globalref(value)
    _ => false
  }
}

///|
fn value_is_image_globalref(value : IRValue) -> Bool {
  match value {
    IRValue::Global(global) =>
      // jl_object_in_image 判断绑定对象是否分配在系统镜像中。编译器
      // 目前不加载运行时绑定地址；Core/Base 及其标准库模块属于镜像，
      // 用户 TestMod 与运行时新建模块不属于。
      global.module_name == "Core" ||
      global.module_name == "Base" ||
      global.module_name.has_prefix("Base.") ||
      global.module_name == "Compiler" ||
      global.module_name.has_prefix("Compiler.")
    IRValue::NestedCodeInfo(ci) => ci.code.any(statement_has_image_globalref)
    _ => false
  }
}
