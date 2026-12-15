///|
/// 以 JuliaLowering `print_ir` 的紧凑格式输出 toplevel thunk。
/// `method_filter` 非空时只打印名字匹配的 define_method 的 lambda。
pub fn print_ir(
  ir : LinearIR,
  module_name~ : String = "TestMod",
  method_filter~ : String = "",
) -> String {
  let selected = if method_filter.is_empty() {
    None
  } else {
    find_method_lambda(ir, method_filter)
  }
  match selected {
    Some(nested) => print_ir_indented(nested, module_name, "")
    None => print_ir_indented(ir, module_name, "")
  }
}

///|
/// Port of JuliaLowering `_find_method_lambda`: scan thunk statements for
/// `define_method` whose signature `svec` first argument (the self type)
/// mentions `name`, dereferencing SSA values through `ssa_assign` nodes.
fn find_method_lambda(ir : LinearIR, name : String) -> LinearIR? {
  for statement in ir.statements {
    if statement.head != "define_method" {
      continue
    }
    let children = statement.children()
    // [fname, sig, code] after lowering; Julia has [mod, fname, sig, lam].
    if children.length() != 3 {
      continue
    }
    let sig = deref_ssa(ir, children[1])
    let sig_children = sig.children()
    if sig.head != "call" || sig_children.length() < 2 {
      continue
    }
    let arg_types = deref_ssa(ir, sig_children[1])
    let arg_children = arg_types.children()
    if arg_types.head != "call" || arg_children.length() < 2 {
      continue
    }
    let self_type = deref_ssa(ir, arg_children[1])
    let text = print_atom(self_type, "TestMod")
    if text.contains(name) {
      match children[2].code_info {
        Some(nested) => return Some(nested)
        None => ()
      }
    }
  }
  None
}

///|
/// JuliaLowering's linear IR numbers statements from 1; `%N` refers directly
/// to statement N (there is no explicit assignment wrapper).
fn deref_ssa(ir : LinearIR, tree : SyntaxTree) -> SyntaxTree {
  if tree.head != "ssavalue" {
    return tree
  }
  let id = @string.parse_int(tree.value.unwrap_or("")) catch { _ => 0 }
  if id <= 0 || id > ir.statements.length() {
    return tree
  }
  deref_ssa(ir, ir.statements[id - 1])
}

///|
fn print_ir_indented(
  ir : LinearIR,
  module_name : String,
  indent : String,
) -> String {
  let lines : Array[String] = []
  if ir.code_info {
    lines.push(indent + "slots: [" + ir.slot_header + "]")
  }
  for i in 0..<ir.statements.length() {
    let statement = ir.statements[i]
    let number = (i + 1).to_string()
    let padding = " ".repeat(4 - number.length())
    match statement.head {
      "code_info" =>
        match statement.code_info {
          Some(nested) => {
            lines.push(indent + number + padding + "--- code_info")
            lines.push(print_ir_indented(nested, module_name, indent + "    "))
          }
          None =>
            lines.push(
              indent +
              number +
              padding +
              print_statement(statement, module_name),
            )
        }
      "define_method" =>
        match statement.children() {
          [fname, sig, code] => {
            let mut text = indent +
              number +
              padding +
              "(call core.define_method TestMod " +
              print_atom(fname, module_name) +
              " " +
              print_atom(sig, module_name)
            match code.code_info {
              Some(nested) =>
                text += "\n" +
                  indent +
                  "    --- code_info\n" +
                  print_ir_indented(nested, module_name, indent + "    ")
              None => text += " " + print_atom(code, module_name) + ")"
            }
            lines.push(text)
          }
          _ =>
            lines.push(
              indent +
              number +
              padding +
              print_statement(statement, module_name),
            )
        }
      _ =>
        lines.push(
          indent + number + padding + print_statement(statement, module_name),
        )
    }
  }
  lines.join("\n")
}

///|
fn print_statement(tree : SyntaxTree, module_name : String) -> String {
  match tree.head {
    "ssa_assign" =>
      match tree.children {
        Some(children) if children.length() == 1 =>
          print_atom(children[0], module_name)
        _ => print_atom(tree, module_name)
      }
    _ => print_atom(tree, module_name)
  }
}

///|
fn print_atom(tree : SyntaxTree, module_name : String) -> String {
  match tree.head {
    "value"
    | "symbol"
    | "syntaxsymbol"
    | "globalref"
    | "top"
    | "core"
    | "nothing"
    | "ssavalue"
    | "static_parameter"
    | "latestworld"
    | "sourcelocation"
    | "slot" => print_leaf(tree, module_name)
    "=" =>
      match tree.children() {
        [lhs, rhs] =>
          "(= " +
          print_atom(lhs, module_name) +
          " " +
          print_atom(rhs, module_name) +
          ")"
        _ => "(=)"
      }
    "return" => "(return " + print_first_child(tree, module_name) + ")"
    "newvar" => "(newvar " + print_first_child(tree, module_name) + ")"
    "leave" => {
      let parts = ["leave"]
      for child in tree.children() {
        parts.push(print_atom(child, module_name))
      }
      "(" + parts.join(" ") + ")"
    }
    "pop_exception" =>
      "(pop_exception " + print_first_child(tree, module_name) + ")"
    "enter" => {
      let parts = [
        "enter",
        "label" + subscript(print_optional_value(tree.value)),
      ]
      for child in tree.children() {
        parts.push(print_atom(child, module_name))
      }
      "(" + parts.join(" ") + ")"
    }
    "the_exception" => "(the_exception)"
    "meta" => {
      let parts = ["meta"]
      for child in tree.children() {
        parts.push(print_atom(child, module_name))
      }
      "(" + parts.join(" ") + ")"
    }
    "call" => {
      let mut head = "call"
      let children = tree.children()
      let mut start_index = 0
      if children.length() > 0 &&
        children[0].head == "globalref" &&
        children[0].value.unwrap_or("") == "Core.svec" {
        head = "call Core.svec"
        start_index = 1
      }
      let parts = [head]
      for child in children[start_index:] {
        if child.head == "code_info" {
          parts.push("--- code_info")
        } else {
          parts.push(print_atom(child, module_name))
        }
      }
      "(" + parts.join(" ") + ")"
    }
    "new_opaque_closure" => {
      let children = tree.children()
      let parts = ["new_opaque_closure"]
      for child in children {
        if child.head == "opaque_closure_method" {
          parts.push(print_opaque_method(child, module_name))
        } else {
          parts.push(print_atom(child, module_name))
        }
      }
      "(" + parts.join(" ") + ")"
    }
    "inert" =>
      if tree.children().is_empty() {
        "(inert " + print_optional_value(tree.value) + ")"
      } else {
        let parts = ["inert"]
        for child in tree.children() {
          parts.push(print_atom(child, module_name))
        }
        "(" + parts.join(" ") + ")"
      }
    "goto" =>
      if tree.children().is_empty() {
        "(goto label" + subscript(print_optional_value(tree.value)) + ")"
      } else {
        "(goto " + print_first_child(tree, module_name) + ")"
      }
    "gotoifnot" =>
      "(gotoifnot " +
      print_first_child(tree, module_name) +
      " label" +
      subscript(print_optional_value(tree.value)) +
      ")"
    "label" => "label" + subscript(print_optional_value(tree.value))
    "captured_local" =>
      "(captured_local " + print_optional_value(tree.value) + ")"
    _ => {
      let parts = [tree.head]
      for child in tree.children() {
        parts.push(print_atom(child, module_name))
      }
      "(" + parts.join(" ") + ")"
    }
  }
}

///|
/// opaque closure 打印为单行 `(opaque_closure_method core.nothing n va
/// SourceLocation:L (code_info Slots (block ...)))`。
fn print_opaque_method(tree : SyntaxTree, module_name : String) -> String {
  let children = tree.children()
  let parts = ["opaque_closure_method"]
  for i in 0..<children.length() {
    let child = children[i]
    if child.head == "opaque_code_info" {
      match child.code_info {
        Some(ir) => parts.push(print_opaque_slots(ir, module_name))
        None => parts.push("(code_info Slots)")
      }
    } else {
      parts.push(print_atom(child, module_name))
    }
  }
  "(" + parts.join(" ") + ")"
}

///|
fn print_opaque_slots(ir : LinearIR, module_name : String) -> String {
  let parts : Array[String] = []
  for statement in ir.statements {
    parts.push(print_statement(statement, module_name))
  }
  "(code_info Slots (block " + parts.join(" ") + "))"
}

///|
fn print_leaf(tree : SyntaxTree, module_name : String) -> String {
  let value = tree.value.unwrap_or("")
  match tree.head {
    "globalref" =>
      if value.has_prefix("Base.") ||
        value.has_prefix("Core.") ||
        value.has_prefix("JuliaLowering.") ||
        value.has_prefix("Main.JuliaLowering.") ||
        value.has_prefix("Main.Base.") ||
        value.has_prefix("top.") {
        value
      } else {
        module_name + "." + value
      }
    "top" =>
      if value == "Dict{Symbol, Any}" ||
        value == "Pair" ||
        value == "Pair{Symbol, Any}" ||
        value == "Dict" {
        value
      } else {
        "top." + value
      }
    "core" => "core." + value
    "symbol" => if value.has_prefix(":") { value } else { ":" + value }
    "syntaxunquote" =>
      "(syntaxunquote " + print_first_child(tree, module_name) + ")"
    "syntaxsymbol" => print_optional_value(tree.value)
    "syntaxinert" =>
      "(syntaxinert " + print_first_child(tree, module_name) + ")"
    "nothing" => "core.nothing"
    "latestworld" => "latestworld"
    "sourcelocation" => "SourceLocation:" + value
    "static_parameter" => "static_parameter" + subscript(value)
    "static_eval" =>
      "(static_eval " + print_first_child(tree, module_name) + ")"
    "foreignsymbol" =>
      "(foreignsymbol " + print_first_child(tree, module_name) + ")"
    "ssavalue" => "%" + subscript(value)
    "slot" =>
      match value.split("/").to_array() {
        [id, name] => "slot" + subscript(id.to_string()) + "/" + name.to_owned()
        _ => value
      }
    _ => value
  }
}

///|
fn print_first_child(tree : SyntaxTree, module_name : String) -> String {
  let children = tree.children()
  match children.get(0) {
    Some(child) => print_atom(child, module_name)
    None => "core.nothing"
  }
}

///|
fn print_optional_value(value : String?) -> String {
  value.unwrap_or("")
}

///|
fn subscript(text : String) -> String {
  let out = StringBuilder()
  for c in text {
    match c {
      '0' => out.write_string("₀")
      '1' => out.write_string("₁")
      '2' => out.write_string("₂")
      '3' => out.write_string("₃")
      '4' => out.write_string("₄")
      '5' => out.write_string("₅")
      '6' => out.write_string("₆")
      '7' => out.write_string("₇")
      '8' => out.write_string("₈")
      '9' => out.write_string("₉")
      _ => out.write_char(c)
    }
  }
  out.to_string()
}
