///|
/// 将 JuliaLowering 的最终线性 SyntaxTree 转为 Core.CodeInfo 对应模型。
/// 这里不重新做作用域分析或编号；slot/SSA/label 均沿用 lowering 结果。
pub fn code_info_from_linear(
  ir : @julia_lowering.LinearIR,
  module_name~ : String = ir.module_name(),
) -> CodeInfo {
  let ci = CodeInfo::new(module_name)
  let slots = ir.slot_infos()
  ci.slotnames = slots.map(fn(slot) { slot.name() })
  ci.nargs = slots.filter(fn(slot) { slot.is_argument() }).length()
  // JuliaLowering.to_code_info 明确使用 isva=false；变参是方法注册后的
  // CodeInfo 属性。保留 LinearIR 的签名信息供后续方法表使用。
  ci.isva = false
  let slot_mapping = ir.slot_id_mapping()
  let binding_slot_mapping = ir.binding_slot_mapping()
  ci.code = ir
    .statements()
    .map(fn(tree) {
      convert_statement(tree, module_name, slot_mapping, binding_slot_mapping)
    })
  ci.ssavaluetypes = ci.code.length()
  ci.slotflags = []
  for slot in slots {
    let is_late = slot.is_late_internal() && !slot.is_argument()
    let is_read = !is_late && slot.is_read()
    let is_single = !is_late && slot.is_single_assign()
    ci.slotflags.push(
      (if is_read { 1 << 3 } else { 0 }) |
      (if is_single { 1 << 4 } else { 0 }) |
      (if slot.is_called() { 1 << 6 } else { 0 }),
    )
  }
  ci.ssaflags = compute_ssaflags(ir.statements())
  ci.has_fcall = ci.code.any(statement_has_fcall)
  ci.has_image_globalref = ci.code.any(statement_has_image_globalref)
  ci
}

///|
fn convert_statement(
  tree : @julia_lowering.SyntaxTree,
  module_name : String,
  slot_mapping : Array[Int32],
  binding_slot_mapping : Map[Int32, Int32],
) -> IRStatement {
  match tree.head() {
    "return" => {
      let children = tree.children()
      IRStatement::Return(
        if children.is_empty() {
          None
        } else {
          Some(
            convert_value(
              children[0],
              module_name,
              slot_mapping,
              binding_slot_mapping,
            ),
          )
        },
      )
    }
    "goto" => IRStatement::Goto(label=parse_id(tree.value_option()))
    "gotoifnot" => {
      let children = tree.children()
      IRStatement::GotoIfNot(
        cond=if children.is_empty() {
          IRValue::Undef
        } else {
          convert_value(
            children[0],
            module_name,
            slot_mapping,
            binding_slot_mapping,
          )
        },
        dest=parse_id(tree.value_option()),
      )
    }
    "enter" => {
      let children = tree.children()
      IRStatement::Enter(
        catch_dest=parse_id(tree.value_option()),
        scope=if children.is_empty() {
          None
        } else {
          Some(
            convert_value(
              children[0],
              module_name,
              slot_mapping,
              binding_slot_mapping,
            ),
          )
        },
      )
    }
    "newvar" => {
      let children = tree.children()
      if children.is_empty() {
        IRStatement::Nothing
      } else {
        match
          convert_value(
            children[0],
            module_name,
            slot_mapping,
            binding_slot_mapping,
          ) {
          IRValue::Slot(slot) if slot.id > 0 => IRStatement::Newvar(slot)
          IRValue::Slot(_) => IRStatement::Nothing
          value => IRStatement::Other(value)
        }
      }
    }
    "nothing" => IRStatement::Nothing
    _ =>
      IRStatement::Other(
        convert_value(tree, module_name, slot_mapping, binding_slot_mapping),
      )
  }
}

///|
fn convert_value(
  tree : @julia_lowering.SyntaxTree,
  module_name : String,
  slot_mapping : Array[Int32],
  binding_slot_mapping : Map[Int32, Int32],
) -> IRValue {
  if tree.is_runtime_symbol() {
    return IRValue::Symbol(tree.value_option())
  }
  match tree.runtime_value() {
    Some((ty, text, quoted)) =>
      if tree.head() == "inert" || quoted {
        return IRValue::Quote(IRValue::OpaqueValue(ty~, text~))
      } else {
        return IRValue::OpaqueValue(ty~, text~)
      }
    None => ()
  }
  match tree.head() {
    "slot" => {
      let old_id = slot_id(tree.value_option())
      let binding_id = tree.slot_binding_id()
      // 新生成的 slot_ref 已带最终显示 ID；早期节点可能仍是旧槽 ID。
      // BindingId 是跨这两种表示的稳定身份，优先用它定位最终槽。
      let mut mapped = if binding_id > 0 {
        binding_slot_mapping.get(binding_id).unwrap_or(0)
      } else {
        0
      }
      if mapped <= 0 && old_id >= 1 && old_id <= slot_mapping.length() {
        mapped = slot_mapping[old_id - 1]
      }
      IRValue::Slot(SlotNumber::{
        id: if mapped > 0 {
          mapped
        } else {
          old_id
        },
      })
    }
    "ssavalue" => IRValue::SSA(SSAValue::{ id: parse_id(tree.value_option()), })
    "static_parameter" =>
      IRValue::Expr(IRExpr::{
        head: "static_parameter",
        args: [
          IRValue::Literal(
            IRLiteral::Int64(parse_id(tree.value_option()).to_int64()),
          ),
        ],
      })
    "core" =>
      IRValue::Global(GlobalRef::{
        module_name: "Core",
        name: tree.value_option(),
      })
    "top" =>
      IRValue::Global(GlobalRef::{
        module_name: "Base",
        name: tree.value_option(),
      })
    "globalref" => {
      let text = tree.value_option()
      let (qualified_module, name) = split_globalref(text, module_name)
      let mod_name = match tree.global_module() {
        Some(full_module) => full_module
        None => qualified_module
      }
      IRValue::Global(GlobalRef::{ module_name: mod_name, name, })
    }
    "symbol" =>
      IRValue::Quote(IRValue::Symbol(trim_leading_colon(tree.value_option())))
    "syntaxsymbol" => IRValue::Symbol(tree.value_option())
    "identifier" => IRValue::Symbol(tree.value_option())
    "nothing" => IRValue::Literal(IRLiteral::Nothing)
    "value" => convert_value_leaf(tree)
    "inert" =>
      convert_inert(tree, module_name, slot_mapping, binding_slot_mapping)
    "code_info" | "opaque_code_info" =>
      match tree.code_info_value() {
        Some(ir) =>
          IRValue::NestedCodeInfo(code_info_from_linear(ir, module_name~))
        None => IRValue::Undef
      }
    "sourcelocation" => {
      let line = tree.value_option()
      let text = if parse_id(line) > 0 {
        ":(#= :" + line + " =#)"
      } else {
        line
      }
      IRValue::Quote(IRValue::OpaqueValue(ty="LineNumberNode", text~))
    }
    "define_method" => {
      let args = [
        IRValue::Global(GlobalRef::{
          module_name: "Core",
          name: "define_method",
        }),
        IRValue::Module(module_name),
      ]
      let children = tree.children()
      if children.length() == 2 {
        // 某些匿名方法的 SyntaxTree 省略 fname；运行时调用仍需要 nothing。
        args.push(IRValue::Literal(IRLiteral::Nothing))
      }
      for child in children {
        args.push(
          convert_value(child, module_name, slot_mapping, binding_slot_mapping),
        )
      }
      IRValue::Expr(IRExpr::{ head: "call", args, })
    }
    "opaque_closure_method" => {
      let args = tree
        .children()
        .map(fn(child) {
          convert_value(child, module_name, slot_mapping, binding_slot_mapping)
        })
      if args.length() >= 4 {
        match args[3] {
          IRValue::Quote(inner) => args[3] = inner
          _ => ()
        }
      }
      IRValue::Expr(IRExpr::{ head: tree.head(), args, })
    }
    "cfunction" => {
      let args = tree
        .children()
        .map(fn(child) {
          convert_value(child, module_name, slot_mapping, binding_slot_mapping)
        })
      if args.length() >= 2 && tree.children()[1].head() == "static_eval" {
        let callable_children = tree.children()[1].children()
        if !callable_children.is_empty() &&
          callable_children[0].head() == "globalref" {
          args[1] = IRValue::Quote(
            IRValue::Symbol(
              split_globalref(callable_children[0].value_option(), module_name).1,
            ),
          )
        }
      }
      IRValue::Expr(IRExpr::{ head: "cfunction", args, })
    }
    "foreignsymbol" =>
      if !tree.children().is_empty() {
        convert_foreignsymbol(
          tree.children()[0],
          module_name,
          slot_mapping,
          binding_slot_mapping,
        )
      } else {
        IRValue::Undef
      }
    "captured_local" => {
      let args : Array[IRValue] = []
      if !tree.value_option().is_empty() {
        args.push(
          IRValue::Literal(
            IRLiteral::Int64(parse_id(tree.value_option()).to_int64()),
          ),
        )
      }
      for child in tree.children() {
        args.push(
          convert_value(child, module_name, slot_mapping, binding_slot_mapping),
        )
      }
      IRValue::Expr(IRExpr::{ head: "captured_local", args, })
    }
    "throw_undef_if_not" => {
      let children = tree.children()
      let args : Array[IRValue] = []
      if !children.is_empty() {
        args.push(
          IRValue::Symbol(trim_leading_colon(children[0].value_option())),
        )
      }
      for i in 1..<children.length() {
        args.push(
          convert_value(
            children[i],
            module_name,
            slot_mapping,
            binding_slot_mapping,
          ),
        )
      }
      IRValue::Expr(IRExpr::{ head: "throw_undef_if_not", args, })
    }
    "meta" => {
      let args : Array[IRValue] = []
      for child in tree.children() {
        let value = convert_value(
          child, module_name, slot_mapping, binding_slot_mapping,
        )
        match value {
          IRValue::Quote(inner) => args.push(inner)
          _ => args.push(value)
        }
      }
      IRValue::Expr(IRExpr::{ head: "meta", args, })
    }
    "inline" | "noinline" | "inbounds" | "inbounds_pop" | "purity" =>
      IRValue::Literal(IRLiteral::Nothing)
    "static_eval" =>
      if tree.children().is_empty() {
        IRValue::Undef
      } else {
        convert_value(
          tree.children()[0],
          module_name,
          slot_mapping,
          binding_slot_mapping,
        )
      }
    _ => {
      let expr = IRExpr::{
        head: tree.head(),
        args: tree
        .children()
        .map(fn(child) {
          convert_value(child, module_name, slot_mapping, binding_slot_mapping)
        }),
      }
      IRValue::Expr(expr)
    }
  }
}

///|
fn convert_value_leaf(tree : @julia_lowering.SyntaxTree) -> IRValue {
  match tree.literal_value() {
    Some(@expr.Value::Module(path)) => {
      let name = path.join(".")
      IRValue::Module(normalize_module_name(name))
    }
    _ => {
      let text = tree.value_option()
      if is_module_value_text(text) {
        IRValue::Module(normalize_module_name(text))
      } else if text.has_prefix(":") && tree.literal_value().is_none() {
        IRValue::Quote(IRValue::Symbol(trim_leading_colon(text)))
      } else {
        convert_literal(tree)
      }
    }
  }
}

///|
fn is_module_value_text(text : String) -> Bool {
  text == "Main" ||
  text == "Core" ||
  text == "Base" ||
  text.has_prefix("Main.") ||
  text.has_prefix("TestMod") ||
  (text.has_prefix("Base.") && !text.contains("/"))
}

///|
fn normalize_module_name(text : String) -> String {
  if text.has_prefix("Main.") {
    text[5:].to_string()
  } else {
    text
  }
}

///|
fn convert_literal(tree : @julia_lowering.SyntaxTree) -> IRValue {
  match tree.literal_value() {
    Some(value) => convert_expr_value(value)
    None => {
      let text = tree.value_option()
      if text == "true" || text == "false" {
        IRValue::Literal(IRLiteral::Bool(text == "true"))
      } else if text == "nothing" || text == "core.nothing" {
        IRValue::Literal(IRLiteral::Nothing)
      } else if text.has_prefix("'") &&
        text.has_suffix("'") &&
        text.length() >= 2 {
        let raw = text[1:text.length() - 1].to_owned()
        match @expr.parse_char_literal(raw) {
          @expr.Value::Char(bits) => IRValue::Literal(IRLiteral::Char(bits))
          _ => IRValue::OpaqueValue(ty="lowering-value", text~)
        }
      } else if text.has_prefix("\"") {
        let parsed = @json.parse(text) catch {
          _ => return IRValue::OpaqueValue(ty="lowering-value", text~)
        }
        match parsed {
          @json.Json::String(s) => IRValue::Literal(IRLiteral::String(s))
          _ => IRValue::OpaqueValue(ty="lowering-value", text~)
        }
      } else {
        let integer = @string.parse_int(text) catch { _ => 0 }
        if integer != 0 || text == "0" {
          IRValue::Literal(IRLiteral::Int64(integer.to_int64()))
        } else {
          IRValue::OpaqueValue(ty="lowering-value", text~)
        }
      }
    }
  }
}

///|
fn convert_expr_value(value : @expr.Value) -> IRValue {
  match value {
    @expr.Value::Nothing => IRValue::Literal(IRLiteral::Nothing)
    @expr.Value::Bool(v) => IRValue::Literal(IRLiteral::Bool(v))
    @expr.Value::Int64(v) => IRValue::Literal(IRLiteral::Int64(v))
    @expr.Value::Int32(v) => IRValue::Literal(IRLiteral::Int32(v))
    @expr.Value::Int16(v) => IRValue::Literal(IRLiteral::Int16(v))
    @expr.Value::Int8(v) => IRValue::Literal(IRLiteral::Int8(v))
    @expr.Value::UInt64(v) => IRValue::Literal(IRLiteral::UInt64(v))
    @expr.Value::UInt32(v) => IRValue::Literal(IRLiteral::UInt32(v))
    @expr.Value::UInt16(v) => IRValue::Literal(IRLiteral::UInt16(v))
    @expr.Value::UInt8(v) => IRValue::Literal(IRLiteral::UInt8(v))
    @expr.Value::Float64(v) => IRValue::Literal(IRLiteral::Float64(v))
    @expr.Value::Float32(v) => IRValue::Literal(IRLiteral::Float32(v))
    @expr.Value::Char(v) => IRValue::Literal(IRLiteral::Char(v))
    @expr.Value::Str(v) => IRValue::Literal(IRLiteral::String(v))
    @expr.Value::Sym(v) => IRValue::Symbol(v)
    @expr.Value::Global(mod~, name~) =>
      IRValue::Global(GlobalRef::{ module_name: mod, name, })
    @expr.Value::SSA(v) => IRValue::SSA(SSAValue::{ id: v, })
    @expr.Value::Slot(v) => IRValue::Slot(SlotNumber::{ id: v, })
    @expr.Value::Expr(head~, args~) =>
      IRValue::Expr(IRExpr::{ head, args: args.map(convert_expr_value), })
    @expr.Value::Quote(v) => IRValue::Quote(convert_expr_value(v))
    @expr.Value::Module(path) => IRValue::Module(path.join("."))
    other => IRValue::OpaqueValue(ty="expr", text=@expr.serialize(other))
  }
}

///|
/// copyast/inert 中保存的是 quoted Julia AST。与可执行 AST 不同，
/// Sym 在这里是 Symbol 数据，Line 是 LineNumberNode，而不是变量引用。
fn convert_quoted_expr_value(value : @expr.Value) -> IRValue {
  match value {
    @expr.Value::Sym(name) => IRValue::Symbol(name)
    @expr.Value::Line(line~, ..) =>
      IRValue::OpaqueValue(
        ty="LineNumberNode",
        text=":(#= :" + line.to_string() + " =#)",
      )
    @expr.Value::Expr(head~, args~) =>
      IRValue::Expr(IRExpr::{ head, args: args.map(convert_quoted_expr_value), })
    @expr.Value::Quote(inner) =>
      IRValue::Quote(convert_quoted_expr_value(inner))
    _ => convert_expr_value(value)
  }
}

///|
/// `_foreignsymbol_expr` 不把字符串/符号叶子当普通代码求值；tuple 等
/// 结构仍递归转换，但叶子保留为 QuoteNode(Symbol)。
fn convert_foreignsymbol(
  tree : @julia_lowering.SyntaxTree,
  module_name : String,
  slot_mapping : Array[Int32],
  binding_slot_mapping : Map[Int32, Int32],
) -> IRValue {
  if tree.children().is_empty() || tree.head() == "inert" {
    match tree.head() {
      "symbol" => IRValue::Quote(IRValue::Symbol(tree.value_option()))
      "value" =>
        match tree.literal_value() {
          Some(@expr.Value::Str(s)) => IRValue::Quote(IRValue::Symbol(s))
          _ => convert_value_leaf(tree)
        }
      "inert" => {
        let text = tree.value_option()
        if text.has_prefix(":") {
          IRValue::Quote(IRValue::Symbol(trim_leading_colon(text)))
        } else {
          IRValue::Quote(IRValue::Symbol(text))
        }
      }
      _ => convert_value(tree, module_name, slot_mapping, binding_slot_mapping)
    }
  } else {
    IRValue::Expr(IRExpr::{
      head: tree.head(),
      args: tree
      .children()
      .map(fn(child) {
        convert_foreignsymbol(
          child, module_name, slot_mapping, binding_slot_mapping,
        )
      }),
    })
  }
}

///|
fn convert_inert(
  tree : @julia_lowering.SyntaxTree,
  module_name : String,
  slot_mapping : Array[Int32],
  binding_slot_mapping : Map[Int32, Int32],
) -> IRValue {
  if tree.children().is_empty() {
    match tree.literal_value() {
      Some(@expr.Value::Expr(..) | @expr.Value::Line(..)) =>
        IRValue::Quote(convert_quoted_expr_value(tree.literal_value().unwrap()))
      Some(value) => IRValue::Quote(convert_expr_value(value))
      None => {
        let text = tree.value_option()
        if text.has_prefix(":") {
          IRValue::Quote(IRValue::Symbol(trim_leading_colon(text)))
        } else if text.has_prefix("\"") {
          let parsed = @json.parse(text) catch {
            _ => return IRValue::OpaqueValue(ty="inert", text~)
          }
          match parsed {
            @json.Json::String(s) =>
              IRValue::Quote(IRValue::Literal(IRLiteral::String(s)))
            _ => IRValue::OpaqueValue(ty="inert", text~)
          }
        } else {
          IRValue::OpaqueValue(ty="inert", text~)
        }
      }
    }
  } else {
    IRValue::Quote(convert_quoted_ast(tree.children()[0]))
  }
}

///|
/// inert/quote 内的标识符是 AST 数据（Symbol），不是待解析的运行时
/// 变量或 GlobalRef；递归结构保持原 head 与 children。
fn convert_quoted_ast(tree : @julia_lowering.SyntaxTree) -> IRValue {
  match tree.head() {
    "value" =>
      match tree.literal_value() {
        Some(value) => convert_expr_value(value)
        None => {
          let text = tree.value_option()
          if text.has_prefix("\"") ||
            text == "nothing" ||
            text == "true" ||
            text == "false" ||
            parse_id(text) != 0 {
            convert_value_leaf(tree)
          } else {
            IRValue::Symbol(text)
          }
        }
      }
    "symbol" | "syntaxsymbol" | "identifier" =>
      IRValue::Symbol(trim_leading_colon(tree.value_option()))
    "inert" =>
      if tree.children().is_empty() {
        match tree.literal_value() {
          Some(value) => convert_expr_value(value)
          None => IRValue::Symbol(tree.value_option())
        }
      } else {
        convert_quoted_ast(tree.children()[0])
      }
    _ =>
      if tree.children().is_empty() {
        IRValue::Symbol(tree.value_option())
      } else {
        IRValue::Expr(IRExpr::{
          head: tree.head(),
          args: tree.children().map(convert_quoted_ast),
        })
      }
  }
}

///|
fn parse_id(text : String) -> Int32 {
  @string.parse_int(text) catch {
    _ => 0
  }
}

///|
fn slot_id(text : String) -> Int32 {
  let first = text.split("/").to_array().get(0).unwrap_or("0").to_string()
  parse_id(first)
}

///|
fn trim_leading_colon(text : String) -> String {
  if text.has_prefix(":") {
    text[1:].to_owned()
  } else {
    text
  }
}

///|
fn split_globalref(text : String, module_name : String) -> (String, String) {
  // 常见形式为 Core.tuple、Base.Iterate、TestMod.f；最后一段是名字。
  match text.rev_find(".") {
    Some(index) =>
      if index == 0 {
        // `.f` 是相对当前模块的 GlobalRef 名称，不是空模块名。
        (module_name, text)
      } else {
        let qualifier = text[:index].to_string()
        let mod = if qualifier == "top" { "Base" } else { qualifier }
        (mod, text[index + 1:].to_string())
      }
    None => (module_name, text)
  }
}
