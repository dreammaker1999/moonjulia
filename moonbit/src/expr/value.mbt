///|
/// Julia 前端值模型。
///
/// 对应 go-embedded-julia 的 `expr` 包：语法树、`Base.Expr` 以及其中可能出现的
/// Julia 值都使用同一个类型表示，使解析、降低和解释阶段可以无损传递。
pub(all) enum Value {
  /// `Base.Expr`：head 与参数列表。
  Expr(head~ : String, args~ : Array[Value])
  /// `Symbol`。
  Sym(String)
  /// `String`。
  Str(String)
  /// `Char`，保存 Julia 的左对齐 UTF-8 位表示。
  Char(UInt32)
  Bool(Bool)
  /// Julia `nothing`。
  Nothing
  /// Julia `Int64`（Julia 的 `Int`），规范化序列化为裸十进制。
  Int64(Int64)
  /// Julia Int8（用 Int32 承载，序列化时保留类型标签）。
  Int8(Int32)
  Int16(Int16)
  Int32(Int32)
  /// Julia UInt8；MoonBit 的字节类型为 Byte。
  UInt8(Byte)
  UInt16(UInt16)
  UInt32(UInt32)
  UInt64(UInt64)
  Float64(Double)
  Float32(Float)
  /// `LineNumberNode`；file 通常是 Sym 或 Nothing。
  Line(line~ : Int32, file~ : Value)
  /// `QuoteNode`。
  Quote(Value)
  /// `GlobalRef`，保存模块名与绑定名。
  Global(mod~ : String, name~ : String)
  /// `Meta.ParseError` / `Meta.Incomplete` 的诊断文本。
  ParseError(String)
  /// `Core.SSAValue`（1-based）。
  SSA(Int32)
  /// `Core.SlotNumber`（1-based）。
  Slot(Int32)
  /// `Core.Argument`（1-based）。
  Arg(Int32)
  /// `Core.GotoNode`。
  Goto(Int32)
  GotoIfNot(cond~ : Value, dest~ : Int32)
  Return(Value)
  /// 没有值的 `ReturnNode`。
  Unreachable
  Newvar(Value)
  Enter(catch_dest~ : Int32, scope~ : Value?)
  /// Julia 模块，按 fullname 保存。
  Module(Array[String])
  /// CodeInfo / DebugInfo 中的向量。
  Vector(Array[Value])
  CodeInfo(CodeInfo)
  DebugInfo(DebugInfo)
  /// 暂未建模、但必须原样穿过前端的值（类型名 + Julia repr）。
  Opaque(ty~ : String, repr~ : String)
  /// Int128/UInt128 等以类型名和十进制文本保存的标量。
  Tagged(ty~ : String, text~ : String)
}

///|
/// `Core.CodeInfo`（Julia 1.12.6，23 个字段，按声明顺序）。
pub(all) struct CodeInfo {
  fields : Array[Value]
}

///|
/// `Core.DebugInfo`。
pub(all) struct DebugInfo {
  def : Value
  linetable : Value
  edges : Array[Value]
  codelocs : String
}

///|
pub fn Value::expr(head : String, args : Array[Value]) -> Value {
  Value::Expr(head~, args~)
}

///|
pub fn Value::sym(name : String) -> Value {
  Value::Sym(name)
}

///|
pub fn Value::integer(value : Int32) -> Value {
  Value::Int64(value.to_int64())
}

///|
pub fn Value::is_expr(self : Value, head : String) -> Bool {
  match self {
    Value::Expr(head=h, ..) => h == head
    _ => false
  }
}

///|
pub fn Value::head(self : Value) -> String? {
  match self {
    Value::Expr(head~, ..) => Some(head)
    _ => None
  }
}

///|
pub fn Value::args(self : Value) -> Array[Value]? {
  match self {
    Value::Expr(args~, ..) => Some(args)
    _ => None
  }
}

///|
pub fn Value::as_sym(self : Value) -> String? {
  match self {
    Value::Sym(name) => Some(name)
    _ => None
  }
}

///|
pub fn Value::serialize(self : Value) -> String {
  serialize(self)
}
