///|
/// 编译器中端使用的 1-based SSA 值引用。指令索引与 CodeInfo.code 相同。
#derive(Debug, Eq)
pub(all) struct SSAValue {
  id : Int32
}

///|
/// Core.SlotNumber；与方法参数 Argument 不同，slot 也包含 #self#。
#derive(Debug, Eq)
pub(all) struct SlotNumber {
  id : Int32
}

///|
#derive(Debug, Eq)
pub(all) struct GlobalRef {
  module_name : String
  name : String
}

///|
/// 未推断/已推断 IR 共用的值模型。`Opaque` 用于尚未精确建模的 Julia
/// 常量或运行时对象，保留类型名与可比较的文本表示。
pub(all) enum IRValue {
  Slot(SlotNumber)
  /// IRCode slot2reg 后的方法参数；编号包含 #self#。
  Argument(Int32)
  SSA(SSAValue)
  Global(GlobalRef)
  Quote(IRValue)
  Literal(IRLiteral)
  StaticParameter(Int32)
  Expr(IRExpr)
  Symbol(String)
  Module(String)
  NestedCodeInfo(CodeInfo)
  OpaqueValue(ty~ : String, text~ : String)
  Undef
}

///|
#derive(Debug)
pub(all) enum IRLiteral {
  Nothing
  Bool(Bool)
  Int64(Int64)
  Int32(Int32)
  Int16(Int16)
  Int8(Int32)
  UInt64(UInt64)
  UInt32(UInt32)
  UInt16(UInt16)
  UInt8(Byte)
  Float64(Double)
  Float32(Float)
  Char(UInt32)
  String(String)
  Opaque(ty~ : String, text~ : String)
}

///|
pub(all) struct IRExpr {
  head : String
  args : Array[IRValue]
}

///|
/// 语句级节点。赋值右侧、return 与分支条件中的 Expr 保留在 IRValue 内。
pub(all) enum IRStatement {
  Expr(IRExpr)
  Return(IRValue?)
  Goto(label~ : Int32)
  GotoIfNot(cond~ : IRValue, dest~ : Int32)
  Enter(catch_dest~ : Int32, scope~ : IRValue?)
  Newvar(SlotNumber)
  /// IRCode PhiNode：edges 为前驱基本块，0 表示入口边；
  /// values 与 edges 一一对应。
  Phi(edges~ : Array[Int32], values~ : Array[IRValue])
  /// catch 入口的 PhiCNode；values 引用各异常路径上的 UpsilonNode。
  PhiC(values~ : Array[IRValue])
  /// 异常路径写值；None 对应无 val 的 UpsilonNode()。
  Upsilon(IRValue?)
  /// 块入口的类型细化；`refinement` 保存 Const(...) 或 Type(...) 显示。
  Pi(value~ : IRValue, refinement~ : String)
  Nothing
  Other(IRValue)
}

///|
#derive(Debug, Eq)
pub(all) struct SlotMetadata {
  name : String
  flags : Int32
}

///|
/// 对应 Core.CodeInfo 的 23 个字段。当前阶段只产生未推断 CodeInfo：
/// ssavaluetypes 是指令数，slottypes/rettype 使用官方默认表示。
pub(all) struct CodeInfo {
  module_name : String
  mut code : Array[IRStatement]
  debuginfo : String
  mut ssavaluetypes : Int32
  mut ssaflags : Array[UInt32]
  mut slotnames : Array[String]
  mut slotflags : Array[Int32]
  slottypes : String
  rettype : String
  parent : String
  edges : String
  min_world : UInt64
  max_world : UInt64
  method_for_inference_limit_heuristics : String
  mut nargs : Int32
  propagate_inbounds : Bool
  mut has_fcall : Bool
  mut has_image_globalref : Bool
  nospecializeinfer : Bool
  mut isva : Bool
  inlining : Int32
  constprop : Int32
  purity : Int32
  inlining_cost : Int32
}

///|
pub fn CodeInfo::new(module_name : String) -> CodeInfo {
  {
    module_name,
    code: [],
    debuginfo: "NullDebugInfo",
    ssavaluetypes: 0,
    ssaflags: [],
    slotnames: [],
    slotflags: [],
    slottypes: "nothing",
    rettype: "Any",
    parent: "nothing",
    edges: "nothing",
    min_world: 1UL,
    max_world: 0xffffffffffffffffUL,
    method_for_inference_limit_heuristics: "nothing",
    nargs: 0,
    propagate_inbounds: false,
    has_fcall: false,
    has_image_globalref: false,
    nospecializeinfer: false,
    isva: false,
    inlining: 0,
    constprop: 0,
    purity: 0,
    inlining_cost: 0xffff,
  }
}

///|
pub fn CodeInfo::module_name(self : CodeInfo) -> String {
  self.module_name
}

///|
pub fn CodeInfo::nargs(self : CodeInfo) -> Int32 {
  self.nargs
}

///|
pub fn CodeInfo::isva(self : CodeInfo) -> Bool {
  self.isva
}

///|
pub fn CodeInfo::statements(self : CodeInfo) -> Array[IRStatement] {
  self.code
}

///|
pub fn CodeInfo::slotnames(self : CodeInfo) -> Array[String] {
  self.slotnames
}

///|
pub fn CodeInfo::slotflags(self : CodeInfo) -> Array[Int32] {
  self.slotflags
}

///|
pub fn CodeInfo::ssaflags(self : CodeInfo) -> Array[UInt32] {
  self.ssaflags
}

///|
pub fn CodeInfo::ssavaluetypes(self : CodeInfo) -> Int32 {
  self.ssavaluetypes
}
