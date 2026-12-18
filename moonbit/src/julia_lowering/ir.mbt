///|
/// JuliaLowering 使用的绑定 ID。SSA、slot、argument 与 label 共用整数 ID 空间，
/// 具体种类由节点 head 与 Bindings 元数据区分。
pub type IdTag = Int32

///|
/// lowering 后的语法节点。叶子节点的 `value` 保存字面量、绑定 ID 或符号文本；
/// 非叶节点的 `children` 保持 JuliaSyntax 的树形结构。
pub(all) struct SyntaxTree {
  head : String
  value : String?
  children : Array[SyntaxTree]?
  code_info : LinearIR?
  // 仅 head == "slot"：指向创建该节点的 BindingId；0 表示旧节点尚未关联。
  binding_id : Int32
  // 字面量的原始 Julia 值；打印文本无法区分 Int32/Int64、字符串与符号。
  mut literal : @expr.Value?
  // CodeInfo 转换所需的编译期对象类型与 repr；普通打印 IR 不显示。
  runtime_type : String?
  runtime_text : String?
  runtime_quoted : Bool
  global_module : String?
  runtime_symbol : Bool
}

///|
pub fn SyntaxTree::leaf(head : String, value~ : String = "") -> SyntaxTree {
  let optional_value = if value.is_empty() { None } else { Some(value) }
  {
    head,
    value: optional_value,
    children: None,
    code_info: None,
    binding_id: 0,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
fn SyntaxTree::slot_leaf(value : String, binding_id : Int32) -> SyntaxTree {
  {
    head: "slot",
    value: Some(value),
    children: None,
    code_info: None,
    binding_id,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
pub fn SyntaxTree::node(
  head : String,
  children : Array[SyntaxTree],
) -> SyntaxTree {
  {
    head,
    value: None,
    children: Some(children),
    code_info: None,
    binding_id: 0,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
pub fn SyntaxTree::labeled_node(
  head : String,
  value : String,
  children : Array[SyntaxTree],
) -> SyntaxTree {
  {
    head,
    value: Some(value),
    children: Some(children),
    code_info: None,
    binding_id: 0,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
pub fn SyntaxTree::code_info(ir : LinearIR) -> SyntaxTree {
  {
    head: "code_info",
    value: None,
    children: None,
    code_info: Some(ir),
    binding_id: 0,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
/// opaque closure 的方法体使用 `Slots` 标记，而不是普通 code_info。
pub fn SyntaxTree::opaque_code_info(ir : LinearIR) -> SyntaxTree {
  {
    head: "opaque_code_info",
    value: None,
    children: None,
    code_info: Some(ir),
    binding_id: 0,
    literal: None,
    runtime_type: None,
    runtime_text: None,
    runtime_quoted: false,
    global_module: None,
    runtime_symbol: false,
  }
}

///|
pub fn SyntaxTree::head(self : SyntaxTree) -> String {
  self.head
}

///|
pub fn SyntaxTree::children(self : SyntaxTree) -> Array[SyntaxTree] {
  match self.children {
    Some(children) => children
    None => []
  }
}

///|
pub fn SyntaxTree::value_option(self : SyntaxTree) -> String {
  self.value.unwrap_or("")
}

///|
pub fn SyntaxTree::literal_value(self : SyntaxTree) -> @expr.Value? {
  self.literal
}

///|
pub fn SyntaxTree::with_runtime_value(
  self : SyntaxTree,
  ty : String,
  text : String,
  quoted~ : Bool = false,
) -> SyntaxTree {
  {
    ..self,
    runtime_type: Some(ty),
    runtime_text: Some(text),
    runtime_quoted: quoted,
  }
}

///|
pub fn SyntaxTree::with_global_module(
  self : SyntaxTree,
  module_path : String,
) -> SyntaxTree {
  { ..self, global_module: Some(module_path), }
}

///|
pub fn SyntaxTree::global_module(self : SyntaxTree) -> String? {
  self.global_module
}

///|
pub fn SyntaxTree::with_runtime_symbol(self : SyntaxTree) -> SyntaxTree {
  { ..self, runtime_symbol: true, }
}

///|
pub fn SyntaxTree::is_runtime_symbol(self : SyntaxTree) -> Bool {
  self.runtime_symbol
}

///|
pub fn SyntaxTree::runtime_value(self : SyntaxTree) -> (String, String, Bool)? {
  match (self.runtime_type, self.runtime_text) {
    (Some(ty), Some(text)) => Some((ty, text, self.runtime_quoted))
    _ => None
  }
}

///|
pub fn SyntaxTree::slot_binding_id(self : SyntaxTree) -> Int32 {
  self.binding_id
}

///|
pub fn SyntaxTree::code_info_value(self : SyntaxTree) -> LinearIR? {
  self.code_info
}

///|
/// 线性 IR 中的一条语句。节点仍保留 SyntaxTree 形式，打印阶段再转成
/// JuliaLowering 测试使用的 `%₁`、`slot₁/x` 与 `label₁₁` 记法。
pub(all) struct LinearStatement {
  tree : SyntaxTree
}

///|
/// 最终编号后的 slot 元数据。数组顺序就是 Core.CodeInfo 的 slot 编号，
/// 不再需要从打印用的 `slot_header` 反解析标志。
pub(all) struct SlotInfo {
  name : String
  is_argument : Bool
  is_read : Bool
  is_single_assign : Bool
  is_called : Bool
  is_nospecialize : Bool
  is_late_internal : Bool
  is_captured : Bool
}

///|
pub fn SlotInfo::name(self : SlotInfo) -> String {
  self.name
}

///|
pub fn SlotInfo::is_argument(self : SlotInfo) -> Bool {
  self.is_argument
}

///|
pub fn SlotInfo::is_read(self : SlotInfo) -> Bool {
  self.is_read
}

///|
pub fn SlotInfo::is_single_assign(self : SlotInfo) -> Bool {
  self.is_single_assign
}

///|
pub fn SlotInfo::is_called(self : SlotInfo) -> Bool {
  self.is_called
}

///|
pub fn SlotInfo::is_nospecialize(self : SlotInfo) -> Bool {
  self.is_nospecialize
}

///|
pub fn SlotInfo::is_late_internal(self : SlotInfo) -> Bool {
  self.is_late_internal
}

///|
pub fn SlotInfo::is_captured(self : SlotInfo) -> Bool {
  self.is_captured
}

///|
pub(all) struct LinearIR {
  mut statements : Array[SyntaxTree]
  slots : Array[String]
  mut is_toplevel_thunk : Bool
  mut code_info : Bool
  mut slot_header : String
  mut source_location : Int32
  mut slot_infos : Array[SlotInfo]
  mut slot_id_mapping : Array[Int32]
  mut binding_slot_mapping : Map[Int32, Int32]
  mut isva : Bool
  mut module_name : String
  mut errors : Array[String]
}

///|
pub fn LinearIR::new() -> LinearIR {
  {
    statements: [],
    slots: [],
    is_toplevel_thunk: true,
    code_info: false,
    slot_header: "",
    source_location: 1,
    slot_infos: [],
    slot_id_mapping: [],
    binding_slot_mapping: Map([]),
    isva: false,
    module_name: "TestMod",
    errors: [],
  }
}

///|
pub fn LinearIR::statements(self : LinearIR) -> Array[SyntaxTree] {
  self.statements
}

///|
pub fn LinearIR::slot_infos(self : LinearIR) -> Array[SlotInfo] {
  self.slot_infos
}

///|
/// 旧 Binding/创建序号到最终 Core.SlotNumber 的映射；0 表示无映射。
pub fn LinearIR::slot_id_mapping(self : LinearIR) -> Array[Int32] {
  self.slot_id_mapping
}

///|
pub fn LinearIR::binding_slot_mapping(self : LinearIR) -> Map[Int32, Int32] {
  self.binding_slot_mapping
}

///|
pub fn LinearIR::is_vararg(self : LinearIR) -> Bool {
  self.isva
}

///|
pub fn LinearIR::module_name(self : LinearIR) -> String {
  self.module_name
}

///|
/// 降级过程中记录的错误；空数组表示所有节点都已识别。
pub fn LinearIR::errors(self : LinearIR) -> Array[String] {
  self.errors
}
