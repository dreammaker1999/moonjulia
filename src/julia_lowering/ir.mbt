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
/// 线性 IR 中的一条语句。节点仍保留 SyntaxTree 形式，打印阶段再转成
/// JuliaLowering 测试使用的 `%₁`、`slot₁/x` 与 `label₁₁` 记法。
pub(all) struct LinearStatement {
  tree : SyntaxTree
}

///|
pub(all) struct LinearIR {
  mut statements : Array[SyntaxTree]
  slots : Array[String]
  mut is_toplevel_thunk : Bool
  mut code_info : Bool
  mut slot_header : String
  mut source_location : Int32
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
  }
}

///|
pub fn LinearIR::statements(self : LinearIR) -> Array[SyntaxTree] {
  self.statements
}
