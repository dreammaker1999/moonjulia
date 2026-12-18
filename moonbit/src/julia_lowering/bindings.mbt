///|
/// JuliaLowering `BindingInfo` 的当前移植。BindingId 标识作用域实体，
/// 与 linear IR 重编号后的 slot 编号分离。
pub(all) struct BindingInfo {
  id : Int32
  name : String
  mut kind : String
  mut is_internal : Bool
  mut is_ssa : Bool
  mut is_read : Bool
  mut is_called : Bool
  mut is_assigned : Bool
  mut is_assigned_once : Bool
  mut is_captured : Bool
  mut is_always_defined : Bool
  mut unboxed : Bool
  lambda_id : Int32
}

///|
/// JuliaLowering `LambdaBindings`：当前 lambda 引用到的绑定及是否被内层捕获。
pub(all) struct LambdaBindings {
  self_id : Int32
  scope_id : Int32
  locals_capt : Map[Int32, Bool]
}

///|
/// JuliaLowering `Bindings`：按 BindingId 保存元数据。
pub(all) struct Bindings {
  info : Array[BindingInfo]
  // CodeInfo Slot flags 需要源码层面的赋值次数。现有 is_assigned 同时
  // 服务 lowering 的 argmap/newvar 决策，不能直接用运行时写槽次数替代。
  codeinfo_assignments : Map[Int32, Int32]
}

///|
pub fn Bindings::new() -> Bindings {
  { info: [], codeinfo_assignments: Map([]), }
}

///|
fn Bindings::next_id(self : Bindings) -> Int32 {
  self.info.length() + 1
}

///|
fn Bindings::add(
  self : Bindings,
  name : String,
  kind : String,
  is_internal~ : Bool = false,
  is_ssa~ : Bool = false,
  is_always_defined~ : Bool = kind == "argument" || is_ssa,
) -> Int32 {
  let id = self.next_id()
  self.info.push({
    id,
    name,
    kind,
    is_internal,
    is_ssa,
    is_read: false,
    is_called: false,
    is_assigned: false,
    is_assigned_once: false,
    is_captured: false,
    is_always_defined,
    unboxed: false,
    lambda_id: 0,
  })
  id
}

///|
fn Bindings::get(self : Bindings, id : Int32) -> BindingInfo? {
  if id <= 0 || id > self.info.length() {
    None
  } else {
    Some(self.info[id - 1])
  }
}

///|
/// scope_analysis.jl `add_assign!`。
fn Bindings::add_assign(self : Bindings, id : Int32) -> Unit {
  match self.get(id) {
    Some(binding) => {
      binding.is_assigned_once = !binding.is_assigned
      binding.is_assigned = true
    }
    None => ()
  }
}

///|
/// 记录一条真正的源码赋值；Box 初始化、argmap 复制等编译器写槽不在此列。
fn Bindings::note_codeinfo_assignment(self : Bindings, id : Int32) -> Unit {
  let count = self.codeinfo_assignments.get(id).unwrap_or(0)
  self.codeinfo_assignments.set(id, count + 1)
}

///|
fn Bindings::codeinfo_assignment_count(self : Bindings, id : Int32) -> Int32 {
  self.codeinfo_assignments.get(id).unwrap_or(0)
}
