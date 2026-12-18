///|
/// 经 finally 的 return/break 动作；tag 在正常路径进入 finally 前写入。
pub struct FinallyAction {
  on_exit : String
  value : SyntaxTree?
}

///|
pub struct FinallyFrame {
  tagvar : SyntaxTree
  end_label : Int32
  handler_depth : Int32
  catch_depth : Int32
  actions : Array[FinallyAction]
}

///|
/// 一个 lambda/toplevel thunk 的绑定表。当前阶段记录 slot 名、定义状态和
/// let 硬作用域；后续 scope/binding analysis 会补充捕获与 single-assign 信息。
let next_lowering_context_id : Ref[Int32] = Ref(0)

///|
pub struct LoweringContext {
  context_id : Int32
  module_name : String
  mut bindings : Bindings
  lambda_bindings : LambdaBindings
  // slot 创建顺序中的原始 ID 与 BindingId 一一对应；当前两者数值相同，
  // 但语义分离，后续作用域预声明可以先分配 BindingId 再创建 slot。
  slot_binding_ids : Map[Int32, Int32]
  binding_slot_ids : Map[Int32, Int32]
  predeclared_binding_ids : Map[String, Int32]
  // 隐式局部在作用域分析时尚未建 slot；首次非 fresh 声明时补记赋值。
  pending_source_assignments : Map[String, Int32]
  slots : Array[String]
  slot_ids : Map[String, Int32]
  slot_always_defined : Map[Int32, Bool]
  slot_ssa_binding : Map[Int32, Bool]
  slot_types : Map[Int32, @expr.Value]
  slot_read : Map[Int32, Bool]
  // 与 slot_read 分离：后者包含闭包物化、argmap 复制等编译器读取，
  // 仍用于 lowering 文本；CodeInfo 的 is_read 只取源码表达式读取。
  slot_codeinfo_read : Map[Int32, Bool]
  slot_assignment_count : Map[Int32, Int32]
  slot_argument : Map[Int32, Bool]
  slot_is_remapped_argument : Map[Int32, Bool]
  slot_remap_origin : Map[Int32, Int32]
  slot_nospecialize : Map[Int32, Bool]
  slot_called : Map[Int32, Bool]
  slot_internal : Map[Int32, Bool]
  slot_late_internal : Map[Int32, Bool]
  slot_function_binding : Map[Int32, Bool]
  slot_argument_order : Array[Int32]
  slot_display_ids : Map[Int32, Int32]
  static_parameters : Map[String, Int32]
  typevar_values : Map[String, SyntaxTree]
  mut next_label : Int32
  mut next_ssa : Int32
  next_closure_id : Int32
  mut hard_scope_depth : Int32
  break_labels : Array[Int32]
  break_value_slots : Array[SyntaxTree]
  continue_labels : Array[Int32]
  symbolic_labels : Map[String, Int32]
  handler_tokens : Array[SyntaxTree]
  catch_tokens : Array[SyntaxTree]
  finally_frames : Array[FinallyFrame]
  mut return_type : SyntaxTree?
  scope_marks : Array[Int32]
  undo_bindings : Array[(String, Int32?)]
  destructuring_state_slots : Array[SyntaxTree]
  captured_names : Array[String]
  captured_indices : Map[String, Int32]
  // 非 boxed 的闭包捕获：方法体直接读取 `getfield #self# name`。
  closure_capture_fields : Map[String, Int32]
  // 捕获名在闭包字段中的顺序；嵌套闭包会合并外层捕获的访问路径。
  closure_capture_order : Array[String]
  // opaque closure 的字段按编号访问：`getfield #self# 1`。
  closure_capture_indices : Map[String, Int32]
  closure_capture_sparams : Array[String]
  nested_captured_names : Array[String]
  initialized_captures : Map[String, Bool]
  // struct 内部构造函数：`new` 重写所需的完整类型、字段类型和类型参数。
  mut ctor_struct_name : String
  mut ctor_self_available : Bool
  mut ctor_field_types : Array[@expr.Value]
  mut ctor_typevar_names : Array[String]
  mut ctor_pending_count : Int32
  ctor_typevar_local_ids : Array[Int32]
  ctor_convert_temp_ids : Array[Int32]
  // let 绑定在 desugaring 阶段已分配 binding id，早于 RHS 线性化临时槽。
  let_binding_ids : Array[Int32]
  ctor_new_temps : Array[SyntaxTree]
  mut new_splat_conversion : Bool
  // 正在解析 struct 字段类型时，core.apply_type 需改为
  // apply_type_or_typeapp，以允许引用尚未建完的同组类型。
  mut in_struct_type_info : Bool
  mut in_typegroup_def : Bool
  mut source_text : String
  source_line_offset : Int32
  // 当前语句在原始文件中的起始行与文件名（整文件对拍时由 TSV 传入）。
  mut source_first_line : Int32
  mut source_filename : String
  // 降级过程中遇到的未支持形式；子上下文共享同一数组，便于顶层一次报告。
  mut errors : Array[String]
  // 旧 flisp 兼容 edition：宏定义注入 __source__/__module__。
  mut flisp_compat : Bool
  // 正在降级的索引上下文，供分支内部的 begin/end 读取数组维度。
  mut index_array : SyntaxTree?
  mut index_position : Int32
  mut index_count : Int32
  mut outer_ctx : LoweringContext?
  mut function_name : String
  mut in_function_method : Bool
  mut is_keyword_method_body : Bool
  mut keyword_body_ref_name : String?
  mut closure_self_name : String
  locally_assigned_names : Array[String]
  static_assignment_counts : Map[String, Int32]
  // 当前 lambda 直接赋值引入的隐式局部；仅用于最终 slot 排序。
  implicit_assignment_names : Array[String]
  explicit_local_ids : Map[Int32, Bool]
  slot_force_implicit : Map[Int32, Bool]
  // neutral scope 分组仅影响 slot 显示顺序；-1 表示循环结果等尾部临时槽。
  mut next_loop_group : Int32
  active_loop_groups : Array[Int32]
  loop_group_newvar_offsets : Map[Int32, Int32]
  slot_group : Map[Int32, Int32]
  slot_structural : Map[Int32, Bool]
  slot_tail_temp : Map[Int32, Bool]
  default_assignment_names : Array[String]
  closure_boxed_ids : Map[Int32, Bool]
  closure_undef_ids : Map[String, Int32]
  // let 中被更早闭包前向引用、初始化前可能未定义的函数名。
  forward_function_names : Array[String]
  // generator 方法体内产生的嵌套闭包，其类型与方法定义提升到外层
  // toplevel/方法所在 IR；实例化仍保留在当前方法体。
  mut generator_lift_ctx : LoweringContext?
  mut generator_lift_ir : LinearIR?
  // toplevel 循环中的 closure 类型/方法定义提升到首次迭代之前；
  // 实例创建和调用仍写入当前循环 IR。
  mut loop_definition_ir : LinearIR?
  // 当前 generator 方法可引用的外层迭代变量；更深层闭包据此建捕获字段。
  mut generator_outer_names : Array[String]
  // 生成器捕获字段在方法参数中的槽 id，供 argmap 标记为已读取。
  generator_capture_slot_ids : Map[String, Int32]
  // 当前正在降级的 typed comprehension：结果数组、索引与 size-unknown SSA。
  typed_comprehension_stack : Array[(SyntaxTree, SyntaxTree, SyntaxTree)]
  typed_comprehension_iters : Map[String, SyntaxTree]
}

///|
pub fn LoweringContext::new(
  module_name~ : String = "TestMod",
) -> LoweringContext {
  next_lowering_context_id.val += 1
  {
    context_id: next_lowering_context_id.val,
    module_name,
    bindings: Bindings::new(),
    lambda_bindings: { self_id: 0, scope_id: 1, locals_capt: Map([]), },
    slot_binding_ids: Map([]),
    binding_slot_ids: Map([]),
    predeclared_binding_ids: Map([]),
    pending_source_assignments: Map([]),
    slots: [],
    slot_ids: Map([]),
    slot_always_defined: Map([]),
    slot_ssa_binding: Map([]),
    slot_types: Map([]),
    slot_read: Map([]),
    slot_codeinfo_read: Map([]),
    slot_assignment_count: Map([]),
    slot_argument: Map([]),
    slot_is_remapped_argument: Map([]),
    slot_remap_origin: Map([]),
    slot_nospecialize: Map([]),
    slot_called: Map([]),
    slot_internal: Map([]),
    slot_late_internal: Map([]),
    slot_function_binding: Map([]),
    slot_argument_order: [],
    slot_display_ids: Map([]),
    static_parameters: Map([]),
    typevar_values: Map([]),
    next_label: 1,
    next_ssa: 1,
    next_closure_id: 0,
    hard_scope_depth: 0,
    break_labels: [],
    break_value_slots: [],
    continue_labels: [],
    symbolic_labels: Map([]),
    handler_tokens: [],
    catch_tokens: [],
    finally_frames: [],
    return_type: None,
    scope_marks: [],
    undo_bindings: [],
    destructuring_state_slots: [],
    captured_names: [],
    captured_indices: Map([]),
    closure_capture_fields: Map([]),
    closure_capture_order: [],
    closure_capture_indices: Map([]),
    closure_capture_sparams: [],
    nested_captured_names: [],
    initialized_captures: Map([]),
    ctor_struct_name: "",
    ctor_self_available: false,
    ctor_field_types: [],
    ctor_typevar_names: [],
    ctor_pending_count: 0,
    ctor_typevar_local_ids: [],
    ctor_convert_temp_ids: [],
    let_binding_ids: [],
    ctor_new_temps: [],
    new_splat_conversion: false,
    in_struct_type_info: false,
    in_typegroup_def: false,
    source_text: "",
    source_line_offset: 0,
    source_first_line: 1,
    source_filename: "",
    errors: [],
    flisp_compat: false,
    index_array: None,
    index_position: 1,
    index_count: 1,
    outer_ctx: None,
    function_name: "",
    in_function_method: false,
    is_keyword_method_body: false,
    keyword_body_ref_name: None,
    closure_self_name: "#self#",
    locally_assigned_names: [],
    static_assignment_counts: Map([]),
    implicit_assignment_names: [],
    explicit_local_ids: Map([]),
    slot_force_implicit: Map([]),
    next_loop_group: 0,
    active_loop_groups: [],
    loop_group_newvar_offsets: Map([]),
    slot_group: Map([]),
    slot_structural: Map([]),
    slot_tail_temp: Map([]),
    default_assignment_names: [],
    closure_boxed_ids: Map([]),
    closure_undef_ids: Map([]),
    forward_function_names: [],
    generator_lift_ctx: None,
    generator_lift_ir: None,
    loop_definition_ir: None,
    generator_outer_names: [],
    generator_capture_slot_ids: Map([]),
    typed_comprehension_stack: [],
    typed_comprehension_iters: Map([]),
  }
}

///|
fn LoweringContext::fresh_ssa(self : LoweringContext) -> Int32 {
  let id = self.next_ssa
  self.next_ssa += 1
  id
}

///|
fn LoweringContext::fresh_label(self : LoweringContext) -> Int32 {
  let id = self.next_label
  self.next_label += 1
  id
}

///|
/// 在当前 lambda 中声明 slot。已存在的同名局部变量复用原 ID；
/// `fresh` 用于 let 绑定列表中同名变量的嵌套绑定。
fn LoweringContext::declare_slot(
  self : LoweringContext,
  name : String,
  always_defined~ : Bool = false,
  fresh~ : Bool = false,
  argument~ : Bool = false,
  internal~ : Bool = false,
) -> Int32 {
  if !fresh {
    match self.slot_ids.get(name) {
      Some(id) => {
        if always_defined {
          self.slot_always_defined.set(id, true)
        }
        if argument {
          self.slot_argument.set(id, true)
          match self.binding_info_for_slot(id) {
            Some(binding) => {
              binding.kind = "argument"
              binding.is_always_defined = true
            }
            None => ()
          }
          if !self.slot_argument_order.contains(id) {
            self.slot_argument_order.push(id)
          }
        }
        if internal {
          self.slot_internal.set(id, true)
        }
        return id
      }
      None => ()
    }
  }
  let old = self.slot_ids.get(name)
  self.undo_bindings.push((name, old))
  self.slots.push(name)
  let id = self.slots.length()
  self.slot_ids.set(name, id)
  let binding_id = if !fresh {
    match self.predeclared_binding_ids.get(name) {
      Some(binding_id) => binding_id
      None =>
        self.bindings.add(
          name,
          if argument {
            "argument"
          } else {
            "local"
          },
          is_internal=internal,
          is_always_defined=always_defined || argument,
        )
    }
  } else {
    self.bindings.add(
      name,
      if argument {
        "argument"
      } else {
        "local"
      },
      is_internal=internal,
      is_always_defined=always_defined || argument,
    )
  }
  self.slot_binding_ids.set(id, binding_id)
  self.binding_slot_ids.set(binding_id, id)
  self.slot_group.set(id, self.active_loop_groups.last().unwrap_or(0))
  if !fresh {
    match self.pending_source_assignments.get(name) {
      Some(count) => {
        for _ in 0..<count {
          self.bindings.add_assign(binding_id)
        }
        ignore(self.pending_source_assignments.remove(name))
      }
      None => ()
    }
  }
  if always_defined || argument {
    self.slot_always_defined.set(id, true)
  }
  if argument {
    self.slot_argument.set(id, true)
    self.slot_argument_order.push(id)
  }
  if internal {
    self.slot_internal.set(id, true)
  }
  id
}

///|
fn LoweringContext::force_implicit_slot_sort(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_force_implicit.set(id, true)
}

///|
fn LoweringContext::enter_loop_group(
  self : LoweringContext,
  ir : LinearIR,
) -> Unit {
  self.next_loop_group += 1
  let group = self.next_loop_group
  self.active_loop_groups.push(group)
  self.loop_group_newvar_offsets.set(group, ir.statements.length())
}

///|
/// `local next` 的 newvar 属于包含该循环的 scope_block，而不是循环体
/// scope。内层循环创建 state 时，把声明插到外层 body scope 的入口。
fn LoweringContext::emit_loop_state_newvar(
  self : LoweringContext,
  ir : LinearIR,
  slot : SyntaxTree,
) -> Unit {
  let statement = SyntaxTree::node("newvar", [slot])
  let target_group = self.active_loop_groups.last().unwrap_or(0)
  if target_group == 0 {
    ir.statements.push(statement)
  } else {
    let position = self.loop_group_newvar_offsets
      .get(target_group)
      .unwrap_or(ir.statements.length())
    ir.statements.insert(position, statement)
    self.loop_group_newvar_offsets.set(target_group, position + 1)
  }
}

///|
fn LoweringContext::leave_loop_group(self : LoweringContext) -> Unit {
  ignore(self.active_loop_groups.pop())
}

///|
fn LoweringContext::mark_slot_tail_temp(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_tail_temp.set(id, true)
}

///|
fn LoweringContext::mark_slot_structural(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_structural.set(id, true)
}

///|
fn LoweringContext::new_internal_slot(self : LoweringContext) -> SyntaxTree {
  self.new_named_internal_slot("")
}

///|
/// linear_ir 阶段才创建的结果/保存槽不会再经过 scope analyze_variables!。
fn LoweringContext::new_late_internal_slot(
  self : LoweringContext,
) -> SyntaxTree {
  let slot = self.new_internal_slot()
  self.slot_late_internal.set(slot_id_of(slot), true)
  slot
}

///|
fn LoweringContext::new_named_internal_slot(
  self : LoweringContext,
  name : String,
) -> SyntaxTree {
  let id = self.declare_slot(
    name,
    always_defined=true,
    fresh=true,
    internal=true,
  )
  self.slot_ref(name, id)
}

///|
fn LoweringContext::lookup_slot(
  self : LoweringContext,
  name : String,
) -> Int32? {
  self.slot_ids.get(name)
}

///|
fn LoweringContext::binding_id_for_slot(
  self : LoweringContext,
  id : Int32,
) -> Int32 {
  self.slot_binding_ids.get(id).unwrap_or(id)
}

///|
fn LoweringContext::binding_info_for_slot(
  self : LoweringContext,
  id : Int32,
) -> BindingInfo? {
  self.bindings.get(self.binding_id_for_slot(id))
}

///|
fn LoweringContext::predeclare_binding(
  self : LoweringContext,
  name : String,
) -> Int32 {
  let id = match self.predeclared_binding_ids.get(name) {
    Some(id) => id
    None => {
      let id = self.bindings.add(name, "local")
      self.predeclared_binding_ids.set(name, id)
      id
    }
  }
  match self.pending_source_assignments.get(name) {
    Some(count) => {
      for _ in 0..<count {
        self.bindings.add_assign(id)
      }
      ignore(self.pending_source_assignments.remove(name))
    }
    None => ()
  }
  id
}

///|
/// 为尚未创建 slot 的 BindingId 生成入口 newvar 引用。
fn LoweringContext::newvar_ref_for_binding(
  self : LoweringContext,
  name : String,
) -> SyntaxTree {
  match self.lookup_slot(name) {
    Some(id) => self.slot_ref(name, id)
    None => {
      let binding_id = self.predeclare_binding(name)
      SyntaxTree::slot_leaf("0/" + name, binding_id)
    }
  }
}

///|
fn LoweringContext::binding_id_for_name(
  self : LoweringContext,
  name : String,
) -> Int32? {
  match self.lookup_slot(name) {
    Some(slot_id) => Some(self.binding_id_for_slot(slot_id))
    None => self.predeclared_binding_ids.get(name)
  }
}

///|
fn LoweringContext::mark_binding_read_for_slot(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  match self.binding_info_for_slot(id) {
    Some(binding) => binding.is_read = true
    None => ()
  }
}

///|
fn LoweringContext::binding_info_for_node(
  self : LoweringContext,
  node : SyntaxTree,
) -> BindingInfo? {
  if node.binding_id != 0 {
    self.bindings.get(node.binding_id)
  } else {
    None
  }
}

///|
fn LoweringContext::outer_has_slot(
  self : LoweringContext,
  name : String,
) -> Bool {
  match self.outer_ctx {
    Some(outer) => outer.lookup_slot(name) is Some(_)
    None => false
  }
}

///|
fn LoweringContext::_outer_slot_is_ssa_binding(
  self : LoweringContext,
  name : String,
) -> Bool {
  match self.outer_ctx {
    Some(outer) =>
      match outer.lookup_slot(name) {
        Some(id) => outer.slot_ssa_binding.get(id).unwrap_or(false)
        None => false
      }
    None => false
  }
}

///|
fn LoweringContext::_outer_slot_is_boxed_capture(
  self : LoweringContext,
  name : String,
) -> Bool {
  match self.outer_ctx {
    Some(outer) =>
      match outer.lookup_slot(name) {
        Some(id) => outer.closure_boxed_ids.get(id).unwrap_or(false)
        None => false
      }
    None => false
  }
}

///|
fn LoweringContext::is_local_binding(
  self : LoweringContext,
  name : String,
) -> Bool {
  if self.lookup_slot(name) is Some(_) {
    return true
  }
  match self.outer_ctx {
    Some(outer) => outer.is_local_binding(name)
    None => false
  }
}

///|
fn LoweringContext::capture_slot(
  self : LoweringContext,
  name : String,
) -> Int32 {
  match self.captured_indices.get(name) {
    Some(index) => index
    None => {
      let index = self.captured_names.length() + 1
      self.captured_names.push(name)
      self.captured_indices.set(name, index)
      index
    }
  }
}

///|
fn LoweringContext::mark_slot_ssa_binding(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_ssa_binding.set(id, true)
}

///|
fn LoweringContext::mark_slot_defined(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_always_defined.set(id, true)
  let count = self.slot_assignment_count.get(id).unwrap_or(0)
  self.slot_assignment_count.set(id, count + 1)
}

///|
fn LoweringContext::mark_slot_called(
  self : LoweringContext,
  name : String,
) -> Unit {
  match self.slot_ids.get(name) {
    Some(id) => self.slot_called.set(id, true)
    None => ()
  }
}

///|
fn LoweringContext::mark_slot_nospecialize(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_nospecialize.set(id, true)
}

///|
fn LoweringContext::mark_slot_read(self : LoweringContext, id : Int32) -> Unit {
  self.slot_read.set(id, true)
  self.slot_codeinfo_read.set(id, true)
}

///|
/// 编译器生成的槽读取（例如闭包捕获物化），只用于 lowering 文本。
fn LoweringContext::mark_compiler_slot_read(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_read.set(id, true)
}

///|
/// 源码表达式中的 slot 读取；不包含闭包捕获物化等编译器生成读取。
fn LoweringContext::mark_codeinfo_slot_read(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  self.slot_read.set(id, true)
  self.slot_codeinfo_read.set(id, true)
  self.mark_binding_read_for_slot(id)
  if self.slot_is_remapped_argument.get(id).unwrap_or(false) {
    match self.slot_remap_origin.get(id) {
      Some(origin) if origin != id => {
        self.slot_codeinfo_read.set(origin, true)
        self.mark_binding_read_for_slot(origin)
      }
      _ => ()
    }
  }
}

///|
/// 记录当前 lambda 中一次真正的源码赋值，并同步到 argmap 前的原参数。
fn LoweringContext::note_codeinfo_source_assignment(
  self : LoweringContext,
  id : Int32,
) -> Unit {
  if self.slot_is_remapped_argument.get(id).unwrap_or(false) {
    match self.slot_remap_origin.get(id) {
      Some(origin) if origin != id =>
        self.bindings.note_codeinfo_assignment(self.binding_id_for_slot(origin))
      _ => self.bindings.note_codeinfo_assignment(self.binding_id_for_slot(id))
    }
  } else {
    self.bindings.note_codeinfo_assignment(self.binding_id_for_slot(id))
  }
}

///|
fn LoweringContext::note_codeinfo_function_binding(
  self : LoweringContext,
  name : String,
) -> Unit {
  match self.lookup_slot(name) {
    Some(id) => {
      self.slot_function_binding.set(id, true)
      self.note_codeinfo_source_assignment(id)
      self.mark_binding_read_for_slot(id)
    }
    None => ()
  }
}

///|
fn LoweringContext::note_codeinfo_assignment_for_name(
  self : LoweringContext,
  name : String,
) -> Unit {
  // 该函数只用于已经确认的捕获赋值；即使当前 lambda 为 newvar/argmap
  // 建了同名槽，源码 BindingId 仍属于外层 lambda。
  if self.outer_has_slot(name) {
    match self.outer_ctx {
      Some(outer) =>
        match outer.lookup_slot(name) {
          Some(outer_id) => {
            let target_slot = match outer.slot_remap_origin.get(outer_id) {
              Some(origin) if outer.slot_is_remapped_argument
                .get(outer_id)
                .unwrap_or(false) => origin
              _ => outer_id
            }
            self.bindings.note_codeinfo_assignment(
              outer.binding_id_for_slot(target_slot),
            )
          }
          None => ()
        }
      None => ()
    }
  } else {
    match self.lookup_slot(name) {
      Some(id) => self.note_codeinfo_source_assignment(id)
      None => ()
    }
  }
}

///|
fn LoweringContext::slot_header(
  self : LoweringContext,
  ir~ : LinearIR? = None,
) -> String {
  let parts : Array[String] = []
  let final_infos : Array[SlotInfo] = []
  let ordered_ids : Array[Int32] = []
  self.slot_display_ids.clear()
  for id in self.slot_argument_order {
    ordered_ids.push(id)
  }
  let ctor_temp_ids = self.ctor_convert_temp_ids
  for temp_id in ctor_temp_ids {
    if !ordered_ids.contains(temp_id) {
      ordered_ids.push(temp_id)
    }
  }
  for i in 0..<self.slots.length() {
    let id = i + 1
    if self.let_binding_ids.contains(id) && !ordered_ids.contains(id) {
      ordered_ids.push(id)
    }
  }
  let implicit_ids : Array[Int32] = []
  for name in self.implicit_assignment_names {
    match self.slot_ids.get(name) {
      Some(id) if !ordered_ids.contains(id) &&
        !self.ctor_typevar_local_ids.contains(id) &&
        !self.slot_type_is_convert_tmp(id) &&
        !self.slot_is_remapped_argument.get(id).unwrap_or(false) =>
        implicit_ids.push(id)
      _ => ()
    }
  }
  for i in 0..<self.slots.length() {
    let id = i + 1
    if self.slot_force_implicit.contains(id) &&
      !implicit_ids.contains(id) &&
      !ordered_ids.contains(id) {
      implicit_ids.push(id)
    }
  }
  if !self.default_assignment_names.is_empty() {
    // 关键字 body 的默认值 binding 由 desugaring 按参数顺序建立，不能再按
    // 名字排序；其余结构绑定仍保留原 slot 顺序。
    let ordered_default_ids : Array[Int32] = []
    for name in self.default_assignment_names {
      match self.slot_ids.get(name) {
        Some(id) if implicit_ids.contains(id) &&
          !ordered_default_ids.contains(id) => ordered_default_ids.push(id)
        _ => ()
      }
    }
    let remaining_ids : Array[Int32] = []
    for id in implicit_ids {
      if !ordered_default_ids.contains(id) {
        remaining_ids.push(id)
      }
    }
    remaining_ids.sort_by(fn(left, right) {
      let left_name = self.slots[left - 1]
      let right_name = self.slots[right - 1]
      if string_lex_less(left_name, right_name) {
        -1
      } else if string_lex_less(right_name, left_name) {
        1
      } else {
        0
      }
    })
    implicit_ids.clear()
    for id in ordered_default_ids {
      implicit_ids.push(id)
    }
    for id in remaining_ids {
      implicit_ids.push(id)
    }
  } else {
    implicit_ids.sort_by(fn(left, right) {
      let left_name = self.slots[left - 1]
      let right_name = self.slots[right - 1]
      if string_lex_less(left_name, right_name) {
        -1
      } else if string_lex_less(right_name, left_name) {
        1
      } else {
        0
      }
    })
  }
  let local_ids : Array[Int32] = []
  for i in 0..<self.slots.length() {
    let id = i + 1
    if !self.slot_argument.get(id).unwrap_or(false) &&
      !self.ctor_typevar_local_ids.contains(id) &&
      !ctor_temp_ids.contains(id) &&
      !self.let_binding_ids.contains(id) &&
      !self.slot_type_is_convert_tmp(id) {
      local_ids.push(id)
    }
  }
  let mut implicit_index = 0
  let has_argmap_slots = self.slot_is_remapped_argument.values().contains(true)
  let use_binding_order = has_argmap_slots &&
    self.next_loop_group == 0 &&
    self.is_keyword_method_body
  if use_binding_order {
    // compile_lambda 按 locals_capt 的 BindingId 排序，而非按名字或
    // LinearIR 临时变量的创建顺序。预声明的 source binding 保留较小 ID；
    // argmap/new_local_binding 在编译期获得较大 ID。
    let binding_ordered : Array[Int32] = []
    let compiler_ordered : Array[Int32] = []
    for id in local_ids {
      if !ordered_ids.contains(id) && !self.let_binding_ids.contains(id) {
        if self.slot_internal.get(id).unwrap_or(false) &&
          !self.slot_is_remapped_argument.get(id).unwrap_or(false) {
          compiler_ordered.push(id)
        } else if self.slot_is_remapped_argument.get(id).unwrap_or(false) &&
          self.slot_remap_origin.get(id).unwrap_or(0) != 0 &&
          self.slot_type(id) is Some(_) {
          compiler_ordered.push(id)
        } else {
          binding_ordered.push(id)
        }
      }
    }
    for i in 0..<self.slots.length() {
      let id = i + 1
      if self.slot_is_remapped_argument.get(id).unwrap_or(false) &&
        self.slot_type(id) is None &&
        !ordered_ids.contains(id) &&
        !binding_ordered.contains(id) &&
        !compiler_ordered.contains(id) {
        binding_ordered.push(id)
      }
    }
    binding_ordered.sort_by(fn(left, right) {
      let left_bid = self.binding_id_for_slot(left)
      let right_bid = self.binding_id_for_slot(right)
      if left_bid < right_bid {
        -1
      } else if left_bid > right_bid {
        1
      } else if left < right {
        -1
      } else if left > right {
        1
      } else {
        0
      }
    })
    for id in binding_ordered {
      if !self.slot_is_remapped_argument.get(id).unwrap_or(false) {
        ordered_ids.push(id)
      }
    }
    for id in binding_ordered {
      if self.slot_is_remapped_argument.get(id).unwrap_or(false) {
        ordered_ids.push(id)
      }
    }
    compiler_ordered.sort_by(fn(left, right) {
      let left_bid = self.binding_id_for_slot(left)
      let right_bid = self.binding_id_for_slot(right)
      if left_bid < right_bid {
        -1
      } else if left_bid > right_bid {
        1
      } else if left < right {
        -1
      } else if left > right {
        1
      } else {
        0
      }
    })
    for id in compiler_ordered {
      ordered_ids.push(id)
    }
  } else if self.next_loop_group > 0 {
    // 函数外层包含 c/world 等普通局部以及外层迭代器状态；循环 body 的
    // neutral scope 按创建顺序排在其后。结果/分支临时槽留到 argmap 之后。
    for id in local_ids {
      if self.slot_group.get(id).unwrap_or(0) != 0 ||
        self.slot_tail_temp.contains(id) {
        continue
      }
      if implicit_ids.contains(id) && implicit_index < implicit_ids.length() {
        let mut next_implicit = implicit_ids[implicit_index]
        let mut skipped = 0
        while (
                self.slot_group.get(next_implicit).unwrap_or(0) != 0 ||
                self.slot_tail_temp.contains(next_implicit)
              ) &&
              implicit_index + 1 < implicit_ids.length() &&
              skipped < implicit_ids.length() {
          implicit_index += 1
          skipped += 1
          next_implicit = implicit_ids[implicit_index]
        }
        if self.slot_group.get(next_implicit).unwrap_or(0) == 0 &&
          !self.slot_tail_temp.contains(next_implicit) {
          ordered_ids.push(next_implicit)
          implicit_index += 1
        } else {
          ordered_ids.push(id)
        }
      } else {
        ordered_ids.push(id)
      }
    }
    for group in 1..<=self.next_loop_group {
      let structural : Array[Int32] = []
      let assigned : Array[Int32] = []
      for id in local_ids {
        if self.slot_group.get(id).unwrap_or(0) == group &&
          !self.slot_tail_temp.contains(id) {
          if self.slot_structural.contains(id) {
            structural.push(id)
          } else {
            assigned.push(id)
          }
        }
      }
      for id in structural {
        ordered_ids.push(id)
      }
      assigned.sort_by(fn(left, right) {
        let left_name = self.slots[left - 1]
        let right_name = self.slots[right - 1]
        if string_lex_less(left_name, right_name) {
          -1
        } else if string_lex_less(right_name, left_name) {
          1
        } else if left < right {
          -1
        } else if left > right {
          1
        } else {
          0
        }
      })
      for id in assigned {
        ordered_ids.push(id)
      }
    }
  } else {
    for id in local_ids {
      if implicit_ids.contains(id) && implicit_index < implicit_ids.length() {
        ordered_ids.push(implicit_ids[implicit_index])
        implicit_index += 1
      } else {
        ordered_ids.push(id)
      }
    }
  }
  // 类型转换临时槽在 JuliaLowering 中晚于普通局部绑定编号。
  for i in 0..<self.slots.length() {
    let id = i + 1
    if !self.slot_argument.get(id).unwrap_or(false) &&
      !self.ctor_typevar_local_ids.contains(id) &&
      !ordered_ids.contains(id) &&
      self.slot_type_is_convert_tmp(id) {
      ordered_ids.push(id)
    }
  }
  if has_argmap_slots {
    for i in 0..<self.slots.length() {
      let id = i + 1
      if self.slot_is_remapped_argument.get(id).unwrap_or(false) &&
        !ordered_ids.contains(id) {
        ordered_ids.push(id)
      }
    }
    for i in 0..<self.slots.length() {
      let id = i + 1
      if self.slot_tail_temp.contains(id) && !ordered_ids.contains(id) {
        ordered_ids.push(id)
      }
    }
  }
  for i in 0..<self.slots.length() {
    let id = i + 1
    if !has_argmap_slots &&
      self.slot_is_remapped_argument.get(id).unwrap_or(false) {
      ordered_ids.push(id)
    } else if !has_argmap_slots &&
      self.slot_tail_temp.contains(id) &&
      !ordered_ids.contains(id) {
      ordered_ids.push(id)
    } else if self.ctor_typevar_local_ids.contains(id) {
      for temp in self.ctor_new_temps {
        let temp_id = slot_id_of(temp)
        if !ordered_ids.contains(temp_id) {
          ordered_ids.push(temp_id)
        }
      }
      if !ordered_ids.contains(id) {
        ordered_ids.push(id)
      }
    }
  }
  // typed captured local 的作用域绑定顺序为 let 绑定、函数名、普通局部；
  // 类型转换临时槽与 undef 新槽属于线性化阶段，排在源码绑定之后。
  let mut has_typed_capture_box = false
  let mut has_function_binding = false
  let mut has_convert_temp = false
  for i in 0..<self.slots.length() {
    let id = i + 1
    if self.slot_function_binding.get(id).unwrap_or(false) {
      has_function_binding = true
    }
    if self.slot_type_is_convert_tmp(id) {
      has_convert_temp = true
    }
    if self.closure_boxed_ids.get(id).unwrap_or(false) &&
      self.slot_type(id) is Some(_) {
      has_typed_capture_box = true
    }
  }
  if has_typed_capture_box && has_function_binding && has_convert_temp {
    let source_bindings : Array[Int32] = []
    let function_bindings : Array[Int32] = []
    let other_locals : Array[Int32] = []
    let convert_temps : Array[Int32] = []
    let late_locals : Array[Int32] = []
    for id in ordered_ids {
      if self.slot_late_internal.get(id).unwrap_or(false) {
        late_locals.push(id)
      } else if self.slot_type_is_convert_tmp(id) {
        convert_temps.push(id)
      } else if self.slot_function_binding.get(id).unwrap_or(false) {
        function_bindings.push(id)
      } else if self.let_binding_ids.contains(id) {
        source_bindings.push(id)
      } else {
        other_locals.push(id)
      }
    }
    ordered_ids.clear()
    for
      group in [
        source_bindings, function_bindings, other_locals, convert_temps, late_locals,
      ] {
      for id in group {
        ordered_ids.push(id)
      }
    }
  }
  let final_assignment_counts : Map[Int32, Int32] = Map([])
  match ir {
    Some(target) =>
      for statement in target.statements {
        if statement.head == "=" && statement.children().length() >= 1 {
          let lhs = statement.children()[0]
          if lhs.head == "slot" {
            let id = slot_id_of(lhs)
            let count = final_assignment_counts.get(id).unwrap_or(0)
            final_assignment_counts.set(id, count + 1)
          }
        }
      }
    None => ()
  }
  for index in 0..<ordered_ids.length() {
    let old_id = ordered_ids[index]
    let id = index + 1
    self.slot_display_ids.set(old_id, id)
    let name = self.slots[old_id - 1]
    let flags : Array[String] = []
    let source_binding = self.binding_info_for_slot(old_id)
    let is_called = self.slot_called.get(old_id).unwrap_or(false)
    let is_nospecialize = self.slot_nospecialize.get(old_id).unwrap_or(false)
    if is_nospecialize {
      flags.push("nospecialize")
    }
    let runtime_assignments = self.slot_assignment_count
      .get(old_id)
      .unwrap_or(0)
    let source_assignments = match source_binding {
      Some(binding) if binding.is_assigned =>
        if binding.is_assigned_once {
          1
        } else {
          2
        }
      _ => 0
    }
    let assignments = if source_assignments > 0 {
      source_assignments
    } else {
      runtime_assignments
    }
    let is_remapped_argument = self.slot_is_remapped_argument
      .get(old_id)
      .unwrap_or(false)
    let mut was_read = self.slot_read.get(old_id).unwrap_or(false)
    if !is_remapped_argument {
      for (remapped_id, origin_id) in self.slot_remap_origin {
        if origin_id == old_id &&
          self.slot_read.get(remapped_id).unwrap_or(false) {
          was_read = true
        }
      }
    }
    // argmap 新建的局部绑定不参与作用域变量读取统计。
    if !was_read || is_remapped_argument {
      flags.push("!read")
    }
    let is_internal = self.slot_internal.get(old_id).unwrap_or(false)
    let is_argument_slot = self.slot_argument.get(old_id).unwrap_or(false) &&
      !is_remapped_argument
    let has_remapped_binding = self.slot_remap_origin.values().contains(old_id)
    let assigned_once_argument = has_remapped_binding && assignments == 1
    if !is_internal &&
      assignments == 1 &&
      (!is_argument_slot || assigned_once_argument) {
      flags.push("single_assign")
    }
    if is_called {
      flags.push("called")
    }
    if name.has_suffix("...") &&
      assignments == 1 &&
      !flags.contains("single_assign") {
      flags.push("single_assign")
    }
    if is_remapped_argument && !self.slot_read.get(old_id).unwrap_or(false) {
      if !flags.contains("!read") {
        flags.push("!read")
      }
    }
    // CodeInfo 与打印共用同一个 Slot 元数据，不能按最终 IR 中是否出现
    // 读取来重新推断。参数/局部的 source binding 统计优先于编译期临时
    // 赋值次数；argmap 新槽使用自身统计。
    let is_original_argument = self.slot_argument.get(old_id).unwrap_or(false) &&
      !is_remapped_argument
    let is_unused_slot = name == "#unused#"
    let binding_single_assign = match source_binding {
      Some(binding) => binding.is_assigned_once
      None => false
    }
    let final_assignments = final_assignment_counts.get(old_id).unwrap_or(0)
    let codeinfo_source_assignments = match source_binding {
      Some(binding) => self.bindings.codeinfo_assignment_count(binding.id)
      None => 0
    }
    let counted_single_assign = if is_original_argument {
      codeinfo_source_assignments == 1
    } else if codeinfo_source_assignments > 0 {
      codeinfo_source_assignments == 1
    } else if final_assignments > 1 {
      false
    } else if source_assignments > 0 {
      source_assignments == 1
    } else {
      runtime_assignments == 1 || binding_single_assign
    }
    let runtime_single_assign = counted_single_assign && !is_unused_slot
    let binding_is_read = match source_binding {
      Some(binding) => binding.is_read
      None => false
    }
    let codeinfo_was_read = self.slot_codeinfo_read.get(old_id).unwrap_or(false)
    let runtime_is_read = !is_unused_slot &&
      (binding_is_read || codeinfo_was_read)
    let source_is_called = match source_binding {
      Some(binding) => binding.is_called
      None => false
    }
    let mut text = "slot" + subscript(id.to_string()) + "/" + name
    if !flags.is_empty() {
      text += "(" + flags.join(",") + ")"
    }
    parts.push(text)
    final_infos.push({
      name: if name != "#unused#" && name.has_prefix("#arg#") {
        ""
      } else if id > 1 && name.has_prefix("##") {
        name[2:].to_owned()
      } else {
        name
      },
      is_argument: is_original_argument,
      is_read: runtime_is_read && !is_remapped_argument,
      is_single_assign: runtime_single_assign,
      is_called: is_called || source_is_called,
      is_nospecialize,
      is_late_internal: self.slot_late_internal.get(old_id).unwrap_or(false),
      is_captured: match source_binding {
        Some(binding) => binding.is_captured
        None => false
      },
    })
  }
  match ir {
    Some(target) => {
      target.slot_infos = final_infos
      let mapping = Array::make(self.slots.length(), 0)
      for index in 0..<ordered_ids.length() {
        mapping[ordered_ids[index] - 1] = index + 1
      }
      target.slot_id_mapping = mapping
      let binding_mapping : Map[Int32, Int32] = Map([])
      for old_id in ordered_ids {
        binding_mapping.set(
          self.binding_id_for_slot(old_id),
          self.slot_display_ids.get(old_id).unwrap_or(0),
        )
      }
      target.binding_slot_mapping = binding_mapping
    }
    None => ()
  }
  parts.join(" ")
}

///|
fn LoweringContext::mark_slot_defined_text(
  self : LoweringContext,
  text : String,
) -> Unit {
  let id_text = match text.find("/") {
    Some(index) => text[:index].to_owned()
    None => text
  }
  let id = @string.parse_int(id_text) catch { _ => 0 }
  self.mark_slot_defined(id)
}

///|
fn LoweringContext::slot_always_defined(
  self : LoweringContext,
  slot : SyntaxTree,
) -> Bool {
  let id = slot_id_of(slot)
  self.slot_always_defined.get(id).unwrap_or(false)
}

///|
fn LoweringContext::slot_is_argument(
  self : LoweringContext,
  id : Int32,
) -> Bool {
  self.slot_argument.get(id).unwrap_or(false)
}

///|
fn LoweringContext::set_typevar_value(
  self : LoweringContext,
  name : String,
  value : SyntaxTree,
) -> Unit {
  self.typevar_values.set(name, value)
}

///|
fn LoweringContext::typevar_value(
  self : LoweringContext,
  name : String,
) -> SyntaxTree? {
  self.typevar_values.get(name)
}

///|
fn LoweringContext::set_slot_type(
  self : LoweringContext,
  id : Int32,
  ty : @expr.Value,
) -> Unit {
  self.slot_types.set(id, ty)
}

///|
fn LoweringContext::slot_type(
  self : LoweringContext,
  id : Int32,
) -> @expr.Value? {
  self.slot_types.get(id)
}

///|
fn LoweringContext::slot_type_is_convert_tmp(
  self : LoweringContext,
  id : Int32,
) -> Bool {
  match self.slot_types.get(id) {
    Some(@expr.Value::Sym("#convert_tmp")) => true
    _ => false
  }
}

///|
/// 构造函数体里给类型参数同名变量赋值后，该名字在后续类型语法中是值，
/// 不再是方法 static parameter。用 slot type 中显式写入的 `Any` 标记。
fn LoweringContext::slot_type_is_local_value(
  self : LoweringContext,
  name : String,
) -> Bool {
  match self.lookup_slot(name) {
    Some(id) =>
      match self.slot_types.get(id) {
        Some(@expr.Value::Sym("#ctor_local_value")) => true
        _ => false
      }
    None => false
  }
}

///|
fn LoweringContext::in_hard_scope(self : LoweringContext) -> Bool {
  self.hard_scope_depth > 0
}

///|
fn LoweringContext::enter_hard_scope(self : LoweringContext) -> Unit {
  self.scope_marks.push(self.undo_bindings.length())
  self.hard_scope_depth += 1
}

///|
fn LoweringContext::leave_hard_scope(self : LoweringContext) -> Unit {
  self.hard_scope_depth -= 1
  let mark = match self.scope_marks.pop() {
    Some(value) => value
    None => 0
  }
  while self.undo_bindings.length() > mark {
    match self.undo_bindings.pop() {
      Some((name, old)) =>
        match old {
          Some(id) => self.slot_ids.set(name, id)
          None => ignore(self.slot_ids.remove(name))
        }
      None => ()
    }
  }
}

///|
fn LoweringContext::slot_ref(
  self : LoweringContext,
  name : String,
  id : Int32,
) -> SyntaxTree {
  let display_id = match self.slot_display_ids.get(id) {
    Some(mapped) => mapped
    None => id
  }
  SyntaxTree::slot_leaf(
    display_id.to_string() + "/" + name,
    self.binding_id_for_slot(id),
  )
}

///|
fn LoweringContext::constant_value(value : @expr.Value) -> SyntaxTree? {
  let result = LoweringContext::constant_value_untyped(value)
  let is_typed_literal = match value {
    @expr.Value::Int64(_)
    | @expr.Value::Int32(_)
    | @expr.Value::Int16(_)
    | @expr.Value::Int8(_)
    | @expr.Value::UInt8(_)
    | @expr.Value::UInt16(_)
    | @expr.Value::UInt32(_)
    | @expr.Value::UInt64(_)
    | @expr.Value::Float64(_)
    | @expr.Value::Float32(_)
    | @expr.Value::Bool(_)
    | @expr.Value::Str(_)
    | @expr.Value::Char(_)
    | @expr.Value::Nothing => true
    _ => false
  }
  if is_typed_literal {
    match result {
      Some(tree) => {
        tree.literal = Some(value)
        Some(tree)
      }
      None => None
    }
  } else {
    result
  }
}

///|
fn LoweringContext::constant_value_untyped(value : @expr.Value) -> SyntaxTree? {
  match value {
    @expr.Value::Int64(i) =>
      Some(SyntaxTree::leaf("value", value=i.to_string()))
    @expr.Value::Int32(i) =>
      Some(SyntaxTree::leaf("value", value=i.to_string()))
    @expr.Value::Int16(i) =>
      Some(SyntaxTree::leaf("value", value=i.to_string()))
    @expr.Value::Int8(i) => Some(SyntaxTree::leaf("value", value=i.to_string()))
    @expr.Value::UInt8(i) =>
      Some(SyntaxTree::leaf("value", value=format_julia_uint8(i.to_int())))
    @expr.Value::UInt16(i) =>
      Some(SyntaxTree::leaf("value", value="0x" + i.to_string(radix=16)))
    @expr.Value::UInt32(i) =>
      Some(SyntaxTree::leaf("value", value="0x" + i.to_string(radix=16)))
    @expr.Value::UInt64(i) =>
      Some(SyntaxTree::leaf("value", value="0x" + i.to_string(radix=16)))
    @expr.Value::Float64(f) =>
      Some(SyntaxTree::leaf("value", value=format_julia_float(f)))
    @expr.Value::Float32(f) =>
      Some(SyntaxTree::leaf("value", value=format_julia_float32(f)))
    @expr.Value::Bool(true) => Some(SyntaxTree::leaf("value", value="true"))
    @expr.Value::Bool(false) => Some(SyntaxTree::leaf("value", value="false"))
    @expr.Value::Str(s) => Some(SyntaxTree::leaf("value", value=json_quote(s)))
    @expr.Value::Char(bits) =>
      Some(SyntaxTree::leaf("value", value=char_repr(bits)))
    @expr.Value::Nothing => Some(SyntaxTree::leaf("nothing"))
    @expr.Value::Quote(v) =>
      match v {
        @expr.Value::Sym(name) => Some(symbol_node(name))
        _ => {
          let tree = SyntaxTree::leaf("inert", value=@expr.serialize(v))
          // 打印仍使用序列化文本；CodeInfo 的 inert 需要原始 AST 结构。
          tree.literal = Some(v)
          Some(tree)
        }
      }
    @expr.Value::Expr(head="macrocall", args=macro_args) if macro_args.length() >=
      3 =>
      match macro_args[0] {
        @expr.Value::Global(
          name="@uint128_str"
          | "@int128_str"
          | "@big_str",
          ..
        ) =>
          match macro_args[2] {
            @expr.Value::Str(text) =>
              Some(large_integer_node(text, macro_args[0]))
            _ => None
          }
        _ => None
      }
    _ => None
  }
}

///|
fn large_integer_node(text : String, callee : @expr.Value) -> SyntaxTree {
  let lower = text.to_lower()
  let radix = if lower.has_prefix("0x") {
    16
  } else if lower.has_prefix("0b") {
    2
  } else if lower.has_prefix("0o") {
    8
  } else {
    10
  }
  let negative = text.has_prefix("-")
  let digits = if radix == 10 && negative {
    text[1:].to_owned()
  } else if radix != 10 {
    text.exact_view(start=2, end=text.length()).to_owned()
  } else {
    text
  }
  let digits = digits.replace_all(old="_", new="")
  let magnitude = bigint_from_digits(digits, radix)
  match callee {
    @expr.Value::Global(name="@uint128_str", ..) =>
      SyntaxTree::leaf("value", value="0x" + bigint_to_hex(magnitude, 32))
    _ =>
      SyntaxTree::leaf(
        "value",
        value=if negative {
          "-" + bigint_to_decimal(magnitude)
        } else {
          bigint_to_decimal(magnitude)
        },
      )
  }
}

///|
priv struct BigUInt {
  limbs : Array[UInt32]
}

///|
fn bigint_from_digits(digits : String, radix : Int32) -> BigUInt {
  let value = { limbs: [0U], }
  let base = radix.reinterpret_as_uint()
  for c in digits {
    let digit = if c >= '0' && c <= '9' {
      (c.to_int() - '0'.to_int()).reinterpret_as_uint()
    } else if c >= 'a' && c <= 'f' {
      (c.to_int() - 'a'.to_int() + 10).reinterpret_as_uint()
    } else if c >= 'A' && c <= 'F' {
      (c.to_int() - 'A'.to_int() + 10).reinterpret_as_uint()
    } else {
      0U
    }
    let mut carry = digit
    for i in 0..<value.limbs.length() {
      let current = value.limbs[i].to_uint64() * base.to_uint64() +
        carry.to_uint64()
      value.limbs[i] = (current & 0xffffffffUL).to_uint()
      carry = (current >> 32).to_uint()
    }
    while carry > 0U {
      value.limbs.push(carry)
      carry = 0U
    }
  }
  value
}

///|
fn bigint_is_zero(value : BigUInt) -> Bool {
  for limb in value.limbs {
    if limb != 0U {
      return false
    }
  }
  true
}

///|
fn bigint_div_small(value : BigUInt, divisor : UInt32) -> UInt32 {
  let mut remainder = 0UL
  let mut i = value.limbs.length()
  while i > 0 {
    i -= 1
    let current = (remainder << 32) | value.limbs[i].to_uint64()
    value.limbs[i] = (current / divisor.to_uint64()).to_uint()
    remainder = current % divisor.to_uint64()
  }
  while value.limbs.length() > 1 && value.limbs[value.limbs.length() - 1] == 0U {
    value.limbs.pop() |> ignore
  }
  remainder.to_uint()
}

///|
fn bigint_to_decimal(value : BigUInt) -> String {
  if bigint_is_zero(value) {
    return "0"
  }
  let out : Array[Char] = []
  while !bigint_is_zero(value) {
    let digit = bigint_div_small(value, 10U)
    out.push(Int32::unsafe_to_char('0'.to_int() + digit.reinterpret_as_int()))
  }
  let builder = StringBuilder()
  let mut i = out.length()
  while i > 0 {
    i -= 1
    builder.write_char(out[i])
  }
  builder.to_string()
}

///|
fn bigint_to_hex(value : BigUInt, min_width : Int32) -> String {
  let digits = "0123456789abcdef"
  let out : Array[Char] = []
  while !bigint_is_zero(value) {
    let digit = bigint_div_small(value, 16U)
    out.push(digits.get_char(digit.reinterpret_as_int()).unwrap_or('0'))
  }
  while out.length() < min_width {
    out.push('0')
  }
  let builder = StringBuilder()
  let mut i = out.length()
  while i > 0 {
    i -= 1
    builder.write_char(out[i])
  }
  builder.to_string()
}

///|
fn format_julia_uint8(i : Int32) -> String {
  let digits = "0123456789abcdef"
  let high = i / 16
  let low = i % 16
  if high == 0 && low < 10 {
    "0x0" + i.to_string()
  } else if high == 0 {
    "0x0" + digits.get_char(low).unwrap_or('0').to_string()
  } else {
    "0x" +
    digits.get_char(high).unwrap_or('0').to_string() +
    digits.get_char(low).unwrap_or('0').to_string()
  }
}

///|
fn format_julia_float(f : Double) -> String {
  if f.is_nan() {
    "NaN"
  } else if f == 1.0 / 0.0 {
    "Inf"
  } else if f == -1.0 / 0.0 {
    "-Inf"
  } else {
    julia_float_to_string(f)
  }
}

///|
/// Julia Ryu 的指数记法不输出指数正号，并且整数也保留 `.0`。
/// 这里先规范化 MoonBit 的最短表示，再按 Julia 的小数点窗口决定记法。
fn julia_float_to_string(f : Double) -> String {
  let negative = f < 0.0 || (f == 0.0 && f.reinterpret_as_uint64() >> 63 != 0UL)
  let abs_f = if f < 0.0 { -f } else { f }
  let raw = abs_f.to_string()
  let raw_chars = raw.to_array()
  let mut exponent_at = -1
  let mut raw_i = 0
  while raw_i < raw_chars.length() {
    if raw_chars[raw_i] == 'e' || raw_chars[raw_i] == 'E' {
      exponent_at = raw_i
    }
    raw_i += 1
  }
  let mut mantissa = raw
  let mut raw_exponent = 0
  if exponent_at >= 0 {
    let index = exponent_at
    mantissa = raw[0:index].to_owned()
    raw_exponent = @string.parse_int(raw[index + 1:].to_owned()) catch {
      _ => 0
    }
  }
  let mantissa_chars = mantissa.to_array()
  let mut dot = mantissa.length()
  let mut dot_i = 0
  while dot_i < mantissa_chars.length() {
    if mantissa_chars[dot_i] == '.' {
      dot = dot_i
    }
    dot_i += 1
  }
  // 去掉小数点与前导零，得到有效数字和十进制指数。
  let digits_builder = StringBuilder()
  let mut leading_zeros = 0
  let mut seen_nonzero = false
  let mut i = 0
  while i < mantissa_chars.length() {
    let c = mantissa_chars[i]
    if c >= '0' && c <= '9' {
      if c != '0' {
        seen_nonzero = true
      }
      if seen_nonzero {
        digits_builder.write_char(c)
      } else {
        leading_zeros += 1
      }
    }
    i += 1
  }
  let mut digits = digits_builder.to_string()
  let exponent = raw_exponent + dot - leading_zeros - 1
  if !digits.is_empty() {
    // 定点整数末尾的零只用于定位小数点，不属于科学计数法的有效数字。
    let mut significant_end = digits.length()
    while significant_end > 1 && digits[significant_end - 1] == '0' {
      significant_end -= 1
    }
    if significant_end < digits.length() {
      digits = digits[0:significant_end].to_owned()
    }
  }
  let use_exp = exponent < -4 || exponent >= 6
  let sign = if negative { "-" } else { "" }
  if use_exp {
    let mut scientific = ""
    if digits.length() == 0 {
      scientific = "0.0"
    } else if digits.length() == 1 {
      scientific = digits + ".0"
    } else {
      scientific = digits[0:1].to_owned() + "." + digits[1:].to_owned()
    }
    sign + scientific + "e" + exponent.to_string()
  } else if raw_exponent != 0 {
    // 将科学计数法展开为定点，再由下方统一补 `.0`。
    let point = exponent + 1
    let fixed = StringBuilder()
    if point <= 0 {
      fixed.write_string("0.")
      let mut z = 0
      while z < -point {
        fixed.write_char('0')
        z += 1
      }
      fixed.write_string(digits)
    } else if point >= digits.length() {
      fixed.write_string(digits)
      let mut z = digits.length()
      while z < point {
        fixed.write_char('0')
        z += 1
      }
      fixed.write_string(".0")
    } else {
      fixed.write_string(digits[0:point].to_owned())
      fixed.write_char('.')
      fixed.write_string(digits[point:].to_owned())
    }
    sign + fixed.to_string()
  } else {
    let mut result = raw
    if !result.contains(".") {
      result += ".0"
    }
    if negative && !result.has_prefix("-") {
      result = "-" + result
    }
    result
  }
}

///|
fn format_julia_float32(f : Float) -> String {
  let d = f.to_double()
  if d.is_nan() {
    "NaN32"
  } else if d == 1.0 / 0.0 {
    "Inf32"
  } else if d == -1.0 / 0.0 {
    "-Inf32"
  } else {
    let s = f.to_string()
    let with_decimal = if s.contains(".") || s.contains("e") || s.contains("E") {
      s
    } else {
      s + ".0"
    }
    with_decimal + "f0"
  }
}

///|
fn char_repr(bits : UInt32) -> String {
  let b0 = ((bits >> 24) & 0xffU).reinterpret_as_int()
  let b1 = ((bits >> 16) & 0xffU).reinterpret_as_int()
  let b2 = ((bits >> 8) & 0xffU).reinterpret_as_int()
  let b3 = (bits & 0xffU).reinterpret_as_int()
  let cp = if b0 < 0x80 {
    b0
  } else if (b0 & 0xe0) == 0xc0 {
    ((b0 & 0x1f) << 6) | (b1 & 0x3f)
  } else if (b0 & 0xf0) == 0xe0 {
    ((b0 & 0x0f) << 12) | ((b1 & 0x3f) << 6) | (b2 & 0x3f)
  } else if (b0 & 0xf8) == 0xf0 {
    ((b0 & 0x07) << 18) | ((b1 & 0x3f) << 12) | ((b2 & 0x3f) << 6) | (b3 & 0x3f)
  } else {
    b0
  }
  if cp == '\''.to_int() {
    "'\\\''"
  } else if cp == '\\'.to_int() {
    "'\\\\'"
  } else if cp == '\n'.to_int() {
    "'\\n'"
  } else if cp == '\t'.to_int() {
    "'\\t'"
  } else if cp == '\r'.to_int() {
    "'\\r'"
  } else if cp == 27 {
    "'\\e'"
  } else if cp == 8 {
    "'\\b'"
  } else if cp == 12 {
    "'\\f'"
  } else if cp == 11 {
    "'\\v'"
  } else if cp >= 32 && cp != 127 {
    "'" + Int32::unsafe_to_char(cp).to_string() + "'"
  } else if cp == 0 {
    "'\\0'"
  } else if cp <= 0xff {
    let hex = "0123456789abcdef"
    "'\\x" +
    hex.get_char(cp / 16).unwrap_or('0').to_string() +
    hex.get_char(cp % 16).unwrap_or('0').to_string() +
    "'"
  } else if cp <= 0xffff {
    "'\\u" + int_hex_fixed(cp, 4) + "'"
  } else {
    "'\\U" + int_hex_fixed(cp, 8) + "'"
  }
}

///|
fn int_hex_fixed(value : Int32, digits : Int32) -> String {
  let hex = "0123456789abcdef"
  let mut out = ""
  let mut v = value
  for _ in 0..<digits {
    out = hex.get_char(v % 16).unwrap_or('0').to_string() + out
    v /= 16
  }
  out
}

///|
fn json_quote(text : String) -> String {
  let out = StringBuilder()
  out.write_char('"')
  let chars = text.to_array()
  let mut i = 0
  while i < chars.length() {
    let c = chars[i]
    match c {
      '"' => out.write_string("\\\"")
      '\\' => out.write_string("\\\\")
      '\n' => out.write_string("\\n")
      '\r' => out.write_string("\\r")
      '\t' => out.write_string("\\t")
      '\u{1b}' => out.write_string("\\e")
      _ => {
        let cp = c.to_int()
        if cp >= 0xF0000 && cp <= 0xF00FF {
          // 词法层用该私有区标记孤立的 0x80..0xff 字节。
          let byte = cp - 0xF0000
          let hex = "0123456789abcdef"
          out.write_string("\\x")
          out.write_char(hex.get_char((byte / 16).to_int()).unwrap_or('0'))
          out.write_char(hex.get_char((byte % 16).to_int()).unwrap_or('0'))
        } else if cp == '$' {
          out.write_string("\\$")
        } else if cp == 0 &&
          (
            i + 1 >= chars.length() ||
            chars[i + 1].to_int() < '0'.to_int() ||
            chars[i + 1].to_int() > '7'.to_int()
          ) {
          // Julia 对 NUL 使用 \0；后续 8/9 不属于八进制转义。
          out.write_string("\\0")
        } else if cp < 32 || cp == 127 {
          let hex = "0123456789abcdef"
          out.write_string("\\x")
          out.write_char(hex.get_char((cp / 16).to_int()).unwrap_or('0'))
          out.write_char(hex.get_char((cp % 16).to_int()).unwrap_or('0'))
        } else {
          out.write_char(c)
        }
      }
    }
    i += 1
  }
  out.write_char('"')
  out.to_string()
}
