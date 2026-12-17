///|
/// 对应 Core.Compiler.StmtRange；first/last 均为 1-based 且 inclusive。
#derive(Debug, Eq)
pub(all) struct StmtRange {
  first : Int32
  last : Int32
}

///|
/// 块编号为 1-based；preds/succs 中的 0 是官方使用的虚拟入口块。
#derive(Debug)
pub(all) struct BasicBlock {
  range : StmtRange
  preds : Array[Int32]
  succs : Array[Int32]
}

///|
#derive(Debug)
pub(all) struct CFG {
  blocks : Array[BasicBlock]
  /// 对应 Core.Compiler.CFG.index：从第二个块开始，每块第一条指令的
  /// 1-based 编号；最后一个元素是最后一个非 nothing 指令之后的位置。
  index : Array[Int32]
  /// 每条指令到 1-based 块号的映射，供中端分析直接使用。
  inst_blocks : Array[Int32]
}

///|
pub fn CFG::blocks(self : CFG) -> Array[BasicBlock] {
  self.blocks
}

///|
pub fn CFG::index(self : CFG) -> Array[Int32] {
  self.index
}

///|
pub fn CFG::inst_blocks(self : CFG) -> Array[Int32] {
  self.inst_blocks
}

///|
pub fn BasicBlock::range(self : BasicBlock) -> StmtRange {
  self.range
}

///|
pub fn BasicBlock::preds(self : BasicBlock) -> Array[Int32] {
  self.preds
}

///|
pub fn BasicBlock::succs(self : BasicBlock) -> Array[Int32] {
  self.succs
}

///|
/// 对应 Core.Compiler.compute_basic_blocks。
pub fn compute_cfg(ci : CodeInfo) -> CFG {
  let n = ci.code.length()
  if n == 0 {
    return { blocks: [], index: [], inst_blocks: [], }
  }
  let starts = basic_blocks_starts(ci)
  let basic_block_index = starts.copy()
  if !basic_block_index.is_empty() && basic_block_index[0] == 1 {
    ignore(basic_block_index.remove(0))
  }
  let blocks : Array[BasicBlock] = []
  let mut first = 1
  for last_plus_one in basic_block_index {
    blocks.push({
      range: { first, last: last_plus_one - 1, },
      preds: [],
      succs: [],
    })
    first = last_plus_one
  }
  let inst_blocks = Array::make(n, 0)
  for b, block in blocks {
    for inst in block.range.first..<=block.range.last {
      if inst >= 1 && inst <= n {
        inst_blocks[inst - 1] = b + 1
      }
    }
  }
  let block_for_inst = fn(inst : Int32) {
    let mut count = 0
    for start in basic_block_index {
      if start <= inst {
        count += 1
      } else {
        break
      }
    }
    count
  }
  for num, block in blocks {
    let b = num + 1
    if block.range.first == 1 {
      block.preds.push(0)
    }
    let last = block.range.last
    if last < 1 || last > n {
      continue
    }
    let terminator = ci.code[last - 1]
    match terminator {
      IRStatement::Return(_) => continue
      IRStatement::Goto(label~) => {
        let target = block_for_inst(label)
        if target >= 0 && target < blocks.length() {
          blocks[target].preds.push(b)
          block.succs.push(target + 1)
        }
        continue
      }
      IRStatement::GotoIfNot(dest~, ..) => {
        let target = block_for_inst(dest)
        if target != b && target >= 0 && target < blocks.length() {
          blocks[target].preds.push(b)
          block.succs.push(target + 1)
        }
      }
      IRStatement::Enter(catch_dest~, ..) =>
        if catch_dest != 0 {
          let target = block_for_inst(catch_dest)
          if target >= 0 && target < blocks.length() {
            blocks[target].preds.push(b)
            blocks[target].preds.push(0)
            block.succs.push(target + 1)
          }
        }
      _ => ()
    }
    if b < blocks.length() {
      blocks[b].preds.push(b)
      block.succs.push(b + 1)
    }
  }
  { blocks, index: basic_block_index, inst_blocks, }
}

///|
/// 返回包含函数入口 1、尚未 pop 的块起点集合。
fn basic_blocks_starts(ci : CodeInfo) -> Array[Int32] {
  let n = ci.code.length()
  let starts = Set::from_array([1])
  for i, statement in ci.code {
    let idx = i + 1
    match statement {
      IRStatement::Goto(label~) => {
        if idx < n {
          starts.insert(idx + 1)
        }
        starts.insert(label)
      }
      IRStatement::GotoIfNot(dest~, ..) => {
        starts.insert(idx + 1)
        starts.insert(dest)
      }
      IRStatement::Return(_) => if idx < n { starts.insert(idx + 1) }
      IRStatement::Enter(catch_dest~, ..) => {
        // enter 自己结束并开启一个基本块。
        starts.insert(idx)
        starts.insert(idx + 1)
        if catch_dest != 0 {
          starts.insert(catch_dest)
        }
      }
      IRStatement::Other(value) =>
        if value_expr_head(value) == "leave" {
          starts.insert(idx + 1)
        }
      _ => ()
    }
  }
  for i = n; i >= 1; i = i - 1 {
    match ci.code[i - 1] {
      IRStatement::Nothing => ()
      _ => {
        starts.insert(i + 1)
        break
      }
    }
  }
  let result = starts.to_array()
  result.sort()
  result
}

///|
fn value_expr_head(value : IRValue) -> String {
  match value {
    IRValue::Expr(expr) => expr.head
    _ => ""
  }
}
