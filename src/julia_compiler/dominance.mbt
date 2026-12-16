///|
/// 基本块支配关系（块编号为 1-based）。dominators[b] 包含 b 自身；
/// 不可达块的集合为空。idom[b]=0 表示没有直接支配者。
pub(all) struct DominatorTree {
  dominators : Array[Set[Int32]]
  idom : Array[Int32]
  children : Array[Array[Int32]]
  dominance_frontier : Array[Set[Int32]]
}

///|
pub fn DominatorTree::dominates(
  self : DominatorTree,
  block : Int32,
  of : Int32,
) -> Bool {
  if of < 1 || of >= self.dominators.length() {
    false
  } else {
    self.dominators[of].contains(block)
  }
}

///|
pub fn DominatorTree::is_reachable(self : DominatorTree, block : Int32) -> Bool {
  self.dominates(block, block)
}

///|
pub fn DominatorTree::idom(self : DominatorTree, block : Int32) -> Int32 {
  if block < 1 || block >= self.idom.length() {
    0
  } else {
    self.idom[block]
  }
}

///|
pub fn DominatorTree::children(
  self : DominatorTree,
  block : Int32,
) -> Array[Int32] {
  if block < 0 || block >= self.children.length() {
    []
  } else {
    self.children[block].copy()
  }
}

///|
pub fn DominatorTree::frontier(
  self : DominatorTree,
  block : Int32,
) -> Array[Int32] {
  if block < 1 || block >= self.dominance_frontier.length() {
    []
  } else {
    set_sorted(self.dominance_frontier[block])
  }
}

///|
pub fn compute_dominators(cfg : CFG) -> DominatorTree {
  let n = cfg.blocks.length()
  let all : Set[Int32] = Set::new()
  for b in 1..<=n {
    all.add(b)
  }
  let dominators : Array[Set[Int32]] = []
  for _ in 0..<=n {
    dominators.push(Set::new())
  }
  if n >= 1 {
    dominators[1] = Set::from_array([1])
  }
  for b in 2..<=n {
    dominators[b] = all.copy()
  }
  let mut changed = true
  let mut rounds = 0
  while changed && rounds <= n + 1 {
    changed = false
    rounds += 1
    for b in 2..<=n {
      let preds = cfg.blocks[b - 1].preds.filter(fn(p) { p > 0 })
      if preds.is_empty() {
        if !dominators[b].is_empty() {
          dominators[b].clear()
          changed = true
        }
        continue
      }
      let mut new_set : Set[Int32]? = None
      let mut has_reachable_pred = false
      for p in preds {
        if dominators[p].is_empty() {
          continue
        }
        has_reachable_pred = true
        match new_set {
          None => new_set = Some(dominators[p].copy())
          Some(set) => {
            let keep : Set[Int32] = Set::new()
            for value in set {
              if dominators[p].contains(value) {
                keep.add(value)
              }
            }
            new_set = Some(keep)
          }
        }
      }
      let updated = match new_set {
        Some(set) => set
        None => Set::new()
      }
      // 只有从入口可达的块才支配自身；全为死前驱的块保持空集。
      if has_reachable_pred {
        updated.add(b)
      } else {
        updated.clear()
      }
      if !sets_equal(updated, dominators[b]) {
        dominators[b] = updated
        changed = true
      }
    }
  }
  build_dominator_tree(cfg, dominators)
}

///|
fn build_dominator_tree(
  cfg : CFG,
  dominators : Array[Set[Int32]],
) -> DominatorTree {
  let n = cfg.blocks.length()
  let idom : Array[Int32] = Array::make(n + 1, 0)
  let children : Array[Array[Int32]] = []
  for _ in 0..<=n {
    children.push([])
  }
  for b in 2..<=n {
    if dominators[b].is_empty() {
      continue
    }
    let mut best = 0
    for candidate in dominators[b] {
      if candidate == b {
        continue
      }
      if best == 0 || dominators[candidate].contains(best) {
        // candidate 被 best 支配时，candidate 更接近 b。
        best = candidate
      }
    }
    idom[b] = best
    if best >= 0 && best < children.length() {
      children[best].push(b)
    }
  }
  let frontier : Array[Set[Int32]] = []
  for _ in 0..<=n {
    frontier.push(Set::new())
  }
  for b in 1..<=n {
    let preds = cfg.blocks[b - 1].preds.filter(fn(p) { p > 0 })
    if preds.length() < 2 || dominators[b].is_empty() {
      continue
    }
    for p in preds {
      let mut runner = p
      while runner != 0 && runner != idom[b] {
        frontier[runner].add(b)
        runner = idom[runner]
      }
    }
  }
  { dominators, idom, children, dominance_frontier: frontier, }
}

///|
fn set_sorted(set : Set[Int32]) -> Array[Int32] {
  let values = set.to_array()
  values.sort()
  values
}
