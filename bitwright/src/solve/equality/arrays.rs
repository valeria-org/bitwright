//! Conjunctions of array equalities and disequalities with symbolic indices.
//! Enumerate partitions of the indices, not values of the index sort.
//! Once aliases are fixed a read or a write just copies a cell number.
//! Positive equalities identify cells. A negative equality whose cells
//! are identified at every position refutes that partition.
//!
//! One additional position represents an arbitrary untouched index when
//! the domain has room. Every untouched index has exactly the same rules:
//! writes miss it, no read observes it, and each required array equality
//! applies to it. Thus identified cells there agree *everywhere* outside
//! the partition. For a model we can give all such cells the same default.
//! If there are too few distinct element values, or any declaration rules
//! out the candidate, leave the question to the full solver.

use super::{
    ArraySymbolId, BitVec, Context, Counter, Decision, Expr, IdMap, IdSet, Meter, Model, OpCode,
    prove,
};
use crate::{ConcreteArray, SymbolId, Width};
use std::collections::HashSet;

#[derive(Clone, Copy)]
struct Test {
    a: u32,
    b: u32,
    equal: bool,
    array: bool,
}

fn tests(cx: &Context, es: &[Expr]) -> Option<Vec<Test>> {
    let mut pending: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut out = Vec::new();
    while let Some((id, pos)) = pending.pop() {
        if !seen.insert((id, pos)) {
            continue;
        }
        let n = cx.node(id);
        match (n.op, pos) {
            (OpCode::Not, _) => pending.push((n.a, !pos)),
            (OpCode::And, true) | (OpCode::Or, false) => pending.extend([(n.a, pos), (n.b, pos)]),
            (OpCode::ArrEq | OpCode::Eq | OpCode::Ne, _) => out.push(Test {
                a: n.a,
                b: n.b,
                equal: pos != (n.op == OpCode::Ne),
                array: n.op == OpCode::ArrEq,
            }),
            (OpCode::Const, _) if cx.const_val(id)?.is_zero() != pos => {}
            _ => return None,
        }
    }
    Some(out)
}

struct Points {
    index: Width,
    element: Width,
    ids: Vec<u32>,
    // Expression index to equality class, then pairwise exclusions.
    class: IdMap<u32, usize>,
    apart: Vec<u128>,
}

impl Points {
    fn read(cx: &Context, order: &[u32], tests: &mut Vec<Test>) -> Option<Self> {
        let mut sort = None;
        let mut ids = Vec::new();
        let mut index = IdMap::default();
        for &id in order {
            let n = cx.node(id);
            if let Some(widths) = cx.array_sort_of(id)
                && *sort.get_or_insert(widths) != widths
            {
                return None;
            }
            if matches!(n.op, OpCode::ArrSelect | OpCode::ArrStore) && !index.contains_key(&n.b) {
                if !matches!(cx.node(n.b).op, OpCode::Sym | OpCode::Const) || ids.len() >= 128 {
                    return None;
                }
                index.insert(n.b, ids.len());
                ids.push(n.b);
            }
        }
        let (width, element) = sort?;
        let mut labels: Vec<_> = (0..ids.len()).collect();
        let mut neq = Vec::new();
        tests.retain(|test| {
            let (Some(&a), Some(&b)) = (index.get(&test.a), index.get(&test.b)) else {
                return true;
            };
            if test.equal {
                let (x, y) = (labels[a], labels[b]);
                for v in &mut labels {
                    if *v == x {
                        *v = y;
                    }
                }
            } else {
                neq.push((a, b));
            }
            false
        });
        let mut names = IdMap::default();
        for v in &mut labels {
            let next = names.len();
            *v = *names.entry(*v).or_insert(next);
        }
        let mut apart = vec![0u128; names.len()];
        for (i, &id) in ids.iter().enumerate() {
            index.insert(id, labels[i]);
            if let Some(k) = cx.const_val(id) {
                for (j, &other) in ids[..i].iter().enumerate() {
                    if cx.const_val(other).is_some_and(|x| x != k) {
                        neq.push((i, j));
                    }
                }
            }
        }
        for (i, j) in neq {
            let (a, b) = (labels[i], labels[j]);
            apart[a] |= 1u128 << b;
            apart[b] |= 1u128 << a;
        }
        Some(Self {
            index: width,
            element,
            ids,
            class: index,
            apart,
        })
    }
}

// One slot holds an element. An array occupies consecutive slots, one per
// possible position. Instructions are already in dependency order.
#[derive(Clone, Copy)]
enum Op {
    Load(usize, usize, usize),
    Store(usize, usize, usize, usize),
    Fill(usize, usize),
    Choose {
        dst: usize,
        a: usize,
        b: usize,
        i: usize,
        j: usize,
        array: bool,
    },
}

type Pair = (usize, usize, bool);

#[derive(Default)]
struct Program {
    slots: usize,
    ops: Vec<Op>,
    symbols: Vec<(u32, usize)>,
    constants: Vec<(BitVec, usize)>,
    equal: Vec<Pair>,
    different: Vec<Pair>,
}

impl Program {
    fn compile(
        cx: &Context,
        points: &Points,
        tests: &[Test],
        aliases: &IdMap<u32, u32>,
    ) -> Option<Self> {
        let mut code = Self::default();
        let mut slot = IdMap::default();
        let mut active = IdSet::default();
        let mut todo = Vec::new();
        let stride = points.apart.len() + 1;
        for t in tests {
            todo.extend([(t.a, false), (t.b, false)]);
            while let Some((id, done)) = todo.pop() {
                if slot.contains_key(&id) {
                    continue;
                }
                let n = cx.node(id);
                if n.width != points.element.bits()
                    || (n.op == OpCode::Sym && points.class.contains_key(&id))
                {
                    return None;
                }
                if !done {
                    if !active.insert(id) {
                        return None;
                    }
                    todo.push((id, true));
                    if let Some(&v) = aliases.get(&id) {
                        todo.push((v, false));
                        continue;
                    }
                    match n.op {
                        OpCode::Sym | OpCode::ArrSym | OpCode::Const => {}
                        OpCode::ArrSelect | OpCode::ArrConst => todo.push((n.a, false)),
                        OpCode::ArrStore => todo.extend([(n.a, false), (n.c, false)]),
                        OpCode::ArrIte | OpCode::Select => {
                            todo.extend([(n.b, false), (n.c, false)])
                        }
                        _ => return None,
                    }
                    continue;
                }
                active.remove(&id);
                let dst = if let Some(rhs) = aliases.get(&id) {
                    slot[rhs]
                } else {
                    let dst = code.slots;
                    code.slots += if n.op.is_array_sort() { stride } else { 1 };
                    if code.slots > 1 << 20 {
                        return None;
                    }
                    match n.op {
                        OpCode::Sym | OpCode::ArrSym => {}
                        OpCode::Const => code.constants.push((cx.const_val(id)?, dst)),
                        OpCode::ArrSelect => {
                            code.ops.push(Op::Load(dst, slot[&n.a], points.class[&n.b]))
                        }
                        OpCode::ArrStore => code.ops.push(Op::Store(
                            dst,
                            slot[&n.a],
                            points.class[&n.b],
                            slot[&n.c],
                        )),
                        OpCode::ArrConst => code.ops.push(Op::Fill(dst, slot[&n.a])),
                        OpCode::ArrIte | OpCode::Select => {
                            let c = cx.node(n.a);
                            let (a, b) = match c.op {
                                OpCode::Eq => (slot[&n.b], slot[&n.c]),
                                OpCode::Ne => (slot[&n.c], slot[&n.b]),
                                _ => return None,
                            };
                            code.ops.push(Op::Choose {
                                dst,
                                a,
                                b,
                                i: *points.class.get(&c.a)?,
                                j: *points.class.get(&c.b)?,
                                array: n.op == OpCode::ArrIte,
                            });
                        }
                        _ => return None,
                    }
                    dst
                };
                if matches!(n.op, OpCode::Sym | OpCode::ArrSym) {
                    code.symbols.push((id, dst));
                }
                slot.insert(id, dst);
            }
            let pair = (slot[&t.a], slot[&t.b], t.array);
            if !t.equal {
                code.different.push(pair);
            } else if pair.0 != pair.1 {
                code.equal.push(pair);
            }
        }
        Some(code)
    }

    fn read(cx: &Context, points: &Points, tests: &[Test]) -> Option<Self> {
        // Reuse a defining expression's slots directly. Cyclic equations
        // still work via the ordinary per-cell equality checks below.
        let mut aliases = IdMap::default();
        for t in tests.iter().filter(|t| t.equal) {
            for (a, b) in [(t.a, t.b), (t.b, t.a)] {
                if matches!(cx.node(a).op, OpCode::Sym | OpCode::ArrSym) && a != b {
                    aliases.entry(a).or_insert(b);
                    break;
                }
            }
        }
        Self::compile(cx, points, tests, &aliases).or_else(|| {
            if aliases.is_empty() {
                None
            } else {
                Self::compile(cx, points, tests, &IdMap::default())
            }
        })
    }

    fn run(&self, cells: &mut [usize], position: &[usize], size: usize) {
        for &op in &self.ops {
            match op {
                Op::Load(dst, a, i) => cells[dst] = cells[a + position[i]],
                Op::Store(dst, a, i, v) => {
                    cells.copy_within(a..a + size, dst);
                    cells[dst + position[i]] = cells[v];
                }
                Op::Fill(dst, v) => {
                    let value = cells[v];
                    cells[dst..dst + size].fill(value);
                }
                Op::Choose {
                    dst,
                    a,
                    b,
                    i,
                    j,
                    array,
                } => {
                    let src = if position[i] == position[j] { a } else { b };
                    let len = if array { size } else { 1 };
                    cells.copy_within(src..src + len, dst);
                }
            }
        }
    }
}

struct Cells {
    parent: Vec<usize>,
    size: Vec<usize>,
    changes: Vec<usize>,
}

impl Cells {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
            size: vec![1; n],
            changes: Vec::new(),
        }
    }

    fn root(&self, mut v: usize) -> usize {
        while self.parent[v] != v {
            v = self.parent[v];
        }
        v
    }

    fn join(&mut self, a: usize, b: usize) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        if self.size[a] > self.size[b] {
            std::mem::swap(&mut a, &mut b);
        }
        self.parent[a] = b;
        self.size[b] += self.size[a];
        self.changes.push(a);
    }

    fn reset(&mut self) {
        while let Some(v) = self.changes.pop() {
            self.size[self.parent[v]] -= self.size[v];
            self.parent[v] = v;
        }
    }
}

struct Search<'a> {
    points: &'a Points,
    program: &'a Program,
    order: Vec<usize>,
    position: Vec<usize>,
    members: Vec<u128>,
    values: Vec<usize>,
    cells: Cells,
    left: usize,
    used: usize,
}

fn capacity(w: Width) -> usize {
    1usize
        .checked_shl(u32::from(w.bits()))
        .unwrap_or(usize::MAX)
}

impl<'a> Search<'a> {
    fn new(points: &'a Points, program: &'a Program) -> Self {
        let n = points.apart.len();
        let mut order: Vec<_> = (0..n).collect();
        order.sort_unstable_by_key(|&i| (std::cmp::Reverse(points.apart[i].count_ones()), i));
        Self {
            points,
            program,
            order,
            position: vec![0; n],
            members: vec![0; n],
            values: (0..program.slots).collect(),
            cells: Cells::new(program.slots),
            left: 1 << 17,
            used: 0,
        }
    }

    fn evaluate(&mut self, used: usize, meter: &mut Meter<'_>) -> Option<bool> {
        self.left = self.left.checked_sub(1)?;
        let p = self.program;
        let size = used + usize::from(used < capacity(self.points.index));
        let steps = p.ops.len() + size * (p.equal.len() + p.different.len()) + 1;
        meter.charge(Counter::PassWork, steps as u64).ok()?;
        p.run(&mut self.values, &self.position, size);
        let value = &self.values;
        let cells = &mut self.cells;
        cells.reset();
        for &(a, b, array) in &p.equal {
            for j in 0..if array { size } else { 1 } {
                cells.join(value[a + j], value[b + j]);
            }
        }
        for &(a, b, array) in &p.different {
            if (0..if array { size } else { 1 })
                .all(|j| cells.root(value[a + j]) == cells.root(value[b + j]))
            {
                return Some(false);
            }
        }
        self.used = used;
        Some(true)
    }

    // At most 128 levels. Reuse an existing block or introduce the next
    // block number, enumerating each partition exactly once.
    fn visit(&mut self, depth: usize, used: usize, meter: &mut Meter<'_>) -> Option<bool> {
        let Some(&v) = self.order.get(depth) else {
            return self.evaluate(used, meter);
        };
        let count = (used + 1).min(capacity(self.points.index));
        meter.charge(Counter::PassWork, count as u64).ok()?;
        let bit = 1u128 << v;
        if self.points.apart[v] & bit != 0 {
            return Some(false);
        }
        for i in (0..count).rev() {
            if self.members[i] & self.points.apart[v] != 0 {
                continue;
            }
            self.position[v] = i;
            self.members[i] |= bit;
            if self.visit(depth + 1, used.max(i + 1), meter)? {
                return Some(true);
            }
            self.members[i] ^= bit;
        }
        Some(false)
    }

    fn model(&self, cx: &Context) -> Option<(Model, crate::ArrayModel)> {
        let mut index = Labels::new(self.points.index);
        let mut data = Labels::new(self.points.element);
        let mut model = Vec::new();
        let mut arrays = Vec::new();
        let block = |id: &u32| self.position[self.points.class[id]];
        for id in &self.points.ids {
            if let Some(k) = cx.const_val(*id) {
                index.fix(block(id), k)?;
            }
        }
        for id in &self.points.ids {
            let n = cx.node(*id);
            if n.op == OpCode::Sym {
                model.push((
                    cx.symbol_key(SymbolId(n.a))?.clone(),
                    index.value(block(id))?,
                ));
            }
        }
        let class = |slot| self.cells.root(self.values[slot]);
        for &(k, slot) in &self.program.constants {
            data.fix(class(slot), k)?;
        }
        for &(id, slot) in &self.program.symbols {
            let n = cx.node(id);
            if n.op == OpCode::Sym {
                model.push((
                    cx.symbol_key(SymbolId(n.a))?.clone(),
                    data.value(class(slot))?,
                ));
            } else {
                let key = cx.array_symbol_key(ArraySymbolId(n.a))?.clone();
                let default = if self.used < capacity(self.points.index) {
                    data.value(class(slot + self.used))?
                } else {
                    BitVec::zero(self.points.element)
                };
                let mut a = ConcreteArray::constant(self.points.index, default);
                for i in 0..self.used {
                    let v = data.value(class(slot + i))?;
                    if v != default {
                        a.entries.insert(index.value(i)?, v);
                    }
                }
                arrays.push((key, a));
            }
        }
        Some((model, arrays))
    }
}

/// A distinct concrete value for each class, reserving literal values first.
struct Labels {
    width: Width,
    next: usize,
    values: IdMap<usize, BitVec>,
    reserved: HashSet<BitVec>,
}

impl Labels {
    fn new(width: Width) -> Self {
        Self {
            width,
            next: 0,
            values: IdMap::default(),
            reserved: HashSet::new(),
        }
    }

    fn fix(&mut self, class: usize, v: BitVec) -> Option<()> {
        if self.values.insert(class, v).is_some_and(|x| x != v) {
            return None;
        }
        self.reserved.insert(v);
        Some(())
    }

    fn value(&mut self, class: usize) -> Option<BitVec> {
        if let Some(&v) = self.values.get(&class) {
            return Some(v);
        }
        while self.next < capacity(self.width) {
            let v = BitVec::wrapping_from_u64(self.width, self.next as u64);
            self.next += 1;
            if !self.reserved.contains(&v) {
                self.values.insert(class, v);
                return Some(v);
            }
        }
        None
    }
}

pub(super) fn attempt(
    cx: &Context,
    es: &[Expr],
    order: &[u32],
    meter: &mut Meter<'_>,
) -> Option<Decision> {
    let mut tests = tests(cx, es)?;
    let points = Points::read(cx, order, &mut tests)?;
    let program = Program::read(cx, &points, &tests)?;
    meter.charge(Counter::PassWork, program.slots as u64).ok()?;
    let mut search = Search::new(&points, &program);
    if search.visit(0, 0, meter)? {
        let (model, arrays) = search.model(cx)?;
        Some((prove::IncrementalAnswer::Sat(model), Some(arrays)))
    } else {
        Some((
            prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
            None,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CmpOp, UnOp, engine::Budget, solve::holds_with_arrays, testutil::Rng};

    #[test]
    fn update_programs_against_every_small_array_and_index_assignment() -> Result<(), crate::Error>
    {
        // All 4^4 arrays and both 2-bit indices. Evaluate the original
        // generated operations on ordinary byte arrays alongside the DAG.
        let w = Width::new(2).unwrap();
        let base: Vec<[u8; 4]> = (0..4096)
            .map(|k| std::array::from_fn(|i| ((k >> (4 + 2 * i)) & 3) as u8))
            .collect();
        let at = |i: usize, k: usize| match i {
            0 => k & 3,
            1 => (k >> 2) & 3,
            _ => 0,
        };
        let mut rng = Rng(834579);
        let mut counts = [0usize; 2];
        for _ in 0..600 {
            let mut cx = Context::new();
            let index = [
                cx.symbol("x", w)?,
                cx.symbol("y", w)?,
                cx.constant_u64(w, 0)?,
            ];
            let mut a = vec![cx.array_symbol("a", w, w)?];
            let mut table = vec![base.clone()];
            for i in 1..=7 {
                let arr = rng.below(i) as usize;
                let other = rng.below(i) as usize;
                let pos = rng.below(3) as usize;
                let src = rng.below(3) as usize;
                let literal = rng.chance(1, 4).then(|| rng.below(4));
                let value = if let Some(v) = literal {
                    cx.constant_u64(w, v)?
                } else {
                    cx.array_select(a[other], index[src])?
                };
                a.push(cx.array_store(a[arr], index[pos], value)?);
                let mut next = table[arr].clone();
                for (k, cells) in next.iter_mut().enumerate() {
                    cells[at(pos, k)] = literal.map_or(table[other][k][at(src, k)], |x| x as u8);
                }
                table.push(next);
            }
            let mut es = Vec::new();
            let mut possible = vec![true; 4096];
            for _ in 0..1 + rng.below(3) {
                let x = rng.below(8) as usize;
                let y = (x + 1 + rng.below(7) as usize) % 8;
                let equal = rng.chance(1, 2);
                let eq = cx.array_eq(a[x], a[y])?;
                es.push(if equal { eq } else { cx.un(UnOp::Not, eq)? });
                for (k, ok) in possible.iter_mut().enumerate() {
                    *ok &= (table[x][k] == table[y][k]) == equal;
                }
            }
            if rng.chance(1, 2) {
                es.push(cx.cmp(CmpOp::Ne, index[0], index[1])?);
                for (k, ok) in possible.iter_mut().enumerate() {
                    *ok &= at(0, k) != at(1, k);
                }
            }
            let order = cx.post_order_ids(&es.iter().map(|e| e.index()).collect::<Vec<_>>());
            let mut meter = Meter::new(Budget::default(), None);
            let sat = possible.into_iter().any(|v| v);
            if let Some((r, arrays)) = attempt(&cx, &es, &order, &mut meter) {
                match r {
                    prove::IncrementalAnswer::Sat(m) => {
                        assert!(sat);
                        assert!(holds_with_arrays(&mut cx, &es, &m, &arrays.unwrap())?);
                    }
                    prove::IncrementalAnswer::Unsat(_) => assert!(!sat),
                    _ => unreachable!(),
                }
                counts[sat as usize] += 1;
            }
        }
        assert!(counts.into_iter().all(|n| n > 40), "{counts:?}");
        Ok(())
    }

    #[test]
    fn untouched_cells_disappear_only_when_all_indices_are_written() -> Result<(), crate::Error> {
        let mut cx = Context::new();
        let mut meter = Meter::new(Budget::default(), None);
        for w in [Width::W1, Width::W8] {
            let i = cx.constant_u64(w, 0)?;
            let j = cx.constant_u64(w, 1)?;
            let x = cx.constant_u64(Width::W8, 3)?;
            let y = cx.constant_u64(Width::W8, 5)?;
            let original = cx.array_const(w, x)?;
            let expected = cx.array_const(w, y)?;
            let first = cx.array_store(original, i, y)?;
            let second = cx.array_store(first, j, y)?;
            let eq = cx.array_eq(second, expected)?;
            let ne = cx.un(UnOp::Not, eq)?;
            let order = cx.post_order_ids(&[ne.index()]);
            let (answer, _) = attempt(&cx, &[ne], &order, &mut meter).unwrap();
            assert_eq!(
                matches!(answer, prove::IncrementalAnswer::Unsat(_)),
                w == Width::W1
            );
        }
        Ok(())
    }
}
