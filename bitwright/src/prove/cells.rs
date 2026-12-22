//! Refute array disequality by comparing just the addressed cells.
//!
//! Stores and reads list finitely many indices. If their distinct symbolic
//! forms take pairwise distinct values, a read takes the last write at its
//! own index or the corresponding fresh input cell. Two store chains over
//! the same array agree everywhere else. A counterexample must therefore
//! either alias two different indices or differ at a listed cell. We keep
//! both alternatives in the query and only trust a refutation.
use super::{
    Blaster, Config,
    aig::{Cnf, FALSE, L},
    blast::{self, Bits},
    sat,
};
use crate::{
    BinOp, BitVec, Context, Expr,
    engine::budget::{Counter, Meter},
    expr::OpCode,
    hash::{IdMap, IdSet},
    memory::Memory,
};

type Key = (Option<u32>, BitVec);

struct Plan {
    inputs: Vec<Key>,
    slots: IdMap<u32, usize>,
    guards: Vec<(u32, bool)>,
    left: u32,
    right: u32,
    width: usize,
}

impl Plan {
    fn new(cx: &Context, es: &[Expr], order: &[u32], meter: &mut Meter<'_>) -> Option<Self> {
        if order.len() > 32_000 || cx.any_declared() {
            return None;
        }
        let mut pending: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
        let mut seen = IdSet::default();
        let mut guards = Vec::new();
        let mut pair = None;
        while let Some((id, pos)) = pending.pop() {
            if !seen.insert((id, pos)) {
                continue;
            }
            meter.charge(Counter::NodeVisits, 1).ok()?;
            let n = cx.node(id);
            match (n.op, pos) {
                (OpCode::Not, _) => pending.push((n.a, !pos)),
                (OpCode::And, true) | (OpCode::Or, false) => {
                    pending.extend([(n.a, pos), (n.b, pos)])
                }
                (OpCode::ArrEq, false) => pair = Some((n.a, n.b)),
                _ if !cx.has_arrays(id) => guards.push((id, pos)),
                _ => {}
            }
        }
        let (left, right) = pair?;
        let mut inputs = Vec::new();
        let mut unique = IdMap::default();
        let mut slots = IdMap::default();
        let mut origins = IdMap::default();
        let mut array = None;
        let mut stores = 0;
        meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
        for &id in order {
            let n = cx.node(id);
            match n.op {
                OpCode::ArrSym => {
                    if array.replace(id).is_some() {
                        return None;
                    }
                }
                OpCode::ArrConst | OpCode::ArrIte => return None,
                OpCode::ArrStore | OpCode::ArrSelect => {
                    stores += usize::from(n.op == OpCode::ArrStore);
                    if slots.contains_key(&n.b) {
                        continue;
                    }
                    if cx.has_arrays(n.b) || slots.len() >= 256 {
                        return None;
                    }
                    meter.charge(Counter::PassWork, 256).ok()?;
                    let (base, off) = Memory::split_bounded(cx, cx.handle(n.b), 256).ok()?;
                    let key = (base.map(|v| v.index()), off);
                    if let Some(base) = key.0 {
                        let origin = origins.entry(base).or_insert((n.b, off));
                        if off.is_zero() {
                            *origin = (n.b, off);
                        }
                    }
                    let slot = *unique.entry(key).or_insert_with(|| {
                        let i = inputs.len();
                        inputs.push(key);
                        i
                    });
                    slots.insert(n.b, slot);
                }
                _ if n.op.as_ext().is_some() => return None,
                _ => {}
            }
        }
        let (index, elem) = cx.array_sort_of(array?)?;
        if !(2..=4096).contains(&stores)
            || inputs.len() < 2
            || index.bits() > 64
            || elem.bits() > 128
        {
            return None;
        }
        // Express each group relative to an actual observed address.
        // Range tests often use the same subterm as their lower bound.
        for (base, offset) in &mut inputs {
            if let Some(b) = base {
                let (origin, at) = origins[b];
                *b = origin;
                *offset = BitVec::apply_bin(BinOp::Sub, offset, &at).ok()?;
            }
        }
        Some(Self {
            inputs,
            slots,
            guards,
            left,
            right,
            width: elem.bits() as usize,
        })
    }

    /// (a+i) = (b+j) iff a-b = j-i, with both computations at
    /// the width of the index. This also covers wrapping additions.
    fn aliases(&self, b: &mut Blaster<'_>, meter: &mut Meter<'_>) -> Option<L> {
        use std::collections::{BTreeMap, BTreeSet};
        let mut diffs = BTreeMap::<_, BTreeSet<u64>>::new();
        let mut apart = IdSet::default();
        for &(id, pos) in &self.guards {
            let n = b.cx.node(id);
            if matches!((n.op, pos), (OpCode::Ne, true) | (OpCode::Eq, false))
                && let (Some(&i), Some(&j)) = (self.slots.get(&n.a), self.slots.get(&n.b))
            {
                apart.insert((i.max(j), i.min(j)));
            }
        }
        let mut count = 0;
        for (i, (a, x)) in self.inputs.iter().enumerate() {
            meter.charge(Counter::PassWork, i as u64).ok()?;
            for (j, (d, y)) in self.inputs[..i].iter().enumerate() {
                if a == d || apart.contains(&(i, j)) {
                    continue;
                }
                let (u, v, delta) = if a < d {
                    (*a, *d, BitVec::apply_bin(BinOp::Sub, y, x).ok()?)
                } else {
                    (*d, *a, BitVec::apply_bin(BinOp::Sub, x, y).ok()?)
                };
                if diffs.entry((u, v)).or_default().insert(delta.to_u64()?) {
                    count += 1;
                    if count > 1024 {
                        return None;
                    }
                }
            }
        }
        let mut result = FALSE;
        for ((u, v), values) in diffs {
            let rhs = b.blast(v?).ok()?;
            let w = rhs.len();
            let lhs = match u {
                Some(k) => b.blast(k).ok()?,
                None => blast::small(w, 0),
            };
            let delta = blast::sub(&mut b.g, &lhs, &rhs);
            // Collapse only runs of consecutive unsigned differences.
            // A run straddling zero produces two separate intervals.
            let mut it = values.into_iter().peekable();
            while let Some(lo) = it.next() {
                let mut hi = lo;
                while it.peek().is_some_and(|&n| hi.checked_add(1) == Some(n)) {
                    hi = it.next()?;
                }
                let lower = blast::small(w, lo);
                let possible = if lo == hi {
                    blast::eq(&mut b.g, &delta, &lower)
                } else {
                    let ge = blast::ule(&mut b.g, &lower, &delta);
                    let le = blast::ule(&mut b.g, &delta, &blast::small(w, hi));
                    b.g.and(ge, le)
                };
                result = b.g.or(result, possible);
                if b.g.refused_gate() {
                    return None;
                }
            }
        }
        Some(result)
    }

    fn read(
        &self,
        b: &mut Blaster<'_>,
        mut array: u32,
        slot: usize,
        initial: &[Bits],
        meter: &mut Meter<'_>,
    ) -> Option<Bits> {
        loop {
            let n = b.cx.node(array);
            meter.charge(Counter::NodeVisits, 1).ok()?;
            match n.op {
                OpCode::ArrStore => {
                    if *self.slots.get(&n.b)? == slot {
                        return b.blast(n.c).ok();
                    }
                    array = n.a;
                }
                OpCode::ArrSym => return Some(initial[slot].clone()),
                _ => return None,
            }
        }
    }

    fn encode(&self, b: &mut Blaster<'_>, order: &[u32], meter: &mut Meter<'_>) -> Option<Vec<L>> {
        let initial: Vec<Bits> = (0..self.inputs.len())
            .map(|_| (0..self.width).map(|_| b.g.input()).collect())
            .collect();
        let mut different = self.aliases(b, meter)?;
        // Postorder guarantees every read in an earlier store's value
        // has already been interpreted before that store is consulted.
        for &id in order {
            let n = b.cx.node(id);
            if n.op == OpCode::ArrSelect {
                let bits = self.read(b, n.a, *self.slots.get(&n.b)?, &initial, meter)?;
                if b.bits.insert(id, bits).is_some() {
                    return None;
                }
            }
        }
        for i in 0..initial.len() {
            let a = self.read(b, self.left, i, &initial, meter)?;
            let d = self.read(b, self.right, i, &initial, meter)?;
            let same = blast::eq(&mut b.g, &a, &d);
            different = b.g.or(different, same ^ 1);
        }
        let mut roots = vec![different];
        for &(id, pos) in &self.guards {
            let [bit]: [L; 1] = b.blast(id).ok()?.try_into().ok()?;
            roots.push(bit ^ u32::from(!pos));
        }
        Some(roots)
    }
}

pub(crate) fn refute(
    cx: &mut Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    let Some(plan) = Plan::new(cx, es, order, meter) else {
        return false;
    };
    let cap = cfg.max_nodes.min(250_000);
    let mut b = Blaster::new(cx, cap);
    b.g.limit_nodes(cap);
    let Some(roots) = plan.encode(&mut b, order, meter) else {
        return false;
    };
    if b.too_large
        || b.g.refused_gate()
        || b.g.len() > cap
        || !b.arrays.is_empty()
        || !b.ext_calls.is_empty()
    {
        return false;
    }
    inconsistent(&b.g, &roots, cfg, meter)
}
pub(super) fn inconsistent(
    g: &super::aig::Aig,
    roots: &[L],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    if meter.charge(Counter::PassWork, g.len() as u64).is_err() || meter.deadline_now().is_err() {
        return false;
    }
    // A witness to the relaxation rules out a proof here. Leave the
    // search budget for the original formula, whose models need to
    // satisfy the full array semantics.
    let values = g.eval_words(|k| super::sample(0, k));
    if roots.iter().fold(u64::MAX, |mask, &l| {
        mask & super::aig::Aig::word(&values, l)
    }) != 0
    {
        return false;
    }
    if meter.charge(Counter::PassWork, g.len() as u64).is_err() {
        return false;
    }
    let mut solver = sat::Solver::new();
    let mut cnf = Cnf::encode(g, roots, &mut solver, false);
    for &l in roots {
        cnf.assert(l, &mut solver);
    }
    let limits = sat::Limits {
        conflicts: (cfg.max_conflicts / 4).min(4000),
        propagations: (cfg.max_propagations / 4).min(1_000_000),
    };
    let answer = solver.solve_with_theory(limits, |_, _, _, _| meter.deadline_now().map(|_| None));
    cfg.max_conflicts = cfg.max_conflicts.saturating_sub(solver.conflicts);
    cfg.max_propagations = cfg.max_propagations.saturating_sub(solver.propagations);
    matches!(answer, Ok(sat::Answer::Unsat))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CmpOp, Error, UnOp, Width};

    fn excludes(cx: &mut Context, es: &[Expr], max_nodes: usize) -> bool {
        let roots: Vec<_> = es.iter().map(|e| e.index()).collect();
        let order = cx.post_order_ids(&roots);
        let mut cfg = Config {
            max_nodes,
            ..Config::default()
        };
        let mut meter = Meter::new(cfg.simplify_budget, None);
        refute(cx, es, &order, &mut cfg, &mut meter)
    }

    #[test]
    fn a_wrapping_alias_must_remain_possible() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("a", Width::W8, Width::W8)?;
        let i = cx.symbol("i", Width::W8)?;
        let j = cx.symbol("j", Width::W8)?;
        let zero = cx.zero(Width::W8)?;
        let one = cx.one(Width::W8)?;
        let last = cx.ones(Width::W8)?;
        let next = cx.bin(BinOp::Add, i, one)?;
        let x = cx.array_store(a, next, zero)?;
        let xy = cx.array_store(x, j, one)?;
        let y = cx.array_store(a, j, one)?;
        let yx = cx.array_store(y, next, zero)?;
        let eq = cx.array_eq(xy, yx)?;
        let diff = cx.un(UnOp::Not, eq)?;
        let different = cx.cmp(CmpOp::Ne, next, j)?;
        let wrap = cx.eq(i, last)?;
        let start = cx.eq(j, zero)?;
        assert!(!excludes(&mut cx, &[diff], 2048));
        assert!(!excludes(&mut cx, &[wrap, start, diff], 2048));
        assert!(excludes(&mut cx, &[different, diff], 2048));
        assert!(!excludes(&mut cx, &[different, diff], 1));
        Ok(())
    }
}
