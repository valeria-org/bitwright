//! Refute order and preservation counterexamples over small array ranges.
//!
//! A strict inversion x < y can be witnessed by a single threshold t = y.
//! Mark every element below t. A comparison between unlike marks must
//! put the marked value first. Comparisons within one class may choose
//! either outcome. For preservation, mark all copies of one missing
//! value instead, allowing every comparator to choose either outcome.
//! Each abstraction includes every concrete counterexample of its kind.
//! Both must be impossible to refute a disjunction of the two.
use super::{
    Config,
    aig::{Aig, FALSE, L, TRUE},
    cells,
};
use crate::{
    BinOp, BitVec, Context, Expr,
    engine::budget::{Counter, Meter},
    expr::OpCode,
    hash::{IdMap, IdSet},
    memory::Memory,
};

mod membership;

const MAX_CELLS: usize = 64;

struct Goals {
    less: Vec<(u32, u32)>,
    missing: Vec<u32>,
    // Every concrete execution reaching the missing-value test must
    // pick one of these cells of the initial array.
    domain: Domain,
}

struct Domain {
    base: Option<u32>,
    cells: IdMap<BitVec, usize>,
}

fn parts(
    cx: &Context,
    root: (u32, bool),
    conjunction: bool,
    meter: &mut Meter<'_>,
) -> Option<Vec<(u32, bool)>> {
    let mut out = Vec::new();
    let mut work = vec![root];
    let mut seen = IdSet::default();
    while let Some((id, positive)) = work.pop() {
        if !seen.insert((id, positive)) {
            continue;
        }
        meter.charge(Counter::NodeVisits, 1).ok()?;
        let n = cx.node(id);
        if n.op == OpCode::Not {
            work.push((n.a, !positive));
        } else if matches!(n.op, OpCode::Or | OpCode::And)
            && (n.op == OpCode::And) == (positive == conjunction)
        {
            work.extend([(n.a, positive), (n.b, positive)]);
        } else {
            out.push((id, positive));
        }
    }
    Some(out)
}

fn split(cx: &Context, id: u32, meter: &mut Meter<'_>) -> Option<(Option<u32>, BitVec)> {
    meter.charge(Counter::PassWork, MAX_CELLS as u64).ok()?;
    let (b, d) = Memory::split_bounded(cx, cx.handle(id), MAX_CELLS).ok()?;
    Some((b.map(|x| x.index()), d))
}

impl Domain {
    fn interval(cx: &Context, lo: u32, hi: u32, meter: &mut Meter<'_>) -> Option<Self> {
        let (base, mut start) = split(cx, lo, meter)?;
        let (end, stop) = split(cx, hi, meter)?;
        if end != base {
            return None;
        }
        let size = BitVec::apply_bin(BinOp::Sub, &stop, &start)
            .ok()?
            .to_u64()?;
        if size == 0 || size > MAX_CELLS as u64 {
            return None;
        }
        // Under lo <= i < hi there is no unsigned wrap between the
        // evaluated endpoints. Their distance is the modular difference.
        let mut cells = IdMap::default();
        for j in 0..size {
            cells.insert(start, j as usize);
            start = BitVec::apply_bin(
                BinOp::Add,
                &start,
                &BitVec::wrapping_from_u64(start.width(), 1),
            )
            .ok()?;
        }
        Some(Self { base, cells })
    }

    fn observed(cx: &Context, order: &[u32], meter: &mut Meter<'_>) -> Option<Self> {
        let mut base = None;
        let mut cells = IdMap::default();
        let mut seen = IdSet::default();
        for &id in order {
            let n = cx.node(id);
            if matches!(n.op, OpCode::ArrSelect | OpCode::ArrStore)
                && seen.insert(n.b)
                && !cx.has_arrays(n.b)
            {
                let (b, off) = split(cx, n.b, meter)?;
                if *base.get_or_insert(b) != b {
                    return None;
                }
                let i = cells.len();
                cells.entry(off).or_insert(i);
                if cells.len() > MAX_CELLS {
                    return None;
                }
            }
        }
        Some(Self { base: base?, cells })
    }
}

fn preservation(
    cx: &Context,
    root: (u32, bool),
    array: u32,
    meter: &mut Meter<'_>,
) -> Option<(Domain, Vec<u32>)> {
    let mut different = Vec::new();
    let mut lower = IdMap::default();
    let mut upper = IdMap::default();
    for (id, pos) in parts(cx, root, true, meter)? {
        let n = cx.node(id);
        match (n.op, pos) {
            (OpCode::Eq, false) | (OpCode::Ne, true) => different.push((n.a, n.b)),
            (OpCode::Ule, true) => {
                lower.insert(n.b, n.a);
            }
            (OpCode::Ult, false) => {
                lower.insert(n.a, n.b);
            }
            (OpCode::Ult, true) => {
                upper.insert(n.a, n.b);
            }
            (OpCode::Ule, false) => {
                upper.insert(n.b, n.a);
            }
            _ => {}
        }
    }
    let &(a, b) = different.first()?;
    for candidate in [a, b] {
        let n = cx.node(candidate);
        if n.op != OpCode::ArrSelect || n.a != array {
            continue;
        }
        let (Some(&lo), Some(&hi)) = (lower.get(&n.b), upper.get(&n.b)) else {
            continue;
        };
        let outputs: Vec<_> = different
            .iter()
            .filter_map(|&(x, y)| {
                if candidate == x {
                    Some(y)
                } else if candidate == y {
                    Some(x)
                } else {
                    None
                }
            })
            .collect();
        if outputs.len() < 2 {
            continue;
        }
        if let Some(domain) = Domain::interval(cx, lo, hi, meter) {
            return Some((domain, outputs));
        }
    }
    None
}

impl Goals {
    fn parse(
        cx: &Context,
        root: u32,
        array: u32,
        order: &[u32],
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        let mut less = Vec::new();
        let mut missing = Vec::new();
        let mut domain = None;
        for (id, positive) in parts(cx, (root, true), false, meter)? {
            let n = cx.node(id);
            match (n.op, positive) {
                (OpCode::Ult, true) => less.push((n.a, n.b)),
                (OpCode::Ule, false) => less.push((n.b, n.a)),
                (OpCode::Eq, false) | (OpCode::Ne, true) => {
                    less.extend([(n.a, n.b), (n.b, n.a)]);
                }
                _ if domain.is_none() => {
                    let (span, outputs) = preservation(cx, (id, positive), array, meter)?;
                    missing = outputs;
                    domain = Some(span);
                }
                _ => return None,
            }
        }
        if less.is_empty() && missing.is_empty() {
            return None;
        }
        let domain = match domain {
            Some(d) => d,
            None => Domain::observed(cx, order, meter)?,
        };
        Some(Self {
            less,
            missing,
            domain,
        })
    }
}

/// A one-hot vector naming the concrete offset reached by each index.
/// The choice may depend on earlier cell comparisons.
type Address = Vec<L>;

/// A mark may be absent from every output only if both arms that
/// deliver it are disabled, or it was already absent before an exchange.
enum Transfer {
    Choice { result: L, test: L, yes: L, no: L },
    Exchange { before: u32, after: u32 },
}

struct Circuit {
    transfers: Vec<Transfer>,
    g: Aig,
    marks: IdMap<u32, L>,
    reads: IdMap<(u32, u32), L>,
    controls: IdMap<u32, L>,
    addresses: IdMap<u32, Address>,
    arrays: IdMap<u32, Vec<L>>,
    ordered: bool,
}

fn combine(g: &mut Aig, c: L, t: &[L], e: &[L]) -> Vec<L> {
    t.iter().zip(e).map(|(&x, &y)| g.mux(c, x, y)).collect()
}

/// Test up to 64 conjunctions in parallel. Each bit in known[l] means
/// that the corresponding pair of assumptions implies literal l. An
/// asserted AND forces both children. A forward pass then propagates
/// known inputs through the gates, possibly finding contradictions.
/// Every pair left undecided is still checked by SAT.
fn conflicting(g: &Aig, pairs: &[(L, L)], meter: &mut Meter<'_>) -> Option<u64> {
    debug_assert!(pairs.len() <= u64::BITS as usize);
    meter.charge(Counter::PassWork, 2 * g.len() as u64).ok()?;
    let mut known = vec![0_u64; 2 * g.len()];
    known[TRUE as usize] = u64::MAX;
    for (i, &(a, b)) in pairs.iter().enumerate() {
        known[a as usize] |= 1 << i;
        known[b as usize] |= 1 << i;
    }
    for i in (1..g.len()).rev() {
        let yes = known[2 * i];
        if yes != 0
            && let Some((a, b)) = g.gate(i)
        {
            known[a as usize] |= yes;
            known[b as usize] |= yes;
        }
    }
    let mut failed = known[FALSE as usize];
    for i in 1..g.len() {
        if let Some((a, b)) = g.gate(i) {
            known[2 * i] |= known[a as usize] & known[b as usize];
            known[2 * i + 1] |= known[(a ^ 1) as usize] | known[(b ^ 1) as usize];
        }
        failed |= known[2 * i] & known[2 * i + 1];
    }
    Some(failed)
}

impl Circuit {
    fn control(&mut self, cx: &Context, id: u32) -> Option<L> {
        let n = cx.node(id);
        let b = &self.controls;
        let g = &mut self.g;
        Some(match n.op {
            OpCode::Const => u32::from(!cx.const_val(id)?.is_zero()),
            OpCode::Not => *b.get(&n.a)? ^ 1,
            OpCode::And => g.and(*b.get(&n.a)?, *b.get(&n.b)?),
            OpCode::Or => g.or(*b.get(&n.a)?, *b.get(&n.b)?),
            OpCode::Xor => g.xor(*b.get(&n.a)?, *b.get(&n.b)?),
            OpCode::Select => g.mux(*b.get(&n.a)?, *b.get(&n.b)?, *b.get(&n.c)?),
            OpCode::Eq | OpCode::Ne if cx.wid(n.a) == 1 => {
                g.xor(*b.get(&n.a)?, *b.get(&n.b)?) ^ u32::from(n.op == OpCode::Eq)
            }
            OpCode::Eq | OpCode::Ne
                if self.addresses.contains_key(&n.a) && self.addresses.contains_key(&n.b) =>
            {
                let mut same = FALSE;
                for (&x, &y) in self.addresses[&n.a].iter().zip(&self.addresses[&n.b]) {
                    let hit = g.and(x, y);
                    same = g.or(same, hit);
                }
                same ^ u32::from(n.op == OpCode::Ne)
            }
            OpCode::Ult | OpCode::Ule if self.ordered && self.marks.contains_key(&n.a) => {
                let x = self.marks[&n.a];
                let y = *self.marks.get(&n.b)?;
                let across = g.xor(x, y);
                let free = g.input();
                g.mux(across, x, free)
            }
            _ => g.input(),
        })
    }

    fn choose(&mut self, cx: &Context, test: u32, x: L, y: L) -> Option<L> {
        let c = cx.node(test);
        // Min and max commute with thresholding, even on ties. The
        // operands may have been reached through a selected address.
        if self.ordered
            && matches!(c.op, OpCode::Ult | OpCode::Ule)
            && let (Some(&a), Some(&b)) = (self.marks.get(&c.a), self.marks.get(&c.b))
        {
            if (a, b) == (x, y) {
                return Some(self.g.or(x, y));
            }
            if (a, b) == (y, x) {
                return Some(self.g.and(x, y));
            }
        }
        let test = *self.controls.get(&test)?;
        let result = self.g.mux(test, x, y);
        if !self.ordered {
            self.transfers.push(Transfer::Choice {
                result,
                test,
                yes: x,
                no: y,
            });
        }
        Some(result)
    }

    /// Reading at a conditional index is a choice between two reads.
    /// The work bound cuts off both deep and highly shared choices.
    fn read(
        &mut self,
        cx: &Context,
        array: u32,
        index: u32,
        left: &mut usize,
        meter: &mut Meter<'_>,
    ) -> Option<L> {
        *left = left.checked_sub(1)?;
        meter.charge(Counter::PassWork, 1).ok()?;
        let n = cx.node(index);
        if n.op == OpCode::Select {
            if let Some(&v) = self.reads.get(&(array, index)) {
                return Some(v);
            }
            let x = self.read(cx, array, n.b, left, meter)?;
            let y = self.read(cx, array, n.c, left, meter)?;
            let v = self.choose(cx, n.a, x, y)?;
            // Index DAGs can have exponentially many paths. Share
            // both the resulting gate and the transfer that justified it.
            if self.reads.len() >= 65_536 {
                return None;
            }
            self.reads.insert((array, index), v);
            return Some(v);
        }
        let pos = self
            .addresses
            .get(&index)?
            .iter()
            .position(|&x| x == TRUE)?;
        Some(self.arrays.get(&array)?[pos])
    }

    fn mark(&mut self, cx: &Context, id: u32, meter: &mut Meter<'_>) -> Option<L> {
        let n = cx.node(id);
        Some(match n.op {
            OpCode::ArrSelect if self.addresses.contains_key(&n.b) => {
                self.read(cx, n.a, n.b, &mut (2 * MAX_CELLS), meter)?
            }
            OpCode::Select => {
                let x = *self.marks.get(&n.b)?;
                let y = *self.marks.get(&n.c)?;
                self.choose(cx, n.a, x, y)?
            }
            _ => self.g.input(),
        })
    }

    fn store(&mut self, cx: &Context, id: u32, meter: &mut Meter<'_>) -> Option<()> {
        let n = cx.node(id);
        let value = *self.marks.get(&n.c)?;
        let mut update: Vec<_> = self
            .arrays
            .get(&n.a)?
            .iter()
            .zip(self.addresses.get(&n.b)?)
            .map(|(&old, &p)| self.g.mux(p, value, old))
            .collect();
        let prev = cx.node(n.a);
        // Two stores exchange the old marks if each writes the
        // mark read at the other's address. If they alias, neither
        // mark changes. A constant first address still has its new
        // mark after the second write, regardless of that alias.
        if prev.op == OpCode::ArrStore
            && let Some(i) = self.addresses.get(&prev.b)?.iter().position(|&x| x == TRUE)
            && value == self.arrays.get(&prev.a)?[i]
            && let Some(&v) = self.marks.get(&prev.c)
            && v == self.read(cx, prev.a, n.b, &mut (2 * MAX_CELLS), meter)?
        {
            if self.ordered {
                update[i] = v;
            } else {
                self.transfers.push(Transfer::Exchange {
                    before: prev.a,
                    after: id,
                });
            }
        }
        self.arrays.insert(id, update);
        Some(())
    }

    /// Propagate absence backwards before asking SAT. Complementary
    /// selectors make the same input available along either branch.
    fn absent(&self, outputs: &[u32], meter: &mut Meter<'_>) -> Option<IdSet<L>> {
        let mut absent = IdSet::default();
        for output in outputs {
            absent.insert(*self.marks.get(output)?);
        }
        let mut conditions = IdSet::default();
        for transfer in self.transfers.iter().rev() {
            meter.charge(Counter::PassWork, 1).ok()?;
            match *transfer {
                Transfer::Choice {
                    result,
                    test,
                    yes,
                    no,
                } if absent.contains(&result) => {
                    for (value, condition) in [(yes, test), (no, test ^ 1)] {
                        if condition == TRUE || conditions.contains(&(value, condition ^ 1)) {
                            absent.insert(value);
                        } else {
                            conditions.insert((value, condition));
                        }
                    }
                }
                Transfer::Exchange { before, after }
                    if self.arrays[&after].iter().all(|l| absent.contains(l)) =>
                {
                    absent.extend(self.arrays[&before].iter().copied());
                }
                _ => {}
            }
        }
        Some(absent)
    }

    fn encode(
        &mut self,
        cx: &Context,
        goals: &Goals,
        order: &[u32],
        array: u32,
        meter: &mut Meter<'_>,
    ) -> Option<L> {
        let (ix, el) = cx.array_sort_of(array)?;
        let domain = &goals.domain;
        let size = domain.cells.len();
        if !(2..=MAX_CELLS).contains(&size) {
            return None;
        }
        for &id in order {
            let n = cx.node(id);
            meter.charge(Counter::PassWork, 1 + size as u64).ok()?;
            if self.g.refused_gate() {
                return None;
            }
            match n.op {
                OpCode::ArrSym => {
                    self.arrays
                        .insert(id, (0..size).map(|_| self.g.input()).collect());
                    continue;
                }
                OpCode::ArrStore => {
                    self.store(cx, id, meter)?;
                    continue;
                }
                OpCode::ArrIte => {
                    // Every cell takes the same branch. Reuse scalar
                    // choice so a conditional exchange also exposes
                    // the min/max relation of the two written cells.
                    let mut selected = Vec::with_capacity(size);
                    for i in 0..size {
                        let yes = self.arrays.get(&n.b)?[i];
                        let no = self.arrays.get(&n.c)?[i];
                        selected.push(if yes == no {
                            yes
                        } else {
                            self.choose(cx, n.a, yes, no)?
                        });
                    }
                    self.arrays.insert(id, selected);
                    continue;
                }
                OpCode::ArrConst | OpCode::ArrEq => return None,
                _ if n.op.as_ext().is_some() => return None,
                _ => {}
            }
            if n.width == ix.bits() {
                if n.op == OpCode::Select {
                    if let (Some(t), Some(e)) = (self.addresses.get(&n.b), self.addresses.get(&n.c))
                    {
                        let selected = combine(&mut self.g, *self.controls.get(&n.a)?, t, e);
                        self.addresses.insert(id, selected);
                    }
                } else if !cx.has_arrays(id) {
                    let (base, off) = split(cx, id, meter)?;
                    if base == domain.base
                        && let Some(&j) = domain.cells.get(&off)
                    {
                        let mut key = vec![FALSE; size];
                        key[j] = TRUE;
                        self.addresses.insert(id, key);
                    }
                }
            }
            if n.width == el.bits() {
                let v = self.mark(cx, id, meter)?;
                self.marks.insert(id, v);
            } else if n.width == 1 {
                let v = self.control(cx, id)?;
                self.controls.insert(id, v);
            }
        }
        let mut bad = FALSE;
        if self.ordered {
            let pairs: Vec<_> = goals
                .less
                .iter()
                .map(|(a, b)| Some((*self.marks.get(a)?, *self.marks.get(b)? ^ 1)))
                .collect::<Option<_>>()?;
            let mut failed = if pairs.len() <= u64::BITS as usize {
                conflicting(&self.g, &pairs, meter)?
            } else {
                0
            };
            for (x, y) in pairs {
                let skip = failed & 1 != 0;
                failed >>= 1;
                if skip {
                    continue;
                }
                let inversion = self.g.and(x, y);
                bad = self.g.or(bad, inversion);
            }
        } else {
            let absent = self.absent(&goals.missing, meter)?;
            for &initial in self.arrays.get(&array)? {
                if !absent.contains(&initial) {
                    bad = self.g.or(bad, initial);
                }
            }
            for output in &goals.missing {
                bad = self.g.and(bad, *self.marks.get(output)? ^ 1);
            }
        }
        Some(bad)
    }
}

fn attempt(
    cx: &Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    let [root] = es else {
        return None;
    };
    if order.len() > 32_000 || cx.any_declared() {
        return None;
    }
    let mut syms = order
        .iter()
        .copied()
        .filter(|&id| cx.node(id).op == OpCode::ArrSym);
    let array = syms.next()?;
    if syms.next().is_some() || cx.wid(array) < 2 {
        return None;
    }
    let goals = Goals::parse(cx, root.index(), array, order, meter)?;
    let cap = cfg.max_nodes.min(250_000);
    for ordered in [false, true] {
        if (ordered && goals.less.is_empty()) || (!ordered && goals.missing.is_empty()) {
            continue;
        }
        let mut c = Circuit {
            transfers: Vec::new(),
            g: Aig::new(),
            marks: IdMap::default(),
            reads: IdMap::default(),
            controls: IdMap::default(),
            arrays: IdMap::default(),
            addresses: IdMap::default(),
            ordered,
        };
        c.g.limit_nodes(cap);
        let bad = c.encode(cx, &goals, order, array, meter)?;
        if c.g.len() > cap
            || c.g.refused_gate()
            || (bad != FALSE && !cells::inconsistent(&c.g, &[bad], cfg, meter))
        {
            return Some(false);
        }
    }
    Some(true)
}

pub(crate) fn refute(
    cx: &Context,
    es: &[Expr],
    order: &[u32],
    cfg: &mut Config,
    meter: &mut Meter<'_>,
) -> bool {
    attempt(cx, es, order, cfg, meter).unwrap_or(false)
        || membership::refute(cx, es, order, cfg, meter).unwrap_or(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CmpOp, Error, Width, engine::Budget};

    #[test]
    fn conflicting_lanes_are_impossible_for_every_assignment() {
        let mut g = Aig::new();
        let x = g.input();
        let y = g.input();
        let a = g.and(x, y);
        let b = g.or(x, y);
        let c = g.mux(y, x, a);
        let choices = [FALSE, TRUE, x, x ^ 1, y, a, b ^ 1, c];
        let pairs = choices
            .into_iter()
            .flat_map(|x| choices.map(move |y| (x, y)))
            .collect::<Vec<_>>();
        let mut meter = Meter::new(Budget::default(), None);
        let conflicts = conflicting(&g, &pairs, &mut meter).unwrap();
        assert_ne!(conflicts, 0);
        assert_ne!(conflicts, u64::MAX);
        for i in 0..4 {
            let model = g.eval_all(|v| i & (1 << v) != 0);
            for (j, &(x, y)) in pairs.iter().enumerate() {
                if conflicts & (1 << j) != 0 {
                    assert!(!Aig::value(&model, x) || !Aig::value(&model, y));
                }
            }
        }
        let mut meter = Meter::new(Budget::ZERO, None);
        assert!(conflicting(&g, &pairs, &mut meter).is_none());
    }

    fn excludes(cx: &mut Context, e: Expr, cap: usize) -> bool {
        let order = cx.post_order_ids(&[e.index()]);
        let mut cfg = Config {
            max_nodes: cap,
            ..Config::default()
        };
        let mut meter = Meter::new(cfg.simplify_budget, None);
        refute(cx, &[e], &order, &mut cfg, &mut meter)
    }

    #[test]
    fn guarded_exchange_orders_both_cells_only_with_the_right_polarity() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.array_symbol("input", Width::W8, Width::W32)?;
        let lo = cx.zero(Width::W8)?;
        let hi = cx.one(Width::W8)?;
        let x = cx.array_select(a, lo)?;
        let y = cx.array_select(a, hi)?;
        let t = cx.array_store(a, lo, y)?;
        let swapped = cx.array_store(t, hi, x)?;
        let guard = cx.cmp(CmpOp::Ult, y, x)?;
        for (then_a, else_a, correct) in [(swapped, a, true), (a, swapped, false)] {
            let out = cx.array_ite(guard, then_a, else_a)?;
            let l = cx.array_select(out, lo)?;
            let h = cx.array_select(out, hi)?;
            let inversion = cx.cmp(CmpOp::Ult, h, l)?;
            assert_eq!(excludes(&mut cx, inversion, 1000), correct);
            let opposite = cx.cmp(CmpOp::Ult, l, h)?;
            assert_eq!(excludes(&mut cx, opposite, 1000), !correct);
        }
        Ok(())
    }

    #[test]
    fn conditional_exchange_sorts_and_preserves_every_selected_value() -> Result<(), Error> {
        let mut cx = Context::new();
        let input = cx.array_symbol("input", Width::W8, Width::W8)?;
        let lo = cx.symbol("lo", Width::W8)?;
        let i = cx.symbol("i", Width::W8)?;
        let one = cx.one(Width::W8)?;
        let hi = cx.bin(BinOp::Add, lo, one)?;
        let end = cx.bin(BinOp::Add, hi, one)?;
        let x = cx.array_select(input, lo)?;
        let y = cx.array_select(input, hi)?;
        let swap = cx.cmp(CmpOp::Ult, y, x)?;
        let min = cx.select(swap, y, x)?;
        let index = cx.select(swap, hi, lo)?;
        let initial = cx.array_select(input, i)?;
        let lower = cx.cmp(CmpOp::Ule, lo, i)?;
        let upper = cx.cmp(CmpOp::Ult, i, end)?;
        let valid = cx.bin(BinOp::And, lower, upper)?;
        let temp = cx.array_store(input, lo, min)?;
        for (replacement, correct) in [(x, true), (y, false)] {
            let result = cx.array_store(temp, index, replacement)?;
            let l = cx.array_select(result, lo)?;
            let h = cx.array_select(result, hi)?;
            let inversion = cx.cmp(CmpOp::Ult, h, l)?;
            let first = cx.cmp(CmpOp::Ne, initial, l)?;
            let last = cx.cmp(CmpOp::Ne, initial, h)?;
            let neither = cx.bin(BinOp::And, first, last)?;
            let missing = cx.bin(BinOp::And, valid, neither)?;
            let either = cx.bin(BinOp::Or, missing, inversion)?;
            assert_eq!(excludes(&mut cx, either, 1000), correct);
            assert_eq!(excludes(&mut cx, missing, 1000), correct);
            assert!(!excludes(&mut cx, either, 1));
            // The incorrect exchange writes y to both cells. Only
            // the genuine exchange permits a strictly increasing pair.
            if correct {
                let reversed = cx.cmp(CmpOp::Ult, l, h)?;
                assert!(!excludes(&mut cx, reversed, 1000));
            }
        }
        Ok(())
    }
}
