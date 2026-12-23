//! Refute all output mismatches using one reduced ordered binary decision
//! diagram. An input has one rank throughout the graph. Every AND gate is
//! built from its two cofactors at the least remaining rank. A proof needs
//! every root to reduce to false. Hitting a limit leaves the SAT path open.
use super::{Aig, Counter, FALSE, L, Meter, TRUE};

const MAX_NODES: usize = 4_000_000;
const MAX_INPUTS: usize = 768;
const MAX_STEPS: u64 = 48_000_000;
const BLOCK: u64 = 2048;

struct Allowance<'a, 'b> {
    meter: &'a mut Meter<'b>,
    left: u64,
    block: u64,
}

impl Allowance<'_, '_> {
    #[inline]
    fn step(&mut self) -> Option<()> {
        if self.block == 0 {
            self.meter.deadline_now().ok()?;
            self.block = self
                .left
                .min(BLOCK)
                .min(self.meter.left_in(|b| b.pass_work));
            if self.block == 0 {
                return None;
            }
            self.meter.charge(Counter::PassWork, self.block).ok()?;
            self.left -= self.block;
        }
        self.block -= 1;
        Some(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Node {
    rank: u32,
    low: L,
    high: L,
}

impl Node {
    fn slot(self) -> usize {
        fold(pair(self.low, self.high) ^ self.rank.wrapping_mul(0xc2b2_ae3d))
    }

    fn split(self, edge: L, rank: u32) -> (L, L) {
        if self.rank == rank {
            (self.low ^ (edge & 1), self.high ^ (edge & 1))
        } else {
            (edge, edge)
        }
    }
}

fn pair(x: u32, y: u32) -> u32 {
    x.wrapping_mul(0x9e37_79b1).rotate_left(11) ^ y.wrapping_mul(0x85eb_ca77)
}

fn fold(h: u32) -> usize {
    (h ^ (h >> 16)) as usize
}

// A direct-mapped cache may evict answers, but a hit must compare the
// complete key. The default all-zero key reduces before the lookup.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
struct Choice {
    test: L,
    yes: L,
    no: L,
}

impl Choice {
    fn new(test: L, yes: L, no: L) -> Self {
        let (test, yes, no) = if test & 1 == 0 {
            (test, yes, no)
        } else {
            (test ^ 1, no, yes)
        };
        // On the true branch the test is known to be one. On the other
        // branch it is zero, including when a branch is its complement.
        let yes = if yes ^ test <= 1 {
            (yes ^ test) ^ 1
        } else {
            yes
        };
        let no = if no ^ test <= 1 { no ^ test } else { no };
        Self { test, yes, no }
    }

    fn simple(self) -> Option<L> {
        if self.test == FALSE || self.yes == self.no {
            Some(self.no)
        } else if self.yes <= TRUE && self.no <= TRUE {
            Some(self.test ^ self.no)
        } else {
            None
        }
    }

    fn hash(self) -> usize {
        fold(pair(self.test, self.yes) ^ self.no.wrapping_mul(0x9e37_57ad))
    }
}

#[derive(Clone, Copy, Default)]
struct Entry {
    key: Choice,
    value: L,
}

struct Pending {
    key: Choice,
    rank: u32,
    high: Option<Choice>,
    low: L,
}

struct Diagram {
    nodes: Vec<Node>,
    table: Vec<u32>,
    cache: Vec<Entry>,
    stack: Vec<Pending>,
    limit: usize,
}

impl Diagram {
    fn new(limit: usize, slots: usize) -> Self {
        Self {
            nodes: vec![Node {
                rank: u32::MAX,
                low: FALSE,
                high: FALSE,
            }],
            table: vec![0; 4096],
            cache: vec![Entry::default(); slots],
            stack: Vec::new(),
            limit,
        }
    }

    fn grow(&mut self, work: &mut Allowance<'_, '_>) -> Option<()> {
        let mask = self.table.len() * 2 - 1;
        let mut table = vec![0; mask + 1];
        for (i, &node) in self.nodes.iter().enumerate().skip(1) {
            work.step()?;
            let mut slot = node.slot() & mask;
            while table[slot] != 0 {
                work.step()?;
                slot = (slot + 1) & mask;
            }
            table[slot] = i as u32;
        }
        self.table = table;
        Some(())
    }

    fn make(&mut self, rank: u32, low: L, high: L, work: &mut Allowance<'_, '_>) -> Option<L> {
        if low == high {
            return Some(low);
        }
        // Complemented edges share the same node. Choose the polarity
        // making the low edge positive, and return the removed complement.
        let sign = low & 1;
        let node = Node {
            rank,
            low: low ^ sign,
            high: high ^ sign,
        };
        let mask = self.table.len() - 1;
        let mut at = node.slot() & mask;
        loop {
            let i = self.table[at];
            if i == 0 {
                break;
            }
            if self.nodes[i as usize] == node {
                return Some((i << 1) | sign);
            }
            work.step()?;
            at = (at + 1) & mask;
        }
        let i = self.nodes.len();
        if i >= self.limit {
            return None;
        }
        self.nodes.push(node);
        self.table[at] = i as u32;
        if 3 * i > 2 * self.table.len() {
            self.grow(work)?;
        }
        Some(((i as u32) << 1) | sign)
    }

    // Evaluate the two cofactors of a choice, then restore its least
    // input. Use an explicit stack of at most one frame per input.
    fn apply(&mut self, mut key: Choice, work: &mut Allowance<'_, '_>) -> Option<L> {
        debug_assert!(self.stack.is_empty());
        let mask = self.cache.len() - 1;
        'descend: loop {
            work.step()?;
            let mut value = if let Some(value) = key.simple() {
                value
            } else {
                let hit = self.cache[key.hash() & mask];
                if hit.key == key {
                    hit.value
                } else {
                    let node = |lit: L| self.nodes[(lit >> 1) as usize];
                    let x = node(key.test);
                    let y = node(key.yes);
                    let z = node(key.no);
                    let rank = x.rank.min(y.rank).min(z.rank);
                    let (xl, xh) = x.split(key.test, rank);
                    let (yl, yh) = y.split(key.yes, rank);
                    let (zl, zh) = z.split(key.no, rank);
                    self.stack.push(Pending {
                        key,
                        rank,
                        high: Some(Choice::new(xh, yh, zh)),
                        low: FALSE,
                    });
                    key = Choice::new(xl, yl, zl);
                    continue;
                }
            };
            while let Some(top) = self.stack.last_mut() {
                if let Some(high) = top.high.take() {
                    top.low = value;
                    key = high;
                    continue 'descend;
                }
                let done = self.stack.pop().unwrap();
                value = self.make(done.rank, done.low, value, work)?;
                self.cache[done.key.hash() & mask] = Entry {
                    key: done.key,
                    value,
                };
            }
            return Some(value);
        }
    }
}

pub(super) fn refute(
    g: &Aig,
    roots: &[L],
    cap: usize,
    steps: u64,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    reduce(g, roots, cap, steps, meter, false)
}

pub(super) fn ordered(
    g: &Aig,
    roots: &[L],
    cap: usize,
    steps: u64,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    reduce(g, roots, cap, steps, meter, true)
}

fn reduce(
    g: &Aig,
    roots: &[L],
    cap: usize,
    steps: u64,
    meter: &mut Meter<'_>,
    wide: bool,
) -> Option<bool> {
    let mut work = Allowance {
        meter,
        left: steps.min(MAX_STEPS),
        block: 0,
    };
    if g.refused_gate()
        || cap < 2
        || steps < g.len() as u64
        || work.meter.left_in(|b| b.pass_work) < g.len() as u64
    {
        return None;
    }
    work.meter.deadline_now().ok()?;
    let mut live = vec![false; g.len()];
    for &root in roots {
        work.step()?;
        live[(root >> 1) as usize] = true;
    }
    let mut count = 0usize;
    for i in (1..g.len()).rev() {
        work.step()?;
        if !live[i] {
            continue;
        }
        if let Some((test, yes, no)) = g.mux_children((i as L) << 1) {
            // Preserve all three operands. If an AND inside this mux has
            // another use it also stays live through that use.
            for k in [test, yes, no] {
                live[(k >> 1) as usize] = true;
            }
        } else if let Some((a, b)) = g.gate(i) {
            live[(a >> 1) as usize] = true;
            live[(b >> 1) as usize] = true;
        } else {
            count += 1;
            if count > MAX_INPUTS {
                return None;
            }
        }
    }
    // The AIG's topological numbering fixes variable order, including
    // abstracted reads. Omit unused lanes and unreachable arithmetic.
    let limit = cap.min(MAX_NODES);
    let mut slots = g.len().next_power_of_two().clamp(4096, 1 << 18);
    // Word comparisons reuse many more cofactors than the circuit has
    // gates. Size the initial tables against both that circuit and the
    // remaining node and work limits. No proof relies on a cache hit.
    let available = limit.min(
        usize::try_from(
            work.meter
                .left_in(|b| b.pass_work)
                .min(work.left.saturating_add(work.block)),
        )
        .unwrap_or(usize::MAX),
    );
    let reserve = if wide {
        let scale = available.max(1).next_power_of_two();
        slots = (slots * 8).min(scale).clamp(4096, 1 << 21);
        (slots * 8).min(2 * scale).clamp(4096, 1 << 23)
    } else {
        4096
    };
    let mut d = Diagram::new(limit, slots);
    if reserve > 4096 {
        d.table = vec![0; reserve];
    }
    let mut edges = vec![FALSE; g.len()];
    for (i, used) in live.into_iter().enumerate().skip(1) {
        work.step()?;
        if !used {
            continue;
        }
        let get = |q: L| edges[(q >> 1) as usize] ^ (q & 1);
        edges[i] = if let Some((test, yes, no)) = g.mux_children((i as L) << 1) {
            d.apply(Choice::new(get(test), get(yes), get(no)), &mut work)?
        } else if let Some((a, b)) = g.gate(i) {
            d.apply(Choice::new(get(a), get(b), FALSE), &mut work)?
        } else {
            d.make(i as u32, FALSE, TRUE, &mut work)?
        };
    }
    for &root in roots {
        work.step()?;
        if edges[(root >> 1) as usize] != (root & 1) {
            return Some(false);
        }
    }
    work.meter.deadline_now().ok()?;
    Some(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{Budget, Clock, Deadline};

    fn attempt(g: &Aig, roots: &[L]) -> Option<bool> {
        refute(
            g,
            roots,
            MAX_NODES,
            MAX_STEPS,
            &mut Meter::new(Budget::default(), None),
        )
    }

    #[test]
    fn complemented_edges_keep_every_cofactor() {
        let mut meter = Meter::new(Budget::default(), None);
        let mut work = Allowance {
            meter: &mut meter,
            left: MAX_STEPS,
            block: 0,
        };
        // One slot forces cache collisions. Every three-variable truth
        // table has a canonical edge, independent of how it was built.
        let mut d = Diagram::new(2048, 1);
        let mut tables = vec![FALSE, TRUE];
        for rank in (0..3).rev() {
            let prev = tables;
            tables = Vec::new();
            for &high in &prev {
                for &low in &prev {
                    tables.push(d.make(rank, low, high, &mut work).unwrap());
                }
            }
        }
        assert_eq!(tables.len(), 256);
        let mut all = tables.clone();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), 256);
        for (i, &x) in tables.iter().enumerate() {
            assert_eq!(x ^ 1, tables[i ^ 255]);
            for (j, &y) in tables.iter().enumerate() {
                assert_eq!(
                    d.apply(Choice::new(x, y, FALSE), &mut work),
                    Some(tables[i & j])
                );
                for k in [0x33, 0x55, 0x69, 0xf0] {
                    let choice = Choice::new(x, y, tables[k]);
                    assert_eq!(d.apply(choice, &mut work), Some(tables[(i & j) | (!i & k)]));
                }
            }
        }
    }

    #[test]
    fn all_live_outputs_must_be_false() {
        let mut g = Aig::new();
        // Dead inputs must not count against the rank limit.
        for _ in 0..MAX_INPUTS {
            g.input();
        }
        let a = g.input();
        let b = g.input();
        let c = g.input();
        let ab = g.and(a, b);
        let ac = g.and(a, c);
        let lhs = g.or(ab, ac);
        let bc = g.or(b, c);
        let rhs = g.and(a, bc);
        let diff = g.xor(lhs, rhs);
        assert_ne!(diff, FALSE);
        assert_eq!(attempt(&g, &[FALSE, diff]), Some(true));
        assert_eq!(attempt(&g, &[diff, ab]), Some(false));
        assert_eq!(attempt(&g, &[diff ^ 1]), Some(false));
        assert_eq!(attempt(&g, &[TRUE]), Some(false));
        let mut meter = Meter::new(Budget::default(), None);
        assert_eq!(refute(&g, &[diff], 2, MAX_STEPS, &mut meter), None);
        assert_eq!(refute(&g, &[diff], MAX_NODES, 1, &mut meter), None);
        let mut active = Vec::new();
        for _ in 0..=MAX_INPUTS {
            active.push(g.input());
        }
        assert_eq!(attempt(&g, &active), None);
        g.limit_nodes(g.len());
        g.input();
        assert!(g.refused_gate());
        assert_eq!(attempt(&g, &[FALSE]), None);
    }

    #[test]
    fn stop_during_a_partial_proof() {
        use std::cell::Cell;
        struct Ticks(Cell<u64>);
        impl Clock for Ticks {
            fn now_ticks(&self) -> u64 {
                let t = self.0.get() + 1;
                self.0.set(t);
                t
            }
        }

        let g = Aig::new();
        let ticks = Ticks(Cell::new(0));
        let mut meter = Meter::new(Budget::default(), Some(Deadline::new(&ticks, 4)));
        let roots = vec![FALSE; 2 * BLOCK as usize];
        assert_eq!(refute(&g, &roots, MAX_NODES, MAX_STEPS, &mut meter), None);
        assert!(meter.deadline_passed());
        assert!(meter.spent.pass_work > 0);
        let mut meter = Meter::new(Budget::default().with_pass_work(27), None);
        assert_eq!(refute(&g, &roots, MAX_NODES, MAX_STEPS, &mut meter), None);
        assert_eq!(meter.spent.pass_work, 27);
    }
}
