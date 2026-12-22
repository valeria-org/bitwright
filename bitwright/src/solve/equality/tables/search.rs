//! Enumerate table cells using masks of remaining labels. Every
//! restriction is a necessary condition on one clause, one permutation
//! or one application. A partial solution never establishes feasibility.
use super::{Mask, Open, Result, Test, Var, Work, witness::Program};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Edge {
    pub table: usize,
    pub x: Var,
    pub y: Var,
    pub z: Var,
}

pub(super) struct Plan {
    pub size: usize,
    pub alias: Vec<Var>,
    pub calls: Vec<Edge>,
    pub tests: Vec<Vec<Test>>,
    pub distinct: Vec<Vec<Var>>,
    pub cells: Vec<Vec<Var>>,
    pub order: Vec<(Var, usize, usize, usize)>,
    pub witnesses: Vec<Vec<Program>>,
}

fn labels(mut d: Mask) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if d == 0 {
            return None;
        }
        let v = d.trailing_zeros();
        d &= d - 1;
        Some(v as usize)
    })
}

struct State<'a> {
    masks: &'a mut [Mask],
    changed: bool,
}

impl State<'_> {
    fn narrow(&mut self, v: Var, allowed: Mask) -> Option<()> {
        let d = self.masks[v] & allowed;
        if d == 0 {
            return None;
        }
        self.changed |= d != self.masks[v];
        self.masks[v] = d;
        Some(())
    }

    fn require(&mut self, Test { x, y, equal }: Test) -> Option<()> {
        let (a, b) = (self.masks[x], self.masks[y]);
        if equal {
            self.narrow(x, b)?;
            self.narrow(y, a)
        } else if x == y {
            None
        } else if a.is_power_of_two() {
            self.narrow(y, !a)
        } else if b.is_power_of_two() {
            self.narrow(x, !b)
        } else {
            Some(())
        }
    }

    fn clause(&mut self, tests: &[Test]) -> Option<()> {
        let mut possible = None;
        for &t in tests {
            let (a, b) = (self.masks[t.x], self.masks[t.y]);
            let holds = if t.equal {
                a & b != 0
            } else {
                t.x != t.y && !(a | b).is_power_of_two()
            };
            if holds && possible.replace(t).is_some() {
                return Some(());
            }
        }
        self.require(possible?)
    }

    fn permutation(&mut self, row: &[Var], full: Mask) -> Option<()> {
        let (mut fixed, mut once, mut twice) = (0, 0, 0);
        for &v in row {
            let d = self.masks[v];
            if d.is_power_of_two() {
                if d & fixed != 0 {
                    return None;
                }
                fixed |= d;
            }
            twice |= d & once;
            once |= d;
        }
        if once != full {
            return None;
        }
        for &v in row {
            let d = self.masks[v];
            if d.is_power_of_two() {
                continue;
            }
            // A label in only one cell must go there. Two such
            // labels requiring the same cell make the row impossible.
            let unique = d & !twice;
            if unique.count_ones() > 1 {
                return None;
            }
            self.narrow(v, if unique == 0 { !fixed } else { unique })?;
        }
        Some(())
    }

    fn application(&mut self, plan: &Plan, e: Edge, full: Mask) -> Option<()> {
        let Edge { table, x, y, z } = e;
        let cells = &plan.cells[table];
        let k = plan.size;
        let (a, b, c) = (self.masks[x], self.masks[y], self.masks[z]);
        // Unary applications have y=x. Their table is indexed by i alone.
        let stride = if cells.len() == k { 0 } else { k };
        if a.is_power_of_two() && b.is_power_of_two() {
            let v = cells[a.trailing_zeros() as usize * stride + b.trailing_zeros() as usize];
            return self.require(Test {
                x: v,
                y: z,
                equal: true,
            });
        }
        if c == full && x != z && y != z {
            return Some(());
        }
        let (mut xs, mut ys, mut zs) = (0, 0, 0);
        for i in labels(a) {
            for j in labels(if x == y { 1 << i } else { b }) {
                let v = cells[i * stride + j];
                let mut d = self.masks[v] & c;
                if x == z || x == v {
                    d &= 1 << i
                }
                if y == z || y == v {
                    d &= 1 << j
                }
                if d != 0 {
                    xs |= 1 << i;
                    ys |= 1 << j;
                    zs |= d;
                }
            }
        }
        self.narrow(x, xs)?;
        self.narrow(y, ys)?;
        self.narrow(z, zs)
    }

    fn propagate(&mut self, plan: &Plan) -> Option<()> {
        let full = (1 << plan.size) - 1;
        for c in &plan.tests {
            self.clause(c)?;
        }
        for row in &plan.distinct {
            self.permutation(row, full)?;
        }
        for &e in &plan.calls {
            self.application(plan, e, full)?;
        }
        Some(())
    }
}

impl Plan {
    pub(super) fn refuted(&self, work: &mut Work<'_, '_>) -> Result<bool> {
        let mut m = vec![(1 << self.size) - 1; self.alias.len()];
        for (i, d) in m.iter_mut().take(self.size).enumerate() {
            *d = 1 << i;
        }
        let cost = self.calls.len()
            + self.distinct.len() * self.size
            + self.tests.iter().map(|c| c.len() + 1).sum::<usize>()
            + 1;
        self.visit(m, 0, 0, cost, work)
    }

    /// The decision prefix names only labels below rank. When a new
    /// question mentions labels up to r-1, all unused labels starting
    /// at max(rank,r) are interchangeable. Swapping one of them with
    /// the first unused label fixes every earlier decision and the
    /// current term. Only the original question needs to be invariant,
    /// since each derived mask is necessary under this decision prefix.
    fn visit(
        &self,
        mut m: Vec<Mask>,
        rank: usize,
        depth: usize,
        cost: usize,
        work: &mut Work<'_, '_>,
    ) -> Result<bool> {
        if depth >= 96 {
            return Err(Open);
        }
        loop {
            work.meter.deadline_now().map_err(|_| Open)?;
            work.charge(cost)?;
            let mut s = State {
                masks: &mut m,
                changed: false,
            };
            if s.propagate(self).is_none() {
                work.conflict()?;
                return Ok(true);
            }
            if !s.changed {
                break;
            }
        }
        work.charge(self.order.len())?;
        let mut best = None;
        let mut high = 0;
        for &(v, r, base, degree) in &self.order {
            let n = m[v].count_ones() as usize;
            if n == 1 {
                continue;
            }
            let score = base.saturating_add(1000 * degree / n);
            if score > high {
                best = Some((v, r));
                high = score;
            }
        }
        let Some((v, r)) = best else {
            let bad = self.impossible(&m, work)?;
            if bad {
                work.conflict()?;
            }
            return Ok(bad);
        };
        let level = rank.max(r);
        for label in labels(m[v]) {
            if label > level {
                break;
            }
            work.charge(m.len())?;
            let mut next = m.clone();
            next[v] = 1 << label;
            if !self.visit(next, level.max(label + 1), depth + 1, cost, work)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}
