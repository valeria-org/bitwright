//! Propagate between already observed cells across an array equality.
//! This is an optional shortcut after a failed candidate. All generated
//! implications hold for arbitrary interpretations, even if the two
//! observed indices agree only in a later candidate.

use super::{BinOp, Expr, Op, Solver, State, Unknown, Work, unsupported};
use crate::hash::IdSet;

impl State<'_, '_> {
    pub(super) fn pair_reads(
        &mut self,
        solver: &Solver,
        work: &mut Work<'_>,
        lemmas: &mut Vec<Expr>,
    ) -> Result<(), Unknown> {
        let arrays = self.numeric().arrays();
        if arrays.cells.len() < 2
            || arrays.terms.len() > 16_000
            || arrays.cells.len() > 16_000
            || arrays.equations.len() > 16_000
        {
            return Ok(());
        }
        let cost = arrays.terms.len()
            + arrays.cells.len()
            + arrays.equations.len()
            + solver.assertions().len();
        let spare = work.limit.saturating_sub(work.propagations) / 8;
        if cost as u64 >= spare {
            return Ok(());
        }
        work.charge(cost)?;
        let mut reads = vec![Vec::new(); arrays.terms.len()];
        for &c in &arrays.cells {
            reads[c.array as usize].push(c);
        }
        let eqs = arrays.equations.clone();
        let mut seen: IdSet<_> = solver.assertions().iter().map(|e| e.index()).collect();
        let mut add = |lemma: Expr| {
            if seen.insert(lemma.index()) {
                lemmas.push(lemma);
            }
        };
        let mut remaining = (spare - cost as u64).min(4000);
        for (x, y, eq) in eqs {
            for (to, from) in [(x, y), (y, x)] {
                let (base, store) = match self.numeric().arrays().terms[from as usize].op {
                    Op::Store(base, k, v) => (base, Some((k, v))),
                    Op::Base(_) if to < from => (from, None),
                    _ => continue,
                };
                if reads[base as usize].is_empty() {
                    continue;
                }
                for &c in &reads[to as usize] {
                    let mut miss = eq;
                    for (i, &d) in reads[base as usize].iter().enumerate() {
                        if remaining == 0 {
                            return Ok(());
                        }
                        remaining -= 1;
                        work.step()?;
                        if i == 0
                            && let Some((k, val)) = store
                        {
                            // X = store(Y, k, v) and c.index = k give c.value = v.
                            let key = self.same_integer(c.index, k).map_err(unsupported)?;
                            let hit = self.cx.bin(BinOp::And, eq, key).map_err(unsupported)?;
                            let rhs = self.same_integer(c.value, val).map_err(unsupported)?;
                            let neg = self.cx.not(hit).map_err(unsupported)?;
                            add(self.cx.bin(BinOp::Or, neg, rhs).map_err(unsupported)?);
                            let neg = self.cx.not(key).map_err(unsupported)?;
                            miss = self.cx.bin(BinOp::And, eq, neg).map_err(unsupported)?;
                        }
                        // At any other index, equal arrays and stores
                        // both preserve the value from the base array.
                        let t = self.numeric();
                        let same = t.terms[c.index as usize] == t.terms[d.index as usize];
                        let premise = if same {
                            miss
                        } else {
                            let guard = self.same_integer(c.index, d.index).map_err(unsupported)?;
                            self.cx.bin(BinOp::And, miss, guard).map_err(unsupported)?
                        };
                        let conclusion =
                            self.same_integer(c.value, d.value).map_err(unsupported)?;
                        let neg = self.cx.not(premise).map_err(unsupported)?;
                        add(self
                            .cx
                            .bin(BinOp::Or, neg, conclusion)
                            .map_err(unsupported)?);
                    }
                }
            }
        }
        Ok(())
    }
}
