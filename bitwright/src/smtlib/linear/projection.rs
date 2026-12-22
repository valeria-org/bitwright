//! Two one-sided variables can encode a single unrestricted integer.
//! Detect opposite columns after orienting each toward its open end.
//! This also prevents integer splits that move both variables forever
//! without changing any of the constraints coupling them.

use super::{Atom, Expr, HashMap, Number, Result, Work};

#[derive(Clone, Copy)]
struct Side {
    var: usize,
    bound: Number,
    lower: bool,
}

#[derive(Default)]
pub(super) struct Projection {
    pairs: Vec<(Side, Side)>,
    drop: Vec<bool>,
    skip: Vec<bool>,
}

impl Projection {
    pub(super) fn find(
        active: &[(&Atom, Expr)],
        atoms: &[Option<(usize, bool)>],
        n: usize,
        work: &mut Work<'_>,
    ) -> Result<Self> {
        let mut sides: Vec<Option<Side>> = vec![None; n];
        let mut mixed = vec![false; n];
        // Several requirements toward the same open end can all be
        // satisfied simultaneously. Keep the strongest for restoration.
        // An occurrence under both polarities excludes that column.
        for &(i, neg) in atoms.iter().flatten() {
            let a = active[i].0;
            if let &[(v, Number::ONE)] = &*a.row {
                let v = v as usize;
                let b = if neg { a.opposite(false)? } else { a.clone() };
                if let Some(side) = sides[v] {
                    mixed[v] |= side.lower != b.lower;
                    if if side.lower {
                        side.bound >= b.bound
                    } else {
                        side.bound <= b.bound
                    } {
                        continue;
                    }
                }
                sides[v] = Some(Side {
                    var: v,
                    bound: b.bound,
                    lower: b.lower,
                });
            }
        }
        if sides
            .iter()
            .enumerate()
            .filter(|(i, s)| s.is_some() && !mixed[*i])
            .count()
            < 2
        {
            return Ok(Self::default());
        }
        let mut columns = vec![Vec::new(); n];
        for (i, &(atom, _)) in active.iter().enumerate() {
            if atom.row.len() == 1 {
                continue;
            }
            work.charge(atom.row.len())?;
            for &(v, c) in &*atom.row {
                let v = v as usize;
                if !mixed[v]
                    && let Some(side) = sides[v]
                {
                    columns[v].push((i, if side.lower { c } else { c.negate()? }));
                }
            }
        }
        let mut paired = vec![false; n];
        let mut unmatched = HashMap::new();
        let mut result = Self {
            pairs: Vec::new(),
            drop: vec![false; n],
            skip: vec![false; active.len()],
        };
        for (v, column) in columns.into_iter().enumerate() {
            if column.is_empty() {
                continue;
            }
            let b = sides[v].unwrap();
            let opposite = column
                .iter()
                .map(|&(i, c)| Ok((i, c.negate()?)))
                .collect::<Result<Vec<_>>>()?;
            if let Some(a) = unmatched.remove(&opposite) {
                let a: Side = a;
                result.drop[v] = true;
                paired[a.var] = true;
                paired[b.var] = true;
                result.pairs.push((a, b));
            } else {
                unmatched.insert(column, b);
            }
        }
        for (i, (a, _)) in active.iter().enumerate() {
            if let &[(v, Number::ONE)] = &*a.row {
                result.skip[i] = paired[v as usize];
            }
        }
        Ok(result)
    }

    pub(super) fn skip(&self, i: usize) -> bool {
        !self.pairs.is_empty() && self.skip[i]
    }

    pub(super) fn add_row(&self, tab: &mut super::Tableau, row: &[(u32, Number)]) -> usize {
        if self.pairs.is_empty() {
            return tab.add_row(row);
        }
        let terms: Vec<_> = row
            .iter()
            .copied()
            .filter(|&(v, _)| !self.drop[v as usize])
            .collect();
        tab.add_row(&terms)
    }

    /// The dropped variable is zero. Both can now be shifted toward
    /// their unbounded ends by the same amount, preserving every other
    /// row. Conversely any feasible original point can be shifted in the
    /// reverse direction until the dropped variable is zero.
    pub(super) fn restore(&self, values: &mut [Number]) -> Result<()> {
        for &(a, b) in &self.pairs {
            let mut delta = Number::ZERO;
            for x in [a, b] {
                let diff = x.bound.plus(values[x.var].negate()?)?;
                delta = delta.max(if x.lower { diff } else { diff.negate()? });
            }
            for x in [a, b] {
                values[x.var] =
                    values[x.var].plus(if x.lower { delta } else { delta.negate()? })?;
            }
        }
        Ok(())
    }
}
