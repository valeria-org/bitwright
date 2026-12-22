//! Small exact sparse polynomials used by bounded sign proofs.
use super::{Atom, Factors, Number};
use std::collections::BTreeMap;

// A key contains a sorted list of column indices, with repetition
// denoting powers.
pub(super) type Key = Vec<u8>;

#[derive(Clone, Default)]
pub(super) struct Sparse<const TERMS: usize, const DEGREE: usize>(pub(super) BTreeMap<Key, Number>);

impl<const TERMS: usize, const DEGREE: usize> Sparse<TERMS, DEGREE> {
    pub(super) fn add(&mut self, mut term: Key, a: Number, room: &mut usize) -> Option<()> {
        if term.len() > DEGREE {
            return None;
        }
        *room = room.checked_sub(1 + term.len())?;
        if a.num == 0 {
            return Some(());
        }
        term.sort_unstable();
        let c = self
            .0
            .get(&term)
            .copied()
            .unwrap_or_default()
            .plus(a)
            .ok()?;
        if c.num == 0 {
            self.0.remove(&term);
        } else {
            self.0.insert(term, c);
        }
        (self.0.len() <= TERMS).then_some(())
    }

    pub(super) fn affine(
        row: &[(u32, Number)],
        offset: Number,
        columns: &[Option<Self>],
        room: &mut usize,
    ) -> Option<Self> {
        if row.len() > TERMS {
            return None;
        }
        *room = room.checked_sub(row.len())?;
        let mut p = Self::default();
        p.add(Vec::new(), offset, room)?;
        for &(i, k) in row {
            for (term, &c) in &columns.get(i as usize)?.as_ref()?.0 {
                p.add(term.clone(), k.times(c).ok()?, room)?;
            }
        }
        Some(p)
    }

    pub(super) fn multiply(
        (x, y): &Factors,
        columns: &[Option<Self>],
        room: &mut usize,
    ) -> Option<Self> {
        let x = Self::affine(&x.row, x.offset, columns, room)?;
        let y = Self::affine(&y.row, y.offset, columns, room)?;
        let mut p = Self::default();
        for (t, &a) in &x.0 {
            for (u, &b) in &y.0 {
                p.add([&t[..], &u[..]].concat(), a.times(b).ok()?, room)?;
            }
        }
        Some(p)
    }

    // Normalize the asserted side to p >= 0 or p > 0.
    pub(super) fn asserted(a: &Atom, columns: &[Option<Self>], room: &mut usize) -> Option<Self> {
        let mut p = Self::affine(&a.row, a.bound.negate().ok()?, columns, room)?;
        if !a.lower {
            for c in p.0.values_mut() {
                *c = c.negate().ok()?;
            }
        }
        Some(p)
    }
}
