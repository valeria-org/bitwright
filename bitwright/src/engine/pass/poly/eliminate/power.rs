//! If t(M - N) is a consequence of two rows, so is t(M^k - N^k):
//! multiply by the geometric sum. This implication only goes one way.
//! A separate valuation check may justify a different scale.
use super::{BinOp, BitVec, Context, LeafTables, OpCode, Poly, Trial, add, trailing_zeros};

impl Trial {
    pub(super) fn powered_pair(&mut self, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        if !self.can_power || self.exhausted || self.left == 0 || !self.goals.is_power_of_two() {
            return None;
        }
        let k = self.goals.trailing_zeros() as usize;
        let goal = cx.node(ids[k]);
        let product = |i| matches!(cx.node(i).op, OpCode::Mul | OpCode::Shl);
        if !product(goal.a) || !product(goal.b) {
            return None;
        }

        // A previous walk may have rolled back leaf IDs. Read the goal
        // and its premises together at the original comparison width.
        self.leaves = LeafTables::default();
        let diff = self.row(cx, ids[k])?;
        let [(m, a), (n, b)] = diff.as_slice() else {
            return None;
        };
        if !BitVec::bin_unchecked(BinOp::Add, a, b).is_zero() {
            return None;
        }
        let len = self.atoms().len();
        // Every possible power divides the smallest positive exponent.
        self.charge(2 * len)?;
        let exponents = m[..len].iter().chain(&n[..len]).copied();
        let min = exponents.clone().filter(|&x| x != 0).min()?;
        let mut roots = Vec::new();
        for d in 2..=min {
            if !min.is_multiple_of(d) {
                continue;
            }
            self.charge(2 * len)?;
            if exponents.clone().all(|x| x.is_multiple_of(d)) {
                // Both exponent vectors are divided by the same positive
                // integer, preserving monomial order. Keep the coefficients.
                roots.push((d, vec![(m.map(|x| x / d), *a), (n.map(|x| x / d), *b)]));
            }
        }
        if roots.is_empty() {
            return None;
        }

        let core = |i, j| {
            let mut ids = vec![i, j, k];
            ids.sort_unstable();
            Some(ids)
        };
        let w = cx.wid(goal.a);
        let mut rows = Vec::new();
        for (j, &id) in ids.iter().enumerate() {
            self.charge(1)?;
            let eq = cx.node(id);
            if eq.op != OpCode::Eq || cx.wid(eq.a) != w {
                continue;
            }
            let h = self.row(cx, id)?;
            for &(i, ref g) in &rows {
                for (_, root) in &roots {
                    self.charge(1)?;
                    if self.derives(g, &h, root)? {
                        return core(i, j);
                    }
                }
            }
            rows.push((j, h));
        }
        // Try every exact coefficient and pair before spending leftover
        // work on a change of scale. Keep the same two root monomials.
        // An even divisor makes 2 the first candidate. In particular,
        // never spend the sixth-power budget retrying a cubic first.
        let has_even = roots[0].0 == 2;
        for (d, root) in roots {
            if has_even && !d.is_multiple_of(2) {
                continue;
            }
            let scaled = |trial: &mut Self, left: &Poly, right: &Poly| {
                trial.proves_power(&add(left, right, true), &root, d)
            };
            for (pos, &(j, ref h)) in rows.iter().enumerate() {
                for &(i, ref g) in &rows[..pos] {
                    self.charge(1)?;
                    if self.derives_if(g, h, scaled)? {
                        return core(i, j);
                    }
                }
            }
        }
        None
    }

    /// Check a consequence c(M-N) against the original goal t(M^d-N^d).
    /// Matching only the monomials would lose information about the scale.
    fn proves_power(&mut self, diff: &Poly, root: &Poly, d: u8) -> Option<bool> {
        let [(x, c), (y, e)] = diff.as_slice() else {
            return Some(false);
        };
        if *x != root[0].0 || *y != root[1].0 {
            return Some(false);
        }
        self.charge(2)?;
        if c.is_zero() || !BitVec::bin_unchecked(BinOp::Add, c, e).is_zero() {
            return Some(false);
        }
        // The odd part of d preserves the W-k matching low bits. Each
        // squaring gains one. If only parity is fixed and d >= 4 is even,
        // odd squares agree mod 8 and even d-th powers vanish mod 2^d.
        let k = trailing_zeros(c);
        let bonus =
            u32::from(d >= 4 && d.is_multiple_of(2) && k + 1 == u32::from(c.width().bits()));
        Some(k <= trailing_zeros(&root[0].1) + d.trailing_zeros() + bonus)
    }
}
