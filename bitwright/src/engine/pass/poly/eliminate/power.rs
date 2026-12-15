//! If t(M - N) is a consequence of two rows, so is t(M^k - N^k):
//! multiply by the geometric sum. This implication only goes one way.
//! In particular t need not be invertible and must not be canceled.
use super::{BinOp, BitVec, Context, LeafTables, OpCode, Trial};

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
                roots.push(vec![(m.map(|x| x / d), *a), (n.map(|x| x / d), *b)]);
            }
        }
        if roots.is_empty() {
            return None;
        }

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
                for root in &roots {
                    self.charge(1)?;
                    if self.derives(g, &h, root)? {
                        let mut core = vec![i, j, k];
                        core.sort_unstable();
                        return Some(core);
                    }
                }
            }
            rows.push((j, h));
        }
        None
    }
}
