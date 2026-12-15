//! Eliminate one shared monomial from a pair of equality premises.
//! This is an exact row combination over Z/(2^W). In particular we
//! never divide the consequence by an even coefficient.
use super::{
    BitVec, Context, LeafKey, LeafTables, MAX_LEAVES, Mono, OpCode, Poly, add, leaf_poly, mul,
};
use crate::BinOp;
use crate::engine::{Allowance, Budget};
use crate::facts::known::{bv_shl, trailing_zeros};

// This trial precedes ordinary guard lifting. Keep both expansion and
// the number of row pairs small, on the caller's existing allowance.
const TERMS: usize = 8;
const CLAUSES: usize = 16;

struct Trial {
    leaves: LeafTables,
    left: u64,
}

impl Trial {
    fn charge(&mut self, work: usize) -> Option<()> {
        self.left = self.left.checked_sub(work as u64)?;
        Some(())
    }

    /// Keep bitwise operations and large subexpressions as shared atoms.
    /// No assumption of independence is needed for polynomial identities.
    fn read(&mut self, cx: &Context, id: u32, depth: u8) -> Option<Poly> {
        self.charge(1)?;
        let w = cx.width_of(id);
        if let Some(k) = cx.const_val(id) {
            return Some(if k.is_zero() {
                Vec::new()
            } else {
                vec![([0; MAX_LEAVES], k)]
            });
        }
        let n = cx.node(id);
        let out = match n.op {
            OpCode::Add | OpCode::Sub | OpCode::Mul if depth > 0 => {
                let x = self.read(cx, n.a, depth - 1)?;
                let y = self.read(cx, n.b, depth - 1)?;
                if n.op == OpCode::Mul {
                    self.charge(x.len() * y.len())?;
                    mul(&x, &y)?
                } else {
                    self.charge(x.len() + y.len())?;
                    add(&x, &y, n.op == OpCode::Sub)
                }
            }
            OpCode::Shl if depth > 0 && cx.is_const(n.b) => {
                let shift = cx.const_val(n.b)?.to_u64()?;
                if shift >= u64::from(w.bits()) {
                    return Some(Vec::new());
                }
                let x = self.read(cx, n.a, depth - 1)?;
                self.charge(x.len())?;
                mul(
                    &x,
                    &vec![([0; MAX_LEAVES], bv_shl(&BitVec::one(w), shift as u32))],
                )?
            }
            _ => leaf_poly(&mut self.leaves, w, LeafKey::Node(id))?,
        };
        (out.len() <= TERMS).then_some(out)
    }

    fn row(&mut self, cx: &Context, i: u32) -> Option<Poly> {
        let n = cx.node(i);
        let a = self.read(cx, n.a, 8)?;
        let b = self.read(cx, n.b, 8)?;
        self.charge(a.len() + b.len())?;
        let row = add(&a, &b, true);
        (row.len() <= TERMS).then_some(row)
    }

    fn derives(&mut self, g: &Poly, h: &Poly, target: &Poly) -> Option<bool> {
        for (m, a) in g {
            for (n, b) in h {
                self.charge(1)?;
                let (mut x, mut y): (Mono, Mono) = (*m, *n);
                let mut shared = false;
                for (i, j) in x.iter_mut().zip(&mut y) {
                    let k = (*i).min(*j);
                    *i -= k;
                    *j -= k;
                    shared |= k != 0;
                }
                if !shared {
                    continue;
                }
                // Multiplying G by (b/2^t)*y and H by (a/2^t)*x
                // cancels the pivot. These are multipliers of the original
                // premises. Arithmetic shift chooses signed representatives.
                let t = trailing_zeros(a).min(trailing_zeros(b));
                let shift = BitVec::wrapping_from_u64(a.width(), u64::from(t));
                let scaled = |c: &BitVec| BitVec::bin_unchecked(BinOp::AShr, c, &shift);
                self.charge(3 * (g.len() + h.len()))?;
                let left = mul(g, &vec![(y, scaled(b))])?;
                let right = mul(h, &vec![(x, scaled(a))])?;
                if add(&left, &right, true) == *target || add(&right, &left, true) == *target {
                    return Some(true);
                }
            }
        }
        Some(false)
    }

    fn search(&mut self, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        let mut rows = Vec::new();
        for (k, &target) in ids.iter().enumerate() {
            let goal = cx.node(target);
            if !matches!(goal.op, OpCode::Ne | OpCode::Ult | OpCode::Slt) {
                continue;
            }
            // Strict order implies disequality. All three differences
            // must use exactly the same ring.
            let w = cx.wid(goal.a);
            rows.clear();
            for (i, &id) in ids.iter().enumerate() {
                self.charge(1)?;
                let eq = cx.node(id);
                if eq.op == OpCode::Eq && cx.wid(eq.a) == w {
                    rows.push((i, self.row(cx, id)?));
                }
            }
            if rows.len() < 2 {
                continue;
            }
            let diff = self.row(cx, target)?;
            for (j, (b, h)) in rows.iter().enumerate() {
                for (a, g) in &rows[..j] {
                    self.charge(1)?;
                    if self.derives(g, h, &diff)? {
                        let mut core = vec![*a, *b, k];
                        core.sort_unstable();
                        return Some(core);
                    }
                }
            }
        }
        None
    }
}

pub(crate) fn conflict(
    cx: &Context,
    units: &[u32],
    external: &[u32],
    allowance: &mut Allowance,
) -> Option<Vec<usize>> {
    let count = units.len() + external.len();
    if !(3..=CLAUSES).contains(&count) {
        return None;
    }
    let mut ids = [0; CLAUSES];
    let mut equations = 0;
    let mut goal = false;
    let mut product = false;
    for (dst, &id) in ids.iter_mut().zip(units.iter().chain(external)) {
        *dst = id;
        let n = cx.node(id);
        equations += usize::from(n.op == OpCode::Eq);
        goal |= matches!(n.op, OpCode::Ne | OpCode::Ult | OpCode::Slt);
        product |= cx.meta[id as usize].ops & crate::engine::dispatch::bit(OpCode::Mul) != 0;
    }
    if equations < 2 || !goal || !product {
        return None;
    }
    let limit = (allowance.remaining().pass_work / 8).min(512);
    let mut trial = Trial {
        leaves: LeafTables::default(),
        left: limit,
    };
    let result = trial.search(cx, &ids[..count]);
    allowance.spend(&Budget::ZERO.with_pass_work(limit - trial.left));
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, ParseOptions, Width};

    fn check(bits: u16, g: &str, h: &str, target: &str) -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(bits)?);
        let x = cx.parse(g, &opts)?.index();
        let y = cx.parse(h, &opts)?.index();
        let bad = cx.parse(&format!("~({target})"), &opts)?.index();
        let extra = cx.parse("unused==not_needed", &opts)?.index();
        let mut budget = Allowance::new(Budget::fuel(200_000));
        let input = [y, extra, bad, x];
        let core = conflict(&cx, &input, &[], &mut budget);
        assert_eq!(
            core,
            Some(vec![0, 2, 3]),
            "W{bits} {g} and {h} imply {target}"
        );
        assert!(budget.spent().pass_work > 0 && budget.spent().pass_work <= 512);
        assert_eq!(
            conflict(&cx, &[bad], &[x, y], &mut budget),
            Some(vec![0, 1, 2])
        );
        assert!(conflict(&cx, &[bad, extra, x], &[], &mut budget).is_none());
        let mut empty = Allowance::new(Budget::ZERO);
        assert!(conflict(&cx, &input, &[], &mut empty).is_none());
        assert_eq!(empty.spent().pass_work, 0);
        Ok(())
    }

    #[test]
    fn eliminate_shared_monomials_with_exact_premises() -> Result<(), Error> {
        for bits in [8, 31, 64, 127, 512] {
            for (g, h, t) in [
                ("x*a==b", "x*c==d", "a*d==b*c"),
                ("x*a+w==b", "x*c+z==d", "a*(d-z)==(b-w)*c"),
                ("6*x==p", "10*x==q", "3*q==5*p"),
                ("x*(a&b)==y*y", "x*(a^b)==z*z", "(a&b)*z*z==(a^b)*y*y"),
                ("x*x*a==y*y", "x*x*c==z*z", "a*z*z==c*y*y"),
                ("(x*(a|1)<<1)==y*y", "(x*b<<1)==z*z", "(a|1)*z*z==b*y*y"),
                ("x*(~x)==z*z", "x*(x^w)==y*y", "(~x)*y*y==(x^w)*z*z"),
            ] {
                check(bits, g, h, t)?;
            }
        }
        Ok(())
    }

    #[test]
    fn never_cancel_a_nonunit_from_a_consequence() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W8);
        // x = p = 0 and q = 128 satisfies these three clauses.
        let mut ids = Vec::new();
        for src in ["x==p", "2*x==2*q", "p!=q"] {
            ids.push(cx.parse(src, &opts)?.index());
        }
        assert!(conflict(&cx, &ids, &[], &mut Allowance::new(Budget::fuel(200_000))).is_none());
        Ok(())
    }
}
