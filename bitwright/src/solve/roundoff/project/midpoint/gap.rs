//! Prove positive separation through rounded bisection. A finite midpoint
//! need not differ from an endpoint. This proof tracks a lower bound on
//! their distance relative to the larger magnitude and declines as soon
//! as the remaining gap could disappear through rounding.

use super::super::super::{Proof as Polynomial, bias};
use super::{Counter, Form, FpOp, IdMap, Mag, OpCode, Proof, Value, literal};
use crate::BitVec;

#[derive(Default)]
struct Gaps {
    known: IdMap<(usize, usize), u32>,
    residuals: Vec<(u32, Mag)>,
    attempts: usize,
}

impl Gaps {
    // A mandatory !(abs(t) < k) can rule out a tiny input. Hypothesize
    // |x| <= minNormal, bound t including every rounding error, and
    // require a finite upper bound strictly below k. This uses only
    // the original expression and the one hypothesized input bound.
    fn normal(&mut self, p: &mut Proof<'_, '_, '_>, x: Value) -> bool {
        let rank = 1i64 << (p.f.sb() - 1);
        if x.lo >= rank || x.hi <= -rank {
            return true;
        }
        let Form::Leaf(id) = x.form else {
            return false;
        };
        if self.residuals.is_empty() || x.lo == 0 && x.hi == 0 || self.attempts >= 4 {
            return false;
        }
        self.attempts += 1;
        let mut poly = Polynomial {
            cx: p.cx,
            limits: IdMap::default(),
            cache: IdMap::default(),
            meter: p.meter,
        };
        let m = Mag::power(1 - bias(p.f));
        poly.limits.insert((id, p.f), [Some(m); 2]);
        self.residuals
            .iter()
            .any(|&(term, k)| poly.value((term, p.f), 0).is_some_and(|b| b.total() < k))
    }

    // A result k guarantees that in each model there is a scale M at
    // least minNormal bounding both magnitudes and |x-y| >= M / 2^k.
    // The scale can depend on the branch or model.
    fn gap(&mut self, p: &mut Proof<'_, '_, '_>, a: usize, b: usize) -> Option<u32> {
        p.charge()?;
        if a == b {
            return None;
        }
        let pair = (a.min(b), a.max(b));
        if let Some(&k) = self.known.get(&pair) {
            return Some(k);
        }
        let (x, y) = (p.values[a], p.values[b]);
        let k = if (x.hi <= 0 && y.lo >= 0 || y.hi <= 0 && x.lo >= 0)
            && (self.normal(p, x) || self.normal(p, y))
        {
            0
        } else if let (Form::Between(Some(g), u, v), Form::Between(Some(h), s, t)) =
            (x.form, y.form)
            && g == h
        {
            self.gap(p, u, s)?.max(self.gap(p, v, t)?)
        } else {
            let (u, v) = [(x.form, b), (y.form, a)]
                .into_iter()
                .find_map(|(form, endpoint)| {
                    let Form::Between(None, u, v) = form else {
                        return None;
                    };
                    (u == endpoint || v == endpoint).then_some((u, v))
                })?;
            let parent = self.gap(p, u, v)?;
            // With precision s and U=2^(1-s), the sum's rounding error
            // is at most 2MU, also in the subnormal range. The rounded
            // sum lies between doubled endpoints, so halving it incurs
            // at most MU more error. The midpoint is within 2MU of the
            // exact average. Require 2U <= 2^(-parent-2), leaving at
            // least one quarter of the certified parent distance.
            if parent + 4 > p.f.sb() {
                return None;
            }
            parent + 2
        };
        self.known.insert(pair, k);
        Some(k)
    }
}

pub(super) fn separated(
    p: &mut Proof<'_, '_, '_>,
    a: usize,
    b: usize,
    atoms: &[(u32, bool)],
) -> Option<()> {
    p.meter
        .charge(Counter::PassWork, 16 * atoms.len() as u64)
        .ok()?;
    let mut gaps = Gaps::default();
    let mask = BitVec::smax(p.f.width());
    for &(id, pos) in atoms {
        if pos {
            continue;
        }
        let Some(d) = p.cx.fp_desc(id) else {
            continue;
        };
        if d.format != p.f || d.op != FpOp::Lt {
            continue;
        }
        let cmp = p.cx.node(id);
        let Some((false, k)) = literal(p.cx, cmp.b, p.f) else {
            continue;
        };
        let n = p.cx.node(cmp.a);
        if n.op == OpCode::And
            && let Some((_, term)) = [(n.a, n.b), (n.b, n.a)]
                .into_iter()
                .find(|&(m, _)| p.cx.const_val(m).as_ref() == Some(&mask))
        {
            gaps.residuals.push((term, k));
        }
    }
    // Earlier nodes are often smaller and have fewer free inputs.
    gaps.residuals.sort_unstable_by_key(|&(term, _)| term);
    gaps.residuals.truncate(4);
    gaps.gap(p, a, b).map(|_| ())
}

#[cfg(test)]
mod tests {
    use crate::fp::FpOp;
    use crate::{Context, Error, FpFormat, RoundingMode, Width, prove};

    #[test]
    fn a_gap_needs_a_normal_scale_and_enough_remaining_precision() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::new(3, 4)?;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let guard = cx.symbol("g", Width::new(1)?)?;
        let other = cx.symbol("h", Width::new(1)?)?;
        let zero = cx.constant(&f.zero(false))?;
        let tiny = cx.constant_u64(f.width(), 1)?;
        let normal = cx.constant_u64(f.width(), 8)?;
        let half = cx.constant_u64(f.width(), 16)?;
        let one = cx.constant_u64(f.width(), 24)?;
        let lower = cx.fp(FpOp::Le, f, &[zero, x])?;
        let strong = cx.fp(FpOp::Le, f, &[normal, x])?;
        let upper = cx.fp(FpOp::Le, f, &[x, one])?;
        let check = |cx: &Context, es: &[_]| {
            super::super::super::conflict(cx, es, &mut prove::Config::default(), None)
        };
        for sum_mode in RoundingMode::ALL {
            for scale_mode in RoundingMode::ALL {
                let mut m = x;
                for i in 1..=4 {
                    let sum = cx.fp(FpOp::Add(sum_mode), f, &[zero, m])?;
                    let next = cx.fp(FpOp::Mul(scale_mode), f, &[sum, half])?;
                    let lo = cx.select(guard, zero, next)?;
                    let hi = cx.select(guard, next, m)?;
                    let collision = cx.fp(FpOp::Eq, f, &[lo, hi])?;
                    if i == 1 {
                        assert!(check(&cx, &[strong, upper, collision]));
                        assert!(!check(&cx, &[lower, upper, collision]));
                        let alt = cx.select(other, next, m)?;
                        let possible = cx.fp(FpOp::Eq, f, &[lo, alt])?;
                        assert!(!check(&cx, &[strong, upper, possible]));
                        let square = cx.fp(FpOp::Mul(sum_mode), f, &[x, x])?;
                        for (term, threshold, ok) in
                            [(square, one, true), (x, tiny, false), (y, one, false)]
                        {
                            let abs = cx.fp_abs(f, term)?;
                            let small = cx.fp(FpOp::Lt, f, &[abs, threshold])?;
                            let residual = cx.not(small)?;
                            assert_eq!(check(&cx, &[lower, upper, residual, collision]), ok);
                        }
                    }
                    if i == 4 {
                        // Starting at minNormal and choosing the left
                        // half three times leaves a width of minSubnormal.
                        // Either branch can meet a rounded endpoint.
                        assert!(!check(&cx, &[strong, upper, collision]));
                    }
                    m = next;
                }
            }
        }
        Ok(())
    }
}
