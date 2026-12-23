//! A finite endpoint excludes NaN and infinity on its side only. For
//! instance x >= a and y >= b permit +infinity, but neither operand can
//! be -infinity. Their sum cannot be NaN and is at least rounded(a+b).
//! Keep missing endpoints out of floating-point arithmetic entirely.

use super::{Context, Counter, FpOp, IdMap, Key, Meter, OpCode, Proof, Range, Test, bits, rank};

#[derive(Clone, Copy, Default)]
struct Sides {
    lo: Option<i64>,
    hi: Option<i64>,
}

impl Sides {
    fn map(self, mut f: impl FnMut(i64) -> Option<i64>) -> Self {
        Self {
            lo: self.lo.and_then(&mut f),
            hi: self.hi.and_then(f),
        }
    }

    fn reverse(self) -> Self {
        Self {
            lo: self.hi,
            hi: self.lo,
        }
    }

    fn excludes(self, t: &Test) -> bool {
        // Every finite rank is strictly between these two sentinels.
        // They are used for comparison only, never as bit encodings.
        Range {
            lo: self.lo.unwrap_or(-i64::MAX),
            hi: self.hi.unwrap_or(i64::MAX),
        }
        .excludes(t)
    }
}

struct Bounds<'a, 'b, 'd> {
    cx: &'a Context,
    memo: IdMap<Key, Sides>,
    meter: &'b mut Meter<'d>,
}

impl Bounds<'_, '_, '_> {
    fn enclose(&mut self, key: Key, depth: usize) -> Option<Sides> {
        self.meter.charge(Counter::PassWork, 16).ok()?;
        if let Some(&known) = self.memo.get(&key) {
            return Some(known);
        }
        let (id, f) = key;
        if depth >= 64 || self.memo.len() >= 256 || !super::super::small(f) {
            return None;
        }
        let cx = self.cx;
        let result = if let Some(v) = cx.const_val(id) {
            let k = rank(f, &v)?;
            Sides {
                lo: Some(k),
                hi: Some(k),
            }
        } else if let Some(x) = super::super::opposite(cx, id, f) {
            self.enclose((x, f), depth + 1)?.reverse().map(|k| Some(-k))
        } else {
            let d = cx.fp_desc(id)?;
            let n = cx.node(id);
            match d.op {
                FpOp::Add(rm) if d.format == f => {
                    let x = self.enclose((n.a, f), depth + 1)?;
                    let y = self.enclose((n.b, f), depth + 1)?;
                    let add = |a: Option<_>, b: Option<_>| {
                        rank(f, &f.add(rm, &bits(f, a?), &bits(f, b?)).ok()?)
                    };
                    Sides {
                        lo: add(x.lo, y.lo),
                        hi: add(x.hi, y.hi),
                    }
                }
                FpOp::Mul(rm) | FpOp::Div(rm) if d.format == f => {
                    // A finite nonzero scale is monotone, possibly
                    // decreasing. Exclude both zeros even for products,
                    // since the other operand can be infinite.
                    let div = matches!(d.op, FpOp::Div(_));
                    let (x, k) = if !div && cx.is_const(n.a) {
                        (n.b, n.a)
                    } else {
                        (n.a, n.b)
                    };
                    let constant = cx.const_val(k)?;
                    let sign = rank(f, &constant)?;
                    if sign == 0 {
                        return None;
                    }
                    let v = self.enclose((x, f), depth + 1)?;
                    let v = if sign < 0 { v.reverse() } else { v };
                    v.map(|i| {
                        let a = bits(f, i);
                        let y = if div {
                            f.div(rm, &a, &constant)
                        } else {
                            f.mul(rm, &a, &constant)
                        };
                        rank(f, &y.ok()?)
                    })
                }
                FpOp::Convert { to, rm } if to == f => {
                    let g = d.format;
                    self.enclose((n.a, g), depth + 1)?
                        .map(|i| rank(f, &g.convert(f, rm, &bits(g, i)).ok()?))
                }
                _ => return None,
            }
        };
        self.memo.insert(key, result);
        Some(result)
    }
}

pub(super) fn conflict(proof: &mut Proof<'_, '_, '_>, tests: &[Test]) -> bool {
    let cx = proof.cx;
    let mut memo = IdMap::<Key, Sides>::default();
    for t in tests {
        if t.asserted && cx.node(t.key.0).op == OpCode::Sym {
            // Relax a strict bound to an inclusive endpoint. A negated
            // comparison would allow NaN and cannot supply either side.
            let entry = memo.entry(t.key).or_default();
            if t.flip || t.op == FpOp::Eq {
                entry.lo = Some(entry.lo.map_or(t.rank, |x| x.max(t.rank)));
            }
            if !t.flip || t.op == FpOp::Eq {
                entry.hi = Some(entry.hi.map_or(t.rank, |x| x.min(t.rank)));
            }
        }
    }
    if !memo.values().any(|s| s.lo.is_none() || s.hi.is_none()) {
        return false;
    }
    let mut bounds = Bounds {
        cx,
        memo,
        meter: proof.meter,
    };
    tests.iter().any(|t| {
        cx.node(t.key.0).op != OpCode::Sym
            && bounds.enclose(t.key, 0).is_some_and(|s| s.excludes(t))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BitVec, Error, RoundingMode, engine::Budget, fp::FpFormat, prove};

    #[test]
    fn one_sided_bounds_allow_infinities_and_preserve_signed_zero_hazards() -> Result<(), Error> {
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let minus_one = cx.constant(&BitVec::from_f32(-1.0))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let min = cx.constant(&BitVec::from_f32(-3.0))?;
        let max = cx.constant(&BitVec::from_f32(3.0))?;
        let lo = cx.fp(FpOp::Le, f, &[minus_one, x])?;
        let hi = cx.fp(FpOp::Le, f, &[x, one])?;
        let negated = cx.fp(FpOp::Lt, f, &[x, minus_one])?;
        let unordered = cx.not(negated)?;
        for rm in RoundingMode::ALL {
            let half = cx.fp(FpOp::Div(rm), f, &[x, two])?;
            let sum = cx.fp(FpOp::Add(rm), f, &[half, x])?;
            let neg = cx.fp(FpOp::Mul(rm), f, &[sum, minus_one])?;
            let bottom = cx.fp(FpOp::Le, f, &[min, sum])?;
            let top = cx.fp(FpOp::Le, f, &[sum, max])?;
            let reversed = cx.fp(FpOp::Le, f, &[neg, max])?;
            let mut cases = vec![
                (lo, bottom, true),
                (hi, top, true),
                (lo, reversed, true),
                (lo, top, false),
                (hi, bottom, false),
                (unordered, bottom, false),
            ];
            let diff = cx.fp_sub(f, rm, x, x)?;
            let valid = cx.fp(FpOp::Le, f, &[min, diff])?;
            // At +infinity the subtraction is NaN.
            cases.push((lo, valid, false));
            for sign in [false, true] {
                let zero = cx.constant(&f.zero(sign))?;
                let product = cx.fp(FpOp::Mul(rm), f, &[x, zero])?;
                let nonnegative = cx.fp(FpOp::Le, f, &[zero, product])?;
                // Zero times infinity is NaN. At x = 0 division by
                // either signed zero is NaN as well.
                cases.push((lo, nonnegative, false));
                let div = cx.fp(FpOp::Div(rm), f, &[x, zero])?;
                let valid = cx.fp(FpOp::Le, f, &[min, div])?;
                cases.push((lo, valid, false));
            }
            for (bound, condition, expected) in cases {
                let bad = cx.not(condition)?;
                let es = [bound, bad];
                let check =
                    |cfg: &mut prove::Config| super::super::super::conflict(&cx, &es, cfg, None);
                let mut cfg = prove::Config::default();
                assert_eq!(check(&mut cfg), expected);
                cfg.simplify_budget = Budget::default().with_pass_work(8);
                assert!(!check(&mut cfg));
            }
        }
        Ok(())
    }
}
