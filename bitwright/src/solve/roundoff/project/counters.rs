//! An unsigned counter bounded away from wraparound can provide exact
//! floating-point bounds. If the casts and scaled products are exact,
//! s <= x*c and d <= k*c imply round(s+d) <= (x+k)*c in every rounding
//! mode. The reverse inequalities work too. Each right-hand endpoint is
//! representable, so monotonicity suffices even when s+d rounds inexactly.
//! Only ordered comparisons are inferred. Neither zero sign is assumed.

use super::super::{Mag, bias, literal, small};
use super::{BitVec, Context, Counter, FpFormat, FpOp, IdMap, Meter, OpCode};

fn nonnegative(cx: &Context, id: u32, f: FpFormat) -> Option<Mag> {
    let (neg, value) = literal(cx, id, f)?;
    (!neg || value == Mag::ZERO).then_some(value)
}

fn operands(cx: &Context, id: u32) -> [(u32, u32); 2] {
    let n = cx.node(id);
    [(n.a, n.b), (n.b, n.a)]
}

// Return x and c for a possibly scaled unsigned conversion, without
// assuming exactness yet. Keep the FP interpretation at every node.
fn grid(cx: &Context, id: u32, f: FpFormat) -> Option<(u32, Mag)> {
    let n = cx.node(id);
    let (input, scale) = match n.op {
        OpCode::FMul if cx.fp_desc(id)?.format == f => operands(cx, id)
            .into_iter()
            .find_map(|(x, c)| Some((x, nonnegative(cx, c, f)?)))?,
        // Multiplication by two can be canonicalized to addition.
        OpCode::FAdd if n.a == n.b && cx.fp_desc(id)?.format == f => (n.a, Mag::power(1)),
        _ => (id, Mag::power(0)),
    };
    let cast = cx.fp_desc(input)?;
    (cast.format == f && matches!(cast.op, FpOp::FromUInt(_)) && scale != Mag::ZERO)
        .then_some((cx.node(input).a, scale))
}

// All integers through N must fit the precision *and* exponent range.
// Write the positive finite scale as m*2^e with odd m. Its least set bit
// already fits the subnormal grid. The largest odd part of any i <= N
// is the largest odd number <= N. Bounding that number times m covers
// the significands of both the casts and products in every rounding mode.
fn increment(f: FpFormat, scale: Mag, upper: u64, k: u64, width: u16) -> Option<Mag> {
    let n = upper.checked_add(k)?;
    if width > 64 || n > u64::MAX >> (64 - width) || k == 0 {
        return None;
    }
    let zeros = scale.sig.trailing_zeros();
    let m = u128::from(scale.sig >> zeros);
    let e = scale.top - 63 + zeros as i32;
    let n = u128::from(n);
    let odd = (n - 1) | 1;
    if odd * m >= 1u128 << f.sb()
        || Mag::normalize(n, 0).top > bias(f)
        || Mag::normalize(n * m, e).top > bias(f)
    {
        return None;
    }
    Some(Mag::normalize(u128::from(k) * m, e))
}

#[derive(Clone, Copy)]
struct Fact {
    state: u32,
    f: FpFormat,
    // None represents the constant zero.
    endpoint: Option<(u32, Mag)>,
    upper: bool,
}

impl Fact {
    fn holds(self, cx: &Context, id: u32, positive: bool) -> bool {
        let Self {
            state,
            f,
            endpoint,
            upper,
        } = self;
        let n = cx.node(id);
        // fp.isZero(s) is lowered to equality after clearing the sign.
        if (upper || endpoint.is_none()) && n.op == if positive { OpCode::Eq } else { OpCode::Ne } {
            return operands(cx, id).into_iter().any(|(x, k)| {
                if x == state {
                    return nonnegative(cx, k, f) == Some(Mag::ZERO);
                }
                cx.node(x).op == OpCode::And
                    && cx.const_val(k) == Some(BitVec::zero(f.width()))
                    && operands(cx, x).into_iter().any(|(y, m)| {
                        y == state && cx.const_val(m) == Some(BitVec::smax(f.width()))
                    })
            });
        }
        let Some(d) = cx.fp_desc(id) else {
            return false;
        };
        if !positive || d.format != f || !matches!(d.op, FpOp::Le | FpOp::Lt | FpOp::Eq) {
            return false;
        }
        let (left, right) = if upper { (n.a, n.b) } else { (n.b, n.a) };
        let bound = if left == state {
            right
        } else if d.op == FpOp::Eq && right == state {
            left
        } else {
            return false;
        };
        match endpoint {
            Some(target) => {
                grid(cx, bound, f) == Some(target)
                    || upper && nonnegative(cx, bound, f) == Some(Mag::ZERO)
            }
            None => nonnegative(cx, bound, f).is_some(),
        }
    }
}

struct Proof<'a, 'd> {
    cx: &'a Context,
    atoms: &'a [(u32, bool)],
    limits: IdMap<u32, u64>,
    meter: &'a mut Meter<'d>,
    remaining: u16,
}

impl Proof<'_, '_> {
    // Find a sufficient state bound for a true ordered comparison.
    fn needed(&self, id: u32) -> Option<Fact> {
        let cx = self.cx;
        let d = cx.fp_desc(id)?;
        let f = d.format;
        if d.op != FpOp::Le || !small(f) {
            return None;
        }
        let n = cx.node(id);
        let left = cx.node(n.a);
        let upper = left.op == OpCode::FAdd && (cx.is_const(left.a) || cx.is_const(left.b));
        let (sum, goal) = if upper { (n.a, n.b) } else { (n.b, n.a) };
        if cx.node(sum).op != OpCode::FAdd || cx.fp_desc(sum)?.format != f {
            return None;
        }
        let (state, step) = operands(cx, sum)
            .into_iter()
            .find_map(|(s, k)| Some((s, nonnegative(cx, k, f)?)))?;
        if !upper && nonnegative(cx, goal, f).is_some_and(|v| v <= step) {
            return Some(Fact {
                state,
                f,
                upper,
                endpoint: None,
            });
        }
        let (next, c) = grid(cx, goal, f)?;
        if cx.node(next).op != OpCode::Add {
            return None;
        }
        let (x, k) = operands(cx, next)
            .into_iter()
            .find_map(|(x, k)| Some((x, cx.const_val(k)?.to_u64()?)))?;
        let delta = increment(f, c, *self.limits.get(&x)?, k, cx.wid(x))?;
        let tight = if upper { step <= delta } else { step >= delta };
        tight.then_some(Fact {
            state,
            f,
            upper,
            endpoint: Some((x, c)),
        })
    }

    // Prove either a state bound or a contradiction from one mandatory
    // atom. In a disjunction both branches must supply the requested fact.
    // Negated comparisons never supply bounds because they admit NaN.
    fn entails(&mut self, id: u32, pos: bool, fact: Option<Fact>, depth: u8) -> Option<bool> {
        if depth == 0 {
            return Some(false);
        }
        self.remaining = self.remaining.checked_sub(1)?;
        self.meter.visit().ok()?;
        self.meter.charge(Counter::PassWork, 16).ok()?;
        let n = self.cx.node(id);
        match n.op {
            OpCode::Not => self.entails(n.a, !pos, fact, depth - 1),
            OpCode::And | OpCode::Or => {
                let conjunction = (n.op == OpCode::And) == pos;
                let left = self.entails(n.a, pos, fact, depth - 1)?;
                if left == conjunction {
                    Some(left)
                } else {
                    self.entails(n.b, pos, fact, depth - 1)
                }
            }
            _ => {
                if let Some(q) = fact {
                    return Some(q.holds(self.cx, id, pos));
                }
                if !pos && let Some(q) = self.needed(id) {
                    for &(i, p) in self.atoms {
                        if self.entails(i, p, Some(q), 12)? {
                            return Some(true);
                        }
                    }
                }
                Some(false)
            }
        }
    }
}

pub(super) fn conflict(cx: &Context, atoms: &[(u32, bool)], meter: &mut Meter<'_>) -> Option<bool> {
    const MIXED: u128 =
        (1 << OpCode::FFromU as u8) | (1 << OpCode::FAdd as u8) | (1 << OpCode::FLe as u8);
    if atoms.len() > 32
        || !atoms
            .iter()
            .any(|&(i, _)| cx.meta[i as usize].ops & MIXED == MIXED)
    {
        return Some(false);
    }
    let mut limits = IdMap::<u32, u64>::default();
    for &(id, pos) in atoms {
        let n = cx.node(id);
        if matches!(n.op, OpCode::Ult | OpCode::Ule) {
            let (x, b) = if pos { (n.a, n.b) } else { (n.b, n.a) };
            let strict = (n.op == OpCode::Ult) == pos;
            if cx.wid(x) <= 64
                && let Some(u) = cx.const_val(b).and_then(|v| v.to_u64())
                && let Some(upper) = u.checked_sub(u64::from(strict))
            {
                let slot = limits.entry(x).or_insert(upper);
                *slot = (*slot).min(upper);
            }
        }
    }
    if limits.is_empty() {
        return Some(false);
    }
    let mut proof = Proof {
        cx,
        atoms,
        meter,
        limits,
        remaining: 256,
    };
    for &(id, pos) in atoms {
        if proof.entails(id, pos, None, 12)? {
            proof.meter.deadline_now().ok()?;
            return Some(true);
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CmpOpExt, Error, RoundingMode, Width, fp::FpTest, prove};

    #[test]
    fn exact_endpoints_need_both_precision_and_range() -> Result<(), Error> {
        let f = FpFormat::new(4, 3)?;
        let one = Mag::power(0);
        let three = Mag::normalize(3, 0);
        assert_eq!(increment(f, one, 6, 2, 4), Some(Mag::power(1)));
        assert_eq!(increment(f, one, 7, 2, 4), None);
        assert_eq!(increment(f, three, 2, 1, 4), None);
        // 6*3 has five bits, but all products through it are exact at
        // four bits of precision. The next odd product is inexact.
        let four = FpFormat::new(4, 4)?;
        assert_eq!(increment(four, three, 5, 1, 4), Some(three));
        assert_eq!(increment(four, three, 6, 1, 4), None);
        assert_eq!(increment(f, one, 6, 2, 3), None);
        assert_eq!(increment(f, one, u64::MAX, 1, 64), None);
        let tiny = FpFormat::new(2, 4)?;
        // A small scale cannot rescue a cast that overflowed first.
        assert_eq!(increment(tiny, Mag::power(-1), 3, 1, 4), None);
        assert_eq!(increment(tiny, Mag::power(1), 1, 1, 4), None);
        assert_eq!(
            increment(tiny, Mag::power(-3), 1, 2, 4),
            Some(Mag::power(-2))
        );
        Ok(())
    }

    #[test]
    fn scaled_counters_need_ordered_bounds_on_every_branch() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let s = cx.symbol("s", f.width())?;
        let x = cx.symbol("x", Width::W32)?;
        let step = cx.constant_u64(Width::W32, 2)?;
        let limit = cx.constant_u64(Width::W32, 500)?;
        let bound = cx.cmp(CmpOpExt::Ult, x, limit)?;
        let next = cx.add(step, x)?;
        let scale = cx.constant(&BitVec::from_f32(1.5))?;
        let delta = cx.constant(&BitVec::from_f32(3.0))?;
        let old = cx.fp(FpOp::FromUInt(RoundingMode::Rtn), f, &[x])?;
        let old = cx.fp(FpOp::Mul(RoundingMode::Rtp), f, &[scale, old])?;
        let new = cx.fp(FpOp::FromUInt(RoundingMode::Rtz), f, &[next])?;
        let new = cx.fp(FpOp::Mul(RoundingMode::Rna), f, &[new, scale])?;
        let zero = cx.fp_test(f, FpTest::Zero, s)?;
        let unordered = cx.fp_test(f, FpTest::Nan, s)?;
        let lower = cx.fp(FpOp::Le, f, &[scale, s])?;
        let upper = cx.fp(FpOp::Le, f, &[s, old])?;
        let reverse = cx.fp(FpOp::Le, f, &[old, s])?;
        let band = cx.and(lower, upper)?;
        let guarded = cx.or(band, zero)?;
        let missing = cx.or(band, unordered)?;
        let reverse_or_zero = cx.or(reverse, zero)?;
        for mode in RoundingMode::ALL {
            let sum = cx.fp(FpOp::Add(mode), f, &[delta, s])?;
            let lo = cx.fp(FpOp::Le, f, &[delta, sum])?;
            let hi = cx.fp(FpOp::Le, f, &[sum, new])?;
            let result = cx.and(hi, lo)?;
            let bad = cx.not(result)?;
            let ge = cx.fp(FpOp::Le, f, &[new, sum])?;
            let lt = cx.not(ge)?;
            let check = |pre, goal, cfg: &mut prove::Config| {
                super::super::conflict(&cx, &[bound, pre, goal], cfg, None)
            };
            let default = prove::Config::default();
            let start = default.simplify_budget;
            let mut cfg = default;
            assert!(check(guarded, bad, &mut cfg));
            let work = start.pass_work - cfg.simplify_budget.pass_work;
            assert!(work <= 4096);
            cfg.simplify_budget = start.with_pass_work(work - 1);
            assert!(!check(guarded, bad, &mut cfg));
            for (p, g, expect) in [
                (missing, bad, false),
                (reverse, lt, true),
                (reverse_or_zero, lt, false),
            ] {
                assert_eq!(check(p, g, &mut prove::Config::default()), expect);
            }
            for mut cfg in [
                prove::Config {
                    strict: true,
                    ..Default::default()
                },
                prove::Config {
                    certificate: true,
                    ..Default::default()
                },
                prove::Config {
                    proved_words: true,
                    ..Default::default()
                },
                prove::Config {
                    simplify: false,
                    ..Default::default()
                },
            ] {
                assert!(!check(guarded, bad, &mut cfg));
            }
        }
        Ok(())
    }
}
