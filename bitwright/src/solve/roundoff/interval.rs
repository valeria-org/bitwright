//! Refute a comparison on a bounded one-dimensional domain. The rank
//! ordering joins the two zero encodings. The supported operations depend
//! only on numerical values, as division across zero and nonfinite endpoints
//! are excluded. All extrema are rounded by the usual software evaluator.
//!
//! Every subdivision covers its parent. We need an exclusion on every
//! piece to discharge even one comparison. No numerical approximation to
//! a root is used.

use super::{Context, Counter, FpFormat, FpOp, IdMap, Key, Meter, OpCode, Proof, Test};
use crate::BitVec;

pub(super) mod scale;
mod side;

/// Consecutive finite numerical values have consecutive ranks in this
/// signed ordering. Accepted formats have at most 63 magnitude bits.
pub(super) fn rank(f: FpFormat, x: &BitVec) -> Option<i64> {
    let sign = 1u64 << (f.width().bits() - 1);
    let bits = x.to_u64()?;
    let mag = bits & (sign - 1);
    if mag >> (f.sb() - 1) == (1 << f.eb()) - 1 {
        return None;
    }
    let i = mag as i64;
    Some(if bits & sign == 0 { i } else { -i })
}

pub(super) fn bits(f: FpFormat, x: i64) -> BitVec {
    let sign = u64::from(x < 0) << (f.width().bits() - 1);
    BitVec::wrapping_from_u64(f.width(), x.unsigned_abs() | sign)
}

#[derive(Copy, Clone)]
struct Range {
    lo: i64,
    hi: i64,
}
impl Range {
    fn point(i: i64) -> Self {
        Self { lo: i, hi: i }
    }
    fn neg(self) -> Self {
        Self {
            lo: -self.hi,
            hi: -self.lo,
        }
    }
    fn excludes(self, test: &Test) -> bool {
        let k = test.rank;
        let (lo, hi, k) = if test.flip {
            (-self.hi, -self.lo, -k)
        } else {
            (self.lo, self.hi, k)
        };
        match (test.op, test.asserted) {
            (FpOp::Lt, true) => lo >= k,
            (FpOp::Lt, false) => hi < k,
            (FpOp::Le, true) => lo > k,
            (FpOp::Le, false) => hi <= k,
            (FpOp::Eq, true) => hi < k || lo > k,
            (FpOp::Eq, false) => lo == k && hi == k,
            _ => false,
        }
    }
    fn divide(self, f: FpFormat) -> Option<(Self, Self)> {
        if self.lo >= self.hi {
            return None;
        }
        // Split close to the arithmetic midpoint. In a long range, one
        // binade down from the larger magnitude is a factor of two.
        let mid = if self.lo < 0 && self.hi > 0 {
            0
        } else {
            let d = ((self.hi - self.lo) / 2).min(1i64 << (f.sb() - 1));
            if self.hi <= 0 {
                self.lo + d
            } else {
                self.hi - 1 - d
            }
        };
        debug_assert!(self.lo <= mid && mid < self.hi);
        Some((
            Self {
                lo: self.lo,
                hi: mid,
            },
            Self {
                lo: mid + 1,
                hi: self.hi,
            },
        ))
    }
}

#[derive(Copy, Clone)]
enum Step {
    Input,
    Constant(i64),
    Fixed(Range),
    Neg(usize),
    Between(usize, usize, usize),
    Choice(FpOp, usize, usize, usize, usize),
    Apply(FpFormat, FpOp, usize, usize, usize),
}

impl Step {
    fn enclose(self, input: Range, values: &[Range]) -> Option<Range> {
        let (f, op, a, b, c) = match self {
            Self::Input => return Some(input),
            Self::Constant(k) => return Some(Range::point(k)),
            Self::Fixed(range) => return Some(range),
            Self::Neg(a) => return Some(values[a].neg()),
            Self::Between(sum, x, y) => {
                let (s, a, b) = (values[sum], values[x], values[y]);
                let lo = s.lo.max(a.lo.min(b.lo));
                let hi = s.hi.min(a.hi.max(b.hi));
                return (lo <= hi).then_some(Range { lo, hi });
            }
            Self::Choice(op, a, b, yes, no) => {
                // Both comparison operands are known finite. Unless the
                // entire box selects one branch, enclose both alternatives.
                let (x, y) = (values[a], values[b]);
                let (take, skip) = match op {
                    FpOp::Lt => (x.hi < y.lo, x.lo >= y.hi),
                    FpOp::Le => (x.hi <= y.lo, x.lo > y.hi),
                    FpOp::Eq => (
                        x.lo == x.hi && y.lo == y.hi && x.lo == y.lo,
                        x.hi < y.lo || y.hi < x.lo,
                    ),
                    _ => return None,
                };
                let (u, v) = (values[yes], values[no]);
                return Some(if take {
                    u
                } else if skip {
                    v
                } else {
                    Range {
                        lo: u.lo.min(v.lo),
                        hi: u.hi.max(v.hi),
                    }
                });
            }
            Self::Apply(f, op, a, b, c) => (f, op, a, b, c),
        };
        let xs = values[a];
        let x = bits(f, xs.lo);
        let y = bits(f, xs.hi);
        match op {
            FpOp::Convert { to, rm } => Some(Range {
                lo: rank(to, &f.convert(to, rm, &x).ok()?)?,
                hi: rank(to, &f.convert(to, rm, &y).ok()?)?,
            }),
            FpOp::Sqrt(rm) => Some(Range {
                lo: rank(f, &f.sqrt(rm, &x).ok()?)?,
                hi: rank(f, &f.sqrt(rm, &y).ok()?)?,
            }),
            FpOp::Add(rm) => Some(Range {
                lo: rank(f, &f.add(rm, &x, &bits(f, values[b].lo)).ok()?)?,
                hi: rank(f, &f.add(rm, &y, &bits(f, values[b].hi)).ok()?)?,
            }),
            // Multiplication and division attain their extrema at
            // corners, also after monotone rounding. The fused operation
            // is additionally monotone in its last argument.
            FpOp::Mul(_) | FpOp::Div(_) | FpOp::Fma(_) => {
                let ys = values[b];
                if matches!(op, FpOp::Div(_)) && ys.lo <= 0 && ys.hi >= 0 {
                    return None;
                }
                let u = bits(f, ys.lo);
                let v = bits(f, ys.hi);
                let mut out = Range {
                    lo: i64::MAX,
                    hi: i64::MIN,
                };
                for a in [&x, &y] {
                    for b in [&u, &v] {
                        let (lo, hi) = match op {
                            FpOp::Fma(rm) => (
                                rank(f, &f.fma(rm, a, b, &bits(f, values[c].lo)).ok()?)?,
                                rank(f, &f.fma(rm, a, b, &bits(f, values[c].hi)).ok()?)?,
                            ),
                            FpOp::Mul(rm) => {
                                let r = rank(f, &f.mul(rm, a, b).ok()?)?;
                                (r, r)
                            }
                            FpOp::Div(rm) => {
                                let r = rank(f, &f.div(rm, a, b).ok()?)?;
                                (r, r)
                            }
                            _ => return None,
                        };
                        out.lo = out.lo.min(lo);
                        out.hi = out.hi.max(hi);
                    }
                }
                // The diagonal of a square cannot attain a negative
                // cross product, even when the box spans zero.
                if matches!(op, FpOp::Mul(_)) && a == b {
                    out.lo = out.lo.max(0);
                }
                Some(out)
            }
            _ => None,
        }
    }
}

/// Enclose a binary arithmetic operation on two numerical intervals.
/// Endpoints are finite ranks in the same format as the operation.
pub(super) fn pair(f: FpFormat, op: FpOp, x: [i64; 2], y: [i64; 2]) -> Option<[i64; 2]> {
    if !matches!(op, FpOp::Add(_) | FpOp::Mul(_) | FpOp::Div(_)) {
        return None;
    }
    let ranges = [x, y].map(|[lo, hi]| Range { lo, hi });
    let r = Step::Apply(f, op, 0, 1, 0).enclose(ranges[0], &ranges)?;
    Some([r.lo, r.hi])
}

#[derive(Default)]
struct Plan<'a> {
    input: Option<Key>,
    fixed: Option<&'a [Test]>,
    steps: Vec<Step>,
    known: IdMap<Key, usize>,
}

impl Plan<'_> {
    // Recognize x + ((y - x) / c), c >= 2, using the *evaluated* steps.
    // Replacing an intermediate by a fresh input must break the pattern.
    // The full expression is still evaluated, so all operands, including
    // the rounded difference, must be finite.
    //
    // For d = |y - x| > 0 let p be the largest representable value <= d.
    // Every finite float is a multiple of the least subnormal, so p > 0.
    // Adjacent positive floats differ by a factor at most two. Hence the
    // rounded difference has magnitude <= 2p in every rounding mode.
    // The exact quotient then has magnitude <= p, and monotone rounding
    // preserves this bound and the direction toward y. The resulting sum
    // stays between x and y, even after rounding. At d = 0 both numerical
    // zeros agree. No conclusion about a raw sign bit is drawn.
    fn toward(&self, x: usize, delta: usize) -> Option<usize> {
        let Step::Apply(f, FpOp::Div(_), difference, k, _) = self.steps[delta] else {
            return None;
        };
        let Step::Constant(c) = self.steps[k] else {
            return None;
        };
        // The biased exponent of two is 2^(eb - 1).
        if c < 1i64 << (f.width().bits() - 2) {
            return None;
        }
        let Step::Apply(_, FpOp::Add(_), a, b, _) = self.steps[difference] else {
            return None;
        };
        [(a, b), (b, a)]
            .into_iter()
            .find_map(|(neg, y)| matches!(self.steps[neg], Step::Neg(i) if i == x).then_some(y))
    }

    fn node(&mut self, cx: &Context, key: Key, depth: usize) -> Option<usize> {
        if let Some(i) = self.known.get(&key) {
            return Some(*i);
        }
        let (id, f) = key;
        if depth >= 128 || self.steps.len() >= 192 || !super::small(f) {
            return None;
        }
        let n = cx.node(id);
        let step = if self.input == Some(key) {
            Step::Input
        } else if let Some(k) = cx.const_val(id) {
            Step::Constant(rank(f, &k)?)
        } else if n.op == OpCode::Sym
            && let Some(bounds) = self.fixed
        {
            Step::Fixed(domain(key, bounds)?)
        } else if n.op == OpCode::Sym {
            if self.input.is_some_and(|x| x != key) {
                return None;
            }
            self.input = Some(key);
            Step::Input
        } else if n.op == OpCode::Select {
            let d = cx.fp_desc(n.a)?;
            if !matches!(d.op, FpOp::Lt | FpOp::Le | FpOp::Eq) {
                return None;
            }
            let p = cx.node(n.a);
            Step::Choice(
                d.op,
                self.node(cx, (p.a, d.format), depth + 1)?,
                self.node(cx, (p.b, d.format), depth + 1)?,
                self.node(cx, (n.b, f), depth + 1)?,
                self.node(cx, (n.c, f), depth + 1)?,
            )
        } else if let Some(x) = super::opposite(cx, id, f) {
            Step::Neg(self.node(cx, (x, f), depth + 1)?)
        } else {
            let d = cx.fp_desc(id)?;
            let g = d.format;
            let arity = match d.op {
                FpOp::Convert { to, .. } if to == f => 1,
                FpOp::Sqrt(_) if g == f => 1,
                FpOp::Mul(_) | FpOp::Div(_) | FpOp::Add(_) if g == f => 2,
                FpOp::Fma(_) if g == f => 3,
                _ => return None,
            };
            let a = self.node(cx, (n.a, g), depth + 1)?;
            let b = if arity >= 2 {
                self.node(cx, (n.b, g), depth + 1)?
            } else {
                0
            };
            let c = if arity == 3 {
                self.node(cx, (n.c, g), depth + 1)?
            } else {
                0
            };
            let sum = Step::Apply(g, d.op, a, b, c);
            if matches!(d.op, FpOp::Add(_))
                && let Some((x, y)) = [(a, b), (b, a)]
                    .into_iter()
                    .find_map(|(x, delta)| self.toward(x, delta).map(|y| (x, y)))
            {
                let i = self.steps.len();
                self.steps.push(sum);
                Step::Between(i, x, y)
            } else {
                sum
            }
        };
        let i = self.steps.len();
        self.known.insert(key, i);
        self.steps.push(step);
        Some(i)
    }

    fn excludes(
        &self,
        domain: Range,
        f: FpFormat,
        test: &Test,
        meter: &mut Meter<'_>,
        left: &mut usize,
    ) -> Option<()> {
        let mut todo = vec![domain];
        let mut values = Vec::with_capacity(self.steps.len());
        while let Some(input) = todo.pop() {
            if *left < self.steps.len() {
                return None;
            }
            *left -= self.steps.len();
            meter
                .charge(Counter::PassWork, 8 * self.steps.len() as u64)
                .ok()?;
            // A coarse enclosure of a denominator can straddle zero
            // even when it stays positive for all actual inputs. Split
            // in that case too. An invalid singleton forces fallback.
            values.clear();
            for step in &self.steps {
                let Some(range) = step.enclose(input, &values) else {
                    break;
                };
                values.push(range);
            }
            if values.len() != self.steps.len() || !values.last()?.excludes(test) {
                let (l, r) = input.divide(f)?;
                todo.push(l);
                todo.push(r);
            }
        }
        Some(())
    }
}

fn domain(key: Key, tests: &[Test]) -> Option<Range> {
    let mut lo = i64::MIN;
    let mut hi = i64::MAX;
    for t in tests.iter().filter(|t| t.key == key && t.asserted) {
        let strict = i64::from(t.op == FpOp::Lt);
        if t.flip || t.op == FpOp::Eq {
            lo = lo.max(t.rank + strict);
        }
        if !t.flip || t.op == FpOp::Eq {
            hi = hi.min(t.rank - strict);
        }
    }
    (lo != i64::MIN && hi != i64::MAX && lo <= hi).then_some(Range { lo, hi })
}

/// Finite inclusive ranks, with strict endpoints advanced by one value.
pub(super) fn endpoints(key: Key, tests: &[Test]) -> Option<[i64; 2]> {
    let r = domain(key, tests)?;
    Some([r.lo, r.hi])
}

// SAT-only seed for the other coordinates of a rounding-boundary trial.
pub(super) fn edge(key: Key, tests: &[Test]) -> Option<BitVec> {
    let r = domain(key, tests)?;
    Some(bits(
        key.1,
        if r.lo > 0 {
            r.hi
        } else if r.hi < 0 {
            r.lo
        } else {
            0
        },
    ))
}

// If every variable reaches a comparison through the same intermediate
// value, its enclosing range suffices. Prove the whole expression again
// with that value as the only input. A remaining free variable causes
// node() to reject the substitution, even if its width matches the cut.
fn intermediate(
    proof: &mut Proof<'_, '_, '_>,
    tests: &[Test],
    test: &Test,
    left: &mut usize,
) -> Option<()> {
    let cx = proof.cx;
    let mut boxed = Plan {
        fixed: Some(tests),
        ..Plan::default()
    };
    boxed.node(cx, test.key, 0)?;
    let cost = boxed.steps.len();
    *left = left.checked_sub(cost)?;
    proof
        .meter
        .charge(Counter::PassWork, 8 * cost as u64)
        .ok()?;
    let mut values = Vec::with_capacity(cost);
    for &step in &boxed.steps {
        let Some(range) = step.enclose(Range::point(0), &values) else {
            break;
        };
        values.push(range);
    }
    if values.len() == cost && values.last()?.excludes(test) {
        return Some(());
    }
    let mut candidates = Vec::new();
    for (&key, &i) in &boxed.known {
        if i < values.len()
            && key != test.key
            && matches!(
                boxed.steps[i],
                Step::Apply(..) | Step::Choice(..) | Step::Between(..)
            )
        {
            candidates.push((i, key));
        }
    }
    candidates.sort_unstable();
    for (i, key) in candidates.into_iter().take(16) {
        proof
            .meter
            .charge(Counter::PassWork, 4 * cost as u64)
            .ok()?;
        let mut cut = Plan {
            input: Some(key),
            ..Plan::default()
        };
        if cut.node(cx, test.key, 0).is_some() {
            return cut.excludes(values[i], key.1, test, proof.meter, left);
        }
    }
    None
}

pub(super) fn conflict(proof: &mut Proof<'_, '_, '_>, tests: &[Test]) -> bool {
    if tests.len() < 2 || tests.len() > 32 {
        return false;
    }
    if side::conflict(proof, tests) {
        return true;
    }
    if tests.len() < 3 {
        return false;
    }
    let mut left = 49_152;
    let mut multiple = Vec::new();
    for test in tests {
        if proof.cx.node(test.key.0).op == OpCode::Sym {
            continue;
        }
        if proof.meter.charge(Counter::PassWork, 256).is_err() {
            return false;
        }
        let mut plan = Plan::default();
        if plan.node(proof.cx, test.key, 0).is_none() {
            if plan.input.is_some() {
                multiple.push(test);
            }
            continue;
        }
        if let Some(key) = plan.input
            && let Some(domain) = domain(key, tests)
            && plan
                .excludes(domain, key.1, test, proof.meter, &mut left)
                .is_some()
        {
            return true;
        }
    }
    for test in multiple.into_iter().take(4) {
        if intermediate(proof, tests, test, &mut left).is_some() {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, FpFormat, RoundingMode, prove};

    #[test]
    fn subdivision_keeps_both_endpoints_and_the_only_zero_rank() {
        let f = FpFormat::F32;
        for (lo, hi) in [
            (-2, -1),
            (-1, 0),
            (0, 1),
            (0, 2),
            (-2, 3),
            (-5, 5),
            (100, 800),
            (-800, -100),
            (-2_139_095_039, 2_139_095_039),
        ] {
            let (left, right) = Range { lo, hi }.divide(f).unwrap();
            assert!(left.lo <= left.hi && right.lo <= right.hi);
            assert_eq!((left.lo, right.hi), (lo, hi));
            assert_eq!(left.hi + 1, right.lo);
        }
        for x in [-0., 0.] {
            assert_eq!(rank(f, &BitVec::from_f32(x)), Some(0));
        }
        for x in [f32::INFINITY, f32::NEG_INFINITY, f32::NAN] {
            assert!(rank(f, &BitVec::from_f32(x)).is_none());
        }
    }

    #[test]
    fn a_reciprocal_proof_needs_the_entire_domain() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let half = cx.constant(&BitVec::from_f32(0.5))?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let slack = cx.constant(&BitVec::from_f32(1.75))?;
        let zero = cx.constant(&BitVec::from_f32(-0.0))?;
        let lower = cx.fp(FpOp::Le, f, &[half, x])?;
        let upper = cx.fp(FpOp::Le, f, &[x, two])?;
        let includes_zero = cx.fp(FpOp::Le, f, &[zero, x])?;
        for rm in RoundingMode::ALL {
            let inverse = cx.fp(FpOp::Div(rm), f, &[one, x])?;
            let sum = cx.fp(FpOp::Add(rm), f, &[x, inverse])?;
            let small = cx.fp(FpOp::Lt, f, &[sum, slack])?;
            let attainable = cx.fp(FpOp::Le, f, &[sum, two])?;
            let proves =
                |es: &[_]| super::super::conflict(&cx, es, &mut prove::Config::default(), None);
            assert!(proves(&[lower, upper, small]));
            // x = 1 gives exactly 2. And -0 would produce negative infinity
            // in the division, so removing the strict positivity is unsafe.
            assert!(!proves(&[lower, upper, attainable]));
            assert!(!proves(&[includes_zero, upper, small]));
            assert!(!proves(&[upper, small]));
        }
        Ok(())
    }

    #[test]
    fn interval_choices_hull_both_sides_and_respect_ties() -> Result<(), Error> {
        use crate::fp::FpCmpOp;
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let zero = cx.constant(&BitVec::from_f32(-0.0))?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let left = cx.constant(&BitVec::from_f32(-1.0))?;
        let lo = cx.fp_cmp(f, FpCmpOp::Le, left, x)?;
        let hi = cx.fp_cmp(f, FpCmpOp::Le, x, one)?;
        let nonpositive = cx.fp_cmp(f, FpCmpOp::Le, x, zero)?;
        let nonnegative = cx.fp_cmp(f, FpCmpOp::Le, zero, x)?;
        for op in [FpCmpOp::Lt, FpCmpOp::Le, FpCmpOp::Eq] {
            let test = cx.fp_cmp(f, op, x, zero)?;
            let y = cx.select(test, one, two)?;
            let bad = cx.fp_cmp(f, FpCmpOp::Gt, y, two)?;
            let high = cx.fp_cmp(f, FpCmpOp::Gt, y, one)?;
            let conflict =
                |es: &[_]| super::super::conflict(&cx, es, &mut prove::Config::default(), None);
            assert!(conflict(&[lo, hi, bad]));
            assert!(!conflict(&[lo, hi, high]));
            assert_eq!(
                conflict(&[nonnegative, nonpositive, high]),
                op != FpCmpOp::Lt
            );
        }
        Ok(())
    }

    #[test]
    fn intermediate_ranges_need_all_inputs_bounded_and_no_bypass() -> Result<(), Error> {
        use crate::RoundingMode::Rne;
        use crate::fp::{FpCmpOp, FpOp};
        let f = FpFormat::F32;
        let mut cx = Context::new();
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        let four = cx.constant(&BitVec::from_f32(4.0))?;
        let lo = cx.fp_cmp(f, FpCmpOp::Le, one, x)?;
        let hi = cx.fp_cmp(f, FpCmpOp::Le, x, four)?;
        let a = cx.fp_cmp(f, FpCmpOp::Le, one, y)?;
        let b = cx.fp_cmp(f, FpCmpOp::Le, y, four)?;
        let t = cx.fp(FpOp::Mul(Rne), f, &[x, y])?;
        let ratio = cx.fp(FpOp::Div(Rne), f, &[t, t])?;
        let bypass = cx.fp(FpOp::Div(Rne), f, &[t, x])?;
        let two = cx.constant(&BitVec::from_f32(2.0))?;
        let bad = cx.fp_cmp(f, FpCmpOp::Gt, ratio, two)?;
        let open = cx.fp_cmp(f, FpCmpOp::Gt, bypass, two)?;
        let conflict =
            |es: &[_]| super::super::conflict(&cx, es, &mut prove::Config::default(), None);
        assert!(conflict(&[lo, hi, a, b, bad]));
        assert!(!conflict(&[lo, hi, a, b, open]));
        assert!(!conflict(&[lo, hi, a, bad]));
        Ok(())
    }
}
