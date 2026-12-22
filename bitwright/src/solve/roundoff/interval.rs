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

fn bits(f: FpFormat, x: i64) -> BitVec {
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
    Neg(usize),
    Apply(FpFormat, FpOp, usize, usize, usize),
}

impl Step {
    fn enclose(self, input: Range, values: &[Range]) -> Option<Range> {
        let (f, op, a, b, c) = match self {
            Self::Input => return Some(input),
            Self::Constant(k) => return Some(Range::point(k)),
            Self::Neg(a) => return Some(values[a].neg()),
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
                Some(out)
            }
            _ => None,
        }
    }
}

#[derive(Default)]
struct Plan {
    input: Option<Key>,
    steps: Vec<Step>,
    known: IdMap<Key, usize>,
}

impl Plan {
    fn node(&mut self, cx: &Context, key: Key, depth: usize) -> Option<usize> {
        if let Some(i) = self.known.get(&key) {
            return Some(*i);
        }
        let (id, f) = key;
        if depth >= 128 || self.steps.len() >= 192 || !super::small(f) {
            return None;
        }
        let n = cx.node(id);
        let step = if let Some(k) = cx.const_val(id) {
            Step::Constant(rank(f, &k)?)
        } else if n.op == OpCode::Sym {
            if self.input.is_some_and(|x| x != key) {
                return None;
            }
            self.input = Some(key);
            Step::Input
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
            Step::Apply(g, d.op, a, b, c)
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

pub(super) fn conflict(proof: &mut Proof<'_, '_, '_>, tests: &[Test]) -> bool {
    if tests.len() < 3 || tests.len() > 32 {
        return false;
    }
    let mut left = 49_152;
    for test in tests {
        if proof.cx.node(test.key.0).op == OpCode::Sym {
            continue;
        }
        if proof.meter.charge(Counter::PassWork, 256).is_err() {
            return false;
        }
        let mut plan = Plan::default();
        if plan.node(proof.cx, test.key, 0).is_some()
            && let Some(key) = plan.input
            && let Some(domain) = domain(key, tests)
            && plan
                .excludes(domain, key.1, test, proof.meter, &mut left)
                .is_some()
        {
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
}
