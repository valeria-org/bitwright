//! Reuse a finite interval proof after scaling a positive floating input.
//! One stride adds a whole number of exponent units to the raw input.
//! A word transformation may change that degree, e.g. a reflection of
//! the quotient by two reverses and halves it. A final degree of zero
//! makes the numerical result invariant over all checked strides.
use super::{Context, Counter, FpFormat, FpOp, IdMap, Key, Meter, OpCode, Range, Step, rank};
use source::{Input, Map};

mod source;

#[derive(Clone, Copy)]
enum Node {
    Numeric(Step),
    Word(Map),
}
struct Plan {
    input: Input,
    steps: Vec<Node>,
    known: IdMap<u32, usize>,
}

impl Plan {
    fn node(&mut self, cx: &Context, id: u32, depth: u8) -> Option<usize> {
        if let Some(&idx) = self.known.get(&id) {
            return Some(idx);
        }
        let f = self.input.f;
        if depth == 32 || self.steps.len() >= 32 || cx.wid(id) != f.width().bits() {
            return None;
        }
        let step = if self.input.words.contains(&id) {
            Node::Numeric(Step::Input)
        } else if let Some(k) = cx.const_val(id) {
            Node::Numeric(Step::Constant(rank(f, &k)?))
        } else if let Some(x) = super::super::opposite(cx, id, f) {
            Node::Numeric(Step::Neg(self.node(cx, x, depth + 1)?))
        } else if let Some(d) = cx.fp_desc(id) {
            if d.format != f || !matches!(d.op, FpOp::Add(_) | FpOp::Mul(_) | FpOp::Div(_)) {
                return None;
            }
            let n = cx.node(id);
            let a = self.node(cx, n.a, depth + 1)?;
            let b = self.node(cx, n.b, depth + 1)?;
            Node::Numeric(Step::Apply(f, d.op, a, b, 0))
        } else {
            Node::Word(Map::parse(cx, id, &self.input)?)
        };
        let idx = self.steps.len();
        if idx >= 32 {
            return None;
        }
        self.known.insert(id, idx);
        self.steps.push(step);
        Some(idx)
    }

    fn degrees(&self) -> Option<(i64, Vec<i64>)> {
        let words: Vec<_> = self
            .steps
            .iter()
            .filter_map(|s| match s {
                Node::Word(w) => Some(w),
                _ => None,
            })
            .collect();
        if words.is_empty() {
            return None;
        }
        let stride = (1i64..=16).find(|n| words.iter().all(|w| n % w.divisor == 0))?;
        let mut degree = Vec::<i64>::with_capacity(self.steps.len());
        for &step in &self.steps {
            degree.push(match step {
                Node::Word(w) => w.direction * (stride / w.divisor),
                Node::Numeric(Step::Input) => stride,
                Node::Numeric(Step::Constant(_)) => 0,
                Node::Numeric(Step::Neg(i)) => degree[i],
                Node::Numeric(Step::Apply(_, op, a, b, _)) => match op {
                    FpOp::Add(_) if degree[a] == degree[b] => degree[a],
                    FpOp::Mul(_) => degree[a].checked_add(degree[b])?,
                    FpOp::Div(_) => degree[a].checked_sub(degree[b])?,
                    _ => return None,
                },
                _ => return None,
            })
        }
        (*degree.last()? == 0).then_some((stride.checked_mul(self.input.unit)?, degree))
    }

    // A nonzero degree d means results on successive strides differ by
    // the exact factor 2^d. A rounded operation commutes with scaling
    // while the rounded value and its two neighbors stay normal. They
    // then have the same significands (including parity for ties) and
    // the same ordering of distances in every rounding mode. Keep a
    // whole normal binade of padding at each end. Degree zero needs no
    // padding: the exact arithmetic input to rounding is unchanged.
    fn repetitions(&self, r: Range, d: i64) -> i64 {
        let (low, high) = if r.lo > 0 {
            (r.lo, r.hi)
        } else if r.hi < 0 {
            (-r.hi, -r.lo)
        } else {
            return 1;
        };
        let u = self.input.unit;
        let up = (self.input.inf / u - 2) - high / u;
        let down = low / u - 2;
        if up < 0 || down < 0 {
            return 1;
        }
        1 + if d > 0 { up / d } else { down / (-d) }
    }

    fn covers(&self, wanted: Range, meter: &mut Meter<'_>) -> Option<bool> {
        let (span, degree) = self.degrees()?;
        let mut left = 131_072usize;
        let mut values = Vec::with_capacity(self.steps.len());
        // Tile the entire raw interval by one or two groups of equal
        // width. The last, partial stride goes with the leading group.
        let Range { lo, hi } = self.input.domain;
        let width = hi - lo + 1;
        let (n, r) = (width / span, width % span);
        let mut todo = Vec::new();
        if r > 0 {
            todo.push((lo, lo + (r - 1), n + 1));
        }
        if n > 0 {
            todo.push((lo + r, lo + (span - 1), n));
        }
        // Cheap singleton checks avoid subdividing large false bounds
        // all the way to a failing edge. They only reject this shortcut.
        if width > 4096 {
            todo.extend([(lo, lo, 1), (hi, hi, 1)]);
        }
        while let Some((a, b, count)) = todo.pop() {
            left = left.checked_sub(self.steps.len())?;
            meter
                .charge(Counter::PassWork, 8 * self.steps.len() as u64)
                .ok()?;
            values.clear();
            let input = Range { lo: a, hi: b };
            let mut covered = count;
            for (&step, &d) in self.steps.iter().zip(&degree) {
                let value = match step {
                    Node::Word(w) => w.range(input)?,
                    Node::Numeric(s) => {
                        let Some(r) = s.enclose(input, &values) else {
                            break;
                        };
                        if d != 0 && covered > 1 && matches!(s, Step::Apply(..)) {
                            covered = covered.min(self.repetitions(r, d));
                        }
                        r
                    }
                };
                values.push(value);
            }
            if values.len() == self.steps.len()
                && values
                    .last()
                    .is_some_and(|r| wanted.lo <= r.lo && r.hi <= wanted.hi)
            {
                // Underflow or overflow can invalidate a scaling step.
                // Re-evaluate the entire remainder at its actual scale.
                if covered < count {
                    let delta = covered.checked_mul(span)?;
                    todo.push((
                        a.checked_add(delta)?,
                        b.checked_add(delta)?,
                        count - covered,
                    ));
                }
            } else {
                if a == b {
                    return Some(false);
                }
                let mid = a + (b - a) / 2;
                todo.extend([(a, mid, count), (mid + 1, b, count)]);
            }
        }
        meter.deadline_now().ok()?;
        Some(true)
    }
}

pub(in super::super) fn conflict(
    cx: &Context,
    atoms: &[(u32, bool)],
    meter: &mut Meter<'_>,
) -> Option<bool> {
    const INTEGER: u128 = (1 << OpCode::SDiv as u8)
        | (1 << OpCode::UDiv as u8)
        | (1 << OpCode::LShr as u8)
        | (1 << OpCode::AShr as u8)
        | (1 << OpCode::Sub as u8)
        | (1 << OpCode::Add as u8);
    const PRODUCTS: u128 = (1 << OpCode::FMul as u8) | (1 << OpCode::FDiv as u8);
    if atoms.len() > 24 {
        return None;
    }
    for &atom in atoms {
        let ops = cx.meta[atom.0 as usize].ops;
        if ops & INTEGER == 0 || ops & PRODUCTS == 0 {
            continue;
        }
        let Some(((id, f), wanted)) = source::goal(cx, atom) else {
            continue;
        };
        meter
            .charge(Counter::PassWork, 64 * atoms.len() as u64 + 256)
            .ok()?;
        let input = Input::from(cx, atoms, f)?;
        let mut plan = Plan {
            input,
            steps: Vec::new(),
            known: IdMap::default(),
        };
        plan.node(cx, id, 0)?;
        return plan.covers(wanted, meter);
    }
    None
}
#[cfg(test)]
mod tests {
    use super::super::super::{project, prove};
    use crate::{BitVec, Context, Error, Expr, FpFormat, RoundingMode, fp::FpOp};

    fn outside(cx: &mut Context, f: FpFormat, x: Expr, lo: Expr, hi: Expr) -> Result<Expr, Error> {
        let start = cx.fp(FpOp::Le, f, &[lo, x])?;
        let end = cx.fp(FpOp::Le, f, &[x, hi])?;
        let inside = cx.and(start, end)?;
        cx.not(inside)
    }

    #[test]
    fn scale_requires_a_matching_alias_and_both_limits() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::F32;
        let x = cx.symbol("x", f.width())?;
        let word = cx.symbol("word", f.width())?;
        let lower = cx.constant_u64(f.width(), 7 << 23)?;
        let upper = cx.constant_u64(f.width(), 247 << 23)?;
        let lo = cx.fp(FpOp::Le, f, &[lower, x])?;
        let hi = cx.fp(FpOp::Le, f, &[x, upper])?;
        let alias = cx.fp(FpOp::Eq, f, &[x, word])?;
        let other = cx.fp(FpOp::Eq, FpFormat::new(9, 23)?, &[x, word])?;
        let center = cx.constant_u64(f.width(), 254 << 23)?;
        let half_bin = cx.constant_u64(f.width(), 1 << 22)?;
        let mirrored = cx.sub(center, word)?;
        let raised = cx.add(word, half_bin)?;
        let a = cx.constant(&BitVec::from_f32(0.5))?;
        let b = cx.constant(&BitVec::from_f32(1.25))?;
        let one = cx.constant(&BitVec::from_f32(1.0))?;
        for mode in RoundingMode::ALL {
            // x = (1 + t) 2^e and mirrored = (1 - t/2) 2^-e.
            // Their product is in [1, 1.125], including both endpoints.
            let product = cx.fp(FpOp::Mul(mode), f, &[x, mirrored])?;
            let ratio = cx.fp(FpOp::Div(mode), f, &[x, raised])?;
            let bad = outside(&mut cx, f, product, a, b)?;
            let possible = outside(&mut cx, f, product, a, one)?;
            let too_far = outside(&mut cx, f, ratio, a, one)?;
            let check =
                |es: &[Expr]| project::conflict(&cx, es, &mut prove::Config::default(), None);
            assert!(check(&[lo, hi, alias, bad]));
            assert!(check(&[too_far, alias, hi, lo]));
            assert!(!check(&[lo, hi, alias, possible]));
            assert!(!check(&[lo, alias, bad]));
            assert!(!check(&[hi, alias, bad]));
            assert!(!check(&[lo, hi, bad]));
            assert!(!check(&[lo, hi, other, bad]));
        }
        Ok(())
    }

    #[test]
    fn scale_rechecks_underflow_and_overflow_at_later_exponents() -> Result<(), Error> {
        let mut cx = Context::new();
        let f = FpFormat::new(4, 4)?;
        let x = cx.symbol("x", f.width())?;
        let center = cx.constant_u64(f.width(), 112)?;
        let y = cx.sub(center, x)?;
        let one = cx.constant_u64(f.width(), 56)?;
        let max = cx.constant_u64(f.width(), 104)?;
        let half = cx.constant_u64(f.width(), 48)?;
        let two = cx.constant_u64(f.width(), 64)?;
        let lo = cx.fp(FpOp::Le, f, &[one, x])?;
        let hi = cx.fp(FpOp::Le, f, &[x, max])?;
        for mode in RoundingMode::ALL {
            // At x=64, y=1/64. Squaring the larger operand first
            // overflows, and squaring the smaller one first underflows.
            for (p, q) in [(x, y), (y, x)] {
                let t = cx.fp(FpOp::Mul(mode), f, &[p, p])?;
                let u = cx.fp(FpOp::Mul(mode), f, &[t, q])?;
                let v = cx.fp(FpOp::Mul(mode), f, &[u, q])?;
                let breach = outside(&mut cx, f, v, half, two)?;
                assert!(!project::conflict(
                    &cx,
                    &[lo, hi, breach],
                    &mut prove::Config::default(),
                    None
                ));
            }
        }
        Ok(())
    }
}
