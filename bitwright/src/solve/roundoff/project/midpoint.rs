//! Preserve non-strict order through rounded midpoints and branch choices.
//! For finite a <= b with both 2a and 2b finite and representable, monotonic
//! rounding encloses the rounded sum in [2a, 2b]. Halving it in any rounding
//! mode therefore stays in [a, b]. This includes subnormals and both zero
//! signs, with no conclusion about strict order or raw representations.

use super::super::{Mag, interval::rank, literal, small};
use super::{Context, Counter, FpFormat, FpOp, IdMap, IdSet, Links, Meter, OpCode, magnitude, nan};

mod gap;

// Accept only a strict violation x > y, possibly disjoined with NaN checks
// on exactly those operands. Both operands must be proved finite below.
fn goal(cx: &Context, id: u32, pos: bool) -> Option<(u32, u32, FpFormat)> {
    if !pos && let Some(d) = cx.fp_desc(id) {
        let n = cx.node(id);
        return (d.op == FpOp::Le && small(d.format)).then_some((n.a, n.b, d.format));
    }
    let mut stack = [id; 3];
    let mut len = 1;
    let mut guards = Vec::new();
    let mut order = None;
    for _ in 0..5 {
        len -= 1;
        let i = stack[len];
        let n = cx.node(i);
        if n.op == if pos { OpCode::Or } else { OpCode::And } {
            if len > 1 {
                return None;
            }
            stack[len] = n.a;
            stack[len + 1] = n.b;
            len += 2;
        } else if pos && n.op == OpCode::Ult {
            guards.push(nan(cx, i)?);
        } else if !pos && n.op == OpCode::Ule {
            guards.push(magnitude(cx, n.b, n.a)?);
        } else {
            if order.is_some() || !pos && n.op != OpCode::Not {
                return None;
            }
            let cmp = if pos { i } else { n.a };
            let d = cx.fp_desc(cmp)?;
            if d.op != FpOp::Lt || !small(d.format) {
                return None;
            }
            let c = cx.node(cmp);
            order = Some((c.b, c.a, d.format));
        }
        if len == 0 {
            let (a, b, f) = order?;
            return guards
                .into_iter()
                .all(|k| k == (a, f) || k == (b, f))
                .then_some((a, b, f));
        }
    }
    None
}

// Ordered positive comparisons exclude NaN. A negated comparison does
// not, so its variable must separately have an asserted non-NaN guard.
fn limits(
    cx: &Context,
    atoms: &[(u32, bool)],
    links: &Links,
    f: FpFormat,
) -> IdMap<u32, (i64, i64)> {
    let mut ordered = IdSet::default();
    for &(id, pos) in atoms {
        let n = cx.node(id);
        let guard = match (n.op, pos) {
            (OpCode::Ule, true) => magnitude(cx, n.b, n.a),
            (OpCode::Ult, false) => nan(cx, id),
            _ => None,
        };
        if let Some((x, g)) = guard
            && g == f
        {
            ordered.insert(x);
        }
    }
    let mut bounds = IdMap::default();
    for &(id, pos) in atoms {
        let Some(d) = cx.fp_desc(id) else { continue };
        if d.format != f || !matches!(d.op, FpOp::Lt | FpOp::Le) {
            continue;
        }
        let n = cx.node(id);
        for (x, k, upper) in [(n.a, n.b, pos), (n.b, n.a, !pos)] {
            if !pos && !ordered.contains(&x) {
                continue;
            }
            if let Some(v) = cx.const_val(k).and_then(|v| rank(f, &v)) {
                let key = links.root((x, f)).0;
                let b = bounds.entry(key).or_insert((i64::MIN, i64::MAX));
                if upper {
                    b.1 = b.1.min(v);
                } else {
                    b.0 = b.0.max(v);
                }
            }
        }
    }
    bounds
}

#[derive(Copy, Clone)]
enum Form {
    Leaf(u32),
    // Both choices and midpoints lie between their children. Preserve
    // the original condition so paired choices can take the same branch.
    Between(Option<u32>, usize, usize),
}

#[derive(Copy, Clone)]
struct Value {
    lo: i64,
    hi: i64,
    form: Form,
}

struct Proof<'a, 'b, 'c> {
    cx: &'a Context,
    f: FpFormat,
    links: &'a Links,
    bounds: IdMap<u32, (i64, i64)>,
    half_max: i64,
    values: Vec<Value>,
    known: IdMap<u32, usize>,
    ordered: IdSet<(usize, usize)>,
    left: usize,
    meter: &'b mut Meter<'c>,
}

impl Proof<'_, '_, '_> {
    fn charge(&mut self) -> Option<()> {
        self.left = self.left.checked_sub(1)?;
        self.meter.charge(Counter::PassWork, 16).ok()
    }

    fn children(&self, id: u32) -> Option<(Option<u32>, u32, u32)> {
        let n = self.cx.node(id);
        if n.op == OpCode::Select {
            return Some((Some(n.a), n.b, n.c));
        }
        let d = self.cx.fp_desc(id)?;
        if d.format != self.f {
            return None;
        }
        let sum = match d.op {
            FpOp::Mul(_) => {
                [(n.a, n.b), (n.b, n.a)]
                    .into_iter()
                    .find(|&(k, _)| literal(self.cx, k, self.f) == Some((false, Mag::power(-1))))?
                    .1
            }
            FpOp::Div(_) if literal(self.cx, n.b, self.f) == Some((false, Mag::power(1))) => n.a,
            _ => return None,
        };
        let add = self.cx.fp_desc(sum)?;
        let p = self.cx.node(sum);
        (add.format == self.f && matches!(add.op, FpOp::Add(_))).then_some((None, p.a, p.b))
    }

    fn node(&mut self, id: u32, depth: usize) -> Option<usize> {
        self.charge()?;
        if depth >= 64 {
            return None;
        }
        let id = self.links.root((id, self.f)).0;
        if let Some(&v) = self.known.get(&id) {
            return Some(v);
        }
        if let Some(rhs) = self.links.definition((id, self.f)) {
            let v = self.node(rhs, depth + 1)?;
            self.known.insert(id, v);
            return Some(v);
        }
        let v = if let Some((guard, a, b)) = self.children(id) {
            let i = self.node(a, depth + 1)?;
            let j = self.node(b, depth + 1)?;
            let (x, y) = (self.values[i], self.values[j]);
            Value {
                lo: x.lo.min(y.lo),
                hi: x.hi.max(y.hi),
                form: Form::Between(guard, i, j),
            }
        } else {
            let (lo, hi) = if let Some(c) = self.cx.const_val(id) {
                let k = rank(self.f, &c)?;
                (k, k)
            } else {
                *self.bounds.get(&id)?
            };
            if lo < -self.half_max || hi > self.half_max || lo > hi {
                return None;
            }
            Value {
                lo,
                hi,
                form: Form::Leaf(id),
            }
        };
        let i = self.values.len();
        self.values.push(v);
        self.known.insert(id, i);
        Some(i)
    }

    fn le(&mut self, a: usize, b: usize) -> Option<()> {
        self.charge()?;
        let (x, y) = (self.values[a], self.values[b]);
        if a == b || x.hi <= y.lo || self.ordered.contains(&(a, b)) {
            return Some(());
        }
        // Process a more recent operation before its inputs. Every
        // recursive call replaces at least one node by a strict child.
        match (x.form, y.form) {
            (Form::Between(Some(g), u, v), Form::Between(Some(h), s, t)) if g == h => {
                self.le(u, s)?;
                self.le(v, t)?;
            }
            (Form::Between(_, u, v), _) if a > b => {
                self.le(u, b)?;
                self.le(v, b)?;
            }
            (_, Form::Between(_, s, t)) => {
                self.le(a, s)?;
                self.le(a, t)?;
            }
            _ => return None,
        }
        self.ordered.insert((a, b));
        Some(())
    }
}

pub(super) fn conflict(
    cx: &Context,
    atoms: &[(u32, bool)],
    links: &Links,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    for &(id, pos) in atoms {
        let ops = cx.meta[id as usize].ops;
        if ops & (1 << OpCode::FAdd as u8) == 0
            || ops & ((1 << OpCode::FMul as u8) | (1 << OpCode::FDiv as u8)) == 0
        {
            continue;
        }
        let equality = pos
            && cx
                .fp_desc(id)
                .is_some_and(|d| d.op == FpOp::Eq && small(d.format));
        let (a, b, f) = if equality {
            let n = cx.node(id);
            (n.a, n.b, cx.fp_desc(id)?.format)
        } else {
            let Some(test) = goal(cx, id, pos) else {
                continue;
            };
            test
        };
        if ![a, b]
            .iter()
            .any(|&v| matches!(cx.node(v).op, OpCode::Select | OpCode::FMul | OpCode::FDiv))
        {
            continue;
        }
        meter
            .charge(Counter::PassWork, 32 * atoms.len() as u64)
            .ok()?;
        // Half of the largest finite magnitude has the same fraction
        // and one lower exponent. Doubling any smaller magnitude is exact.
        let half_max = (f.inf(false).to_u64()? - 1 - (1u64 << (f.sb() - 1))) as i64;
        let mut p = Proof {
            cx,
            links,
            f,
            meter,
            half_max,
            bounds: limits(cx, atoms, links, f),
            values: Vec::new(),
            known: IdMap::default(),
            ordered: IdSet::default(),
            left: 512,
        };
        let low = p.node(a, 0)?;
        let high = p.node(b, 0)?;
        if equality {
            return gap::separated(&mut p, low, high, atoms).map(|()| true);
        }
        return p.le(low, high).map(|()| true);
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::FpTest;
    use crate::{Error, RoundingMode, Width, prove};

    #[test]
    fn rounded_midpoints_preserve_nonstrict_order_only_inside_the_safe_domain() -> Result<(), Error>
    {
        let mut cx = Context::new();
        let f = FpFormat::new(3, 4)?;
        let x = cx.symbol("x", f.width())?;
        let y = cx.symbol("y", f.width())?;
        let g = cx.symbol("g", Width::new(1)?)?;
        let h = cx.symbol("h", Width::new(1)?)?;
        let zero = cx.constant(&f.zero(false))?;
        let half = cx.constant_u64(f.width(), 16)?;
        let max = cx.constant_u64(f.width(), 55)?;
        let safe = cx.constant_u64(f.width(), 47)?;
        let min = cx.fp_neg(f, safe)?;
        let lower = cx.fp(FpOp::Le, f, &[min, x])?;
        let upper = cx.fp(FpOp::Le, f, &[x, safe])?;
        let positive = cx.fp(FpOp::Le, f, &[zero, x])?;
        let too_large = cx.fp(FpOp::Le, f, &[x, max])?;
        let check = |cx: &Context, es: &[_]| {
            super::super::conflict(cx, es, &mut prove::Config::default(), None)
        };
        for sum_mode in RoundingMode::ALL {
            let sum = cx.fp(FpOp::Add(sum_mode), f, &[zero, x])?;
            let other = cx.fp(FpOp::Add(sum_mode), f, &[x, y])?;
            for scale_mode in RoundingMode::ALL {
                let m = cx.fp(FpOp::Mul(scale_mode), f, &[sum, half])?;
                let lo = cx.select(g, zero, m)?;
                let hi = cx.select(g, m, x)?;
                let le = cx.fp(FpOp::Le, f, &[lo, hi])?;
                let gt = cx.not(le)?;
                assert!(check(&cx, &[positive, upper, gt]));
                let lt = cx.fp(FpOp::Lt, f, &[lo, hi])?;
                let ge = cx.not(lt)?;
                assert!(!check(&cx, &[positive, upper, ge]));
                assert!(!check(&cx, &[lower, upper, gt]));
                let mismatched_lo = cx.select(g, x, m)?;
                let mismatched_hi = cx.select(h, x, m)?;
                let crossed = cx.fp(FpOp::Lt, f, &[mismatched_hi, mismatched_lo])?;
                assert!(!check(&cx, &[positive, upper, crossed]));
                let p = cx.fp(FpOp::Mul(scale_mode), f, &[other, half])?;
                let limit_y = cx.fp(FpOp::Le, f, &[y, max])?;
                let half_y = cx.fp(FpOp::Le, f, &[y, safe])?;
                let start_y = cx.fp(FpOp::Le, f, &[min, y])?;
                let bad = cx.fp(FpOp::Lt, f, &[safe, p])?;
                assert!(check(&cx, &[lower, upper, start_y, half_y, bad]));
                // Both inputs may be maxFinite. Upward and nearest
                // rounding then produce +inf. Downward and toward-zero
                // rounding saturate, putting the result below the inputs.
                let overshoot = if matches!(sum_mode, RoundingMode::Rtn | RoundingMode::Rtz) {
                    cx.fp(FpOp::Lt, f, &[p, x])?
                } else {
                    bad
                };
                assert!(!check(
                    &cx,
                    &[lower, too_large, start_y, limit_y, overshoot]
                ));
                let unrelated = cx.fp_test(f, FpTest::Nan, y)?;
                let bypass = cx.or(gt, unrelated)?;
                assert!(!check(&cx, &[positive, upper, bypass]));
                let mut cfg = prove::Config {
                    simplify_budget: crate::engine::Budget::default().with_pass_work(128),
                    ..Default::default()
                };
                assert!(!super::super::conflict(
                    &cx,
                    &[positive, upper, gt],
                    &mut cfg,
                    None
                ));
            }
        }
        Ok(())
    }
}
