//! An ordered positive interval and the words known to encode its input.
use super::{Context, FpFormat, FpOp, Key, OpCode, Range, rank};
type Atom = (u32, bool);

fn bounds(cx: &Context, id: u32, wanted: bool) -> Option<(Key, Range)> {
    let desc = cx.fp_desc(id)?;
    let f = desc.format;
    if !super::super::super::small(f) || !matches!(desc.op, FpOp::Le | FpOp::Lt) {
        return None;
    }
    let n = cx.node(id);
    for (x, k, flip) in [(n.a, n.b, false), (n.b, n.a, true)] {
        if let Some(v) = cx.const_val(k) {
            let at = rank(f, &v)?;
            let strict = i64::from((desc.op == FpOp::Lt) == wanted);
            let range = if flip == wanted {
                Range {
                    lo: at + strict,
                    hi: i64::MAX,
                }
            } else {
                Range {
                    lo: i64::MIN,
                    hi: at - strict,
                }
            };
            return Some(((x, f), range));
        }
    }
    None
}

// Require both conditions to contradict a disjunction, or the denial of
// a conjunction. Every comparison operand is proved finite before use.
pub(super) fn goal(cx: &Context, (id, yes): Atom) -> Option<(Key, Range)> {
    let n = cx.node(id);
    if n.op != if yes { OpCode::Or } else { OpCode::And } {
        return bounds(cx, id, !yes);
    }
    let (a, l) = bounds(cx, n.a, !yes)?;
    let (b, r) = bounds(cx, n.b, !yes)?;
    (a == b).then_some((
        a,
        Range {
            lo: l.lo.max(r.lo),
            hi: l.hi.min(r.hi),
        },
    ))
}

// A positive ordered lower bound excludes NaN and -infinity. If the
// upper bound is missing, an exact bit-level guard rejecting +infinity
// can suffice. Unknown symbols, conversions and FP operations are opaque.
fn at_inf(cx: &Context, id: u32, key: Key, left: &mut u8) -> Option<u64> {
    *left = left.checked_sub(1)?;
    if id == key.0 {
        return key.1.inf(false).to_u64();
    }
    if let Some(c) = cx.const_val(id) {
        return c.to_u64();
    }
    let width = cx.wid(id);
    if width > 64 {
        return None;
    }
    let n = cx.node(id);
    let mut child = |x| at_inf(cx, x, key, left);
    let mask = u64::MAX >> (64 - width);
    Some(match n.op {
        OpCode::And => child(n.a)? & child(n.b)?,
        OpCode::Or => child(n.a)? | child(n.b)?,
        OpCode::Not => !child(n.a)? & mask,
        OpCode::Xor => child(n.a)? ^ child(n.b)?,
        OpCode::Add => child(n.a)?.wrapping_add(child(n.b)?) & mask,
        OpCode::Eq => u64::from(child(n.a)? == child(n.b)?),
        OpCode::Ne => u64::from(child(n.a)? != child(n.b)?),
        OpCode::Ult => u64::from(child(n.a)? < child(n.b)?),
        OpCode::Ule => u64::from(child(n.a)? <= child(n.b)?),
        _ => return None,
    })
}

pub(super) struct Input {
    pub f: FpFormat,
    pub words: Vec<u32>,
    pub domain: Range,
    pub unit: i64,
    pub inf: i64,
}
impl Input {
    pub fn from(cx: &Context, atoms: &[Atom], f: FpFormat) -> Option<Self> {
        let unit = 1i64 << (f.sb() - 1);
        let inf = f.inf(false).to_u64()? as i64;
        let (key, _) = atoms
            .iter()
            .filter(|e| e.1)
            .filter_map(|e| bounds(cx, e.0, true))
            .find(|&((x, g), r)| g == f && r.lo >= unit && cx.node(x).op == OpCode::Sym)?;
        let mut lo = 0;
        let mut hi = i64::MAX;
        let mut words = vec![key.0];
        for &(id, pos) in atoms {
            if !pos {
                continue;
            }
            if let Some((x, r)) = bounds(cx, id, true)
                && x == key
            {
                lo = lo.max(r.lo);
                hi = hi.min(r.hi);
            }
            if let Some(d) = cx.fp_desc(id)
                && d.op == FpOp::Eq
                && d.format == f
            {
                let n = cx.node(id);
                for (a, b) in [(n.a, n.b), (n.b, n.a)] {
                    if a == key.0 {
                        words.push(b);
                    }
                }
            }
        }
        if hi == i64::MAX
            && atoms
                .iter()
                .any(|&(id, pos)| at_inf(cx, id, key, &mut 32) == Some(u64::from(!pos)))
        {
            hi = inf - 1;
        }
        // Positive normals have unique encodings, even for numerical
        // equality. The same guarantee would fail at zero.
        (unit <= lo && lo <= hi && hi < inf).then_some(Self {
            f,
            words,
            domain: Range { lo, hi },
            unit,
            inf,
        })
    }
}

// Word translates and reflections of a positive integer quotient.
// Division and shifts coincide with floor here, including signed forms.
#[derive(Clone, Copy)]
pub(super) struct Map {
    offset: i128,
    pub divisor: i64,
    pub direction: i64,
}
impl Map {
    fn apply(self, x: i64) -> Option<i64> {
        i64::try_from(self.offset + i128::from(self.direction * (x / self.divisor))).ok()
    }
    pub fn range(self, r: Range) -> Option<Range> {
        let (a, b) = (self.apply(r.lo)?, self.apply(r.hi)?);
        Some(Range {
            lo: a.min(b),
            hi: a.max(b),
        })
    }
    pub fn parse(cx: &Context, id: u32, input: &Input) -> Option<Self> {
        let n = cx.node(id);
        let lit = |x| cx.const_val(x)?.to_u64();
        let width = input.f.width().bits();
        let sign = 1u64 << (width - 1);
        let (offset, direction, term) = match n.op {
            OpCode::Sub => (i128::from(lit(n.a)?), -1, n.b),
            OpCode::Add => {
                let k = lit(n.b)?;
                let k = i128::from(k) - if k >= sign { 1i128 << width } else { 0 };
                (k, 1, n.a)
            }
            _ => (0, 1, id),
        };
        let q = cx.node(term);
        let (x, d) = match q.op {
            OpCode::SDiv if lit(q.b)? < sign => (q.a, lit(q.b)?),
            OpCode::UDiv => (q.a, lit(q.b)?),
            OpCode::LShr | OpCode::AShr if lit(q.b)? <= 4 => (q.a, 1 << lit(q.b)?),
            _ => (term, 1),
        };
        if !(1..=16).contains(&d) || !input.words.contains(&x) {
            return None;
        }
        let map = Self {
            offset,
            direction,
            divisor: d as i64,
        };
        // Check the whole unscaled domain before reusing a single bin.
        // This excludes modular wrap and both nonnormal regions.
        let r = map.range(input.domain)?;
        (input.unit <= r.lo && r.hi < input.inf).then_some(map)
    }
}
