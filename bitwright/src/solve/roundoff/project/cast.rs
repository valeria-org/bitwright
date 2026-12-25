//! Discharge a negated equality of a rounded value and a cast through an
//! integer. A guarded integer conversion is usable only if the guard is
//! proved on the entire input interval, including both endpoints.

use super::super::interval::{bits, rank};
use super::{BitVec, Context, Counter, FpFormat, FpOp, Key, Links, Meter, OpCode};
use crate::fp::FpCmpOp;

impl Links {
    // Follow exact typed definitions and branches with a proven selector.
    pub(super) fn resolve(&self, cx: &Context, mut id: u32, f: FpFormat) -> Option<u32> {
        for _ in 0..16 {
            let key = self.root((id, f));
            if let Some(rhs) = self.definition(key) {
                id = rhs;
                continue;
            }
            let n = cx.node(key.0);
            if n.op != OpCode::Select {
                return Some(*self.fixed.get(&key.0).unwrap_or(&key.0));
            }
            // An unproved selector is still a value we can bound as
            // a whole. It does not justify choosing either branch.
            let Some(yes) = self.truth(cx, n.a) else {
                return Some(key.0);
            };
            id = if yes { n.b } else { n.c };
        }
        None
    }
}

struct Input {
    key: Key,
    rounded: u32,
    domain: [i64; 2],
    integral: [i64; 2],
}

impl Input {
    fn bounded(
        cx: &Context,
        links: &Links,
        atoms: &[(u32, bool)],
        rounded: u32,
        f: FpFormat,
    ) -> Option<Self> {
        let desc = cx.fp_desc(rounded)?;
        let FpOp::RoundToIntegral(rm) = desc.op else {
            return None;
        };
        if desc.format != f || 1u32 << (f.eb() - 1) < f.sb() {
            return None;
        }
        let x = cx.node(rounded).a;
        let (mut lo, mut hi) = (i64::MIN, i64::MAX);
        for &(id, pos) in atoms {
            let Some(d) = cx.fp_desc(id) else { continue };
            if !pos || d.format != f || !matches!(d.op, FpOp::Lt | FpOp::Le) {
                continue;
            }
            let n = cx.node(id);
            let strict = i64::from(d.op == FpOp::Lt);
            let endpoint = |k| rank(f, &cx.const_val(links.resolve(cx, k, f)?)?);
            if n.a == x
                && let Some(y) = endpoint(n.b)
            {
                hi = hi.min(y - strict);
            }
            if n.b == x
                && let Some(y) = endpoint(n.a)
            {
                lo = lo.max(y + strict);
            }
        }
        if lo == i64::MIN || hi == i64::MAX || lo > hi {
            return None;
        }
        let image = |k| rank(f, &f.round_to_integral(rm, &bits(f, k)).ok()?);
        Some(Self {
            key: (x, f),
            rounded,
            domain: [lo, hi],
            integral: [image(lo)?, image(hi)?],
        })
    }

    fn gate(&self, cx: &Context, id: u32, left: &mut u32) -> Option<bool> {
        *left = left.checked_sub(1)?;
        let n = cx.node(id);
        match n.op {
            OpCode::And | OpCode::Or => {
                let x = self.gate(cx, n.a, left)?;
                let y = self.gate(cx, n.b, left)?;
                return Some(if n.op == OpCode::And { x && y } else { x || y });
            }
            OpCode::Not => return Some(!self.gate(cx, n.a, left)?),
            OpCode::Ult if super::nan(cx, id) == Some(self.key) => return Some(false),
            OpCode::Eq | OpCode::Ne
                if super::magnitude(cx, n.a, n.b).or_else(|| super::magnitude(cx, n.b, n.a))
                    == Some(self.key) =>
            {
                return Some(n.op == OpCode::Ne);
            }
            _ => {}
        }
        let d = cx.fp_desc(id)?;
        if d.format != self.key.1 || !matches!(d.op, FpOp::Lt | FpOp::Le) {
            return None;
        }
        let range = |i| {
            if i == self.key.0 {
                Some(self.domain)
            } else if i == self.rounded {
                Some(self.integral)
            } else {
                Some([rank(d.format, &cx.const_val(i)?)?; 2])
            }
        };
        let [a, b] = range(n.a)?;
        let [c, d0] = range(n.b)?;
        let (yes, no) = match d.op {
            FpOp::Lt => (b < c, a >= d0),
            FpOp::Le => (b <= c, a > d0),
            _ => return None,
        };
        (yes || no).then_some(yes)
    }

    fn agrees(&self, cx: &Context, converted: u32) -> Option<bool> {
        let (x, f) = self.key;
        let cast = cx.fp_desc(converted)?;
        let FpOp::RoundToIntegral(rm) = cx.fp_desc(self.rounded)?.op else {
            return None;
        };
        if cast.format != f || !matches!(cast.op, FpOp::FromSInt(_) | FpOp::FromUInt(_)) {
            return None;
        }
        let integer = cx.node(converted).a;
        let n = cx.node(integer);
        let id = if n.op == OpCode::Select {
            if self.gate(cx, n.a, &mut 32)? {
                n.b
            } else {
                n.c
            }
        } else {
            integer
        };
        let d = cx.fp_desc(id)?;
        if d.format != f || cx.node(id).a != x {
            return None;
        }
        // In range, converting an integral float to an integer and back
        // is exact. Outside it the primitive saturates, so equality holds
        // precisely between the images of the endpoints, inclusive.
        let (lo, hi) = match (d.op, cast.op) {
            (FpOp::ToSInt(m, w), FpOp::FromSInt(back)) if m == rm => (
                f.from_sint(back, &BitVec::smin(w)),
                f.from_sint(back, &BitVec::smax(w)),
            ),
            (FpOp::ToUInt(m, w), FpOp::FromUInt(back)) if m == rm => {
                (f.zero(false), f.from_uint(back, &BitVec::ones(w)))
            }
            _ => return None,
        };
        let [a, b] = self.integral;
        Some(
            f.cmp(FpCmpOp::Le, &lo, &bits(f, a)).ok()?
                && f.cmp(FpCmpOp::Le, &bits(f, b), &hi).ok()?,
        )
    }
}

pub(super) fn conflict(
    cx: &Context,
    links: &Links,
    atoms: &[(u32, bool)],
    meter: &mut Meter<'_>,
) -> bool {
    for &(id, pos) in atoms {
        let Some(d) = cx.fp_desc(id) else { continue };
        if pos || d.op != FpOp::Eq || !super::super::small(d.format) {
            continue;
        }
        let n = cx.node(id);
        for (a, b) in [(n.a, n.b), (n.b, n.a)] {
            if cx.node(a).op != OpCode::FRound {
                continue;
            }
            if meter
                .charge(Counter::PassWork, 512 + 32 * atoms.len() as u64)
                .is_err()
            {
                return false;
            }
            if let Some(cast) = links.resolve(cx, b, d.format)
                && let Some(input) = Input::bounded(cx, links, atoms, a, d.format)
                && input.agrees(cx, cast) == Some(true)
            {
                return true;
            }
        }
    }
    false
}

// A finite nonnegative interval with an integral upper endpoint is
// closed under every round-to-integral mode. This lets a caller reuse
// the same guard checker for both the source and its rounded image.
pub(super) fn interval_gate(cx: &Context, id: u32, key: Key, hi: i64) -> Option<bool> {
    let mut stack = vec![id];
    let mut rounded = key.0;
    for _ in 0..32 {
        let Some(i) = stack.pop() else {
            break;
        };
        let n = cx.node(i);
        if n.op == OpCode::FRound && n.a == key.0 && cx.fp_desc(i)?.format == key.1 {
            rounded = i;
            break;
        }
        if matches!(
            n.op,
            OpCode::And | OpCode::Or | OpCode::Not | OpCode::FLe | OpCode::FLt
        ) {
            stack.extend(n.children());
        }
    }
    let input = Input {
        key,
        rounded,
        domain: [0, hi],
        integral: [0, hi],
    };
    input.gate(cx, id, &mut 32)
}
