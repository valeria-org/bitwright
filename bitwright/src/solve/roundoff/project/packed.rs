//! Refute tests on fields of a finite floating-point computation.
//!
//! Numerical intervals and raw word intervals are separate. A typed
//! equality may identify different NaN encodings, and numerical rank
//! joins the zeros. Cross from a typed alias to a word only after
//! proving finiteness and excluding zero. A query uses one floating
//! interpretation throughout, including all alias lookups.

use super::super::{
    interval::{pair, rank},
    opposite, small,
};
use super::{Context, Counter, FpFormat, FpOp, IdMap, Links, Meter, OpCode};
use crate::{BitVec, Width};

type Real = [i64; 2];
type Word = [u64; 2];

fn mask(w: u16) -> u64 {
    u64::MAX >> (64 - w)
}

// Every bit above the highest difference is common to the interval.
// All lower bits can independently vary for this enclosure.
fn prefix([lo, hi]: Word) -> Word {
    let low = u64::MAX.checked_shr((lo ^ hi).leading_zeros()).unwrap_or(0);
    [lo & !low, hi | low]
}

fn order([a, b]: Word, w: u16, signed: bool) -> Option<Word> {
    let flip = if signed { 1u64 << (w - 1) } else { 0 };
    ((a ^ flip) <= (b ^ flip)).then_some([a ^ flip, b ^ flip])
}

fn encoded([a, b]: Real, w: u16) -> Option<Word> {
    if a > 0 {
        Some([a as u64, b as u64])
    } else if b < 0 {
        let sign = 1u64 << (w - 1);
        Some([sign | b.unsigned_abs(), sign | a.unsigned_abs()])
    } else {
        None
    }
}

struct Analysis<'a, 'b, 'c> {
    cx: &'a Context,
    links: &'a Links,
    f: FpFormat,
    bounds: IdMap<u32, Real>,
    words: IdMap<u32, Option<Word>>,
    values: IdMap<u32, Option<Real>>,
    meter: &'b mut Meter<'c>,
}

impl Analysis<'_, '_, '_> {
    fn charge(&mut self, cost: u64) -> Option<()> {
        if self.words.len() + self.values.len() >= 512 {
            return None;
        }
        self.meter.visit().ok()?;
        self.meter.charge(Counter::PassWork, cost).ok()
    }

    fn number(&mut self, id: u32, depth: u8) -> Option<Real> {
        if let Some(&answer) = self.values.get(&id) {
            return answer;
        }
        self.charge(64)?;
        // An unresolved entry also breaks cycles across aliases.
        self.values.insert(id, None);
        let result = self.floating(id, depth.checked_sub(1)?)?;
        self.values.insert(id, Some(result));
        Some(result)
    }

    fn floating(&mut self, id: u32, d: u8) -> Option<Real> {
        let (cx, f) = (self.cx, self.f);
        if cx.wid(id) != f.width().bits() {
            return None;
        }
        if let Some(&[lo, hi]) = self.bounds.get(&id)
            && lo != i64::MIN
            && hi != i64::MAX
            && lo <= hi
        {
            return Some([lo, hi]);
        }
        let target = self.links.resolve(cx, id, f)?;
        if target != id {
            return self.number(target, d);
        }
        if let Some(bits) = cx.const_val(id) {
            return Some([rank(f, &bits)?; 2]);
        }
        if let Some(x) = opposite(cx, id, f) {
            let [a, b] = self.number(x, d)?;
            return Some([-b, -a]);
        }
        let n = cx.node(id);
        if n.op == OpCode::And {
            for (x, k) in [(n.a, n.b), (n.b, n.a)] {
                if cx.const_val(k) == Some(BitVec::smax(f.width())) {
                    let [a, b] = self.number(x, d)?;
                    return Some([a.max(-b).max(0), b.max(-a)]);
                }
            }
        }
        if let Some(desc) = cx.fp_desc(id) {
            if desc.format != f {
                return None;
            }
            return match desc.op {
                FpOp::Add(_) | FpOp::Div(_) | FpOp::Mul(_) => {
                    let x = self.number(n.a, d)?;
                    let y = self.number(n.b, d)?;
                    pair(f, desc.op, x, y)
                }
                FpOp::FromSInt(rm) | FpOp::FromUInt(rm) => {
                    let signed = matches!(desc.op, FpOp::FromSInt(_));
                    let input = self.word(n.a, d)?;
                    let width = Width::new(cx.wid(n.a)).ok()?;
                    order(input, width.bits(), signed)?;
                    let convert = |v| {
                        let bits = BitVec::wrapping_from_u64(width, v);
                        let value = if signed {
                            f.from_sint(rm, &bits)
                        } else {
                            f.from_uint(rm, &bits)
                        };
                        rank(f, &value)
                    };
                    Some([convert(input[0])?, convert(input[1])?])
                }
                _ => None,
            };
        }
        let bytes = self.word(id, d)?;
        // Stay in a single sign region. Within it finite raw values
        // map monotonically (possibly in reverse) to numerical ranks.
        order(bytes, f.width().bits(), true)?;
        let [a, b] = bytes.map(|v| rank(f, &BitVec::wrapping_from_u64(f.width(), v)));
        let (a, b) = (a?, b?);
        Some([a.min(b), a.max(b)])
    }

    fn word(&mut self, id: u32, depth: u8) -> Option<Word> {
        if let Some(&answer) = self.words.get(&id) {
            return answer;
        }
        self.charge(8)?;
        self.words.insert(id, None);
        let result = self.raw(id, depth.checked_sub(1)?)?;
        self.words.insert(id, Some(result));
        Some(result)
    }

    fn raw(&mut self, id: u32, d: u8) -> Option<Word> {
        let cx = self.cx;
        let w = cx.wid(id);
        if w > 64 {
            return None;
        }
        if let Some(v) = cx.const_val(*self.links.fixed.get(&id).unwrap_or(&id)) {
            return Some([v.to_u64()?; 2]);
        }
        let n = cx.node(id);
        match n.op {
            OpCode::Sym => encoded(self.number(id, d)?, w),
            OpCode::Select => {
                let [a, b] = self.word(n.a, d)?;
                if a != b {
                    return None;
                }
                self.word(if a == 0 { n.c } else { n.b }, d)
            }
            OpCode::Zext => self.word(n.a, d),
            OpCode::Sext => {
                let value = self.word(n.a, d)?;
                let width = cx.wid(n.a);
                order(value, width, true)?;
                let high = if value[0] >> (width - 1) == 0 {
                    0
                } else {
                    mask(w) ^ mask(width)
                };
                Some(value.map(|v| v | high))
            }
            OpCode::Extract => {
                let [a, b] = self.word(n.a, d)?.map(|v| v >> n.b);
                let m = mask(w);
                Some(if a & !m == b & !m {
                    [a & m, b & m]
                } else {
                    [0, m]
                })
            }
            OpCode::Concat => {
                let hi = self.word(n.a, d)?;
                let lo = self.word(n.b, d)?;
                let shift = cx.wid(n.b);
                Some([(hi[0] << shift) | lo[0], (hi[1] << shift) | lo[1]])
            }
            OpCode::Add => {
                let [a, b] = self.word(n.a, d)?;
                let [c, e] = self.word(n.b, d)?;
                // Matching carry bits permit a modular translation of
                // the entire interval, even when both sums wrap.
                let lo = u128::from(a) + u128::from(c);
                let hi = u128::from(b) + u128::from(e);
                (lo >> w == hi >> w).then_some([lo as u64 & mask(w), hi as u64 & mask(w)])
            }
            OpCode::And | OpCode::Or => {
                let [a, b] = prefix(self.word(n.a, d)?);
                let [c, e] = prefix(self.word(n.b, d)?);
                Some(if n.op == OpCode::And {
                    [a & c, b & e]
                } else {
                    [a | c, b | e]
                })
            }
            OpCode::Eq | OpCode::Ne => {
                let [a, b] = self.word(n.a, d)?;
                let [c, e] = self.word(n.b, d)?;
                if b < c || e < a {
                    Some([u64::from(n.op == OpCode::Ne); 2])
                } else if a == b && c == e {
                    Some([u64::from(n.op == OpCode::Eq); 2])
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn excludes(&mut self, goal: (u32, bool)) -> Option<bool> {
        let (id, yes) = goal;
        let n = self.cx.node(id);
        let w = self.cx.wid(n.a);
        let signed = matches!(n.op, OpCode::Slt | OpCode::Sle);
        let [a, b] = order(self.word(n.a, 128)?, w, signed)?;
        let [c, d] = order(self.word(n.b, 128)?, w, signed)?;
        Some(match (matches!(n.op, OpCode::Slt | OpCode::Ult), yes) {
            (true, true) => a >= d,
            (true, false) => b < c,
            (false, true) => a > d,
            (false, false) => b <= c,
        })
    }
}

pub(super) fn conflict(
    cx: &Context,
    atoms: &[(u32, bool)],
    links: &Links,
    meter: &mut Meter<'_>,
) -> Option<bool> {
    if links.rhs.is_empty() || atoms.len() > 48 {
        return Some(false);
    }
    let mut goals = atoms
        .iter()
        .copied()
        .filter(|&(id, _)| {
            let n = cx.node(id);
            matches!(n.op, OpCode::Slt | OpCode::Sle | OpCode::Ult | OpCode::Ule)
                && (cx.node(n.a).op == OpCode::Extract || cx.node(n.b).op == OpCode::Extract)
        })
        .take(4)
        .peekable();
    goals.peek()?;
    let mut f = None;
    let mut bounds = IdMap::default();
    for &(id, pos) in atoms {
        let Some(desc) = cx.fp_desc(id) else { continue };
        if !pos || !matches!(desc.op, FpOp::Le | FpOp::Lt) || !small(desc.format) {
            continue;
        }
        let n = cx.node(id);
        for (x, k, lower) in [(n.a, n.b, false), (n.b, n.a, true)] {
            let Some(v) = cx.const_val(k).and_then(|b| rank(desc.format, &b)) else {
                continue;
            };
            if *f.get_or_insert(desc.format) != desc.format {
                continue;
            }
            let [lo, hi] = bounds.entry(x).or_insert([i64::MIN, i64::MAX]);
            if lower {
                *lo = (*lo).max(v);
            } else {
                *hi = (*hi).min(v);
            }
        }
    }
    let mut analysis = Analysis {
        cx,
        links,
        f: f?,
        bounds,
        words: IdMap::default(),
        values: IdMap::default(),
        meter,
    };
    for goal in goals {
        if analysis.excludes(goal) == Some(true) {
            analysis.meter.deadline_now().ok()?;
            return Some(true);
        }
    }
    Some(false)
}
