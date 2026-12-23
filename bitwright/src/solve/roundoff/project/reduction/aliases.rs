//! Use a proved nonnegative index range through mandatory word bindings.
//! Strictly separate exact bit equalities from typed float aliases.

use super::{Context, Counter, Meter, OpCode, Reduction, pairs};

struct Index {
    word: u32,
    high: u64,
}

impl Index {
    // Require a clear sign bit at each step. Within this domain both
    // signed and unsigned comparisons have the same ordering.
    fn span(&self, cx: &Context, id: u32, depth: u8) -> Option<[u64; 2]> {
        let w = cx.wid(id);
        if depth == 0 || w > 64 {
            return None;
        }
        let n = cx.node(id);
        let range = if id == self.word {
            [0, self.high]
        } else if let Some(k) = cx.const_val(id) {
            [k.to_u64()?; 2]
        } else if matches!(n.op, OpCode::Sext | OpCode::Zext) {
            self.span(cx, n.a, depth - 1)?
        } else if n.op == OpCode::Add {
            let (x, k) = pairs(cx, id)
                .into_iter()
                .find_map(|(x, k)| Some((x, cx.const_val(k)?.to_u64()?)))?;
            let [lo, hi] = self.span(cx, x, depth - 1)?;
            [lo.checked_add(k)?, hi.checked_add(k)?]
        } else {
            return None;
        };
        (range[1] < (1u64 << (w - 1))).then_some(range)
    }

    fn forces(&self, cx: &Context, id: u32, yes: bool, left: &mut u32) -> bool {
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let n = cx.node(id);
        match n.op {
            OpCode::Not => self.forces(cx, n.a, !yes, left),
            OpCode::And | OpCode::Or => {
                let both = (n.op == OpCode::And) == yes;
                let first = self.forces(cx, n.a, yes, left);
                if first == both {
                    self.forces(cx, n.b, yes, left)
                } else {
                    first
                }
            }
            OpCode::Slt | OpCode::Sle | OpCode::Ult | OpCode::Ule => {
                let Some([a, b]) = self.span(cx, n.a, 4) else {
                    return false;
                };
                let Some([c, d]) = self.span(cx, n.b, 4) else {
                    return false;
                };
                match (matches!(n.op, OpCode::Slt | OpCode::Ult), yes) {
                    (true, true) => b < c,
                    (true, false) => a >= d,
                    (false, true) => b <= c,
                    (false, false) => a > d,
                }
            }
            _ => false,
        }
    }
}

pub(super) fn conflict(proof: &Reduction<'_>, meter: &mut Meter<'_>) -> Option<bool> {
    let Reduction { cx, atoms, .. } = *proof;
    const DIV: u128 = 1 << OpCode::FDiv as u8;
    const CAST: u128 = (1 << OpCode::FToS as u8) | (1 << OpCode::FToU as u8);
    if atoms.len() > 32
        || !atoms
            .iter()
            .any(|&(i, _)| cx.meta[i as usize].ops & DIV != 0)
    {
        return Some(false);
    }
    let mut remaining = 4u8;
    for &(id, pos) in atoms {
        if cx.node(id).op != if pos { OpCode::Eq } else { OpCode::Ne } {
            continue;
        }
        for (word, cast) in pairs(cx, id) {
            if cx.node(word).op != OpCode::Sym
                || cx.wid(word) > 64
                || cx.meta[cast as usize].ops & CAST == 0
            {
                continue;
            }
            remaining = remaining.checked_sub(1)?;
            meter.visit().ok()?;
            meter
                .charge(Counter::PassWork, 1024 + 64 * atoms.len() as u64)
                .ok()?;
            let Some(high) = proof.index(cast).and_then(|v| u64::try_from(v).ok()) else {
                continue;
            };
            let index = Index { word, high };
            for &(i, p) in atoms {
                if index.forces(cx, i, !p, &mut 32) {
                    meter.deadline_now().ok()?;
                    return Some(true);
                }
            }
        }
    }
    Some(false)
}
