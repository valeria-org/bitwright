//! Read a proposed low-bit zero set beside an expanded polynomial.
//! The proposal is an untrusted witness; check the complete identity.
use super::counts;
use crate::Width;
use crate::engine::budget::{Counter, Meter};
use crate::engine::pass::WordQuadratic;
use crate::expr::{Context, Node, OpCode};

enum Witness {
    Empty,
    Sum { sum: u32, bits: Width, top: bool },
    Roots(u32, Option<u32>),
}

pub(super) struct Trial {
    source: Node,
    witness: Witness,
    value: bool,
}

impl Trial {
    /// Recognize only the operand heads. Do not descend into a selector
    /// chain or expand a polynomial until a budget is in effect.
    pub(super) fn candidate(cx: &Context, mut n: Node) -> Option<Self> {
        use OpCode::*;
        if !matches!(n.op, Eq | Ne) {
            return None;
        }
        if cx.wid(n.a) != 1 {
            // A standalone contradiction needs no proposed roots. Put
            // the word first so a low projection is read at its source.
            if cx.is_const(n.a) {
                std::mem::swap(&mut n.a, &mut n.b);
            }
            return (cx.is_const(n.b) && WordQuadratic::standalone(cx, n.a)).then_some(Self {
                source: n,
                witness: Witness::Empty,
                value: n.op == Ne,
            });
        }
        let mut roots = None;
        for (src, dst) in [(n.a, n.b), (n.b, n.a)] {
            let source = cx.node(src);
            if !matches!(source.op, Eq | Ne)
                || cx.wid(source.a) < 2
                || cx.meta[src as usize].ops & (1u128 << Mul as u8) == 0
            {
                continue;
            }
            if let Some((witness, negative)) = witness(cx, dst, cx.wid(source.a)) {
                let value = (n.op == Eq) ^ (source.op == Ne) ^ negative;
                let trial = Self {
                    source,
                    witness,
                    value,
                };
                // A top-bit count equality may itself contain a product
                // below the count. Prefer its role as a witness even if
                // the other predicate also looks like a short prefix.
                if matches!(trial.witness, Witness::Sum { .. }) {
                    return Some(trial);
                }
                roots = Some(trial);
            }
        }
        roots
    }

    pub(super) fn check(&self, cx: &Context, meter: &mut Meter<'_>) -> Option<bool> {
        // Leave the full budget for ordinary simplification if the
        // standalone check cannot afford its smallest polynomial.
        if meter.left_in(|b| b.rewrites) == 0
            || matches!(self.witness, Witness::Empty)
                && meter.left_in(|b| b.pass_work) < WordQuadratic::MIN_EMPTY_WORK
        {
            return None;
        }
        meter.visit().ok()?;
        meter.charge(Counter::Candidates, 1).ok()?;
        let f = WordQuadratic::read(cx, self.source.a, self.source.b, meter)?;
        match self.witness {
            Witness::Empty => f.empty(meter)?,
            Witness::Sum { sum, bits, top } => {
                // Normalizing a product can only lower its precision.
                if bits.bits() < f.precision() {
                    return None;
                }
                let words = counts::trailing_pair(cx, sum, meter)?;
                f.counts(cx, words, bits, top, meter)?;
            }
            Witness::Roots(one, other) => f.roots(cx, one, other, meter)?,
        }
        meter.charge(Counter::Rewrites, 1).ok()?;
        meter.deadline_now().ok()?;
        Some(self.value)
    }
}

/// Return both the evidence and whether its predicate is complemented.
fn witness(cx: &Context, id: u32, width: u16) -> Option<(Witness, bool)> {
    use OpCode::*;
    let n = cx.node(id);
    let inverse = n.op == Not;
    let id = if inverse { n.a } else { id };
    let n = cx.node(id);
    if matches!(n.op, Or | And) {
        let cmp = if n.op == Or { Eq } else { Ne };
        let (a, b) = (cx.node(n.a), cx.node(n.b));
        return (a.op == cmp
            && b.op == cmp
            && cx.wid(a.a) == cx.wid(b.a)
            && (2..=width).contains(&cx.wid(a.a)))
        .then_some((Witness::Roots(n.a, Some(n.b)), inverse ^ (n.op == And)));
    }
    if !matches!(n.op, Eq | Ne | Ule | Ult) {
        return None;
    }
    let left = cx.is_const(n.a);
    let (constant, sum) = if left { (n.a, n.b) } else { (n.b, n.a) };
    if cx.is_const(constant) && counts::trailing_sum(cx, sum) {
        let k = u16::try_from(cx.const_val(constant)?.to_u64()?).ok()?;
        let top = matches!(n.op, Eq | Ne);
        // k < sum and sum <= k use the cut k+1, as do exact counts.
        let step = top || (n.op == Ult) == left;
        let k = k.checked_add(u16::from(step))?;
        if k < 2 || k > cx.wid(sum) {
            return None;
        }
        let bits = Width::new(k).ok()?;
        let negative = if top { n.op == Ne } else { !left };
        return Some((Witness::Sum { sum, bits, top }, inverse ^ negative));
    }
    (matches!(n.op, Eq | Ne) && cx.wid(n.a) <= width.div_ceil(2))
        .then_some((Witness::Roots(id, None), inverse ^ (n.op == Ne)))
}
