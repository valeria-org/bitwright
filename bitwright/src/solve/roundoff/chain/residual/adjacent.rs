//! Try values on either side of an ordered comparison. The input may
//! be a word assembled from concrete memory cells or compared after an
//! exact widening. These hints can come from a disjunction, so they
//! constrain only the search. All original assertions must still hold.

use super::{
    BitVec, Context, Counter, Expr, FpFormat, FpOp, IdSet, Meter, OpCode, Proposal, Seed, bits,
    memory, prepare, rank, satisfies, small,
};
use crate::RoundingMode;

pub(super) const WORK: u64 = 2048;

pub(super) fn eligible(cx: &Context, es: &[Expr]) -> bool {
    const ORDER: u128 = (1 << OpCode::FLt as u8) | (1 << OpCode::FLe as u8);
    const ARITH: u128 =
        (1 << OpCode::FAdd as u8) | (1 << OpCode::FMul as u8) | (1 << OpCode::FDiv as u8);
    let ops = es
        .iter()
        .fold(0, |mask, e| mask | cx.meta[e.index() as usize].ops);
    ops & ORDER != 0 && ops & ARITH != 0
}

struct Hint {
    input: u32,
    f: FpFormat,
    center: i64,
    step: i64,
    strict: bool,
}

fn hint(cx: &Context, id: u32, pos: bool) -> Option<Hint> {
    let d = cx.fp_desc(id)?;
    if !matches!(d.op, FpOp::Lt | FpOp::Le) || !small(d.format) {
        return None;
    }
    let n = cx.node(id);
    for (term, k, above) in [(n.a, n.b, !pos), (n.b, n.a, pos)] {
        let Some(c) = cx.const_val(k) else { continue };
        let (input, f) =
            super::super::super::widening(cx, term, d.format).unwrap_or((term, d.format));
        if !matches!(
            cx.node(input).op,
            OpCode::Sym | OpCode::ArrSelect | OpCode::Concat
        ) {
            continue;
        }
        let v = if f == d.format {
            c
        } else {
            d.format.convert(f, RoundingMode::Rne, &c).ok()?
        };
        return Some(Hint {
            input,
            f,
            center: rank(f, &v)?,
            step: if above { 1 } else { -1 },
            strict: (d.op == FpOp::Lt) == pos,
        });
    }
    None
}

fn samples(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<(u32, Vec<BitVec>)> {
    let mut stack: Vec<_> = es.iter().map(|e| (e.index(), true)).collect();
    let mut seen = IdSet::default();
    let mut hints = Vec::new();
    while let Some((id, pos)) = stack.pop() {
        meter.visit().ok()?;
        if !seen.insert((id, pos)) {
            continue;
        }
        if seen.len() > 64 {
            return None;
        }
        meter.charge(Counter::PassWork, 4).ok()?;
        let n = cx.node(id);
        match n.op {
            OpCode::Not => stack.push((n.a, !pos)),
            OpCode::And | OpCode::Or => stack.extend([(n.a, pos), (n.b, pos)]),
            OpCode::FLt | OpCode::FLe => {
                if let Some(h) = hint(cx, id, pos) {
                    hints.push(h);
                    if hints.len() == 8 {
                        break;
                    }
                }
            }
            _ => {}
        }
    }
    // Try the nearest point of each bound first. A strict comparison
    // starts one step inside. Keep both zero signs as separate words.
    hints.sort_by_key(|h| !h.strict);
    let input = hints.first()?.input;
    let mut words = Vec::new();
    for pass in 0..3 {
        for h in hints.iter().filter(|h| h.input == input) {
            let offset = if pass == 2 {
                -h.step
            } else if (pass == 0) == h.strict {
                h.step
            } else {
                0
            };
            let k = h.center + offset;
            let v = bits(h.f, k);
            if rank(h.f, &v).is_none() {
                continue;
            }
            for word in [Some(v), (k == 0).then(|| h.f.zero(true))]
                .into_iter()
                .flatten()
            {
                if !words.contains(&word) {
                    words.push(word);
                    if words.len() == 8 {
                        return Some((input, words));
                    }
                }
            }
        }
    }
    Some((input, words))
}

pub(super) fn sample(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Proposal> {
    let (input, words) = samples(cx, es, meter)?;
    let mut chain = prepare(cx, es, input, meter)?;
    for v in words {
        meter.deadline_now().ok()?;
        chain.value.clear();
        chain.value.insert(input, v);
        if satisfies(cx, es, &mut chain, Seed::Near(input, v), meter)? {
            return Some((chain.model(cx)?, memory(cx, input, v)?));
        }
    }
    None
}
