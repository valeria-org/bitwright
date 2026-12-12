//! Range of a sum of masked copies of a word plus different offsets.
//! At each bit the copies all see the same input but may carry differently.
//! The low prefix of the word matters to higher columns only through that
//! vector of carries. Keep extrema for each vector, then combine independent
//! bounds for different words. Correlation between words can only narrow them.

use super::{Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop, finish};

const MAX_TERMS: usize = 8;

struct Term {
    word: u32,
    offset: u64,
    mask: u64,
    scale: u64,
}

/// All arithmetic is modulo 2^bits. In particular a multiplier that has
/// already been trimmed to the demanded prefix may represent subtraction.
fn collect(cx: &Context, root: u32, work: &mut usize) -> Option<(Vec<Term>, u64)> {
    let parts = super::terms(cx, &[(root, 1)], &[], work)?;
    let mut terms: Vec<Term> = Vec::with_capacity(parts.len().min(MAX_TERMS));
    let mut base = 0u64;
    for (mut id, scale) in parts {
        if let Some(c) = cx.const_val(id) {
            base = base.wrapping_add(scale.wrapping_mul(c.limbs()[0]));
            continue;
        }
        let mut mask = u64::MAX;
        while cx.node(id).op == OpCode::And {
            let n = cx.node(id);
            *work += 1;
            if *work > 256 {
                return None;
            }
            let Some(m) = cx.const_val(n.b) else {
                break;
            };
            mask &= m.limbs()[0];
            id = n.a;
        }
        let n = cx.node(id);
        let (word, offset) = match n.op {
            OpCode::Add if cx.is_const(n.b) => (n.a, cx.const_val(n.b)?.limbs()[0]),
            OpCode::Sub if cx.is_const(n.b) => (n.a, cx.const_val(n.b)?.limbs()[0].wrapping_neg()),
            _ => (id, 0),
        };
        if terms.len() == MAX_TERMS {
            return None;
        }
        // Keep groups in encounter order so interning unrelated nodes
        // cannot change the order of budgeted queries for known bits.
        let at = terms
            .iter()
            .position(|t| t.word == word)
            .unwrap_or(terms.len());
        terms.insert(
            at,
            Term {
                word,
                offset,
                mask,
                scale,
            },
        );
    }
    Some((terms, base))
}

#[derive(Clone, Copy, Default)]
struct State {
    carries: u8,
    lo: i128,
    hi: i128,
}

fn bounds(terms: &[Term], [zero, one]: [u64; 2], bits: u32) -> Option<(i128, i128)> {
    // At bit j each carry tests whether the common low j bits reach one
    // threshold. The sorted thresholds partition the inputs into at most
    // terms.len() + 1 distinct states, even on an entirely unknown word.
    let mut states = [State::default(); MAX_TERMS + 1];
    let mut count = 1;
    for j in 0..bits {
        let mut next = [State::default(); MAX_TERMS + 1];
        let mut len = 0;
        let mut offsets = 0u8;
        let mut active = 0u8;
        for (i, t) in terms.iter().enumerate() {
            offsets |= ((t.offset >> j) as u8 & 1) << i;
            active |= ((t.mask >> j) as u8 & 1) << i;
        }
        for state in &states[..count] {
            for (x, forbidden) in [(0, one), (1, zero)] {
                if forbidden >> j & 1 != 0 {
                    continue;
                }
                let carries = if x == 0 {
                    state.carries & offsets
                } else {
                    state.carries | offsets
                };
                let mut set = (state.carries ^ offsets ^ 0u8.wrapping_sub(x)) & active;
                let mut k = 0u64;
                while set != 0 {
                    k = k.wrapping_add(terms[set.trailing_zeros() as usize].scale);
                    set &= set - 1;
                }
                // Sign-extend the contribution modulo the observed prefix.
                // At most 64 columns per word and eight words fit in i128.
                let delta = i128::from((k << j << (64 - bits)) as i64 >> (64 - bits));
                let (lo, hi) = (state.lo + delta, state.hi + delta);
                if let Some(old) = next[..len].iter_mut().find(|s| s.carries == carries) {
                    old.lo = old.lo.min(lo);
                    old.hi = old.hi.max(hi);
                } else {
                    *next.get_mut(len)? = State { carries, lo, hi };
                    len += 1;
                }
            }
        }
        count = len;
        states = next;
    }
    let states = &states[..count];
    Some((
        states.iter().map(|s| s.lo).min()?,
        states.iter().map(|s| s.hi).max()?,
    ))
}

/// Prove a bit of (sum ^ key) + bias. XOR need not preserve order, but
/// the common high prefix of the entire interval transforms exactly.
pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let add = cx.node(n.a);
    let xor = cx.node(add.a);
    if xor.op != OpCode::Xor || !matches!(cx.node(xor.a).op, OpCode::Add | OpCode::Sub) {
        return Ok(None);
    }
    let (Some(bias), Some(key)) = (cx.const_val(add.b), cx.const_val(xor.b)) else {
        return Ok(None);
    };
    let bits = n.b + 1;
    let mut work = 0;
    let sum = collect(cx, xor.a, &mut work);
    r.meter.charge(Counter::PassWork, work as u64)?;
    let Some((terms, base)) = sum else {
        return Ok(None);
    };
    if !terms.windows(2).any(|p| p[0].word == p[1].word)
        || r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id)))
    {
        return Ok(None);
    }
    let mut fin = Fin::FINAL;
    let mut common = None;
    let (mut lo, mut hi) = (i128::from(base), i128::from(base));
    for part in terms.chunk_by(|a, b| a.word == b.word) {
        let cost = 2 * u64::from(bits) * (part.len() as u64 + 1).pow(2);
        if r.meter.left_in(|b| b.pass_work) < cost {
            return Ok(Some(Step::Normal(Fin::PROVISIONAL)));
        }
        r.meter.charge(Counter::PassWork, cost)?;
        let (k, f) = super::super::super::known(r, cx, part[0].word)?;
        fin = fin.and(f);
        let mask = k.map_or([0; 2], |v| {
            [v.known_zero().limbs()[0], v.known_one().limbs()[0]]
        });
        if part.len() == terms.len() {
            common = Some(mask);
        }
        let Some((a, b)) = bounds(part, mask, bits) else {
            return Ok(Some(Step::Normal(fin.unchanged())));
        };
        lo += a;
        hi += b;
    }
    let key = key.limbs()[0];
    let bias = bias.limbs()[0];
    let bias = if add.op == OpCode::Sub {
        bias.wrapping_neg()
    } else {
        bias
    };
    let before = cx.len() as u32;
    if let Some(bit) = observed(lo, hi, n.b, key, bias) {
        let value = super::super::bool_const(r, cx, bit)?;
        return finish(r, cx, PassKind::Compares, id, value, before, &[], fin).map(Some);
    }
    // A nonconstant result can still be a single input bit, possibly
    // inverted. Try at most two high masked bits of a common word. Each
    // polarity must be established on both complete input partitions.
    if let Some([zero, one]) = common {
        let word = terms[0].word;
        let masked = terms.iter().fold(0, |m, t| m | t.mask);
        let mut candidates = masked & !(zero | one) & (u64::MAX >> (64 - bits));
        let cost = 4 * u64::from(bits) * (terms.len() as u64 + 1).pow(2);
        for _ in 0..2 {
            if candidates == 0 || r.meter.left_in(|b| b.pass_work) < cost {
                break;
            }
            let at = 63 - candidates.leading_zeros();
            let mask = 1u64 << at;
            candidates ^= mask;
            r.meter.charge(Counter::PassWork, cost)?;
            let prove = |known| {
                let (a, b) = bounds(&terms, known, bits)?;
                observed(i128::from(base) + a, i128::from(base) + b, n.b, key, bias)
            };
            let Some(off) = prove([zero | mask, one]) else {
                continue;
            };
            let Some(on) = prove([zero, one | mask]) else {
                continue;
            };
            if off == on {
                let value = super::super::bool_const(r, cx, off)?;
                return finish(r, cx, PassKind::Compares, id, value, before, &[], fin).map(Some);
            }
            // Remove an input mask only if it preserves this bit.
            let input = cx.node(word);
            let word = if input.op == OpCode::And
                && cx
                    .const_val(input.b)
                    .is_some_and(|c| c.limbs()[0] & mask != 0)
            {
                input.a
            } else {
                word
            };
            let mut value = r.build(cx, |cx| cx.c_extract(word, at as u16, 1))?;
            if off {
                value = r.build(cx, |cx| cx.c_un(crate::UnOp::Not, value))?;
            }
            return finish(r, cx, PassKind::Compares, id, value, before, &[word], fin).map(Some);
        }
    }
    Ok(Some(Step::Normal(fin.unchanged())))
}

fn observed(lo: i128, hi: i128, at: u32, key: u64, bias: u64) -> Option<bool> {
    if lo >> (at + 1) != hi >> (at + 1) {
        return None;
    }
    let free = u64::MAX
        .checked_shr(((lo ^ hi) as u64).leading_zeros())
        .unwrap_or(0);
    let first = u128::from((lo as u64 ^ key) & !free) + u128::from(bias);
    (first >> at == (first + u128::from(free)) >> at).then_some(first >> at & 1 != 0)
}
