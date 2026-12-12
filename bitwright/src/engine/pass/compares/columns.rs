//! Bound an observed field of a weighted sum of Boolean words. Each
//! column uses a truth table, including all occurrences of shared atoms.
//! Choices at different columns are independent for the bound only.
use super::{BitVec, Context, Counter, Fin, OpCode, PassKind, Runner, Step, Stop};
use super::{collect_arm_bitwise, eval_arm_bitwise, finish};
use crate::engine::dispatch::bit;

mod offsets;
mod slices;

/// Keep a shared word opaque when it occurs both as an addend and inside
/// a Boolean term. Expanding only the former would lose their correlation.
fn terms(
    cx: &Context,
    roots: &[(u32, u64)],
    cuts: &[u32],
    work: &mut usize,
) -> Option<Vec<(u32, u64)>> {
    let mut stack = roots.to_vec();
    let mut out = Vec::new();
    while let Some((id, k)) = stack.pop() {
        *work += 1;
        if *work > 256 {
            return None;
        }
        let n = cx.node(id);
        if k == 0 {
            continue;
        }
        if !cuts.contains(&id) {
            match n.op {
                OpCode::Add | OpCode::Sub => {
                    stack.push((n.a, k));
                    stack.push((
                        n.b,
                        if n.op == OpCode::Add {
                            k
                        } else {
                            k.wrapping_neg()
                        },
                    ));
                    continue;
                }
                OpCode::Neg => {
                    stack.push((n.a, k.wrapping_neg()));
                    continue;
                }
                OpCode::Mul if cx.is_const(n.b) => {
                    stack.push((n.a, k.wrapping_mul(cx.const_val(n.b)?.limbs()[0])));
                    continue;
                }
                OpCode::Shl if cx.is_const(n.b) => {
                    if let Some(shift) = cx.const_val(n.b)?.to_u64().filter(|&v| v < 64) {
                        stack.push((n.a, k << shift));
                    }
                    continue;
                }
                _ => {}
            }
            if let Some((t, c, scale)) = slices::shifted(cx, id, k, cuts) {
                if out.len() > 30 {
                    return None;
                }
                out.push((t, scale));
                out.push((c, scale.wrapping_neg()));
                continue;
            }
        }
        if out.len() == 32 {
            return None;
        }
        out.push((id, k));
    }
    Some(out)
}

struct Sum {
    parts: Vec<(u32, u64)>,
    atoms: Vec<u32>,
    constants: Vec<BitVec>,
}

fn prepare(cx: &Context, roots: &[(u32, u64)], work: &mut usize) -> Option<Sum> {
    let first = terms(cx, roots, &[], work)?;
    if first.len() < 4 {
        return None;
    }
    let mut atoms = Vec::new();
    let mut constants = Vec::new();
    for &(id, _) in &first {
        if matches!(
            cx.node(id).op,
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not
        ) && !collect_arm_bitwise(cx, id, 8, &mut atoms, &mut constants)
        {
            return None;
        }
    }
    if atoms.is_empty() {
        return None;
    }
    let parts = terms(cx, roots, &atoms, work)?;
    for &(id, _) in &parts {
        if !collect_arm_bitwise(cx, id, 8, &mut atoms, &mut constants) {
            return None;
        }
    }
    Some(Sum {
        parts,
        atoms,
        constants,
    })
}

/// A rotation shares the non-wrapping columns with a logical shift on
/// the same input. No relation is imposed on the wrapped columns. Only
/// the low limb is observed, even for a rotation of a wider source.
fn overlap(cx: &Context, rot: u32, shift: u32) -> Option<u64> {
    let (a, b) = (cx.node(rot), cx.node(shift));
    if !matches!(a.op, OpCode::RotL | OpCode::RotR)
        || !matches!(b.op, OpCode::LShr | OpCode::Shl)
        || a.a != b.a
    {
        return None;
    }
    let width = u64::from(a.width);
    let count = cx.const_val(a.b)?.to_u64()? % width;
    let right = if a.op == OpCode::RotR {
        count
    } else {
        (width - count) % width
    };
    let d = cx.const_val(b.b)?.to_u64()?;
    match b.op {
        OpCode::LShr if d == right => Some(u64::MAX >> (64 - (width - d).min(64))),
        OpCode::Shl if d < width.min(64) && (d + right).is_multiple_of(width) => {
            Some(u64::MAX << d)
        }
        _ => None,
    }
}

fn restrict(rows: &mut [u64; 64], mut bits: u64, allow: u64) {
    while bits != 0 {
        rows[bits.trailing_zeros() as usize] &= allow;
        bits &= bits - 1;
    }
}

fn legal_rows(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    atoms: &[u32],
) -> Result<([u64; 64], Fin), Stop> {
    let mut rows = [u64::MAX; 64];
    let mut fin = Fin::FINAL;
    for (i, &id) in atoms.iter().enumerate() {
        let (known, f) = if cx.wid(id) <= 64 {
            super::super::known_words(r, cx, id)?
        } else {
            let (facts, f) = super::super::known(r, cx, id)?;
            (
                facts.map(|k| [k.known_zero().limbs()[0], k.known_one().limbs()[0]]),
                f,
            )
        };
        fin = fin.and(f);
        let x = super::ARM_ATOMS[i];
        if let Some([zero, one]) = known {
            restrict(&mut rows, zero, !x);
            restrict(&mut rows, one, x);
        }
        for (j, &other) in atoms.iter().enumerate() {
            if let Some(bits) = overlap(cx, id, other) {
                restrict(&mut rows, bits, !(x ^ super::ARM_ATOMS[j]));
            }
        }
    }
    Ok((rows, fin))
}

/// A signed representative of each difference from a legal row preserves
/// the exact residue modulo 2^bits. Summing extrema in i128 leaves room
/// for all 64 columns, including carries into the requested field.
fn range(
    cx: &Context,
    sum: &Sum,
    legal: &[u64; 64],
    bits: u32,
    work: &mut usize,
) -> Option<(i128, i128)> {
    let Sum {
        parts,
        atoms,
        constants,
    } = sum;
    let rows = 1usize << atoms.len();
    let all = u64::MAX >> (64 - rows);
    let mut remaining = u64::MAX >> (64 - bits);
    let (mut lo, mut hi) = (0i128, 0i128);
    let w = cx.width_of(parts.first()?.0);
    // All columns in a class see the same constant bits. Evaluate each
    // Boolean word once for the class, across all assignments at once.
    while remaining != 0 {
        let low = remaining.isolate_lowest_one();
        let mut class = remaining;
        for c in constants {
            let v = c.limbs()[0];
            class &= if v & low == 0 { !v } else { v };
        }
        remaining &= !class;
        *work += rows * (parts.len() + class.count_ones() as usize);
        if *work > 8192 {
            return None;
        }
        let mask = BitVec::wrapping_from_u64(w, class);
        let mut coeff = [0u64; 64];
        for &(id, k) in parts {
            let mut active = eval_arm_bitwise(cx, id, 8, atoms, &mask, all);
            while active != 0 {
                let j = active.trailing_zeros() as usize;
                coeff[j] = coeff[j].wrapping_add(k);
                active &= active - 1;
            }
        }
        while class != 0 {
            let j = class.trailing_zeros();
            class &= class - 1;
            let mut active = legal[j as usize] & all;
            let k0 = *coeff.get(active.trailing_zeros() as usize)?;
            let base = i128::from(k0 << j);
            let (mut min, mut max) = (0, 0);
            while active != 0 {
                let k = coeff[active.trailing_zeros() as usize];
                active &= active - 1;
                let d = (k.wrapping_sub(k0) << j << (64 - bits)) as i64 >> (64 - bits);
                min = min.min(d);
                max = max.max(d);
            }
            lo += base + i128::from(min);
            hi += base + i128::from(max);
        }
    }
    Some((lo, hi))
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let mut cancel = None;
    let (lhs, other, bits, full) = match n.op {
        OpCode::Extract if n.width == 1 && n.b != 0 => (n.a, None, n.b + 1, false),
        OpCode::Eq | OpCode::Ne => {
            let (a, b) = (cx.node(n.a), cx.node(n.b));
            if a.op == OpCode::Extract
                && b.op == OpCode::Extract
                && a.b != 0
                && a.b == b.b
                && cx.wid(a.a) == cx.wid(b.a)
            {
                (a.a, Some(b.a), a.b + u32::from(a.width), false)
            } else {
                let ops = cx.meta[id as usize].ops;
                let shifts = bit(OpCode::LShr) | bit(OpCode::Shl);
                let rotations = bit(OpCode::RotL) | bit(OpCode::RotR);
                if ops & bit(OpCode::Mul) == 0
                    || ops & (shifts | bit(OpCode::Extract)) == 0
                    || r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id)))
                {
                    return Ok(None);
                }
                if ops & (bit(OpCode::Extract) | bit(OpCode::LShr)) != 0
                    && let Some(pair) = slices::pair(cx, n.a, n.b)
                {
                    let [x, y] = pair.sources;
                    let bits = pair.bits;
                    cancel = Some(pair);
                    (x, Some(y), bits, true)
                } else {
                    // Opposite shifts can also expose disjoint known bits
                    // even when a rotation has already been eliminated.
                    if ops & shifts == 0 || (ops & rotations == 0 && ops & shifts != shifts) {
                        return Ok(None);
                    }
                    let (x, y) = if matches!(b.op, OpCode::Add | OpCode::Sub) {
                        (n.b, n.a)
                    } else {
                        (n.a, n.b)
                    };
                    (x, Some(y), u32::from(a.width), true)
                }
            }
        }
        _ => return Ok(None),
    };
    let ops = cx.meta[lhs as usize].ops;
    if bits > 64
        || !matches!(cx.node(lhs).op, OpCode::Add | OpCode::Sub)
        || ops & bit(OpCode::Mul) == 0
        || ops & (bit(OpCode::And) | bit(OpCode::Xor)) == 0
        || r.meter.left_in(|b| b.pass_work) < 8192
    {
        return Ok(None);
    }
    if n.op == OpCode::Extract
        && let Some(step) = offsets::reduce(r, cx, id)?
    {
        return Ok(Some(step));
    }
    let roots = [(lhs, 1), (other.unwrap_or(lhs), u64::MAX)];
    let mut work = 0;
    let Some(sum) = prepare(cx, &roots[..1 + usize::from(other.is_some())], &mut work) else {
        r.meter.charge(Counter::PassWork, work as u64)?;
        return Ok(None);
    };
    let (legal, fin) = if full {
        legal_rows(r, cx, &sum.atoms)?
    } else {
        ([u64::MAX; 64], Fin::FINAL)
    };
    let bounds = range(cx, &sum, &legal, bits, &mut work);
    r.meter.charge(Counter::PassWork, work as u64)?;
    let Some((lo, hi)) = bounds else {
        return Ok(Some(Step::Normal(fin.unchanged())));
    };
    let value = if other.is_some() {
        if lo != hi || lo & ((1i128 << bits) - 1) != 0 {
            return Ok(Some(Step::Normal(fin.unchanged())));
        }
        n.op == OpCode::Eq
    } else {
        if lo >> n.b != hi >> n.b {
            return Ok(Some(Step::Normal(fin.unchanged())));
        }
        (lo >> n.b) & 1 != 0
    };
    let before = cx.len() as u32;
    if let Some(pair) = cancel {
        let [u, v] = pair.rest;
        let a = r.build(cx, |cx| cx.c_extract(u, 0, pair.width))?;
        let b = r.build(cx, |cx| cx.c_extract(v, 0, pair.width))?;
        let cmp = n.op.as_cmp().expect("equality or disequality");
        let result = r.build(cx, |cx| cx.c_cmp(cmp, a, b))?;
        return finish(r, cx, PassKind::Compares, id, result, before, &[u, v], fin).map(Some);
    }
    let result = super::bool_const(r, cx, value)?;
    finish(r, cx, PassKind::Compares, id, result, before, &[], fin).map(Some)
}
