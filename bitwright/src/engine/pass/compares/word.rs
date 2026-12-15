//! Equalities whose solutions can be described without solving for the inputs.
use super::super::{known, residue};
use super::{
    BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, UnOp, finish_word,
};
use crate::engine::dispatch::bit;

mod quadratic;
#[cfg(feature = "prove")]
pub(crate) use quadratic::WordQuadratic;

/// x * (a*x ± b), including distributed forms. An omitted coefficient
/// is one. The two polynomial coefficients must match across both sides.
struct Quadratic {
    x: u32,
    a: Option<u32>,
    b: Option<u32>,
    minus: bool,
}

/// The other operand in an explicit product with x.
fn factor(cx: &Context, term: u32, x: u32) -> Option<u32> {
    let n = cx.node(term);
    match n.op {
        OpCode::Mul if n.a == x => Some(n.b),
        OpCode::Mul if n.b == x => Some(n.a),
        _ => None,
    }
}

/// A square with an optional coefficient. Products can have been
/// reassociated by the linear pass, including (a*x)*x.
fn square(cx: &Context, id: u32) -> Option<(u32, Option<u32>)> {
    let n = cx.node(id);
    if n.op != OpCode::Mul {
        return None;
    }
    if n.a == n.b {
        return Some((n.a, None));
    }
    for (p, q) in [(n.a, n.b), (n.b, n.a)] {
        let v = cx.node(p);
        if v.op == OpCode::Mul && v.a == v.b {
            return Some((v.a, Some(q)));
        }
        if let Some(a) = factor(cx, p, q) {
            return Some((q, Some(a)));
        }
    }
    None
}

fn quadratic(cx: &Context, id: u32) -> Option<Quadratic> {
    let n = cx.node(id);
    for (p, q) in [(n.a, n.b), (n.b, n.a)] {
        let (x, a, b, minus) = match n.op {
            OpCode::Mul => {
                let v = cx.node(q);
                if !matches!(v.op, OpCode::Add | OpCode::Sub) {
                    continue;
                }
                let (a, b) = if v.a == p {
                    (None, v.b)
                } else if v.op == OpCode::Add && v.b == p {
                    (None, v.a)
                } else if let Some(a) = factor(cx, v.a, p) {
                    (Some(a), v.b)
                } else if v.op == OpCode::Add
                    && let Some(a) = factor(cx, v.b, p)
                {
                    (Some(a), v.a)
                } else {
                    continue;
                };
                (p, a, Some(b), v.op == OpCode::Sub)
            }
            OpCode::Add | OpCode::Sub => {
                if n.op == OpCode::Sub && p != n.a {
                    break;
                }
                let Some((x, a)) = square(cx, p) else {
                    continue;
                };
                let minus = n.op == OpCode::Sub;
                if q == x {
                    (x, a, None, minus)
                } else if cx.node(q).op == OpCode::Neg && cx.node(q).a == x {
                    (x, a, None, !minus)
                } else if let Some(b) = factor(cx, q, x) {
                    (x, a, Some(b), minus)
                } else {
                    continue;
                }
            }
            _ => break,
        };
        // Construction can store subtraction of one as addition of all ones.
        let (b, minus) = match b.and_then(|b| cx.const_val(b)) {
            Some(k) if k.to_u64() == Some(1) => (None, minus),
            Some(k) if k.is_ones() => (None, !minus),
            _ => (b, minus),
        };
        return Some(Quadratic { x, a, b, minus });
    }
    None
}

/// Addition, multiplication and same-width bitwise operators commute
/// with truncation. No corresponding property holds for a high slice.
fn low_word(cx: &Context, id: u32) -> u32 {
    let n = cx.node(id);
    if n.op == OpCode::Extract && n.b == 0 {
        n.a
    } else {
        id
    }
}

/// A low view of one free symbol maps zero to zero and the word two
/// to two modulo four. Only the two low bits of that second value matter.
fn low_witness(r: &mut Runner<'_, '_>, cx: &Context, mut id: u32) -> Result<Option<u32>, Stop> {
    for _ in 0..8 {
        r.meter.charge(Counter::PassWork, 1)?;
        let n = cx.node(id);
        if n.width < 2 {
            break;
        }
        id = match n.op {
            OpCode::Sym => return Ok(Some(id)),
            OpCode::Extract if n.b == 0 => n.a,
            OpCode::Sext | OpCode::Zext => n.a,
            OpCode::And if cx.const_val(n.b).and_then(|v| v.bit(1)) == Some(true) => n.a,
            OpCode::And if cx.const_val(n.a).and_then(|v| v.bit(1)) == Some(true) => n.b,
            _ => break,
        };
    }
    Ok(None)
}

fn compare_quadratics(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    cmp: CmpOp,
    varies: &mut bool,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let Some(Quadratic { x, a, b: c, minus }) = quadratic(cx, low_word(cx, n.a)) else {
        return Ok(None);
    };
    let Some(other) = quadratic(cx, low_word(cx, n.b)) else {
        return Ok(None);
    };
    if (a, c, minus) != (other.a, other.b, other.minus) {
        return Ok(None);
    }
    // A literal even coefficient may expose an odd one at lower precision.
    if c.and_then(|id| cx.const_val(id))
        .is_some_and(|k| k.bit(0) == Some(false))
    {
        return Ok(None);
    }
    let y = other.x;
    // The second branch can trigger speculative circuit comparisons
    // in the demanded-bits pass if either input contains a view, or
    // a projection would push through a symbolic multiplier.
    const VIEWS: u128 =
        bit(OpCode::Extract) | bit(OpCode::Zext) | bit(OpCode::Sext) | bit(OpCode::Concat);
    // Shuffle can recover a view from an equivalent mask or shift.
    const PARTS: u128 =
        VIEWS | bit(OpCode::And) | bit(OpCode::LShr) | bit(OpCode::AShr) | bit(OpCode::Shl);
    let even = a
        .and_then(|v| cx.const_val(v))
        .is_some_and(|k| k.bit(0) == Some(false));
    let mixed = cfg!(feature = "prove")
        && cx.meta[id as usize].ops & VIEWS != 0
        && (a.is_some_and(|v| !cx.is_const(v))
            || c.is_some_and(|v| !cx.is_const(v))
            || (cx.meta[x as usize].ops | cx.meta[y as usize].ops) & PARTS != 0)
        && r.inner
            .strategy
            .phases
            .iter()
            .any(|p| matches!(p, crate::engine::Phase::Demanded));
    let xor_test = a == c && (!minus || cx.wid(n.a) == 2 || mixed);
    if mixed && !even && !xor_test {
        return Ok(None);
    }
    // The difference is (x-y)(a*(x+y)±c). When x-y is even, x+y
    // is even too, so odd c makes the second factor a unit. Otherwise
    // the first factor is a unit. No restriction on a is necessary.
    let fin = if let Some(c) = c {
        let (bits, fin) = known(r, cx, c)?;
        if bits.and_then(|k| k.bit(0)) != Some(true) {
            return Ok(Some(Step::Normal(fin.unchanged())));
        }
        fin
    } else {
        Fin::FINAL
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let w = cx.width_of(n.a);
        let x = cx.c_extract(x, 0, w.bits())?;
        let y = cx.c_extract(y, 0, w.bits())?;
        // An even leading coefficient makes the second factor odd on
        // every input. An identical odd scale cancels from both terms.
        if even {
            return cx.c_cmp(cmp, x, y);
        }
        let (a, c) = if a == c { (None, None) } else { (a, c) };
        if xor_test {
            // x+y == -1 iff x and y are bitwise complements. Together
            // with x == y this gives -(x XOR y) in {0,1}.
            // For x+y == 1, use the same test on -x and -y when
            // avoiding the otherwise cheaper two-branch comparison.
            // At W=2, x*(x-1) is the high bit of x in place.
            let k = cx.mk_const(&BitVec::one(w))?;
            let (x, y) = if minus && w.bits() != 2 {
                (cx.c_un(UnOp::Neg, x)?, cx.c_un(UnOp::Neg, y)?)
            } else {
                (x, y)
            };
            let xor = cx.c_bin(BinOp::Xor, x, y)?;
            let neg = if minus && w.bits() == 2 {
                xor
            } else {
                cx.c_un(UnOp::Neg, xor)?
            };
            return if cmp == CmpOp::Eq {
                cx.c_cmp(CmpOp::Ule, neg, k)
            } else {
                cx.c_cmp(CmpOp::Ult, k, neg)
            };
        }
        let k = match c {
            None => cx.mk_const(&BitVec::one(w))?,
            Some(v) => cx.c_extract(v, 0, w.bits())?,
        };
        let target = if minus { k } else { cx.c_un(UnOp::Neg, k)? };
        let mut sum = cx.c_bin(BinOp::Add, x, y)?;
        if let Some(a) = a {
            let a = cx.c_extract(a, 0, w.bits())?;
            sum = cx.c_bin(BinOp::Mul, a, sum)?;
        }
        let same = cx.c_cmp(cmp, x, y)?;
        let other = cx.c_cmp(cmp, sum, target)?;
        cx.c_bin(
            if cmp == CmpOp::Eq {
                BinOp::Or
            } else {
                BinOp::And
            },
            same,
            other,
        )
    })?;
    // Ties remove at least one product. Neither comparison can
    // reconstruct the original pair of quadratic expressions.
    let mut atoms = [x, y, 0, 0];
    let mut len = 2;
    for coefficient in [a, c].into_iter().flatten() {
        atoms[len] = coefficient;
        len += 1;
    }
    let step = finish_word(r, cx, id, e, before, &atoms[..len], fin, true)?;
    // A shared operand can make this rewrite unprofitable. At x=y=0
    // both polynomials vanish. With x=2 mod 4 and y=0 the difference
    // is 2 mod 4 for every leading coefficient, since c was proved odd.
    // These are legal assignments only for independently settable inputs.
    // Skip constant proofs but still consider cheaper rewrites.
    if let Step::Normal(f) = &step
        && !f.done
        && f.why.is_none()
        && fin.rel.is_none()
        && r.life.live_roots.len() > 1
        && r.hooks.is_none()
        && r.assumptions.is_none()
        && cx.declaration_revision == 0
        && cx.registry().is_none()
        && r.meter.may_skip_constant_probes()
        && let (Some(a), Some(b)) = (low_witness(r, cx, x)?, low_witness(r, cx, y)?)
    {
        *varies = a != b;
    }
    Ok(Some(step))
}

// Keep the XOR walk local even on a multiply shared expression. Look for
// the payload first so an XOR-valued payload is an atom on the second walk.
// Both payload discovery and parity checks charge the same small budget.
const ROTATION_STEPS: u32 = 64;

fn polarity(cx: &Context, i: u32) -> (u32, bool) {
    let n = cx.node(i);
    if n.op == OpCode::Not {
        (n.a, true)
    } else {
        (i, false)
    }
}

fn rotation_base(cx: &Context, id: u32, left: &mut u32) -> Option<u32> {
    *left = left.checked_sub(1)?;
    let n = cx.node(id);
    match n.op {
        OpCode::RotL | OpCode::RotR => Some(polarity(cx, n.a).0),
        OpCode::Not => rotation_base(cx, n.a, left),
        // A bare XOR-valued operand beside its rotation is the payload.
        // Descending into it could find an unrelated inner rotation.
        OpCode::Xor
            if cx.node(n.a).op == OpCode::Xor
                && matches!(cx.node(n.b).op, OpCode::RotL | OpCode::RotR)
                && polarity(cx, cx.node(n.b).a).0 == n.a =>
        {
            Some(n.a)
        }
        OpCode::Xor => rotation_base(cx, n.a, left).or_else(|| rotation_base(cx, n.b, left)),
        _ => None,
    }
}

/// Parity of the number of copies and of the complements. Rotation by
/// zero is implicit on a bare copy. Complements commute with rotations.
fn rotation_parity(
    cx: &Context,
    id: u32,
    x: u32,
    left: &mut u32,
    mut counts: Option<&mut Vec<(OpCode, u32)>>,
) -> Option<(bool, bool)> {
    *left = left.checked_sub(1)?;
    if id == x {
        return Some((true, false));
    }
    let n = cx.node(id);
    match n.op {
        OpCode::Xor => {
            let (a, b) = rotation_parity(cx, n.a, x, left, counts.as_deref_mut())?;
            let (c, d) = rotation_parity(cx, n.b, x, left, counts)?;
            Some((a ^ c, b ^ d))
        }
        OpCode::Not => {
            let (a, b) = rotation_parity(cx, n.a, x, left, counts)?;
            Some((a, !b))
        }
        OpCode::RotL | OpCode::RotR => {
            let v = cx.node(n.a);
            let inv = v.op == OpCode::Not && v.a == x;
            if n.a == x || inv {
                if let Some(counts) = counts {
                    // W divides 2^W here, so negating a W-bit count
                    // reverses the direction even when subtraction wraps.
                    let k = cx.node(n.b);
                    counts.push(match (n.op, k.op) {
                        (OpCode::RotL, OpCode::Neg) => (OpCode::RotR, k.a),
                        (OpCode::RotR, OpCode::Neg) => (OpCode::RotL, k.a),
                        _ => (n.op, n.b),
                    });
                }
                Some((true, inv))
            } else if counts.is_none() {
                // In a zero test, rotating a nested XOR just adds this
                // rotation to every summand. Only its parity matters.
                rotation_parity(cx, n.a, x, left, None)
            } else {
                None
            }
        }
        OpCode::Const => {
            let k = cx.const_val(id)?;
            (k.is_zero() || k.is_ones()).then_some((false, k.is_ones()))
        }
        _ => None,
    }
}

/// The two arms can lose their matching count expressions during
/// normalization. Look for an intact pair before the whole-root passes.
pub(in crate::engine) fn paired_rotations(cx: &Context, id: u32) -> bool {
    let n = cx.node(id);
    if !matches!(n.op, OpCode::Eq | OpCode::Ne)
        || cx.meta[id as usize].ops & (bit(OpCode::RotL) | bit(OpCode::RotR)) == 0
        || cx.wid(n.a) <= 1
        || !cx.wid(n.a).is_power_of_two()
    {
        return false;
    }
    let rot = |i| matches!(cx.node(polarity(cx, i).0).op, OpCode::RotL | OpCode::RotR);
    let arm = |i| {
        let a = cx.node(polarity(cx, i).0);
        a.op == OpCode::Xor && (rot(a.a) || rot(a.b))
    };
    arm(n.a) && arm(n.b)
}

pub(in crate::engine) fn rotations_first(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Step, Stop> {
    r.stats
        .passes
        .entry(super::PassKind::Compares.name())
        .or_default()
        .calls += 1;
    let cmp = cx.node(id).op.as_cmp().expect("paired rotation comparison");
    Ok(rotations(r, cx, id, cmp)?.unwrap_or(Step::Normal(Fin::FINAL)))
}

fn rotations(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    cmp: CmpOp,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let mut left = ROTATION_STEPS;
    let found = (|| {
        let single = |x, left: &mut u32| {
            let (a, b) = rotation_parity(cx, n.a, x, left, None)?;
            let (c, d) = rotation_parity(cx, n.b, x, left, None)?;
            (a != c).then_some((x, None, b ^ d))
        };
        // A bare symbol is the only possible common payload.
        for operand in [n.a, n.b] {
            if cx.node(operand).op == OpCode::Sym {
                return single(operand, &mut left);
            }
        }
        let lhs = rotation_base(cx, n.a, &mut left);
        let rhs = rotation_base(cx, n.b, &mut left);
        let x = lhs.or(rhs)?;
        // Distinct symbols cannot contain one another. Only the paired
        // check can work, so spend the remaining walk there.
        let distinct = rhs.is_some_and(|y| {
            y != x && cx.node(x).op == OpCode::Sym && cx.node(y).op == OpCode::Sym
        });
        if !distinct {
            if let Some(result) = single(x, &mut left) {
                return Some(result);
            }
            // A rotation on the other side can identify an inner
            // payload without descending another layer of the sum.
            if cx.node(x).op == OpCode::Xor {
                if let Some(y) = rhs
                    && cx.node(y).op == OpCode::Sym
                    && let Some(result) = single(y, &mut left)
                {
                    return Some(result);
                }
                if let Some(inner) = rotation_base(cx, x, &mut left)
                    && let Some(result) = single(inner, &mut left)
                {
                    return Some(result);
                }
            }
        }
        // Cancel P(x) == P(y) only for the same operator at this
        // assignment. Compare direction and count IDs modulo pairs.
        // Odd total parity on both sides also matches the bare copies.
        let y = rhs?;
        if x == y {
            return None;
        }
        let mut counts = Vec::new();
        let (a, b) = rotation_parity(cx, n.a, x, &mut left, Some(&mut counts))?;
        let (c, d) = rotation_parity(cx, n.b, y, &mut left, Some(&mut counts))?;
        if !a || !c {
            return None;
        }
        counts.sort_unstable();
        let (pairs, rest) = counts.as_chunks::<2>();
        (rest.is_empty() && pairs.iter().all(|[p, q]| p == q)).then_some((x, Some(y), b ^ d))
    })();
    r.meter
        .charge(Counter::PassWork, u64::from(ROTATION_STEPS - left))?;
    let Some((x, y, inv)) = found else {
        return Ok(None);
    };
    // Fix the counts at this assignment. The rotations commute, so in
    // characteristic two their odd sum P satisfies P^W=I by squaring.
    // P fixes both zero and all ones. No assumption of fixed counts
    // across different assignments (or of global injectivity) is needed.
    let before = cx.len() as u32;
    let w = cx.width_of(x);
    let e = r.build(cx, |cx| {
        let k = match y {
            Some(y) if inv => cx.c_un(UnOp::Not, y)?,
            Some(y) => y,
            None if inv => cx.mk_const(&BitVec::ones(w))?,
            None => cx.mk_const(&BitVec::zero(w))?,
        };
        cx.c_cmp(cmp, x, k)
    })?;
    finish_word(
        r,
        cx,
        id,
        e,
        before,
        &[x, y.unwrap_or(x)],
        Fin::FINAL,
        false,
    )
    .map(Some)
}

/// Drop operands whose entire observed prefix is shifted away. When
/// only one operand survives we can also shorten the prefix itself.
fn trim_shifts(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    test: &mut residue::ZeroPrefix,
) -> Result<(), Stop> {
    let mut kept = 0;
    let mut survivor = None;
    for i in 0..test.terms {
        let mut x = test.atoms[i];
        let mut bits = test.bits;
        for _ in 0..super::MAX_PEEL {
            let n = cx.node(x);
            if bits == 0 || n.op != OpCode::Shl {
                break;
            }
            let Some(k) = cx.const_val(n.b) else { break };
            r.meter.charge(Counter::PassWork, 1)?;
            let shift = k.to_u64().unwrap_or(u64::MAX);
            bits -= shift.min(u64::from(bits)) as u16;
            x = n.a;
        }
        if bits > 0 {
            test.atoms.swap(kept, i);
            kept += 1;
            survivor = Some((x, bits));
        }
    }
    test.terms = kept;
    if let Some((x, bits)) = survivor
        && kept == 1
        && x != test.atoms[0]
    {
        // The shifted factor stopped the region walk and its input is reused.
        test.atoms.push(test.atoms[0]);
        test.atoms[0] = x;
        test.bits = bits;
    }
    Ok(())
}

fn scaled(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    cmp: CmpOp,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let product = |id: u32| cx.meta[id as usize].ops & bit(OpCode::Mul) != 0;
    let mut observed = cx.wid(n.a);
    let mut a = low_word(cx, n.a);
    let b = if cx.const_val(n.b).is_some_and(|c| c.is_zero()) {
        None
    } else {
        // Local rules may have written (a XOR b) == 0 as a == b.
        let b = low_word(cx, n.b);
        if cx.wid(a) != cx.wid(b) || !product(a) || !product(b) {
            return Ok(None);
        }
        Some(b)
    };
    // Multiplication by a literal with k trailing zeros loses exactly
    // the high k bits in a zero test. Account for that loss before
    // choosing a residue precision, avoiding a tree of all-zero rows.
    let outer = cx.node(a);
    let mut scale = None;
    if b.is_none()
        && matches!(outer.op, OpCode::Shl | OpCode::Mul)
        && product(outer.a)
        && let Some(literal) = cx.const_val(outer.b)
    {
        r.meter.charge(Counter::PassWork, 1)?;
        let k = if outer.op == OpCode::Shl {
            literal.to_u64().unwrap_or(u64::MAX)
        } else {
            u64::from(crate::facts::known::trailing_zeros(&literal))
        };
        if k >= u64::from(observed) {
            if r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
                return Ok(None);
            }
            let before = cx.len() as u32;
            let e = super::bool_const(r, cx, cmp == CmpOp::Eq)?;
            return finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some);
        }
        a = outer.a;
        observed -= k as u16;
        scale = Some(outer.b);
    }
    let base = cx.node(a);
    let mut test = if b.is_none() && base.op == OpCode::Mul && base.a == base.b {
        // A square can be a power of an arbitrary word. Keep the payload
        // opaque and combine successive squares, even on a very deep DAG.
        let mut x = a;
        let mut bits = observed;
        while bits > 1 && cx.node(x).op == OpCode::Mul && cx.node(x).a == cx.node(x).b {
            r.meter.charge(Counter::PassWork, 1)?;
            x = cx.node(x).a;
            bits = bits.div_ceil(2);
        }
        residue::ZeroPrefix {
            atoms: vec![x],
            terms: 1,
            bits,
        }
    } else if let Some(test) = residue::zero_prefix(r, cx, a, b, observed)? {
        test
    } else {
        return Ok(None);
    };
    trim_shifts(r, cx, &mut test)?;
    if let Some(i) = scale {
        test.atoms.push(i);
    }
    if test.terms == 0 {
        if r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
            return Ok(None);
        }
        let before = cx.len() as u32;
        let e = super::bool_const(r, cx, cmp == CmpOp::Eq)?;
        return finish_word(r, cx, id, e, before, &test.atoms, Fin::FINAL, false).map(Some);
    }
    // A narrower zero replaces the old constant. The ordinary cost
    // estimate treats constants as local, so reject ties when that zero
    // is still needed by another output.
    let tie = if super::super::alone(r) || b.is_some() {
        true
    } else {
        super::super::refresh_uses(r, cx)?;
        let live = &r.life.live;
        !live.others.reach.contains(n.b) && live.uses(n.b).is_none_or(|uses| uses <= 1)
    };
    let before = cx.len() as u32;
    let e = r.build(cx, |cx| {
        let mut union = test.atoms[0];
        for &leaf in &test.atoms[1..test.terms] {
            union = cx.c_bin(BinOp::Or, union, leaf)?;
        }
        let prefix = cx.c_extract(union, 0, test.bits)?;
        // Construction can see through a concatenation or an extension.
        // Its underlying word was already part of the retained factor.
        if test.terms == 1 {
            let mut word = union;
            let view = cx.node(prefix);
            for _ in 0..super::MAX_PEEL {
                let part = cx.node(word);
                word = match part.op {
                    OpCode::Zext | OpCode::Sext | OpCode::Extract => part.a,
                    OpCode::Concat => part.b,
                    _ => break,
                };
                if word == prefix || view.op == OpCode::Extract && word == view.a {
                    test.atoms.push(word);
                    break;
                }
            }
        }
        let zero = cx.mk_const(&BitVec::zero(cx.width_of(prefix)))?;
        cx.c_cmp(cmp, prefix, zero)
    })?;
    finish_word(r, cx, id, e, before, &test.atoms, Fin::FINAL, tie).map(Some)
}

/// Nonconstant comparisons can test the same region of a word in different
/// forms. Compare their existing exact descriptions for Boolean Eq and Ne.
fn comparison_truth(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
) -> Result<Option<bool>, Stop> {
    use super::{ExactBits, common, complement, interval_of, peel_exact_bits};
    let n = cx.node(id);
    let (a, b) = (cx.node(n.a), cx.node(n.b));
    let (Some(p), Some(q)) = (a.op.as_cmp(), b.op.as_cmp()) else {
        return Ok(None);
    };
    let want_equal = n.op == OpCode::Eq;
    // Moving a complement to the opposite operand preserves equality.
    // A changed parity alone does not make two word comparisons opposites.
    if matches!(p, CmpOp::Eq | CmpOp::Ne)
        && matches!(q, CmpOp::Eq | CmpOp::Ne)
        && cx.meta[id as usize].ops & bit(OpCode::Not) != 0
    {
        let pair = |x, y| {
            let (x, inv_x) = polarity(cx, x);
            let (y, inv_y) = polarity(cx, y);
            (x.min(y), x.max(y), inv_x ^ inv_y)
        };
        if pair(a.a, a.b) == pair(b.a, b.b) {
            return Ok(Some(want_equal == (p == q)));
        }
    }
    // Two exact masked-equality tests, including any extraction's original lanes.
    if matches!(p, CmpOp::Eq | CmpOp::Ne)
        && matches!(q, CmpOp::Eq | CmpOp::Ne)
        && let (Some(x), Some(y)) = (cx.const_val(a.b), cx.const_val(b.b))
    {
        r.meter.charge(Counter::PassWork, 16)?;
        if let (ExactBits::Exact(u, m, c), ExactBits::Exact(v, k, d)) = (
            peel_exact_bits(cx, a.a, BitVec::ones(x.width()), x),
            peel_exact_bits(cx, b.a, BitVec::ones(y.width()), y),
        ) && m == k
            && c == d
            && cx.wid(u) == cx.wid(v)
            && (u == v || super::super::bitwise::inclusion(r, cx, u, v)? == (true, true))
        {
            return Ok(Some(want_equal == (p == q)));
        }
    }
    // Pull both interval sets back to their nearest common word. Avoid
    // the general comparison classifier here: its difference recognizer
    // would rescan a shared chain of additions for every comparison.
    let values = |op, x, y| {
        if let Some(c) = cx.const_val(y) {
            Some((x, interval_of(op, &c, true)))
        } else {
            cx.const_val(x).map(|c| (y, interval_of(op, &c, false)))
        }
    };
    if let Some((x, s)) = values(p, a.a, a.b)
        && let Some((y, t)) = values(q, b.a, b.b)
    {
        r.meter
            .charge(Counter::PassWork, (2 * super::MAX_PEEL) as u64)?;
        if let Some((base, s, t)) = common(cx, x, &s, y, &t) {
            if s == t {
                return Ok(Some(want_equal));
            }
            if s == complement(&t, cx.width_of(base)) {
                return Ok(Some(!want_equal));
            }
        }
    }
    Ok(None)
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    varies: &mut bool,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let ops = cx.meta[id as usize].ops;
    if super::div_rem::possible(ops)
        && let Some(step) = super::div_rem::reduce(r, cx, id)?
    {
        return Ok(Some(step));
    }
    let Some(cmp @ (CmpOp::Eq | CmpOp::Ne)) = n.op.as_cmp() else {
        return Ok(None);
    };
    let w = cx.wid(n.a);
    if w == 1 {
        if let Some(value) = comparison_truth(r, cx, id)?
            && r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(id)))
        {
            let before = cx.len() as u32;
            let e = super::bool_const(r, cx, value)?;
            return finish_word(r, cx, id, e, before, &[], Fin::FINAL, false).map(Some);
        }
        return Ok(None);
    }
    if ops & (bit(OpCode::RotL) | bit(OpCode::RotR)) != 0 {
        // Fix this assignment. Equal directions and the same count ID
        // give a common permutation even when the count reads both inputs.
        let a = cx.node(n.a);
        let b = cx.node(n.b);
        if matches!(a.op, OpCode::RotL | OpCode::RotR) && a.op == b.op && a.b == b.b {
            let before = cx.len() as u32;
            let e = r.build(cx, |cx| cx.c_cmp(cmp, a.a, b.a))?;
            return finish_word(r, cx, id, e, before, &[a.a, b.a], Fin::FINAL, false).map(Some);
        }
        let sum = |i| {
            let v = cx.node(i);
            let v = if v.op == OpCode::Not { cx.node(v.a) } else { v };
            v.op == OpCode::Xor
                || matches!(v.op, OpCode::RotL | OpCode::RotR) && cx.node(v.a).op == OpCode::Xor
        };
        if w.is_power_of_two()
            && (sum(n.a) || sum(n.b))
            && let Some(step) = rotations(r, cx, id, cmp)?
        {
            return Ok(Some(step));
        }
    }
    if ops & bit(OpCode::Mul) == 0
        || !matches!(
            cx.node(low_word(cx, n.a)).op,
            OpCode::Add
                | OpCode::Sub
                | OpCode::Mul
                | OpCode::And
                | OpCode::Xor
                | OpCode::Or
                | OpCode::Shl
                | OpCode::Neg
        )
    {
        return Ok(None);
    }
    if ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0
        && let Some(step) = compare_quadratics(r, cx, id, cmp, varies)?
    {
        return Ok(Some(step));
    }
    if let Some(step) = scaled(r, cx, id, cmp)? {
        return Ok(Some(step));
    }
    if ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0 {
        return quadratic::reduce(r, cx, id, cmp);
    }
    Ok(None)
}
