//! Factor a small quadratic comparison over the *observed* low bits.
//! Leaves may be correlated. The identities hold for all independent words.

use super::{
    BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, UnOp, finish_word,
    low_word, residue,
};
use crate::Width;
use crate::facts::known::{bv_lshr, bv_shl, trailing_zeros};
use crate::invert::mul_inverse;
use residue::Op;

fn add(a: BitVec, b: BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Add, &a, &b)
}

fn sub(a: BitVec, b: BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Sub, &a, &b)
}

fn mul(a: BitVec, b: BitVec) -> BitVec {
    BitVec::bin_unchecked(BinOp::Mul, &a, &b)
}

// Coefficients in order x², xy, y², x, y, 1.
type Form = [BitVec; 6];

fn product(p: Form, q: Form) -> Option<Form> {
    if p[..5].iter().all(BitVec::is_zero) {
        return Some(q.map(|c| mul(c, p[5])));
    }
    if q[..5].iter().all(BitVec::is_zero) {
        return Some(p.map(|c| mul(c, q[5])));
    }
    if p[..3].iter().chain(&q[..3]).any(|v| !v.is_zero()) {
        return None;
    }
    let [_, _, _, a, b, c] = p;
    let [_, _, _, d, e, f] = q;
    Some([
        mul(a, d),
        add(mul(a, e), mul(b, d)),
        mul(b, e),
        add(mul(a, f), mul(c, d)),
        add(mul(b, f), mul(c, e)),
        mul(c, f),
    ])
}

/// Reuse the residue compiler's bounded post-order walk and leaf identities.
/// Its small-residue literal values and capped shifts are insufficient here.
fn expand(cx: &Context, ops: &[Op], w: Width) -> Option<Form> {
    let zero = BitVec::zero(w);
    let mut forms: Vec<Form> = Vec::with_capacity(ops.len());
    for (i, &op) in ops.iter().enumerate() {
        let p = match op {
            Op::Const(_, id) => {
                let mut p = [zero; 6];
                p[5] = cx.const_val(id)?.trunc(w).ok()?;
                p
            }
            Op::Leaf(j) => {
                let mut p = [zero; 6];
                p[3 + j] = BitVec::one(w);
                p
            }
            Op::Add(a, b) => std::array::from_fn(|j| add(forms[a][j], forms[b][j])),
            Op::Sub(a, b) => std::array::from_fn(|j| sub(forms[a][j], forms[b][j])),
            // Only the final XOR compares the two sides. Arithmetic nested
            // under a bitwise operation cannot be distributed through it.
            Op::Xor(a, b) if i + 1 == ops.len() => {
                std::array::from_fn(|j| sub(forms[a][j], forms[b][j]))
            }
            Op::Mul(a, b) => product(forms[a], forms[b])?,
            Op::Neg(a) => forms[a].map(|v| sub(zero, v)),
            Op::Not(a) => {
                let mut p = forms[a].map(|v| sub(zero, v));
                p[5] = sub(p[5], BitVec::one(w));
                p
            }
            Op::Shl(a, _, id) => {
                let k = cx
                    .const_val(id)?
                    .to_u64()
                    .unwrap_or(u64::MAX)
                    .min(u64::from(w.bits()));
                forms[a].map(|v| bv_shl(&v, k as u32))
            }
            _ => return None,
        };
        forms.push(p);
    }
    forms.pop()
}

/// x = scale*y + offset in the low bits of offset, optionally together
/// with a narrower y = target. The two fields together fit in one word.
struct Test {
    scale: BitVec,
    offset: BitVec,
    target: Option<BitVec>,
}

fn factor(p: Form, leaves: &mut [u32]) -> Option<Test> {
    // Dividing by 2^g is valid only after lowering the modulus by g.
    let g = p.iter().map(trailing_zeros).min()?;
    let bits = p[0].width().bits() - g as u16;
    if bits < 2 {
        return None;
    }
    let w = Width::new(bits).ok()?;
    let mut p = p.map(|v| BitVec::wrapping_from_limbs(w, bv_lshr(&v, g).limbs()));
    if p[0].bit(0) != Some(true) {
        if p[2].bit(0) != Some(true) || leaves.len() != 2 {
            return None;
        }
        p.swap(0, 2);
        p.swap(3, 4);
        leaves.swap(0, 1);
    }
    let [a, b, c, d, e, f] = p;
    let s = bits.div_ceil(2);
    let prefix = Width::new(s).ok()?;
    let low = |v: BitVec| BitVec::wrapping_from_limbs(prefix, v.limbs());
    let zero = BitVec::zero(w);
    if b.bit(0) == Some(true) {
        // With all three quadratic coefficients odd, Q is odd on every
        // primitive pair. Translate by solving Hh=(d,e), det H = 4ac-b²
        // odd. Recheck the constant before using Q(x+h₁,y+h₂).
        if c.bit(0) != Some(true) {
            return None;
        }
        let aa = add(a, a);
        let cc = add(c, c);
        let inv = mul_inverse(&sub(mul(aa, cc), mul(b, b)))?;
        let u = mul(inv, sub(mul(cc, d), mul(b, e)));
        let v = mul(inv, sub(mul(aa, e), mul(b, d)));
        if add(mul(u, add(mul(a, u), mul(b, v))), mul(c, mul(v, v))) != f {
            return None;
        }
        return Some(Test {
            scale: low(zero),
            offset: low(sub(zero, u)),
            target: Some(low(sub(zero, v))),
        });
    }
    if d.bit(0) != Some(false) {
        return None;
    }
    // Complete a*(x+u*y+v)^2. The two halves are determined modulo
    // 2^(bits-1), which suffices since the lifted square is invariant.
    let inv = if a == BitVec::one(w) || a.is_ones() {
        a
    } else {
        mul_inverse(&a)?
    };
    let u = bv_lshr(&mul(inv, b), 1);
    let v = bv_lshr(&mul(inv, d), 1);
    let c = sub(c, mul(a, mul(u, u)));
    let e = sub(e, mul(b, v));
    let f = sub(f, mul(a, mul(v, v)));
    if c.is_zero() {
        return (e.is_zero() && f.is_zero()).then(|| Test {
            scale: low(sub(zero, u)),
            offset: low(sub(zero, v)),
            target: None,
        });
    }
    // The remaining polynomial must be c*(y+h)^2, including its
    // constant term. At the top bit both lifts of h may be needed.
    let k = trailing_zeros(&c);
    if trailing_zeros(&e) <= k {
        return None;
    }
    let unit = bv_lshr(&c, k);
    let h = if k + 1 == u32::from(bits) && f == c {
        BitVec::one(w)
    } else if e.is_zero() {
        zero
    } else {
        mul(bv_lshr(&e, k + 1), mul_inverse(&unit)?)
    };
    if mul(c, mul(h, h)) != f {
        return None;
    }
    // An odd k makes the summands' valuations different. For even k
    // put U=x+u*y+v and V=2^(k/2)*(y+h). If their valuations tie at j,
    // the odd squares are 1 mod 8. With a+unit nonzero mod 8 only
    // j=s-1 can yield another zero. In that case require U=V mod 2^s
    // and V=0 mod 2^(s-1), which also covers both summands zero.
    let mut shift = zero;
    let mut tail = (bits - k as u16).div_ceil(2);
    if k.is_multiple_of(2) {
        let sum = trailing_zeros(&add(a, unit));
        if sum >= 3 {
            return None;
        }
        if sum >= u32::from(bits - 2 * (s - 1)) {
            shift = bv_shl(&BitVec::one(w), k / 2);
            tail -= 1;
        }
    }
    let mut scale = sub(shift, u);
    let mut offset = sub(mul(shift, h), v);
    if trailing_zeros(&scale) + u32::from(tail) >= u32::from(s) {
        // The known prefix of y fixes its whole contribution.
        scale = zero;
        offset = sub(mul(u, h), v);
    }
    let target = if tail == 0 {
        None
    } else {
        Some(BitVec::wrapping_from_limbs(
            Width::new(tail).ok()?,
            sub(zero, h).limbs(),
        ))
    };
    Some(Test {
        scale: low(scale),
        offset: low(offset),
        target,
    })
}

pub(super) fn reduce(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    cmp: CmpOp,
) -> Result<Option<Step>, Stop> {
    let n = cx.node(id);
    let mut w = cx.width_of(n.a);
    let mut x = low_word(cx, n.a);
    let mut y = low_word(cx, n.b);
    let mut mask = None;
    // Observe only a contiguous low field. The other side must have
    // the same mask or be zero. A high slice is never a ring map.
    if cx.node(x).op == OpCode::And && x == n.a {
        let v = cx.node(x);
        let Some(bits) = cx
            .const_val(v.b)
            .and_then(|k| super::super::low_mask_bits(&k))
        else {
            return Ok(None);
        };
        if cx.node(y).op == OpCode::And && cx.node(y).b == v.b {
            y = cx.node(y).a;
        } else if !cx.const_val(y).is_some_and(|c| c.is_zero()) {
            return Ok(None);
        }
        mask = Some(v.b);
        x = v.a;
        w = Width::new(bits).expect("a nonempty low mask");
    }
    let sum = |i| {
        let v = cx.node(i);
        matches!(v.op, OpCode::Add | OpCode::Sub)
            || matches!(v.op, OpCode::Shl | OpCode::Mul)
                && cx.is_const(v.b)
                && matches!(cx.node(v.a).op, OpCode::Add | OpCode::Sub)
    };
    if w.bits() < 2 || !(sum(x) || sum(y)) {
        return Ok(None);
    }
    let mut visits = 0;
    let mut atoms = Vec::new();
    if cx.meta[id as usize].ops
        & (super::bit(OpCode::Xor) | super::bit(OpCode::And) | super::bit(OpCode::Or))
        != 0
    {
        let mut left = residue::MAX_NODES;
        residue::square_atoms(cx, x, &mut left, &mut atoms);
        residue::square_atoms(cx, y, &mut left, &mut atoms);
        r.meter
            .charge(Counter::PassWork, (residue::MAX_NODES - left) as u64)?;
    }
    let program = residue::compile(cx, x, Some(y), &atoms, &mut visits);
    r.meter.charge(Counter::PassWork, visits as u64)?;
    let Some((ops, mut leaves)) = program else {
        return Ok(None);
    };
    let nonlinear = |op: &Op| match *op {
        Op::Mul(a, b) => !matches!(ops[a], Op::Const(..)) && !matches!(ops[b], Op::Const(..)),
        _ => false,
    };
    if !(1..=2).contains(&leaves.len())
        || leaves.iter().any(|&i| cx.wid(i) < w.bits())
        || !ops.iter().any(nonlinear)
    {
        return Ok(None);
    }
    r.meter
        .charge(Counter::PassWork, (8 * ops.len() + 64) as u64)?;
    let Some(test) = expand(cx, &ops, w).and_then(|p| factor(p, &mut leaves)) else {
        return Ok(None);
    };
    let x = leaves[0];
    let y = leaves.get(1).copied().unwrap_or(x);
    let before = cx.len() as u32;
    let result = r.build(cx, |cx| {
        let bits = test.offset.width().bits();
        if test.target.is_none()
            && test.scale == BitVec::one(test.scale.width())
            && test.offset.is_zero()
            && cx.wid(x) == cx.wid(y)
        {
            // A single exact bit test also combines with a masked XOR.
            let diff = cx.c_bin(BinOp::Xor, x, y)?;
            let prefix = cx.c_extract(diff, 0, bits)?;
            let zero = cx.mk_const(&test.offset)?;
            return cx.c_cmp(cmp, prefix, zero);
        }
        let mut lhs = cx.c_extract(x, 0, bits)?;
        let mut rhs = if test.scale.is_zero() {
            cx.mk_const(&test.offset)?
        } else {
            let mut value = cx.c_extract(y, 0, bits)?;
            if test.scale.is_ones() {
                value = cx.c_un(UnOp::Neg, value)?;
            } else if test.scale != BitVec::one(test.scale.width()) {
                let k = cx.mk_const(&test.scale)?;
                value = cx.c_bin(BinOp::Mul, value, k)?;
            }
            if !test.offset.is_zero() {
                let k = cx.mk_const(&test.offset)?;
                value = cx.c_bin(BinOp::Add, value, k)?;
            }
            value
        };
        if let Some(t) = test.target {
            let part = cx.c_extract(y, 0, t.width().bits())?;
            lhs = cx.c_concat(lhs, part)?;
            let k = cx.mk_const(&t)?;
            rhs = cx.c_concat(rhs, k)?;
        }
        cx.c_cmp(cmp, lhs, rhs)
    })?;
    if cx.is_const(result) && r.hooks.is_some_and(|h| !h.fold_known(cx, cx.handle(id))) {
        super::super::super::discard(r, cx, before);
        return Ok(None);
    }
    leaves.extend(mask);
    leaves.extend(ops.iter().filter_map(|op| match *op {
        Op::Const(_, id) | Op::Shl(_, _, id) => Some(id),
        _ => None,
    }));
    // A tie discards a nonlinear product. The output comparison has
    // only a linear expression on shorter fields or a concatenation.
    finish_word(r, cx, id, result, before, &leaves, Fin::FINAL, true).map(Some)
}
