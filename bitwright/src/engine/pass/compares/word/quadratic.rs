//! Factor a small quadratic comparison over the *observed* low bits.
//! Leaves may be correlated. The identities hold for all independent words.

use super::{
    BinOp, BitVec, CmpOp, Context, Counter, Fin, OpCode, Runner, Step, Stop, UnOp, finish_word,
    low_word, residue,
};
use crate::facts::known::{bv_lshr, bv_shl, trailing_zeros};
use crate::invert::mul_inverse;
use crate::{Error, Width};
use residue::Op;
#[cfg(feature = "prove")]
mod identity;
#[cfg(feature = "prove")]
pub(crate) use identity::WordQuadratic;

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

fn normalize(p: Form) -> Option<Form> {
    // Dividing by 2^g is valid only after lowering the modulus by g.
    let g = p.iter().map(trailing_zeros).min()?;
    let bits = p[0].width().bits() - g as u16;
    if bits < 2 {
        return None;
    }
    let w = Width::new(bits).ok()?;
    Some(p.map(|v| BitVec::wrapping_from_limbs(w, bv_lshr(&v, g).limbs())))
}

fn odd(x: BitVec) -> bool {
    x.bit(0) == Some(true)
}

/// After dividing out the common power of two, x² = x and y² = y
/// modulo two. A constant one on the four parity pairs rules out zero
/// even if the atoms are correlated. Covered by the fixed factor charge.
fn always_odd(p: &Form) -> bool {
    odd(p[5]) && !odd(p[1]) && odd(p[0]) == odd(p[3]) && odd(p[2]) == odd(p[4])
}

fn evaluate(a: BitVec, b: BitVec, c: BitVec, x: BitVec) -> BitVec {
    add(mul(add(mul(a, x), b), x), c)
}

/// Find a root t of G(x) = a*x² + d*x + f and the inverse of G'(t).
/// d is odd. Start with one correct bit. Each Newton step doubles the
/// precision of t. The derivative at the new t still has its old low
/// bits, so one reciprocal step doubles the precision of h as well.
fn lift(a: BitVec, d: BitVec, f: BitVec, rounds: u32) -> Option<(BitVec, BitVec)> {
    let w = a.width();
    let zero = BitVec::zero(w);
    let one = BitVec::one(w);
    if f.is_zero() {
        return Some((zero, mul_inverse(&d)?));
    }
    if odd(a) && odd(f) {
        // G vanishes at neither parity. There is no root at y=0.
        return None;
    }
    let mut t = if odd(f) { one } else { zero };
    let mut h = one;
    let two = add(one, one);
    for _ in 0..rounds {
        t = sub(t, mul(h, evaluate(a, d, f, t)));
        let derivative = add(mul(add(a, a), t), d);
        h = mul(h, sub(two, mul(h, derivative)));
    }
    Some((t, h))
}

/// With b even, an odd linear coefficient gives an odd partial derivative.
/// Seek an affine root L(y) = t + s*y, including translated roots.
fn affine(mut p: Form, leaves: &mut [u32], rounds: u32) -> Option<(Test, Option<Test>)> {
    if !odd(p[3]) {
        if leaves.len() != 2 {
            return None;
        }
        p.swap(0, 2);
        p.swap(3, 4);
        leaves.swap(0, 1);
    }
    let [a, b, c, d, e, f] = p;
    debug_assert!(!odd(b) && odd(d) && a.width().bits() >= 2);
    let zero = BitVec::zero(a.width());
    let (t, h) = lift(a, d, f, rounds)?;

    // F(L,y) = A*y² + B*y + G(t). First choose s to give B=0.
    // A*y² + B*y vanishes for all y iff A+B=0 and 2*A=0 (test
    // y=1,2 and use that y*(y-1) is even). Thus a solution can
    // differ from the trial s only by the top bit. Subtracting A
    // leaves A unchanged and sets B=-A when A is zero or that bit.
    let linear = add(mul(b, t), e);
    let trial = sub(zero, mul(linear, h));
    let residual = evaluate(a, b, c, trial);
    if !add(residual, residual).is_zero() {
        return None;
    }
    let s = sub(trial, residual);
    let root = Test {
        scale: s,
        offset: t,
        target: None,
    };

    // F(x,y) = (x-L)*(a*(x+L)+b*y+d) as a word function. For
    // even a the second factor is a unit. For odd a the factors
    // have opposite parity, hence the even one must vanish in full.
    if !odd(a) {
        return Some((root, None));
    }
    let inv = mul_inverse(&a)?;
    let other = Test {
        scale: sub(zero, add(s, mul(b, inv))),
        offset: sub(zero, add(t, mul(d, inv))),
        target: None,
    };
    Some((root, Some(other)))
}

// Keep the fixed-size coefficients on the stack, as in the affine branch.
#[allow(clippy::large_enum_variant)]
enum Factor {
    Empty,
    Roots(Test),
}

/// For an odd multiple of a square, or a homogeneous quadratic odd
/// on every primitive pair, every nonzero value has even valuation.
/// Removing 2^j from the argument(s) removes 2^(2j) from the result.
/// A zero residue still has roots, including at odd word widths. For
/// a single square, its odd coefficient supplies a second necessary test.
fn even_valuation(
    delta: BitVec,
    square_unit: Option<BitVec>,
    roots: impl FnOnce() -> Test,
) -> Option<Factor> {
    if delta.is_zero() {
        return Some(Factor::Roots(roots()));
    }
    let k = trailing_zeros(&delta);
    if !k.is_multiple_of(2) {
        return Some(Factor::Empty);
    }
    // a*U² = -delta. After stripping 2^k, an odd square is 1 mod 8.
    // Compare only the bits still observed, even at the last two bits.
    let a = square_unit?;
    let target = sub(BitVec::zero(delta.width()), delta);
    let precision = u32::from(delta.width().bits()) - k;
    (trailing_zeros(&sub(bv_lshr(&target, k), a)) < precision.min(3)).then_some(Factor::Empty)
}

/// For a odd and d even, 2*a*v = d. Keep the representative with
/// the top bit clear so proof and model construction agree.
fn square_shift(a: BitVec, d: BitVec) -> Option<(BitVec, BitVec)> {
    let inv = if a == BitVec::one(a.width()) || a.is_ones() {
        a
    } else {
        mul_inverse(&a)?
    };
    Some((inv, bv_lshr(&mul(inv, d), 1)))
}

/// Choose an odd leading coefficient, permuting leaves and coefficients
/// together. Return the two shifts and the residual constant. For odd b
/// the translated variables are (x+u, y+v), otherwise (x+u*y+v, y).
fn translate(p: &mut Form, leaves: &mut [u32]) -> Option<(BitVec, BitVec, BitVec)> {
    if p[0].bit(0) != Some(true) {
        if p[2].bit(0) != Some(true) || leaves.len() != 2 {
            return None;
        }
        p.swap(0, 2);
        p.swap(3, 4);
        leaves.swap(0, 1);
    }
    let [a, b, c, d, e, f] = *p;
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
        let q = add(mul(u, add(mul(a, u), mul(b, v))), mul(c, mul(v, v)));
        return Some((u, v, sub(f, q)));
    }
    if d.bit(0) != Some(false) {
        return None;
    }
    // Complete a*(x+u*y+v)^2. The two halves are determined modulo
    // 2^(bits-1), which suffices since the lifted square is invariant.
    let (inv, v) = square_shift(a, d)?;
    let u = bv_lshr(&mul(inv, b), 1);
    Some((u, v, sub(f, mul(a, mul(v, v)))))
}

/// None declines. The empty set proves the equality impossible.
fn factor(mut p: Form, leaves: &mut [u32]) -> Option<Factor> {
    let (u, v, f) = translate(&mut p, leaves)?;
    let [a, b, c, _, e, _] = p;
    let w = a.width();
    let bits = w.bits();
    let s = bits.div_ceil(2);
    let prefix = Width::new(s).ok()?;
    let low = |v: BitVec| BitVec::wrapping_from_limbs(prefix, v.limbs());
    let zero = BitVec::zero(w);
    if odd(b) {
        return even_valuation(f, None, || Test {
            scale: low(zero),
            offset: low(sub(zero, u)),
            target: Some(low(sub(zero, v))),
        });
    }
    let c = sub(c, mul(a, mul(u, u)));
    let e = sub(e, mul(b, v));
    // c*y² + e*y vanishes identically iff c+e = 2*c = 0, since
    // y*(y-1) is even. This includes a cancelling pair of top bits.
    if add(c, e).is_zero() && add(c, c).is_zero() {
        return even_valuation(f, Some(a), || Test {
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
    Some(Factor::Roots(Test {
        scale: low(scale),
        offset: low(offset),
        target,
    }))
}

fn magnitude(x: BitVec) -> BitVec {
    if x.msb() {
        sub(BitVec::zero(x.width()), x)
    } else {
        x
    }
}

/// If s is a unit, x = s*y+t also means y = x/s - t/s. Prefer
/// the smaller signed multiplier independently for each branch.
fn orient(test: &mut Test, x: &mut u32, y: &mut u32) {
    let s = test.scale;
    if odd(s)
        && !s.is_ones()
        && s != BitVec::one(s.width())
        && let Some(inv) = mul_inverse(&s)
        && BitVec::cmp_unchecked(CmpOp::Ult, &magnitude(inv), &magnitude(s))
    {
        test.scale = inv;
        test.offset = sub(BitVec::zero(s.width()), mul(test.offset, inv));
        std::mem::swap(x, y);
    }
}

fn emit_test(
    cx: &mut Context,
    cmp: CmpOp,
    mut x: u32,
    mut y: u32,
    mut test: Test,
    lifted: bool,
) -> Result<u32, Error> {
    if lifted {
        orient(&mut test, &mut x, &mut y);
        if !test.scale.is_zero() && !test.offset.is_zero() && cx.wid(x) == cx.wid(y) {
            // Keep a single low projection around the difference. Either
            // representative of the multiplier is exact at that precision.
            let k = magnitude(test.scale);
            let sy = if k == BitVec::one(k.width()) {
                y
            } else {
                let v = BitVec::wrapping_from_limbs(cx.width_of(y), k.limbs());
                let n = cx.mk_const(&v)?;
                cx.c_bin(BinOp::Mul, y, n)?
            };
            let op = if test.scale.msb() {
                BinOp::Add
            } else {
                BinOp::Sub
            };
            let diff = cx.c_bin(op, x, sy)?;
            let lhs = cx.c_extract(diff, 0, test.offset.width().bits())?;
            let rhs = cx.mk_const(&test.offset)?;
            return cx.c_cmp(cmp, lhs, rhs);
        }
    }
    let bits = test.offset.width().bits();
    if !lifted
        && test.target.is_none()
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
    // Linear can already have factored a sum into a product.
    let sum = |i| {
        let v = cx.node(i);
        let is_sum = |op| matches!(op, OpCode::Add | OpCode::Sub);
        is_sum(v.op)
            || v.op == OpCode::Mul && (is_sum(cx.node(v.a).op) || is_sum(cx.node(v.b).op))
            || v.op == OpCode::Shl && cx.is_const(v.b) && is_sum(cx.node(v.a).op)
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
    let Some(p) = expand(cx, &ops, w).and_then(normalize) else {
        return Ok(None);
    };
    let lifted = !odd(p[1]) && (odd(p[3]) || odd(p[4]));
    let (test, other) = if always_odd(&p) {
        (Factor::Empty, None)
    } else if lifted {
        let steps = p[0].width().bits().next_power_of_two().ilog2();
        // At most nine Newton steps. Allow two bounded inversions for
        // constructing the roots and one per possible reversal.
        r.meter
            .charge(Counter::PassWork, 128 + 12 * u64::from(steps))?;
        let Some((test, other)) = affine(p, &mut leaves, steps) else {
            return Ok(None);
        };
        (Factor::Roots(test), other)
    } else {
        let Some(test) = factor(p, &mut leaves) else {
            return Ok(None);
        };
        (test, None)
    };
    let x = leaves[0];
    let y = leaves.get(1).copied().unwrap_or(x);
    let before = cx.len() as u32;
    let result = r.build(cx, |cx| {
        let Factor::Roots(test) = test else {
            return cx.mk_const(&BitVec::from_bool(cmp == CmpOp::Ne));
        };
        let mut emit = |test| emit_test(cx, cmp, x, y, test, lifted);
        let left = emit(test)?;
        if let Some(other) = other {
            let right = emit(other)?;
            return cx.c_bin(
                if cmp == CmpOp::Eq {
                    BinOp::Or
                } else {
                    BinOp::And
                },
                left,
                right,
            );
        }
        Ok(left)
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
    // Keep the existing tie policy for shorter fields or a concatenation.
    // Lifted roots must strictly shrink the live DAG, including shared uses.
    finish_word(r, cx, id, result, before, &leaves, Fin::FINAL, !lifted).map(Some)
}
