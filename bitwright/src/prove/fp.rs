//! Floating-point operations as circuits, bit for bit what bitwright's software arithmetic
//! (`fp::soft`) computes: the canonical NaN for every NaN result, IEEE 754 rounding in the
//! five modes, `min`/`max` as minimumNumber/maximumNumber with `−0 < +0`, saturating
//! conversions to integers (a NaN converts to 0).
//!
//! An encoding is a poor operand: its leading one is hidden, a subnormal's is anywhere, and
//! the special values share the exponent field. So operations take and give *forms*
//! ([`form`]), and round once, in one place ([`round`]). The form of a result is kept, and an
//! encoding made of it only where something reads its bits ([`reads`]): a chain of operations,
//! with the comparisons, negations, selections and tests of its results, is never encoded and
//! decoded on the way.

mod form;
mod ops;
mod reads;
mod round;

use super::aig::{Aig, FALSE, L};
use super::blast::Bits;
use crate::fp::node::Desc;
use crate::fp::{FpFormat, FpOp};
use form::{C, F, Un};
pub(super) use reads::{Forms, Reads};

/// What an operation computes: a float, or a word.
enum Out {
    Float(FpFormat, Un),
    Word(Bits),
}

/// The operation `d` of `floats`, or for a conversion from an integer of `word`.
fn apply(c: &mut C<'_>, d: Desc, floats: &[&Un], word: &[L]) -> Out {
    let f = &F::of(d.format);
    let x = |k: usize| floats[k];
    let float = match d.op {
        FpOp::Add(rm) => c.add_floats(f, rm, x(0), x(1)),
        FpOp::Mul(rm) => c.mul_floats(f, rm, x(0), x(1)),
        FpOp::Div(rm) => c.div_floats(f, rm, x(0), x(1)),
        FpOp::Fma(rm) => c.fma_floats(f, rm, x(0), x(1), x(2)),
        FpOp::Sqrt(rm) => c.sqrt_float(f, rm, x(0)),
        FpOp::Rem => c.rem_floats(f, x(0), x(1)),
        FpOp::RoundToIntegral(rm) => c.integral(f, rm, x(0)),
        FpOp::Min => c.min_floats(x(0), x(1), false),
        FpOp::Max => c.min_floats(x(0), x(1), true),
        FpOp::Eq => return Out::Word(vec![c.relation(x(0), x(1), false, true)]),
        FpOp::Lt => return Out::Word(vec![c.relation(x(0), x(1), true, false)]),
        FpOp::Le => return Out::Word(vec![c.relation(x(0), x(1), true, true)]),
        FpOp::Convert { to, rm } => {
            return Out::Float(to, c.convert_float(f, &F::of(to), rm, x(0)));
        }
        FpOp::FromSInt(rm) => c.float_of_int(f, rm, word, true),
        FpOp::FromUInt(rm) => c.float_of_int(f, rm, word, false),
        FpOp::ToSInt(rm, w) => {
            return Out::Word(c.int_of_float(f, rm, x(0), usize::from(w.bits()), true));
        }
        FpOp::ToUInt(rm, w) => {
            return Out::Word(c.int_of_float(f, rm, x(0), usize::from(w.bits()), false));
        }
    };
    Out::Float(d.format, float)
}

/// Whether `op` only orders its operands, which their encodings do as well as their forms.
fn orders(op: FpOp) -> bool {
    matches!(op, FpOp::Eq | FpOp::Lt | FpOp::Le | FpOp::Min | FpOp::Max)
}

/// An operation that [`orders`], of the encodings `a` and `b`. `may_nan` and `may_zero` are
/// whether each can be a NaN and a zero.
fn order(
    c: &mut C<'_>,
    d: Desc,
    (a, b): (&[L], &[L]),
    may_nan: [bool; 2],
    may_zero: [bool; 2],
) -> Bits {
    let f = F::of(d.format);
    let top = f.w - 1;
    let mut nan = |x: &[L], may: bool| {
        if !may {
            return FALSE;
        }
        let (tail, field) = (c.any(&x[..f.p - 1]), c.g.and_all(&x[f.p - 1..top]));
        c.and(field, tail)
    };
    let (na, nb) = (nan(a, may_nan[0]), nan(b, may_nan[1]));
    let (less, equal) = c.order(&a[..top], &b[..top]);
    let more = c.g.and(less ^ 1, equal ^ 1);
    if matches!(d.op, FpOp::Min | FpOp::Max) {
        let other = if d.op == FpOp::Max {
            c.signed(a[top], b[top], less, more)
        } else {
            c.signed(b[top], a[top], more, less)
        };
        let result = c.mux(other, b, a);
        let result = c.mux(nb, a, &result);
        let result = c.mux(na, b, &result);
        let both = c.and(na, nb);
        return c.mux(both, &C::nan(&f), &result);
    }
    let zeros = if may_zero == [true; 2] {
        let magnitude = c.any(&a[..top]);
        c.and(equal, magnitude ^ 1)
    } else {
        FALSE
    };
    let mut holds = FALSE;
    if d.op != FpOp::Lt {
        let alike = c.g.xnor(a[top], b[top]);
        let alike = c.or(alike, zeros);
        holds = c.and(equal, alike);
    }
    if d.op != FpOp::Eq {
        let before = c.signed(a[top], b[top], less, more);
        let before = c.and(before, zeros ^ 1);
        holds = c.or(holds, before);
    }
    vec![c.g.and_all(&[holds, na ^ 1, nb ^ 1])]
}

/// The circuit of the operation `d` over its operands' bits.
pub(crate) fn circuit(g: &mut Aig, d: Desc, kids: &[Bits]) -> Bits {
    let mut c = C { g, records: None };
    if orders(d.op) {
        return order(&mut c, d, (&kids[0], &kids[1]), [true; 2], [true; 2]);
    }
    let floats: Vec<Un> = if matches!(d.op, FpOp::FromSInt(_) | FpOp::FromUInt(_)) {
        Vec::new()
    } else {
        let f = F::of(d.format);
        (kids.iter())
            .map(|x| c.unpack(&f, x, (true, true, true)))
            .collect()
    };
    let floats: Vec<&Un> = floats.iter().collect();
    match apply(&mut c, d, &floats, &kids[0]) {
        Out::Float(f, x) => c.pack(&F::of(f), &x),
        Out::Word(bits) => bits,
    }
}
