//! About how many gates the circuit of a question takes, read off its expressions.
//!
//! The simplifier counts operations, all alike: reading one register through a chain of
//! selections written anew under each guard, or one divider's operand replaced by its equal in
//! a third of its uses, are a few operations more against the many saved elsewhere, and
//! thousands of gates. Two forms of one question are compared by this estimate, where what
//! they have in common counts the same on both sides and only what differs is weighed.

use crate::engine::pass::cse::coeff_mul_adders;
use crate::expr::{Context, OpCode};
use crate::facts::known::{count_ones, leading_zeros};
use crate::fp::{FpFormat, FpOp};

/// The estimate for the nodes `roots` reach, each counted once.
pub(super) fn gates(cx: &mut Context, roots: &[u32]) -> u64 {
    let nodes = cx.post_order_ids(roots);
    nodes.into_iter().map(|i| of_node(cx, i)).sum()
}

/// What the circuits of [`blast`](super::blast) take for one operation: a full adder is 9
/// gates a bit, a parity and a selection 3, and of an operation on a constant about half
/// folds.
fn of_node(cx: &Context, i: u32) -> u64 {
    let n = cx.node(i);
    let w = u64::from(n.width);
    let read = |id: u32| u64::from(cx.wid(id));
    let constant = match n.op.arity() {
        2 => cx.is_const(n.a) || cx.is_const(n.b),
        3 => cx.is_const(n.b) || cx.is_const(n.c),
        _ => false,
    };
    // Stages of a shift by a word of `w` bits.
    let stages = |w: u64| u64::from(w.next_power_of_two().ilog2()) + 1;
    match n.op {
        OpCode::And | OpCode::Or if !constant => w,
        OpCode::Xor if !constant => 3 * w,
        OpCode::Select if constant => w,
        OpCode::Select => 3 * w,
        OpCode::Neg => 4 * w,
        OpCode::Add | OpCode::Sub if constant => 4 * w,
        OpCode::Add | OpCode::Sub => 9 * w,
        OpCode::Eq | OpCode::Ne if constant => read(n.a),
        OpCode::Eq | OpCode::Ne => 4 * read(n.a),
        OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle if constant => read(n.a),
        OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle => 6 * read(n.a),
        OpCode::Shl | OpCode::LShr | OpCode::AShr | OpCode::RotL | OpCode::RotR
            if !cx.is_const(n.b) =>
        {
            3 * w * stages(w)
        }
        OpCode::Pdep | OpCode::Pext if !cx.is_const(n.b) => 9 * w * stages(w),
        OpCode::Popcnt => 9 * read(n.a),
        OpCode::Clz | OpCode::Ctz => 6 * read(n.a),
        OpCode::Mul => match cx.const_val(n.b).or_else(|| cx.const_val(n.a)) {
            Some(c) => 9 * w * u64::from(coeff_mul_adders(&c)),
            None => 5 * w * w,
        },
        OpCode::UMulHi | OpCode::SMulHi => 10 * w * w,
        // Each step keeps a remainder of no more bits than the divisor has. Of a power of two
        // it is the dividend's own bits, and the quotient the rest of them.
        OpCode::UDiv | OpCode::URem | OpCode::SDiv | OpCode::SRem => match cx.const_val(n.b) {
            Some(d) if count_ones(&d) == 1 => 0,
            Some(d) => 6 * w * (w - u64::from(leading_zeros(&d))),
            None => 13 * w * w,
        },
        // Slices, extensions and negations are wires. Arrays and extensions are not rewritten
        // into one another.
        _ => cx.fp_desc(i).map_or(0, |d| of_float(d.op, d.format)),
    }
}

/// The same for a floating-point operation, which facts about its operands can take away: the
/// alignment and rounding of a result, by the width of its format, and what is done with the
/// significands. (Measured at 16, 32 and 64 bits; the remainder takes a step for each value of the
/// exponents' difference.)
fn of_float(op: FpOp, f: FpFormat) -> u64 {
    let w = u64::from(f.width().bits());
    let p = u64::from(f.sb());
    match op {
        FpOp::Add(_) => 95 * w,
        FpOp::Mul(_) => 75 * w + 9 * p * p,
        FpOp::Div(_) => 75 * w + 13 * p * p,
        FpOp::Sqrt(_) => 40 * w + 7 * p * p,
        FpOp::Fma(_) => 180 * w + 9 * p * p,
        FpOp::Rem => 13 * p * (1 << f.eb().min(16)),
        FpOp::Min | FpOp::Max | FpOp::Eq | FpOp::Lt | FpOp::Le => 11 * w,
        _ => 40 * w,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::RoundingMode::Rne;
    use crate::prove::Blaster;

    /// Within a third of the circuit built.
    #[test]
    fn estimates_of_float_operations_are_near_their_circuits() {
        for f in [FpFormat::F16, FpFormat::F32, FpFormat::F64] {
            for op in [
                FpOp::Add(Rne),
                FpOp::Mul(Rne),
                FpOp::Div(Rne),
                FpOp::Sqrt(Rne),
                FpOp::Fma(Rne),
                FpOp::Le,
            ] {
                let mut cx = Context::new();
                let args = ["x", "y", "z"].map(|name| cx.symbol(name, f.width()).unwrap());
                let e = cx.fp(op, f, &args[..op.arity()]).unwrap();
                let estimate = gates(&mut cx, &[e.index()]);
                let mut b = Blaster::new(&mut cx, usize::MAX);
                b.blast(e.index()).unwrap();
                let built = b.g.len() as u64;
                assert!(
                    3 * built <= 4 * estimate && 3 * estimate <= 4 * built,
                    "{op:?} {f:?}: {estimate} for {built}"
                );
            }
        }
    }
}
