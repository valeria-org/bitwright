//! Shared estimate of binary bit-vector work for synthesis and equality saturation.

use crate::{BinOp, Width};

/// A positive structural weight, independent of concrete operand values. Estimate
/// logarithmically many stages for shifts and permutations, and one row per bit
/// for products and long division. Charge subtraction and selection per division row.
pub(crate) fn bit_work(op: Option<BinOp>, width: Width) -> u64 {
    use BinOp::*;

    let w = u64::from(width.bits());
    match op {
        None => 1,
        Some(And | Or | Xor | Add | Sub) => w,
        Some(Shl | LShr | AShr | RotL | RotR | Pdep | Pext) => {
            w * u64::from(w.next_power_of_two().ilog2().max(1))
        }
        Some(Mul | UMulHi | SMulHi) => w * w,
        Some(UDiv | SDiv | URem | SRem) => 2 * w * w,
    }
}
