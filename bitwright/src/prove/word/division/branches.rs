//! Evaluate a term under a single split on a zero divisor. A
//! description is a guaranteed value on that branch. Falling back
//! to the original node always preserves its meaning.
use super::{Context, OpCode};
use OpCode::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Raw(u32),
    Zero,
    One,
    Max,
    // All ones if the given word is zero, otherwise zero.
    ZeroMask(u32),
    Minus(u32),
}

use Value::*;

fn known_nonmax(cx: &Context, id: u32) -> bool {
    let n = cx.node(id);
    match n.op {
        Const => cx.const_val(id).is_some_and(|v| !v.is_ones()),
        // Squares end in 00 or 01 modulo four.
        Mul => n.width >= 2 && n.a == n.b,
        Zext => n.width > cx.wid(n.a),
        _ => false,
    }
}

struct Branch<'a> {
    cx: &'a Context,
    pivot: u32,
    zero: bool,
}

impl Branch<'_> {
    fn zero_mask(&self, i: u32, value: Value) -> Value {
        match value {
            Zero => Max,
            One | Max => Zero,
            Raw(x) | Minus(x) => {
                if x == self.pivot {
                    return if self.zero { Max } else { Zero };
                }
                let n = self.cx.node(x);
                ZeroMask(if n.op == Neg { n.a } else { x })
            }
            ZeroMask(_) => ZeroMask(i),
        }
    }

    // A branch can simplify an operand even when the operation around
    // it stays symbolic. Compare just one layer of these operations,
    // respecting operand order for division and remainder.
    fn agrees(&self, x: u32, y: u32) -> bool {
        let (a, b) = (self.eval(x), self.eval(y));
        if a == b {
            return true;
        }
        let (Raw(i), Raw(j)) = (a, b) else {
            return false;
        };
        let (l, r) = (self.cx.node(i), self.cx.node(j));
        if l.op != r.op || !matches!(l.op, And | Mul | UDiv | URem) {
            return false;
        }
        let (la, lb) = (self.eval(l.a), self.eval(l.b));
        let (ra, rb) = (self.eval(r.a), self.eval(r.b));
        la == ra && lb == rb || matches!(l.op, And | Mul) && la == rb && lb == ra
    }

    fn eval(&self, id: u32) -> Value {
        if id == self.pivot && self.zero {
            return Zero;
        }
        let n = self.cx.node(id);
        if n.op == Const {
            let value = self.cx.const_val(id).expect("constant");
            if value.is_zero() {
                return Zero;
            }
            if value.is_ones() {
                return Max;
            }
        }
        let raw = Raw(id);
        match n.op {
            Not | Neg => {
                let x = self.eval(n.a);
                match (n.op, x) {
                    (Not, Zero) => Max,
                    (Not, Max) | (Neg, Zero) => Zero,
                    (Neg, Max) => One,
                    (Neg, One) => Max,
                    (Neg, Raw(x)) => Minus(x),
                    (Neg, Minus(x)) => Raw(x),
                    _ => raw,
                }
            }
            And | Mul | UDiv | URem => {
                let (x, y) = (self.eval(n.a), self.eval(n.b));
                match (n.op, x, y) {
                    (And | Mul, Zero, _) | (And | Mul, _, Zero) => Zero,
                    (And, Max, z) | (And, z, Max) | (Mul, One, z) | (Mul, z, One) => z,
                    (Mul, Max, Raw(t)) | (Mul, Raw(t), Max) => Minus(t),
                    (URem, _, Zero) => x,
                    (URem, Zero, _) | (URem, _, One) => Zero,
                    (UDiv, _, Zero) => Max,
                    (UDiv, _, One) => x,
                    // Nonzero x divided by itself is one.
                    (UDiv, _, _) if n.a == self.pivot && n.b == self.pivot && !self.zero => One,
                    // 0 / t and (v % t) / t have the same value.
                    (UDiv, Zero, _) => self.zero_mask(n.b, y),
                    (UDiv, _, _) if self.cx.node(n.a).op == URem && self.cx.node(n.a).b == n.b => {
                        self.zero_mask(n.b, y)
                    }
                    (UDiv, _, Max) if known_nonmax(self.cx, n.a) => Zero,
                    _ => raw,
                }
            }
            _ => raw,
        }
    }
}

pub(super) fn equal(cx: &Context, x: u32, y: u32) -> bool {
    if cx.wid(x) <= 1 {
        return false;
    }
    // Split only on a divisor whose quotient becomes constant on
    // both branches. All other terms stay symbolic.
    fn pivot(cx: &Context, id: u32) -> Option<u32> {
        let n = cx.node(id);
        match n.op {
            UDiv if n.a == n.b || cx.const_val(n.a).is_some_and(|v| v.is_zero()) => Some(n.b),
            And | Mul | UDiv | URem => pivot(cx, n.a).or_else(|| pivot(cx, n.b)),
            Not | Neg => pivot(cx, n.a),
            _ => None,
        }
    }
    let Some(pivot) = pivot(cx, x).or_else(|| pivot(cx, y)) else {
        return false;
    };
    [false, true].into_iter().all(|zero| {
        let branch = Branch { cx, pivot, zero };
        branch.agrees(x, y)
    })
}
