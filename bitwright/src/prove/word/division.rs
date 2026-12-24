//! Unsigned quotients, remainders and comparisons that depend only on
//! equality at a bound. These checks reason on the original words. No
//! product bound is ever evaluated at the (wrapping) word width.
use super::{Context, OpCode};
use crate::engine::{Allowance, Budget};
use OpCode::*;

mod branches;

/// Every set bit of x is also set in y. In particular x <= y.
fn subset(cx: &Context, x: u32, y: u32) -> bool {
    submask(cx, x, y, 4)
}
fn submask(cx: &Context, x: u32, y: u32, depth: u8) -> bool {
    if x == y
        || cx.const_val(x).is_some_and(|v| v.is_zero())
        || cx.const_val(y).is_some_and(|v| v.is_ones())
    {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let n = cx.node(x);
    match n.op {
        And => submask(cx, n.a, y, depth - 1) || submask(cx, n.b, y, depth - 1),
        // For a <= b, a % b is either a or zero (including b = 0).
        URem => submask(cx, n.a, n.b, depth - 1) && submask(cx, n.a, y, depth - 1),
        _ => false,
    }
}

/// Exactly describe when a term bounded above by t can attain t.
/// Every result is a conjunction. We never infer inequivalence from
/// different descriptions.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
enum Test {
    Zero(u32),
    Disjoint(u32, u32),
    Covers(u32, u32),
    // y is zero or strictly larger than t.
    Survives(u32, u32),
}
fn disjoint(a: u32, b: u32) -> Test {
    Test::Disjoint(a.min(b), a.max(b))
}
fn zero(cx: &Context, id: u32) -> Test {
    let n = cx.node(id);
    if n.op == And {
        disjoint(n.a, n.b)
    } else {
        Test::Zero(id)
    }
}

fn covers(cx: &Context, mask: u32, t: u32) -> Test {
    let n = cx.node(mask);
    match n.op {
        Not => disjoint(t, n.a),
        // If t and y overlap, at their least common set bit there
        // is no incoming carry and the sum clears that bit.
        Add if n.a == t => disjoint(t, n.b),
        Add if n.b == t => disjoint(t, n.a),
        _ => Test::Covers(mask, t),
    }
}

/// The most operands one question about a remainder or a quotient visits: a chain of masks can
/// be as long as the script, and a shared one has exponentially many paths.
const MAX_VISITS: u32 = 256;

fn reaches(cx: &Context, x: u32, t: u32) -> Option<Vec<Test>> {
    reaches_within(cx, x, t, &mut { MAX_VISITS })
}

fn reaches_within(cx: &Context, x: u32, t: u32, left: &mut u32) -> Option<Vec<Test>> {
    if x == t {
        return Some(vec![]);
    }
    *left = left.checked_sub(1)?;
    let n = cx.node(x);
    if n.op == URem {
        // x = a % b <= a <= t. Attaining t requires a = t and
        // either b = 0 or t < b. A submask of t cannot exceed t.
        let mut tests = reaches_within(cx, n.a, t, left)?;
        tests.push(if subset(cx, n.b, t) {
            zero(cx, n.b)
        } else {
            Test::Survives(t, n.b)
        });
        return Some(tests);
    }
    if n.op == And {
        for (a, b) in [(n.a, n.b), (n.b, n.a)] {
            if let Some(mut tests) = reaches_within(cx, a, t, left) {
                if !subset(cx, t, b) {
                    tests.push(covers(cx, b, t));
                }
                return Some(tests);
            }
        }
    }
    None
}

#[derive(PartialEq, Eq)]
enum Predicate {
    Reaches(Vec<Test>),
    ProductLe((u32, bool), (u32, bool), u32),
    NonzeroOrDoubleZero(u32, u32),
    IsZero(Test),
}

/// y <= x/d iff the mathematical product y*d <= x.
/// At d=0 both sides are true for all unsigned words y.
/// Complement reverses the order on unsigned words.
fn product(cx: &Context, y: u32, q: u32) -> Option<Predicate> {
    let term = |id, flip: bool| {
        let n = cx.node(id);
        if n.op == Not {
            (n.a, !flip)
        } else {
            (id, flip)
        }
    };
    let (y, q) = if cx.node(q).op == UDiv {
        (term(y, false), cx.node(q))
    } else if cx.node(y).op == Not {
        (term(q, true), cx.node(cx.node(y).a))
    } else {
        return None;
    };
    if q.op != UDiv {
        return None;
    }
    let d = term(q.b, false);
    Some(Predicate::ProductLe(y.min(d), y.max(d), q.a))
}

fn predicate(cx: &Context, id: u32) -> Option<(Predicate, bool)> {
    let n = cx.node(id);
    let (a, b, neg) = match n.op {
        Ule => (n.a, n.b, false),
        Ult => (n.b, n.a, true),
        Eq | Ne => {
            for (x, y) in [(n.a, n.b), (n.b, n.a)] {
                if cx.const_val(y).is_some_and(|c| c.is_zero()) {
                    return Some((Predicate::IsZero(zero(cx, x)), n.op == Ne));
                }
                if let Some(key) = unchanged(cx, x, y) {
                    return Some((key, n.op == Ne));
                }
            }
            let mut r = reaches(cx, n.a, n.b).or_else(|| reaches(cx, n.b, n.a))?;
            r.sort_unstable();
            r.dedup();
            return Some((Predicate::Reaches(r), n.op == Ne));
        }
        Not => {
            let (key, neg) = predicate(cx, n.a)?;
            return Some((key, !neg));
        }
        _ => return None,
    };
    let left = cx.node(a);
    // a=urem(x,b) <= b fails only when b=0 and x is nonzero.
    if left.op == URem
        && left.b == b
        && let Some(x) = double(cx, left.a)
    {
        return Some((Predicate::NonzeroOrDoubleZero(b, x), neg));
    }
    // a=udiv(b,d) <= b unless d=0 and b<MAX.
    if left.op == UDiv && left.a == b && odd_at_max(cx, left.b, b, &mut { MAX_VISITS }) {
        return Some((Predicate::IsZero(zero(cx, left.b)), !neg));
    }
    if let Some(q) = product(cx, a, b) {
        return Some((q, neg));
    }
    let mut r = reaches(cx, b, a)?;
    r.sort_unstable();
    r.dedup();
    Some((Predicate::Reaches(r), neg))
}

/// If x ≡ y modulo d then x%d = y%d. For d=0 require equality.
/// The exact difference v - (v%w) is w*(v/w), including w=0.
/// Complementing both operands of the congruence reverses this
/// difference without wraparound, since ~v = MAX - v.
fn congruent(cx: &Context, mut x: u32, mut y: u32, d: u32) -> bool {
    if cx.node(x).op == Not && cx.node(y).op == Not {
        (x, y) = (cx.node(x).a, cx.node(y).a);
    }
    if x == y {
        return true;
    }
    for (a, b) in [(x, y), (y, x)] {
        let r = cx.node(a);
        let q = cx.node(d);
        if r.op == URem && r.a == b && (r.b == d || q.op == UDiv && q.a == b && q.b == r.b) {
            return true;
        }
    }
    false
}

/// x - x%d = d*(x/d) in unsigned arithmetic, including d=0.
/// Complementing the product turns the left side into ~x + x%d.
fn reconstructed(cx: &Context, x: u32, y: u32) -> bool {
    let (a, b) = (cx.node(x), cx.node(y));
    let (i, r, mul) = match (a.op, b.op) {
        (Sub, Mul) => (a.a, a.b, b),
        (Add, Not) => {
            let (i, r) = if cx.node(a.a).op == Not {
                (cx.node(a.a).a, a.b)
            } else if cx.node(a.b).op == Not {
                (cx.node(a.b).a, a.a)
            } else {
                return false;
            };
            (i, r, cx.node(b.a))
        }
        _ => return false,
    };
    let rem = cx.node(r);
    if rem.op != URem || rem.a != i || mul.op != Mul {
        return false;
    }
    [(mul.a, mul.b), (mul.b, mul.a)].into_iter().any(|(q, d)| {
        let div = cx.node(q);
        d == rem.b && div.op == UDiv && div.a == i && div.b == d
    })
}

fn equal(cx: &Context, x: u32, y: u32) -> bool {
    for (i, j) in [(x, y), (y, x)] {
        if reconstructed(cx, i, j) {
            return true;
        }
        let n = cx.node(i);
        if n.op == And && (n.a == j && subset(cx, j, n.b) || n.b == j && subset(cx, j, n.a)) {
            return true;
        }
    }
    let (a, b) = (cx.node(x), cx.node(y));
    if a.op != b.op || a.b != b.b {
        return false;
    }
    match a.op {
        URem => congruent(cx, a.a, b.a, a.b),
        UDiv => {
            if adjacent(cx, a.a, b.a, a.b) || adjacent(cx, b.a, a.a, b.b) {
                return true;
            }
            // At a positive divisor the two quotients lie in {0,1}
            // and reach one under exactly the same conditions. At
            // zero both are all ones.
            if let (Some(mut l), Some(mut r)) = (reaches(cx, a.a, a.b), reaches(cx, b.a, b.b)) {
                l.sort_unstable();
                l.dedup();
                r.sort_unstable();
                r.dedup();
                return l == r;
            }
            false
        }
        _ => false,
    }
}

pub(super) fn constant(cx: &Context, id: u32, allowance: &mut Allowance) -> Option<bool> {
    let n = cx.node(id);
    if !matches!(n.op, Eq | Ne | Xor) || n.width != 1 || cx.meta[id as usize].tree > 32 {
        return None;
    }
    const COST: u64 = 256;
    if allowance.remaining().pass_work < COST {
        return None;
    }
    allowance.spend(&Budget::ZERO.with_pass_work(COST));
    let invert = n.op != Eq;
    if cx.wid(n.a) == 1
        && let (Some((a, p)), Some((b, q))) = (predicate(cx, n.a), predicate(cx, n.b))
        && a == b
    {
        return Some(!(p ^ q ^ invert));
    }
    (equal(cx, n.a, n.b) || branches::equal(cx, n.a, n.b)).then_some(!invert)
}

/// A multiple of twice x which is nonzero has more trailing
/// zeroes than x. It cannot divide x or -x. Thus incrementing an
/// adjacent dividend from x-1 to x (or ~x to -x) preserves the
/// quotient. If x = 0 then the divisor is zero as well.
fn adjacent(cx: &Context, a: u32, b: u32, d: u32) -> bool {
    let (u, v) = (cx.node(a), cx.node(b));
    let x = if u.op == Not && v.op == Neg && u.a == v.a {
        u.a
    } else if u.op == Add {
        let other = if u.a == b {
            u.b
        } else if u.b == b {
            u.a
        } else {
            return false;
        };
        if !cx.const_val(other).is_some_and(|c| c.is_ones()) {
            return false;
        }
        b
    } else {
        return false;
    };
    doubled(cx, d, x)
}

fn doubled(cx: &Context, id: u32, x: u32) -> bool {
    let m = cx.node(id);
    match m.op {
        Add => m.a == x && m.b == x,
        Mul => [(m.a, m.b), (m.b, m.a)]
            .iter()
            .any(|&(i, c)| i == x && cx.const_val(c).is_some_and(|k| k.bit(0) == Some(false))),
        Shl => m.a == x && cx.const_val(m.b).is_some_and(|k| !k.is_zero()),
        _ => false,
    }
}

/// A quotient can strictly exceed its dividend only at a zero
/// divisor. If it is odd at MAX we need no separate MAX test.
fn odd_at_max(cx: &Context, id: u32, x: u32, left: &mut u32) -> bool {
    if id == x {
        return true;
    }
    if *left == 0 {
        return false;
    }
    *left -= 1;
    let n = cx.node(id);
    match n.op {
        Const => cx.const_val(id).is_some_and(|v| v.bit(0) == Some(true)),
        And | Mul => odd_at_max(cx, n.a, x, left) && odd_at_max(cx, n.b, x, left),
        Or => odd_at_max(cx, n.a, x, left) || odd_at_max(cx, n.b, x, left),
        _ => false,
    }
}

fn double(cx: &Context, id: u32) -> Option<u32> {
    let n = cx.node(id);
    match n.op {
        Add if n.a == n.b => Some(n.a),
        Mul | Shl => {
            let value = if n.op == Mul { 2 } else { 1 };
            let k = crate::BitVec::wrapping_from_u64(cx.width_of(id), value);
            if cx.const_val(n.b) == Some(k) {
                return Some(n.a);
            }
            if n.op == Mul && cx.const_val(n.a) == Some(k) {
                return Some(n.b);
            }
            None
        }
        _ => None,
    }
}

/// x = x*(y/y) holds exactly if y is nonzero or 2*x = 0, since
/// division by zero gives the all-ones word, i.e. -1 modulo 2^W.
fn unchanged(cx: &Context, x: u32, id: u32) -> Option<Predicate> {
    let n = cx.node(id);
    if n.op != Mul {
        return None;
    }
    for (a, b) in [(n.a, n.b), (n.b, n.a)] {
        let q = cx.node(b);
        if a == x && q.op == UDiv && q.a == q.b {
            return Some(Predicate::NonzeroOrDoubleZero(q.b, x));
        }
    }
    None
}

#[cfg(test)]
mod tests;
