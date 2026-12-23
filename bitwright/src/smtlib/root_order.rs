//! Exact comparison at a tightly isolated real root when ordinary
//! signed remainders would exceed the rational representation.

use super::super::signed::Signed;
use super::{Element, Error, Ordering, Root, evaluate, large, primitive};

type Endpoint = Signed<4>;
type Integer = Signed<80>;

// The original isolating interval has dyadic endpoints of magnitude
// <= 2^16 and at most 64 fractional bits. After 160 bisections the
// numerator magnitude is at most 2^240. Clearing powers of two in a
// degree-10 polynomial gives < 11 * 2^(127+10*240) < 2^2531.
fn sign(p: &[i128], x: Endpoint, bits: usize) -> Ordering {
    type T = Signed<40>;
    let mut z = T::from(0);
    for (i, &c) in p.iter().rev().enumerate() {
        z = z.by(x).sum(T::from(c).shifted(i * bits));
    }
    z.sign()
}

// Put the difference over one common positive denominator. Each
// numerator has magnitude <2^2541 from at most 20 i128 factors.
fn coefficients(x: Element, y: Element, n: usize) -> Vec<Integer> {
    let small = Signed::<2>::from;
    (0..n)
        .map(|i| {
            let (a, b) = (x.0[i], y.0[i]);
            let mut c = Integer::from(a.num)
                .by(small(b.den))
                .diff(Integer::from(b.num).by(small(a.den)));
            for j in 0..n {
                if i != j {
                    c = c.by(small(x.0[j].den)).by(small(y.0[j].den));
                }
            }
            c
        })
        .collect()
}

// Horner interval evaluation, with the same power of two multiplying
// each operand. Endpoints are bounded by 10 * 2^(2541+9*240) < 2^4705.
// Their pairwise differences also fit into 80 signed limbs.
fn separates(q: &[Integer], l: Endpoint, r: Endpoint, bits: usize) -> Option<Ordering> {
    let mut lo = Integer::from(0);
    let mut hi = lo;
    for (i, &a) in q.iter().rev().enumerate() {
        let products = [lo.by(l), lo.by(r), hi.by(l), hi.by(r)];
        lo = products[0];
        hi = lo;
        for &c in &products[1..] {
            if c.diff(lo).sign().is_lt() {
                lo = c;
            }
            if c.diff(hi).sign().is_gt() {
                hi = c;
            }
        }
        let k = a.shifted(i * bits);
        lo = lo.sum(k);
        hi = hi.sum(k);
    }
    if lo.sign().is_gt() {
        Some(Ordering::Greater)
    } else if hi.sign().is_lt() {
        Some(Ordering::Less)
    } else {
        None
    }
}

#[cold]
pub(super) fn compare(
    f: &Root,
    x: Element,
    y: Element,
    stopped: &impl Fn() -> bool,
) -> Result<Ordering, Error> {
    let p = &f.polynomial[..=f.degree];
    let anchor = evaluate(p, f.left)?.num.cmp(&0);
    let p = primitive(p).ok_or_else(large)?;
    let q = coefficients(x, y, f.degree);
    let den = f.left.den.max(f.right.den);
    let mut bits = den.ilog2() as usize;
    if bits > 64
        || den != 1i128 << bits
        || f.degree > 10
        || den % f.left.den != 0
        || den % f.right.den != 0
        || f.left < super::Number::integer(-65536)
        || f.right > super::Number::integer(65536)
    {
        return Err(large());
    }
    let mut l = Endpoint::from(f.left.num).mul(Endpoint::from(den / f.left.den));
    let mut r = Endpoint::from(f.right.num).mul(Endpoint::from(den / f.right.den));
    for _ in 0..5 {
        for step in 0..32 {
            if step % 8 == 0 && stopped() {
                return Err(large());
            }
            let m = l.sum(r);
            bits += 1;
            let order = sign(&p, m, bits);
            if order == Ordering::Equal {
                return Err(large());
            }
            if order == anchor {
                l = m;
                r = r.sum(r);
            } else {
                l = l.sum(l);
                r = m;
            }
        }
        if let Some(sign) = separates(&q, l, r, bits) {
            return Ok(sign);
        }
    }
    Err(large())
}
