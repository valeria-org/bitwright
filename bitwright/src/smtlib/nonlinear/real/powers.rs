//! An odd exact power is strictly increasing on the real line. Even
//! powers are strictly increasing in the absolute value. Require an
//! exact rational endpoint before replacing a power comparison.

use super::super::Range;
use super::{Atom, Form, Number, Products, Rule, Test};

/// Search for a positive perfect power. Overflow of a trial power
/// means the trial is strictly larger than the requested magnitude.
fn root(n: u128, k: u32) -> Option<i128> {
    let bits = u128::BITS - n.leading_zeros();
    let mut lo = 0u128;
    let mut hi = 1u128 << bits.div_ceil(k);
    while hi - lo > 1 {
        let m = (lo + hi) / 2;
        if m.checked_pow(k).is_some_and(|p| p <= n) {
            lo = m;
        } else {
            hi = m;
        }
    }
    (lo.checked_pow(k) == Some(n)).then_some(lo as i128)
}

pub(super) fn reduce(
    atom: &Atom,
    products: &Products,
    bounds: &[Range],
    room: &mut usize,
) -> Option<Rule> {
    let &[(i, Number::ONE)] = &*atom.row else {
        return None;
    };
    let fetch = |v| {
        products
            .rows
            .binary_search_by_key(&v, |&(j, _)| j)
            .ok()
            .map(|j| &*products.rows[j].1)
    };
    let (x, y) = fetch(i)?;
    let mut pending = vec![x, y];
    let mut base = None;
    let mut k = 0u32;
    while let Some(f) = pending.pop() {
        *room = room.checked_sub(1 + f.row.len())?;
        if pending.len() > 32 || k >= 32 {
            return None;
        }
        if let Some((a, b)) = f.variable().and_then(|v| fetch(v as u32)) {
            pending.extend([a, b]);
        } else {
            if base.is_some_and(|other| other != f) {
                return None;
            }
            base = Some(f);
            k += 1;
        }
    }
    let base = base?;
    if k < 3 {
        return None;
    }
    *room = room.checked_sub(128)?;
    let c = atom.bound;
    // Even when the threshold has no rational root, an asserted
    // endpoint can put the whole domain on one side of it.
    let range = Range::affine(base, bounds);
    let power = |v: Number| Some(Number::new(v.num.checked_pow(k)?, v.den.checked_pow(k)?));
    let lo = range.lo.and_then(power);
    let hi = range.hi.and_then(power);
    let odd = !k.is_multiple_of(2);
    let above = lo.is_some_and(|p| p > c) && (odd || range.lo.is_some_and(|x| x.num >= 0))
        || !odd && hi.is_some_and(|p| p > c) && range.hi.is_some_and(|x| x.num <= 0);
    let below = hi.is_some_and(|p| p < c) && (odd || lo.is_some_and(|p| p < c));
    if above || below {
        return Some(Rule {
            invert: atom.lower == above,
            open: false,
            kind: Test::Impossible,
        });
    }
    let kind = if k.is_multiple_of(2) && c.num < 0 {
        Test::Impossible
    } else {
        let r = Number::new(
            c.num.signum() * root(c.num.unsigned_abs(), k)?,
            root(c.den as u128, k)?,
        );
        if k.is_multiple_of(2) {
            Test::Interval(base.clone(), r)
        } else {
            Test::Linear(Form::sum(&[base.clone(), Form::constant(r)], true).ok()?)
        }
    };
    Some(Rule {
        invert: atom.lower,
        open: atom.strict ^ atom.lower,
        kind,
    })
}
