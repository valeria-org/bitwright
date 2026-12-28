//! Polynomials with whole factors in several variables, which have an order: each is a sum of
//! powers of its last variable, with polynomials in earlier ones for factors.

use super::big::Int;
use super::{Budget, Stop};
use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

/// A prime to compute remainders by.
const PRIME: u64 = (1 << 61) - 1;

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Poly {
    Constant(Int),
    /// The factor of each power of this variable, that of the constant first and one that is
    /// not zero last. There are two at least.
    Powers(u32, Rc<[Self]>),
}

use Poly::{Constant, Powers};

const ZERO: Poly = Constant(Int::ZERO);
const ONE: Poly = Constant(Int::ONE);

/// Takes away the highest powers whose factor is zero.
fn trim(all: &mut Vec<Poly>) {
    while all.last().is_some_and(Poly::is_zero) {
        all.pop();
    }
}

impl From<Int> for Poly {
    fn from(k: Int) -> Self {
        Constant(k)
    }
}

impl Poly {
    pub(super) const ZERO: Self = ZERO;
    pub(super) const ONE: Self = ONE;

    pub(super) fn variable(v: u32) -> Self {
        Powers(v, [ZERO, ONE].into())
    }

    /// A sum of powers of `v`, by the factors.
    pub(super) fn new(v: u32, mut all: Vec<Self>) -> Self {
        trim(&mut all);
        if all.len() < 2 {
            return all.pop().unwrap_or(ZERO);
        }
        Powers(v, all.into())
    }

    pub(super) fn is_zero(&self) -> bool {
        matches!(self, Constant(k) if k.is_zero())
    }

    fn is_unit(&self) -> bool {
        matches!(self, Constant(k) if k.is_one() || k.small() == Some(-1))
    }

    pub(super) fn constant(&self) -> Option<&Int> {
        match self {
            Constant(k) => Some(k),
            Powers(..) => None,
        }
    }

    /// The last variable.
    pub(super) fn last(&self) -> Option<u32> {
        match self {
            Constant(_) => None,
            Powers(v, _) => Some(*v),
        }
    }

    /// The factors of the powers of `v`, which no variable comes after.
    pub(super) fn powers(&self, v: u32) -> &[Self] {
        match self {
            Powers(w, all) if *w == v => all,
            _ => std::slice::from_ref(self),
        }
    }

    /// Every variable in it, more than once maybe.
    pub(super) fn variables(&self, out: &mut Vec<u32>) {
        if let Powers(v, all) = self {
            out.push(*v);
            all.iter().for_each(|p| p.variables(out));
        }
    }

    /// Limbs of all its numbers.
    pub(super) fn size(&self) -> usize {
        match self {
            Constant(k) => k.bits() as usize / 64 + 1,
            Powers(_, all) => all.iter().map(Self::size).sum(),
        }
    }

    /// The factor of the highest powers.
    fn lead(&self) -> &Int {
        match self {
            Constant(k) => k,
            Powers(_, all) => all[all.len() - 1].lead(),
        }
    }

    pub(super) fn neg(&self) -> Self {
        match self {
            Constant(k) => Constant(k.neg()),
            Powers(v, all) => Powers(*v, all.iter().map(Self::neg).collect()),
        }
    }

    /// This or its negative: the one that is positive far out.
    fn positive(self) -> Self {
        if self.lead().is_negative() {
            self.neg()
        } else {
            self
        }
    }

    pub(super) fn add(&self, o: &Self) -> Self {
        match (self, o) {
            (Constant(a), Constant(b)) => Constant(a.add(b)),
            (Powers(v, a), Powers(w, b)) if v == w => {
                let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
                let sum = (long.iter().enumerate()).map(|(i, x)| match short.get(i) {
                    Some(y) => x.add(y),
                    None => x.clone(),
                });
                if a.len() == b.len() {
                    Self::new(*v, sum.collect())
                } else {
                    Powers(*v, sum.collect())
                }
            }
            (Powers(v, a), _) if Some(*v) > o.last() => {
                let first = a[0].add(o);
                Powers(
                    *v,
                    std::iter::once(first)
                        .chain(a[1..].iter().cloned())
                        .collect(),
                )
            }
            _ => o.add(self),
        }
    }

    pub(super) fn sub(&self, o: &Self) -> Self {
        if o.is_zero() {
            return self.clone();
        }
        self.add(&o.neg())
    }

    pub(super) fn scaled(&self, k: &Int) -> Self {
        if k.is_zero() {
            return ZERO;
        }
        if k.is_one() {
            return self.clone();
        }
        match self {
            Constant(x) => Constant(x.mul(k)),
            Powers(v, all) => Powers(*v, all.iter().map(|p| p.scaled(k)).collect()),
        }
    }

    fn times(&self, o: &Self) -> Self {
        match (self, o) {
            (Constant(k), p) | (p, Constant(k)) => p.scaled(k),
            (Powers(v, a), Powers(w, b)) if v == w => {
                let mut out = vec![ZERO; a.len() + b.len() - 1];
                for (i, x) in a.iter().enumerate().filter(|(_, x)| !x.is_zero()) {
                    for (j, y) in b.iter().enumerate().filter(|(_, y)| !y.is_zero()) {
                        out[i + j] = out[i + j].add(&x.times(y));
                    }
                }
                Powers(*v, out.into())
            }
            (Powers(v, a), Powers(w, _)) if v > w => {
                Powers(*v, a.iter().map(|x| x.times(o)).collect())
            }
            _ => o.times(self),
        }
    }

    pub(super) fn mul(&self, o: &Self, budget: &mut Budget<'_>) -> Result<Self, Stop> {
        budget.charge(self.size().saturating_mul(o.size()))?;
        Ok(self.times(o))
    }

    fn power(&self, n: usize, budget: &mut Budget<'_>) -> Result<Self, Stop> {
        let mut out = ONE;
        for _ in 0..n {
            out = out.mul(self, budget)?;
        }
        Ok(out)
    }

    /// `self / d` if that has whole factors.
    pub(super) fn divided(&self, d: &Self, budget: &mut Budget<'_>) -> Result<Option<Self>, Stop> {
        if d.is_unit() {
            let one = d.lead().is_one();
            return Ok(Some(if one { self.clone() } else { self.neg() }));
        }
        budget.charge(self.size())?;
        let each = |v: u32, all: &[Self], budget: &mut Budget<'_>| {
            let mut out = Vec::with_capacity(all.len());
            for p in all {
                let Some(q) = p.divided(d, budget)? else {
                    return Ok(None);
                };
                out.push(q);
            }
            Ok(Some(Powers(v, out.into())))
        };
        match (self, d) {
            _ if self.is_zero() => Ok(Some(ZERO)),
            (Constant(a), Constant(b)) => Ok(a.divided(b).map(Constant)),
            (Powers(v, all), Constant(_)) => each(*v, all, budget),
            (Powers(v, all), Powers(w, _)) if v > w => each(*v, all, budget),
            (Powers(v, a), Powers(w, b)) if v == w && a.len() >= b.len() => {
                let (lead, rest) = b.split_last().expect("some powers");
                let mut left = a.to_vec();
                let mut out = vec![ZERO; a.len() - rest.len()];
                for i in (0..out.len()).rev() {
                    let top = left.pop().expect("a power for each step");
                    if top.is_zero() {
                        continue;
                    }
                    let Some(k) = top.divided(lead, budget)? else {
                        return Ok(None);
                    };
                    for (x, y) in left[i..].iter_mut().zip(rest) {
                        *x = x.sub(&k.mul(y, budget)?);
                    }
                    out[i] = k;
                }
                Ok((left.iter().all(Self::is_zero)).then(|| Self::new(*v, out)))
            }
            _ => Ok(None),
        }
    }

    /// `self / d` where `d` divides it.
    fn exact(&self, d: &Self, budget: &mut Budget<'_>) -> Result<Self, Stop> {
        Ok(self.divided(d, budget)?.expect("a multiple"))
    }

    /// The greatest number that divides this one and all factors.
    fn common_number(&self, k: &Int) -> Int {
        match self {
            _ if k.is_one() => Int::ONE,
            Constant(x) => x.gcd(k),
            Powers(_, all) => all.iter().fold(k.clone(), |k, p| p.common_number(&k)),
        }
    }

    pub(super) fn gcd(&self, o: &Self, budget: &mut Budget<'_>) -> Result<Self, Stop> {
        budget.charge(self.size() + o.size())?;
        match (self, o) {
            _ if self.is_zero() || self == o => Ok(o.clone().positive()),
            _ if o.is_zero() => Ok(self.clone().positive()),
            (Constant(k), p) | (p, Constant(k)) => Ok(Constant(p.common_number(k).abs())),
            (Powers(v, a), Powers(w, b)) if v == w => {
                let (x, y) = (content(a, budget)?, content(b, budget)?);
                let common = x.gcd(&y, budget)?;
                let (a, b) = (without(a, &x, budget)?, without(b, &y, budget)?);
                if clearly_apart(&a, &b) {
                    return Ok(common);
                }
                let last = subresultants(&a, &b, budget)?.1;
                if last.len() < 2 {
                    return Ok(common);
                }
                let x = content(&last, budget)?;
                let shared = Self::new(*v, without(&last, &x, budget)?);
                Ok(shared.mul(&common, budget)?.positive())
            }
            (Powers(v, all), Powers(w, _)) if v > w => {
                let mut out = o.clone();
                for p in all.iter().filter(|p| !p.is_zero()) {
                    out = out.gcd(p, budget)?;
                    if out.is_unit() {
                        break;
                    }
                }
                Ok(out.positive())
            }
            _ => o.gcd(self, budget),
        }
    }

    /// The least multiple of this with whole factors that have no divisor in common. Its sign
    /// is the same everywhere.
    pub(super) fn primitive(self) -> Self {
        let k = self.common_number(&Int::ZERO).abs();
        if k.is_zero() || k.is_one() {
            return self;
        }
        self.each_number(&|x| x.exact(&k))
    }

    fn each_number(&self, f: &dyn Fn(&Int) -> Int) -> Self {
        match self {
            Constant(k) => Constant(f(k)),
            Powers(v, all) => Powers(*v, all.iter().map(|p| p.each_number(f)).collect()),
        }
    }

    /// The derivative by the last variable.
    pub(super) fn derivative(&self) -> Self {
        match self {
            Constant(_) => ZERO,
            Powers(v, all) => Self::new(*v, derived(all)),
        }
    }

    /// Polynomials that are zero, one or another, just where this is. None has a zero twice,
    /// taken for one of its last variable, or shares one of those with the others.
    pub(super) fn factors(&self, budget: &mut Budget<'_>) -> Result<Vec<Self>, Stop> {
        let mut out: Vec<Self> = Vec::new();
        let mut todo = vec![self.clone()];
        while let Some(p) = todo.pop() {
            let Powers(v, all) = &p else { continue };
            let zeros = all.iter().take_while(|x| x.is_zero()).count();
            if zeros > 0 {
                todo.push(Self::new(*v, all[zeros..].to_vec()));
                let x = Self::variable(*v);
                if !out.contains(&x) {
                    out.push(x);
                }
                continue;
            }
            let shared = content(all, budget)?;
            let p = Self::new(*v, without(all, &shared, budget)?).positive();
            todo.push(shared);
            if p.powers(*v).len() > 2 {
                let again = p.gcd(&p.derivative(), budget)?;
                if !again.is_unit() {
                    let each = p.exact(&again, budget)?;
                    let twice = each.gcd(&again, budget)?;
                    let once = each.exact(&twice, budget)?;
                    out.extend([once, twice].into_iter().filter(|p| p.last() == Some(*v)));
                    continue;
                }
            }
            out.push(p);
        }
        Ok(out)
    }

    /// The remainder modulo [`PRIME`] with numbers in place of the variables.
    fn residue(&self) -> u64 {
        match self {
            Constant(k) => k.residue(PRIME),
            Powers(v, all) => {
                // Any numbers would do.
                let x = (u64::from(*v) + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) % PRIME;
                (all.iter().rev()).fold(0, |sum, p| (modular(sum, x) + p.residue()) % PRIME)
            }
        }
    }
}

fn modular(a: u64, b: u64) -> u64 {
    (u128::from(a) * u128::from(b) % u128::from(PRIME)) as u64
}

pub(super) fn derived(all: &[Poly]) -> Vec<Poly> {
    (1..)
        .zip(&all[1..])
        .map(|(i, p)| p.scaled(&Int::from(i)))
        .collect()
}

/// What divides all of these.
pub(super) fn content(all: &[Poly], budget: &mut Budget<'_>) -> Result<Poly, Stop> {
    let mut order: Vec<&Poly> = all.iter().filter(|p| !p.is_zero()).collect();
    order.sort_by_key(|p| p.size());
    let mut out = ZERO;
    for p in order {
        out = out.gcd(p, budget)?;
        if out.is_unit() {
            break;
        }
    }
    Ok(out)
}

/// All of these divided by a divisor of each.
pub(super) fn without(all: &[Poly], d: &Poly, budget: &mut Budget<'_>) -> Result<Vec<Poly>, Stop> {
    all.iter().map(|p| p.exact(d, budget)).collect()
}

/// Whether the images of two polynomials have no common factor, so they themselves have none
/// with their last variable.
pub(super) fn clearly_apart(a: &[Poly], b: &[Poly]) -> bool {
    let image = |all: &[Poly]| all.iter().map(Poly::residue).collect::<Vec<u64>>();
    let (mut a, mut b) = (image(a), image(b));
    if a.last() == Some(&0) && b.last() == Some(&0) {
        return false;
    }
    let trim = |all: &mut Vec<u64>| {
        while all.last() == Some(&0) {
            all.pop();
        }
    };
    trim(&mut a);
    trim(&mut b);
    if a.is_empty() || b.is_empty() {
        return false;
    }
    if a.len() < b.len() {
        std::mem::swap(&mut a, &mut b);
    }
    while b.len() > 1 {
        // a := a mod b, up to a factor
        while a.len() >= b.len() {
            let (x, y) = (a[a.len() - 1], b[b.len() - 1]);
            let at = a.len() - b.len();
            for (i, k) in a.iter_mut().enumerate() {
                let other = if i < at { 0 } else { modular(x, b[i - at]) };
                *k = (modular(*k, y) + PRIME - other) % PRIME;
            }
            trim(&mut a);
        }
        std::mem::swap(&mut a, &mut b);
    }
    !b.is_empty()
}

/// What is left of `a` once multiples of `b` are taken away, after `a` was multiplied by the
/// highest factor of `b` as often as that takes at most.
pub(super) fn remainder(
    a: &[Poly],
    b: &[Poly],
    budget: &mut Budget<'_>,
) -> Result<Vec<Poly>, Stop> {
    let (lead, rest) = b.split_last().expect("not zero");
    let mut left = a.to_vec();
    for _ in b.len()..=a.len() {
        let top = left.pop().expect("a power for each step");
        if !lead.is_unit() {
            for x in &mut left {
                *x = x.mul(lead, budget)?;
            }
        } else if lead.lead().is_negative() {
            left.iter_mut().for_each(|x| *x = x.neg());
        }
        if !top.is_zero() {
            let at = left.len() - rest.len();
            for (x, y) in left[at..].iter_mut().zip(rest) {
                *x = x.sub(&top.mul(y, budget)?);
            }
        }
    }
    trim(&mut left);
    Ok(left)
}

/// `a / b` up to a factor without the last variable, where `b` divides a multiple of `a` by
/// such a factor.
pub(super) fn quotient(a: &[Poly], b: &[Poly], budget: &mut Budget<'_>) -> Result<Vec<Poly>, Stop> {
    let (lead, rest) = b.split_last().expect("not zero");
    let mut left = a.to_vec();
    let mut out = vec![ZERO; a.len() - rest.len()];
    for i in (0..out.len()).rev() {
        let top = left.pop().expect("a power for each step");
        for x in left.iter_mut().chain(&mut out[i + 1..]) {
            *x = x.mul(lead, budget)?;
        }
        for (x, y) in left[i..].iter_mut().zip(rest) {
            *x = x.sub(&top.mul(y, budget)?);
        }
        out[i] = top;
    }
    Ok(out)
}

/// For two polynomials with their last variable in them: by power, the highest factors of their
/// subresultants, up to signs. The first that is not zero says how many zeros the two share.
/// Then the last one of these that is not zero itself, which the shared zeros belong to.
/// (Ducos, Optimizations of the subresultant algorithm, 2000.)
pub(super) fn subresultants(
    a: &[Poly],
    b: &[Poly],
    budget: &mut Budget<'_>,
) -> Result<(Vec<Poly>, Vec<Poly>), Stop> {
    let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
    let mut out = vec![ZERO; b.len() - 1];
    if b.len() < 2 {
        return Ok((out, b.to_vec()));
    }
    let mut scale = b[b.len() - 1].power(a.len() - b.len(), budget)?;
    let mut next = remainder(a, b, budget)?;
    let mut last = b.to_vec();
    while !next.is_empty() {
        let gap = last.len() - next.len();
        let divisor = scale
            .power(gap, budget)?
            .mul(&last[last.len() - 1], budget)?;
        let rest = remainder(&last, &next, budget)?;
        if gap > 1 {
            let lead = next[next.len() - 1].power(gap - 1, budget)?;
            let by = scale.power(gap - 1, budget)?;
            for x in &mut next {
                *x = x.mul(&lead, budget)?.exact(&by, budget)?;
            }
        }
        scale = next[next.len() - 1].clone();
        out[next.len() - 1] = scale.clone();
        last = next;
        if last.len() == 1 {
            break;
        }
        next = without(&rest, &divisor, budget)?;
    }
    Ok((out, last))
}

/// A polynomial without `v` that is zero wherever some value of `v` makes both of these zero.
pub(super) fn resultant(p: &Poly, q: &Poly, v: u32, budget: &mut Budget<'_>) -> Result<Poly, Stop> {
    let (a, b) = (p.powers(v), q.powers(v));
    if a.len().min(b.len()) < 2 {
        return Ok(if a.len() < 2 { p } else { q }.clone());
    }
    Ok(subresultants(a, b, budget)?.0.swap_remove(0))
}

/// By size, then in any fixed order.
pub(super) fn simpler(a: &Poly, b: &Poly) -> Ordering {
    let degree = |p: &Poly| p.last().map_or(0, |v| p.powers(v).len());
    (degree(a), a.size()).cmp(&(degree(b), b.size()))
}

impl fmt::Debug for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Constant(k) => write!(f, "{k}"),
            Powers(v, all) => {
                f.write_str("(")?;
                let mut first = true;
                for (i, p) in all.iter().enumerate().rev().filter(|(_, p)| !p.is_zero()) {
                    if !std::mem::take(&mut first) {
                        f.write_str(" + ")?;
                    }
                    match i {
                        0 => write!(f, "{p:?}")?,
                        _ => write!(f, "{p:?}*x{v}^{i}")?,
                    }
                }
                f.write_str(")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A small generator of numbers.
    pub(super) struct Random(u64);

    impl Random {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(99);
            (self.0 >> 33) % n
        }

        fn poly(&mut self, vars: u32, degree: u64, size: i64) -> Poly {
            let Some(v) = vars.checked_sub(1) else {
                let k = self.below(2 * size as u64 + 1) as i64 - size;
                return Constant(k.into());
            };
            let n = self.below(degree + 1);
            Poly::new(v, (0..=n).map(|_| self.poly(v, degree, size)).collect())
        }
    }

    /// The determinant, one row after another.
    fn determinant(rows: &[Vec<Poly>]) -> Poly {
        if rows.is_empty() {
            return ONE;
        }
        let mut sum = ZERO;
        for i in 0..rows.len() {
            let minor: Vec<Vec<Poly>> = (rows[1..].iter())
                .map(|r| [&r[..i], &r[i + 1..]].concat())
                .collect();
            let part = rows[0][i].times(&determinant(&minor));
            sum = if i % 2 == 0 {
                sum.add(&part)
            } else {
                sum.sub(&part)
            };
        }
        sum
    }

    #[test]
    fn subresultants_are_determinants() {
        let mut r = Random(7);
        let mut budget = Budget::unlimited();
        let mut defective = 0;
        for _ in 0..1500 {
            let (mut a, mut b) = (r.poly(2, 4, 2), r.poly(2, 4, 2));
            if r.below(3) == 0 {
                let c = r.poly(2, 2, 2);
                (a, b) = (a.times(&c), b.times(&c));
            }
            let (a, b) = (a.powers(1), b.powers(1));
            if a.len() < 2 || b.len() < 2 || a.len() + b.len() > 9 {
                continue;
            }
            let (a, b) = if a.len() < b.len() { (b, a) } else { (a, b) };
            let found = subresultants(a, b, &mut budget).unwrap().0;
            assert_eq!(found.len(), b.len() - 1);
            for (j, found) in found.iter().enumerate() {
                // The rows of Sylvester's matrix without the last j of each kind, and the
                // columns of the highest powers.
                let n = a.len() + b.len() - 2 - 2 * j;
                let row = |p: &[Poly], i: usize| -> Vec<Poly> {
                    let at = |c: usize| (p.len() - 1 + i).checked_sub(c);
                    (0..n)
                        .map(|c| at(c).and_then(|k| p.get(k)).cloned().unwrap_or(ZERO))
                        .collect()
                };
                let rows: Vec<Vec<Poly>> = (0..b.len() - 1 - j)
                    .map(|i| row(a, i))
                    .chain((0..a.len() - 1 - j).map(|i| row(b, i)))
                    .collect();
                let real = determinant(&rows);
                assert!(*found == real || *found == real.neg(), "{a:?} {b:?} {j}");
                defective += usize::from(j + 2 < b.len() && real.is_zero());
            }
        }
        assert!(defective > 50, "{defective}");
    }

    #[test]
    fn common_divisors_and_factors() {
        let mut r = Random(3);
        let mut budget = Budget::unlimited();
        for _ in 0..400 {
            let [a, b, c] = [1, 1, 2].map(|d| r.poly(3, d, 3));
            let (x, y) = (a.times(&c), b.times(&c));
            let g = x.gcd(&y, &mut budget).unwrap();
            if x.is_zero() && y.is_zero() {
                assert!(g.is_zero());
                continue;
            }
            let (p, q) = (x.exact(&g, &mut budget), y.exact(&g, &mut budget));
            let left = p.unwrap().gcd(&q.unwrap(), &mut budget).unwrap();
            assert!(left.is_unit(), "{x:?} {y:?} {g:?}");
            assert!(g.divided(&c, &mut budget).unwrap().is_some() || c.is_zero());
            // The factors of a product with squares are free of those, and divide it.
            let whole = x.times(&c);
            if whole.is_zero() {
                continue;
            }
            let mut rest = whole.clone();
            let factors = whole.factors(&mut budget).unwrap();
            for (i, f) in factors.iter().enumerate() {
                assert!(f.last().is_some());
                assert!(f.gcd(&f.derivative(), &mut budget).unwrap().is_unit());
                for g in &factors[..i] {
                    assert!(f.gcd(g, &mut budget).unwrap().is_unit());
                }
                while let Some(q) = rest.divided(f, &mut budget).unwrap() {
                    rest = q;
                }
            }
            assert!(rest.constant().is_some(), "{whole:?} {factors:?}");
        }
    }
}
