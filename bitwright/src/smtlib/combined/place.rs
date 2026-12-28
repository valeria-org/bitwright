//! Points of real space with exact coordinates. Each is a fraction, or a zero of a polynomial
//! whose factors are polynomials in the coordinates before it, told from the other zeros by an
//! interval. That is enough for the sign of any polynomial there, and for the zeros of one with
//! a variable more.

use super::big::{Int, Rat};
use super::poly::{
    Poly, clearly_apart, content, derived, quotient, remainder, subresultants, without,
};
use super::{Budget, Stop};
use std::cmp::Ordering;
use std::rc::Rc;

/// Intervals are halved this often before an exact test whether something is zero.
const HALVINGS: u32 = 6;
/// Longer factors have too many divisors to look for zeros that are fractions.
const LONG_FACTOR: u32 = 40;

/// The only zero of a polynomial in an interval. The polynomial has no zero twice, and none at
/// the ends.
#[derive(Clone, Debug)]
pub(super) struct Root {
    /// By powers of the coordinate itself.
    poly: Rc<[Poly]>,
    low: Rat,
    high: Rat,
    /// The sign at the lower end.
    start: Ordering,
}

impl Root {
    /// The factors of the powers of the coordinate.
    pub(super) fn poly(&self) -> &[Poly] {
        &self.poly
    }
}

#[derive(Clone, Debug)]
pub(super) enum Point {
    Number(Rat),
    Root(Root),
}

impl Point {
    /// An interval it is inside, or the number.
    fn ends(&self) -> (&Rat, &Rat) {
        match self {
            Self::Number(x) => (x, x),
            Self::Root(r) => (&r.low, &r.high),
        }
    }

    pub(super) fn number(&self) -> Option<&Rat> {
        match self {
            Self::Number(x) => Some(x),
            Self::Root(_) => None,
        }
    }
}

#[derive(Clone, Default, Debug)]
pub(super) struct Place {
    pub(super) points: Vec<Point>,
}

fn half(low: &Rat, high: &Rat) -> Rat {
    low.add(high).mul(&Rat::new(Int::ONE, Int::from(2)))
}

/// The value of powers with these factors, times a positive number.
fn value_at(all: &[Poly], x: &Rat) -> Poly {
    let mut sum = Poly::ZERO;
    let mut scale = Int::ONE;
    for p in all.iter().rev() {
        sum = sum.scaled(x.num()).add(&p.scaled(&scale));
        scale = scale.mul(x.den());
    }
    sum
}

fn flip(o: Ordering, times: bool) -> Ordering {
    if times { o.reverse() } else { o }
}

impl Place {
    /// `p` with the coordinates that are fractions in it, times a positive number.
    pub(super) fn put_in(&self, p: &Poly, budget: &mut Budget<'_>) -> Result<Poly, Stop> {
        budget.charge(p.size())?;
        Ok(self.fill(p).0)
    }

    fn fill(&self, p: &Poly) -> (Poly, Int) {
        let Poly::Powers(v, all) = p else {
            return (p.clone(), Int::ONE);
        };
        let parts: Vec<(Poly, Int)> = all.iter().map(|p| self.fill(p)).collect();
        let mut den = Int::ONE;
        for (_, d) in &parts {
            if !d.is_one() {
                den = den.mul(&d.exact(&den.gcd(d)));
            }
        }
        let scaled = |(p, d): (Poly, Int)| {
            if d == den {
                p
            } else {
                p.scaled(&den.exact(&d))
            }
        };
        let all: Vec<Poly> = parts.into_iter().map(scaled).collect();
        match self.points.get(*v as usize) {
            Some(Point::Number(x)) => {
                let sum = value_at(&all, x);
                for _ in 1..all.len() {
                    den = den.mul(x.den());
                }
                (sum, den)
            }
            _ => (Poly::new(*v, all), den),
        }
    }

    /// An interval with the value of a polynomial, whose variables are zeros.
    fn range(&self, p: &Poly, budget: &mut Budget<'_>) -> Result<(Rat, Rat), Stop> {
        let Poly::Powers(v, all) = p else {
            let k = Rat::from(p.constant().expect("a constant").clone());
            return Ok((k.clone(), k));
        };
        let (low, high) = self.points[*v as usize].ends();
        budget.charge(all.len() * (low.bits() + high.bits()) as usize / 16 + 1)?;
        let mut sum = (Rat::ZERO, Rat::ZERO);
        for p in all.iter().rev() {
            let ends = [
                sum.0.mul(low),
                sum.0.mul(high),
                sum.1.mul(low),
                sum.1.mul(high),
            ];
            let (k, l) = self.range(p, budget)?;
            let (least, most) = (ends.iter().min(), ends.iter().max());
            sum = (
                least.expect("four ends").add(&k),
                most.expect("four ends").add(&l),
            );
        }
        Ok(sum)
    }

    /// Halves the interval of a zero after the coordinates. If it is the middle, says so.
    fn halve(&mut self, r: &mut Root, budget: &mut Budget<'_>) -> Result<Option<Rat>, Stop> {
        let middle = half(&r.low, &r.high);
        match self.sign_of(&value_at(&r.poly, &middle), budget)? {
            Ordering::Equal => return Ok(Some(middle)),
            o if o == r.start => r.low = middle,
            _ => r.high = middle,
        }
        Ok(None)
    }

    pub(super) fn sharpen(&mut self, x: &mut Point, budget: &mut Budget<'_>) -> Result<(), Stop> {
        if let Point::Root(r) = x
            && let Some(middle) = self.halve(r, budget)?
        {
            *x = Point::Number(middle);
        }
        Ok(())
    }

    /// Halves the interval of a coordinate.
    fn sharpen_own(&mut self, v: u32, budget: &mut Budget<'_>) -> Result<(), Stop> {
        let x = std::mem::replace(&mut self.points[v as usize], Point::Number(Rat::ZERO));
        let mut x = x;
        let done = self.sharpen(&mut x, budget);
        self.points[v as usize] = x;
        done
    }

    /// The sign of a polynomial in the coordinates.
    pub(super) fn sign(&mut self, p: &Poly, budget: &mut Budget<'_>) -> Result<Ordering, Stop> {
        let p = self.put_in(p, budget)?;
        self.sign_of(&p, budget)
    }

    fn sign_of(&mut self, p: &Poly, budget: &mut Budget<'_>) -> Result<Ordering, Stop> {
        if let Some(k) = p.constant() {
            return Ok(k.sign());
        }
        let mut p = self.put_in(p, budget)?;
        let mut vars = Vec::new();
        p.variables(&mut vars);
        vars.sort_unstable();
        vars.dedup();
        for tries in 0.. {
            if let Some(k) = p.constant() {
                return Ok(k.sign());
            }
            let (low, high) = self.range(&p, budget)?;
            if !low.is_negative() && !low.is_zero() {
                return Ok(Ordering::Greater);
            }
            if high.is_negative() {
                return Ok(Ordering::Less);
            }
            if tries == HALVINGS && self.vanishes(&p, budget)? {
                return Ok(Ordering::Equal);
            }
            // (Each further try costs more, and gets as much closer.)
            for _ in 0..=tries / 4 {
                for &v in &vars {
                    self.sharpen_own(v, budget)?;
                }
            }
            p = self.put_in(&p, budget)?;
        }
        unreachable!("a number other than zero has a sign")
    }

    /// Takes away the highest powers whose factor is zero here.
    fn trim(&mut self, all: &mut Vec<Poly>, budget: &mut Budget<'_>) -> Result<(), Stop> {
        while let Some(p) = all.last()
            && self.sign_of(p, budget)?.is_eq()
        {
            all.pop();
        }
        Ok(())
    }

    /// Smaller factors in the same proportions. The highest one is not zero here, so what
    /// divides all of them is not either.
    fn smaller(&self, all: Vec<Poly>, budget: &mut Budget<'_>) -> Result<Vec<Poly>, Stop> {
        let shared = content(&all, budget)?;
        without(&all, &shared, budget)
    }

    /// The greatest common divisor of two polynomials with a variable more, both trimmed.
    fn common(
        &mut self,
        mut a: Vec<Poly>,
        mut b: Vec<Poly>,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<Poly>, Stop> {
        if a.iter().chain(&b).all(|p| p.constant().is_some()) {
            if clearly_apart(&a, &b) {
                return Ok(vec![Poly::ONE]);
            }
            let last = subresultants(&a, &b, budget)?.1;
            return self.smaller(last, budget);
        }
        if a.len() < b.len() {
            std::mem::swap(&mut a, &mut b);
        }
        while b.len() > 1 {
            let mut rest = remainder(&a, &b, budget)?;
            self.trim(&mut rest, budget)?;
            a = b;
            b = self.smaller(rest, budget)?;
        }
        Ok(if b.is_empty() { a } else { b })
    }

    /// Whether a polynomial is zero here, decided without intervals.
    fn vanishes(&mut self, p: &Poly, budget: &mut Budget<'_>) -> Result<bool, Stop> {
        let Poly::Powers(v, all) = p else {
            return Ok(p.is_zero());
        };
        let Point::Root(root) = &self.points[*v as usize] else {
            return Ok(self.sign(p, budget)?.is_eq());
        };
        let own = root.poly.to_vec();
        let mut all = all.to_vec();
        self.trim(&mut all, budget)?;
        if all.len() >= own.len() {
            all = remainder(&all, &own, budget)?;
            self.trim(&mut all, budget)?;
        }
        if all.len() < 2 {
            return Ok(all.is_empty());
        }
        let shared = self.common(own.clone(), all, budget)?;
        if shared.len() < 2 {
            return Ok(false);
        }
        // The coordinate is a zero of one of the two parts of its polynomial.
        let Point::Root(root) = &self.points[*v as usize] else {
            return Ok(self.sign(p, budget)?.is_eq());
        };
        let (low, high) = (root.low.clone(), root.high.clone());
        let mut start = self.sign_of(&value_at(&shared, &low), budget)?;
        let inside = start != self.sign_of(&value_at(&shared, &high), budget)?;
        let part = if inside {
            shared
        } else {
            let other = quotient(&own, &shared, budget)?;
            let other = self.smaller(other, budget)?;
            start = self.sign_of(&value_at(&other, &low), budget)?;
            other
        };
        if let Point::Root(root) = &mut self.points[*v as usize] {
            // (Its interval can have become smaller meanwhile, which leaves this sign.)
            root.poly = part.into();
            root.start = start;
        }
        Ok(inside)
    }

    /// The zeros of a polynomial with one variable more than there are coordinates, in order.
    /// `None` if it is zero whatever that is.
    pub(super) fn roots(
        &mut self,
        p: &Poly,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Point>>, Stop> {
        let v = self.points.len() as u32;
        let mut all = self.put_in(p, budget)?.powers(v).to_vec();
        self.trim(&mut all, budget)?;
        if all.is_empty() {
            return Ok(None);
        }
        if all.len() < 2 {
            return Ok(Some(Vec::new()));
        }
        all = self.smaller(all, budget)?;
        if all.len() > 2 {
            let mut change = derived(&all);
            self.trim(&mut change, budget)?;
            let again = self.common(all.clone(), change, budget)?;
            if again.len() > 1 {
                all = quotient(&all, &again, budget)?;
                all = self.smaller(all, budget)?;
            }
        }
        self.isolate(&all, budget).map(Some)
    }

    /// A power of two that no zero is as large as.
    fn reach(&mut self, all: &[Poly], budget: &mut Budget<'_>) -> Result<Int, Stop> {
        let (lead, rest) = all.split_last().expect("not zero");
        let bits = |x: &Rat| i64::from(x.num().bits()) - i64::from(x.den().bits());
        let lead = self.put_in(lead, budget)?;
        // (The sign brought the interval away from zero.)
        self.sign_of(&lead, budget)?;
        let least = loop {
            let lead = self.put_in(&lead, budget)?;
            let (low, high) = self.range(&lead, budget)?;
            if low.sign() == high.sign() && !low.is_zero() {
                break bits(&low.abs().min(high.abs())) - 1;
            }
            self.sign_of(&lead, budget)?;
        };
        // Lagrange: twice the greatest |a[n-i] / a[n]|^(1/i).
        let mut most = 0;
        for (i, p) in (1..).zip(rest.iter().rev()) {
            if p.is_zero() {
                continue;
            }
            let p = self.put_in(p, budget)?;
            let (low, high) = self.range(&p, budget)?;
            let size = low.abs().max(high.abs());
            if !size.is_zero() {
                most = most.max((bits(&size) + 1 - least).div_euclid(i) + 1);
            }
        }
        Ok(Int::power_of_two(most as u32 + 1))
    }

    /// The zeros of a polynomial that has none twice, by Descartes' rule of signs.
    fn isolate(&mut self, all: &[Poly], budget: &mut Budget<'_>) -> Result<Vec<Point>, Stop> {
        let whole = all.iter().all(|p| p.constant().is_some());
        if let ([p, q], true) = (all, whole) {
            let of = |p: &Poly| p.constant().expect("a constant").clone();
            let x = Rat::new(of(p).neg(), of(q));
            return Ok(vec![Point::Number(x)]);
        }
        let reach = self.reach(all, budget)?;
        let mut exact: Vec<Rat> = Vec::new();
        let mut open: Vec<(Rat, Rat)> = Vec::new();
        let mut all = all.to_vec();
        if self.sign_of(&all[0], budget)?.is_eq() {
            exact.push(Rat::ZERO);
            all.remove(0);
        }
        for negative in [true, false] {
            // As a polynomial with its zeros of this sign between zero and one.
            let mut scale = Int::ONE;
            let mut unit = Vec::with_capacity(all.len());
            for (i, p) in all.iter().enumerate() {
                let k = if negative && i % 2 == 1 {
                    scale.neg()
                } else {
                    scale.clone()
                };
                unit.push(p.scaled(&k));
                scale = scale.mul(&reach);
            }
            let mut stack = vec![(unit, Rat::ZERO, Rat::from(reach.clone()))];
            while let Some((mut p, low, width)) = stack.pop() {
                budget.charge(p.len() * p.iter().map(Poly::size).sum::<usize>() + 1)?;
                if self.sign_of(&p[0], budget)?.is_eq() {
                    // A zero at the lower end, met as the middle of an interval.
                    exact.push(if negative { low.neg() } else { low.clone() });
                    p.remove(0);
                }
                let count = self.changes(&p, budget)?;
                if count == 1 {
                    let high = low.add(&width);
                    open.push(if negative {
                        (high.neg(), low.neg())
                    } else {
                        (low.clone(), high)
                    });
                }
                if count < 2 {
                    continue;
                }
                // The lower half, and from there the upper one.
                let mut scale = Int::ONE;
                for x in p.iter_mut().rev() {
                    *x = x.scaled(&scale);
                    scale = scale.mul(&Int::from(2));
                }
                let mut upper = p.clone();
                shift(&mut upper);
                let width = width.mul(&Rat::new(Int::ONE, Int::from(2)));
                stack.push((upper, low.add(&width), width.clone()));
                stack.push((p, low, width));
            }
        }
        // What the exact ones are zeros of would be zero at some of the ends.
        for x in &exact {
            let line = [Poly::from(x.num().neg()), Poly::from(x.den().clone())];
            if !x.is_zero() || all[0].is_zero() {
                let rest = quotient(&all, &line, budget)?;
                all = self.smaller(rest, budget)?;
            }
        }
        let poly: Rc<[Poly]> = all.into();
        let mut out: Vec<Point> = exact.into_iter().map(Point::Number).collect();
        for (low, high) in open {
            let start = self.sign_of(&value_at(&poly, &low), budget)?;
            let mut root = Root {
                poly: poly.clone(),
                low,
                high,
                start,
            };
            let found = if whole {
                self.as_fraction(&mut root, budget)?
            } else {
                None
            };
            out.push(found.map_or(Point::Root(root), Point::Number));
        }
        out.sort_by(|a, b| a.ends().cmp(&b.ends()));
        Ok(out)
    }

    /// The zero of a polynomial with whole factors if it is a fraction: its denominator divides
    /// the highest one.
    fn as_fraction(&mut self, r: &mut Root, budget: &mut Budget<'_>) -> Result<Option<Rat>, Stop> {
        let lead = r.poly.last().and_then(Poly::constant).expect("a number");
        if r.poly.len() == 2 {
            let first = r.poly[0].constant().expect("a number");
            return Ok(Some(Rat::new(first.neg(), lead.clone())));
        }
        if lead.bits() > LONG_FACTOR {
            return Ok(None);
        }
        let by = Rat::from(lead.abs());
        while r.high.sub(&r.low).mul(&by) >= Rat::ONE {
            if let Some(x) = self.halve(r, budget)? {
                return Ok(Some(x));
            }
        }
        let x = Rat::from(r.high.mul(&by).ceil().sub(&Int::ONE)).div(&by);
        let inside = r.low < x && value_at(&r.poly, &x).is_zero();
        Ok(inside.then_some(x))
    }

    /// How many zeros a polynomial has between zero and one at most, and the parity of that.
    fn changes(&mut self, all: &[Poly], budget: &mut Budget<'_>) -> Result<usize, Stop> {
        let mut p: Vec<Poly> = all.iter().rev().cloned().collect();
        shift(&mut p);
        let (mut count, mut last) = (0, Ordering::Equal);
        for x in &p {
            let o = self.sign_of(x, budget)?;
            if o.is_ne() {
                count += usize::from(last == o.reverse());
                last = o;
                if count > 1 {
                    break;
                }
            }
        }
        Ok(count)
    }

    /// The order of two points after the coordinates.
    pub(super) fn compare(
        &mut self,
        a: &mut Point,
        b: &mut Point,
        budget: &mut Budget<'_>,
    ) -> Result<Ordering, Stop> {
        for tries in 0.. {
            let ((low, high), (least, most)) = (a.ends(), b.ends());
            if let (Point::Number(x), Point::Number(y)) = (&*a, &*b) {
                return Ok(x.cmp(y));
            }
            // (A zero is strictly inside of its interval.)
            if high <= least {
                return Ok(Ordering::Less);
            }
            if most <= low {
                return Ok(Ordering::Greater);
            }
            let (x, r, turned) = match (&mut *a, &mut *b) {
                (Point::Number(x), Point::Root(r)) => (x.clone(), r, false),
                (Point::Root(r), Point::Number(x)) => (x.clone(), r, true),
                (Point::Root(x), Point::Root(y)) => {
                    if tries == HALVINGS && self.same_root(x, y, budget)? {
                        return Ok(Ordering::Equal);
                    }
                    self.sharpen(a, budget)?;
                    self.sharpen(b, budget)?;
                    continue;
                }
                _ => unreachable!("two numbers"),
            };
            let o = self.sign_of(&value_at(&r.poly, &x), budget)?;
            if o.is_eq() {
                (*a, *b) = (Point::Number(x.clone()), Point::Number(x));
                return Ok(Ordering::Equal);
            }
            let below = o == r.start;
            if below {
                r.low = x;
            } else {
                r.high = x;
            }
            return Ok(flip(Ordering::Greater, below != turned));
        }
        unreachable!("different points have an order")
    }

    /// Whether two zeros whose intervals overlap are the same.
    fn same_root(
        &mut self,
        a: &mut Root,
        b: &mut Root,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Stop> {
        if !Rc::ptr_eq(&a.poly, &b.poly) {
            let shared = self.common(a.poly.to_vec(), b.poly.to_vec(), budget)?;
            if shared.len() < 2 {
                return Ok(false);
            }
            let low = a.low.clone().max(b.low.clone());
            let high = a.high.clone().min(b.high.clone());
            let start = self.sign_of(&value_at(&shared, &low), budget)?;
            if start == self.sign_of(&value_at(&shared, &high), budget)? {
                return Ok(false);
            }
            *a = Root {
                poly: shared.into(),
                low,
                high,
                start,
            };
            *b = a.clone();
        }
        Ok(true)
    }

    /// A simple number between two points, the first of which is less: `near` if that is.
    /// `None` stands for no end.
    pub(super) fn between(
        &mut self,
        low: Option<&mut Point>,
        high: Option<&mut Point>,
        near: Option<&Rat>,
        budget: &mut Budget<'_>,
    ) -> Result<Rat, Stop> {
        let (mut low, mut high) = (low, high);
        if let Some(x) = near {
            let mut x = Point::Number(x.clone());
            let above = match &mut low {
                Some(low) => self.compare(low, &mut x, budget)?.is_lt(),
                None => true,
            };
            let below = above
                && match &mut high {
                    Some(high) => self.compare(&mut x, high, budget)?.is_lt(),
                    None => true,
                };
            if below && let Point::Number(x) = x {
                return Ok(x);
            }
        }
        loop {
            let least = low.as_ref().map(|p| p.ends().1);
            let most = high.as_ref().map(|p| p.ends().0);
            match (least, most) {
                (Some(a), Some(b)) if a >= b => {}
                _ => return Ok(simple(least, most)),
            }
            for p in [&mut low, &mut high].into_iter().flatten() {
                self.sharpen(p, budget)?;
            }
        }
    }
}

/// `p(x + 1)`
fn shift(p: &mut [Poly]) {
    for i in 0..p.len().saturating_sub(1) {
        for j in (i..p.len() - 1).rev() {
            p[j] = p[j].add(&p[j + 1]);
        }
    }
}

/// A number with a small denominator strictly between two others.
pub(super) fn simple(low: Option<&Rat>, high: Option<&Rat>) -> Rat {
    let zero = Rat::ZERO;
    if low.is_none_or(|l| *l < zero) && high.is_none_or(|h| *h > zero) {
        return zero;
    }
    if high.is_some_and(|h| *h <= zero) {
        let turned = |x: Option<&Rat>| x.map(Rat::neg);
        return simple(turned(high).as_ref(), turned(low).as_ref()).neg();
    }
    let mut low = low.expect("a bound of this sign").clone();
    let mut high = high.cloned();
    // The digits of a continued fraction, as far as both agree.
    let mut digits: Vec<Rat> = Vec::new();
    let mut out = loop {
        let whole = Rat::from(low.floor());
        let next = whole.add(&Rat::ONE);
        if high.as_ref().is_none_or(|h| next < *h) {
            break next;
        }
        let (from, to) = (low.sub(&whole), high.expect("a bound").sub(&whole));
        digits.push(whole);
        low = to.recip();
        high = (!from.is_zero()).then(|| from.recip());
    };
    for d in digits.iter().rev() {
        out = d.add(&out.recip());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn poly(v: u32, all: &[i64]) -> Poly {
        Poly::new(v, all.iter().map(|&k| Poly::from(Int::from(k))).collect())
    }

    fn rat(a: i64, b: i64) -> Rat {
        Rat::new(a.into(), b.into())
    }

    #[test]
    fn simple_numbers_lie_between() {
        for a in -30..30 {
            for b in a + 1..31 {
                let (low, high) = (rat(a, 7), rat(b, 7));
                let x = simple(Some(&low), Some(&high));
                assert!(low < x && x < high, "{low:?} {x:?} {high:?}");
                assert!(x.den().small().unwrap() <= 7 + 7);
            }
        }
    }

    #[test]
    fn zeros_are_found_and_told_apart() {
        let b = &mut Budget::unlimited();
        let mut place = Place::default();
        // (x - 1)(x + 2)(3x - 1)(x^2 - 2)^2 x
        let mut p = Poly::variable(0);
        for f in [&[-1, 1][..], &[2, 1], &[-1, 3], &[-2, 0, 1], &[-2, 0, 1]] {
            p = p.mul(&poly(0, f), b).unwrap();
        }
        let mut roots = place.roots(&p, b).unwrap().unwrap();
        let shown: Vec<Option<&Rat>> = roots.iter().map(Point::number).collect();
        let (one, third) = (rat(1, 1), rat(1, 3));
        let zero = Rat::ZERO;
        let two = rat(-2, 1);
        assert_eq!(
            shown,
            [
                Some(&two),
                None,
                Some(&zero),
                Some(&third),
                Some(&one),
                None
            ]
        );
        // The root of two is one of x^4 - 4 as well, and the other zeros of both are apart.
        let mut others = place
            .roots(&poly(0, &[-4, 0, 0, 0, 1]), b)
            .unwrap()
            .unwrap();
        assert_eq!(others.len(), 2);
        assert!(
            place
                .compare(&mut roots[5], &mut others[1], b)
                .unwrap()
                .is_eq()
        );
        assert!(
            place
                .compare(&mut roots[1], &mut others[1], b)
                .unwrap()
                .is_lt()
        );
        assert!(
            place
                .compare(&mut others[0], &mut roots[1], b)
                .unwrap()
                .is_eq()
        );
        // With x the root of two: y^2 = x + 1, and (y^2 - x - 1)^2 + (x^2 - 2) is as good.
        place.points.push(roots[5].clone());
        let x = Poly::variable(0);
        let square = Poly::new(1, vec![x.add(&Poly::ONE).neg(), Poly::ZERO, Poly::ONE]);
        let mut ys = place.roots(&square, b).unwrap().unwrap();
        assert_eq!(ys.len(), 2);
        let twice = square.mul(&square, b).unwrap().add(&poly(0, &[-2, 0, 1]));
        let mut same = place.roots(&twice, b).unwrap().unwrap();
        assert_eq!(same.len(), 2);
        assert!(place.compare(&mut ys[1], &mut same[1], b).unwrap().is_eq());
        place.points.push(ys[1].clone());
        // y^4 = x^2 + 2x + 1 = 2x + 3, so y^4 - 2x - 3 is zero, and one more is not.
        let zero = Poly::new(
            1,
            vec![
                poly(0, &[-3, -2]),
                Poly::ZERO,
                Poly::ZERO,
                Poly::ZERO,
                Poly::ONE,
            ],
        );
        assert!(place.sign(&zero, b).unwrap().is_eq());
        assert!(place.sign(&zero.add(&Poly::ONE), b).unwrap().is_gt());
        assert!(place.sign(&zero.sub(&Poly::ONE), b).unwrap().is_lt());
        // x * z^2 + (x^2 - 2) * z^3 - x: a cubic only elsewhere.
        let z = Poly::new(
            2,
            vec![x.neg(), Poly::ZERO, x.clone(), poly(0, &[-2, 0, 1])],
        );
        let zs = place.roots(&z, b).unwrap().unwrap();
        assert_eq!(zs.len(), 2);
        assert!(place.roots(&poly(0, &[-2, 0, 1]), b).unwrap().is_none());
    }
}
