//! Decides whether polynomials can have given signs together, by covering space with cells
//! where some of them have others.
//!
//! The variables get values in turn. The constraints that are about nothing else exclude
//! intervals of the next one. If those leave a gap, a number from it is the next value. If not,
//! the last value was wrong, and so are all around it for which the same intervals still cover
//! everything: an interval as well, whose ends are zeros of polynomials without the covered
//! variable. (Ábrahám, Davenport, England and Kremer, Deciding the consistency of non-linear
//! real arithmetic constraints with a conflict driven search using cylindrical algebraic
//! coverings, 2021.)
//!
//! What makes the intervals still cover is that the zeros which bound them stay zeros and keep
//! their order. The number of zeros of a polynomial, and of those two have in common, cannot
//! change as long as its highest factor and the first subresultant that is not zero keep their
//! sign, and all those before stay zero (Collins). That is asked for all of these polynomials,
//! and never more of any than its sign.

use super::big::Rat;
use super::place::{Place, Point};
use super::poly::{Poly, derived, simpler, subresultants};
use super::{Budget, Stop};
use crate::hash::IdSet;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::rc::Rc;

/// What a polynomial has to be.
#[derive(Clone, Debug)]
pub(super) struct Constraint {
    pub(super) poly: Poly,
    /// Whether it may be negative, zero, and positive.
    pub(super) signs: [bool; 3],
    pub(super) name: u32,
}

impl Constraint {
    fn allows(&self, sign: Ordering) -> bool {
        self.signs[(sign as i8 + 1) as usize]
    }
}

pub(super) enum Outcome {
    /// Values for the variables, in order.
    Point(Place),
    /// Constraints that contradict each other.
    Conflict(Vec<u32>),
}

/// The end of an interval, a zero of this polynomial.
#[derive(Clone, Debug)]
struct End {
    at: Point,
    /// Whether the interval has it.
    closed: bool,
    poly: Poly,
}

/// A polynomial whose zeros matter to an interval, with where it has some.
#[derive(Clone, Debug)]
struct Part {
    poly: Poly,
    before: bool,
    inside: bool,
    after: bool,
}

/// Values of a variable that are excluded together with the ones before, and what has to stay
/// as it is for that.
#[derive(Clone, Debug)]
struct Interval {
    low: Option<End>,
    high: Option<End>,
    parts: Vec<Part>,
    /// Polynomials without the variable.
    below: Vec<Poly>,
    names: Rc<[u32]>,
}

enum Gap {
    /// Intervals that cover everything, each reaching into the next.
    None(Vec<usize>),
    /// Between the end of an interval and the start of another.
    Between(Option<usize>, Option<usize>),
}

/// Different polynomials, free of common and repeated factors as far as is easy to tell.
#[derive(Default)]
struct Bag(Vec<Poly>);

pub(super) struct Cells<'b, 'w> {
    budget: &'b mut Budget<'w>,
    factors: HashMap<Poly, Rc<[Poly]>>,
    /// Subresultants by pairs of polynomials in the same last variable.
    shared: HashMap<(Poly, Poly), Rc<[Poly]>>,
}

impl<'b, 'w> Cells<'b, 'w> {
    pub(super) fn new(budget: &'b mut Budget<'w>) -> Self {
        Self {
            budget,
            factors: HashMap::new(),
            shared: HashMap::new(),
        }
    }

    /// Looks for values of `near.len()` variables. Those in `near` are taken where nothing
    /// speaks against them.
    pub(super) fn decide(
        &mut self,
        all: &[Constraint],
        near: &[Option<Rat>],
    ) -> Result<Outcome, Stop> {
        let mut by_variable: Vec<Vec<&Constraint>> = vec![Vec::new(); near.len()];
        for c in all {
            match (c.poly.last(), c.poly.constant()) {
                (Some(v), _) => by_variable[v as usize].push(c),
                (None, Some(k)) if !c.allows(k.sign()) => {
                    return Ok(Outcome::Conflict(vec![c.name]));
                }
                _ => {}
            }
        }
        let mut place = Place::default();
        if near.is_empty() {
            return Ok(Outcome::Point(place));
        }
        let mut stack = vec![self.excluded(&mut place, &by_variable[0])?];
        loop {
            self.budget.charge(1)?;
            let own = stack.last_mut().expect("a variable");
            match self.gap(&mut place, own)? {
                Gap::Between(low, high) => {
                    let v = place.points.len();
                    let x = self.inside(&mut place, own, low, high, near[v].as_ref())?;
                    place.points.push(x);
                    if v + 1 == near.len() {
                        return Ok(Outcome::Point(place));
                    }
                    stack.push(self.excluded(&mut place, &by_variable[v + 1])?);
                }
                Gap::None(cover) => {
                    let all = stack.pop().expect("a variable");
                    let cover: Vec<Interval> = pick(all, &cover);
                    let mut names: IdSet<u32> = IdSet::default();
                    names.extend(cover.iter().flat_map(|i| i.names.iter().copied()));
                    let mut names: Vec<u32> = names.into_iter().collect();
                    names.sort_unstable();
                    let Some(own) = stack.last_mut() else {
                        return Ok(Outcome::Conflict(names));
                    };
                    let polys = self.projection(&mut place, &cover)?;
                    let x = place.points.pop().expect("a value");
                    let around = self.around(&mut place, x, polys)?;
                    own.push(Interval {
                        names: names.into(),
                        ..around
                    });
                }
            }
        }
    }

    /// Signs of polynomials in the first `keep` coordinates that those of the place have, and
    /// that are enough for values of the others to exist with all of `polys` having the signs
    /// they have now.
    pub(super) fn surround(
        &mut self,
        place: &mut Place,
        polys: &[Poly],
        keep: usize,
    ) -> Result<Vec<(Poly, Ordering)>, Stop> {
        let mut now = Bag::default();
        for p in polys {
            self.keep(p, &mut now)?;
        }
        let mut now = now.0;
        let mut out = Vec::new();
        while let Some(x) = place.points.pop() {
            let v = place.points.len();
            let mut cell = self.around(place, x.clone(), now.clone())?;
            if v >= keep {
                now = self.projection(place, &[cell])?;
                continue;
            }
            // The signs of a polynomial and its derivatives tell where between its zeros a
            // number is (Thom's lemma). From degree four on that needs the zeros of all of them
            // to keep their order. (Of three zeros the last comes after that of the second
            // derivative, and the first before it.)
            let mut ends: Vec<Poly> = Vec::new();
            for end in [&cell.low, &cell.high].into_iter().flatten() {
                if !ends.contains(&end.poly) {
                    ends.push(end.poly.clone());
                }
            }
            let mut families = Vec::with_capacity(ends.len());
            let mut own = Bag(now);
            let mut more = Vec::new();
            for p in &ends {
                let n = self.degree(place, p, None)?;
                let mut family = vec![Poly::new(v as u32, p.powers(v as u32)[..n].to_vec())];
                while let Some(last) = family.last()
                    && last.powers(v as u32).len() > 2
                {
                    let next = last.derivative();
                    family.push(next);
                }
                if n > 4 {
                    let mut all = Bag::default();
                    for p in &family {
                        self.keep(p, &mut all)?;
                        self.keep(p, &mut own)?;
                    }
                    all.0.retain(|p| p.last() == Some(v as u32));
                    more.push(all.0);
                }
                families.push(family);
            }
            if !more.is_empty() {
                cell = self.around(place, x.clone(), own.0)?;
            }
            let mut next = Bag(self.projection(place, &[cell])?);
            for all in &more {
                for (i, p) in all.iter().enumerate() {
                    for q in &all[..i] {
                        self.apart(place, p, q, &mut next)?;
                    }
                }
            }
            place.points.push(x);
            for family in families {
                let n = family[0].powers(v as u32).len();
                let mut signs = Vec::with_capacity(family.len());
                for p in &family {
                    signs.push(place.sign(p, self.budget)?);
                }
                // Between its two zeros a square is on the other side than far out.
                if n == 3 {
                    let lead = &family[0].powers(v as u32)[2];
                    if signs[0] == place.sign(lead, self.budget)?.reverse() {
                        signs.truncate(1);
                    }
                }
                out.extend(family.into_iter().zip(signs));
            }
            place.points.pop();
            now = next.0;
        }
        Ok(out)
    }

    /// The polynomials whose signs decide that around these values the last variable is
    /// covered as it is here.
    fn projection(&mut self, place: &mut Place, cover: &[Interval]) -> Result<Vec<Poly>, Stop> {
        let mut out = Bag::default();
        for i in cover {
            for p in &i.below {
                self.keep(p, &mut out)?;
            }
            for part in &i.parts {
                self.delineate(place, &part.poly, &mut out)?;
            }
            // Its ends stay apart: else it could vanish and come back as another one.
            if let (Some(low), Some(high)) = (&i.low, &i.high) {
                self.apart(place, &low.poly, &high.poly, &mut out)?;
            }
            for part in &i.parts {
                if let Some(low) = &i.low
                    && (part.before || part.inside)
                {
                    self.apart(place, &part.poly, &low.poly, &mut out)?;
                }
                if let Some(high) = &i.high
                    && (part.after || part.inside)
                {
                    self.apart(place, &part.poly, &high.poly, &mut out)?;
                }
            }
            let inside: Vec<&Poly> =
                (i.parts.iter().filter(|p| p.inside).map(|p| &p.poly)).collect();
            for (k, p) in inside.iter().enumerate() {
                for q in &inside[..k] {
                    self.apart(place, p, q, &mut out)?;
                }
            }
        }
        for pair in cover.windows(2) {
            if let (Some(high), Some(low)) = (&pair[0].high, &pair[1].low) {
                self.apart(place, &high.poly, &low.poly, &mut out)?;
            }
        }
        Ok(out.0)
    }

    /// The factors of a polynomial.
    fn factors(&mut self, p: &Poly) -> Result<Rc<[Poly]>, Stop> {
        if let Some(found) = self.factors.get(p) {
            return Ok(found.clone());
        }
        let found: Rc<[Poly]> = p.factors(self.budget)?.into();
        self.factors.insert(p.clone(), found.clone());
        Ok(found)
    }

    /// Notes that the sign of a polynomial matters.
    fn keep(&mut self, p: &Poly, out: &mut Bag) -> Result<(), Stop> {
        for f in self.factors(p)?.iter() {
            if !out.0.contains(f) {
                out.0.push(f.clone());
            }
        }
        Ok(())
    }

    /// The powers of a polynomial that count here, those with a factor other than zero at the
    /// top. That these stay the ones is noted.
    fn degree(
        &mut self,
        place: &mut Place,
        p: &Poly,
        out: Option<&mut Bag>,
    ) -> Result<usize, Stop> {
        let all = p.powers(place.points.len() as u32);
        let mut n = all.len();
        let mut out = out;
        while n > 0 {
            let lead = &all[n - 1];
            if let Some(out) = &mut out {
                self.keep(lead, out)?;
            }
            if place.sign(lead, self.budget)?.is_ne() {
                break;
            }
            n -= 1;
        }
        Ok(n)
    }

    /// What has to stay for a polynomial to have as many zeros as here.
    fn delineate(&mut self, place: &mut Place, p: &Poly, out: &mut Bag) -> Result<(), Stop> {
        let n = self.degree(place, p, Some(out))?;
        if n < 3 {
            return Ok(());
        }
        let v = place.points.len() as u32;
        let all = &p.powers(v)[..n];
        self.zeros_shared(place, all, &derived(all), out)
    }

    /// What has to stay for the zeros of two polynomials to keep their order.
    fn apart(&mut self, place: &mut Place, p: &Poly, q: &Poly, out: &mut Bag) -> Result<(), Stop> {
        if p == q {
            return Ok(());
        }
        let (n, m) = (self.degree(place, p, None)?, self.degree(place, q, None)?);
        if n < 2 || m < 2 {
            return Ok(());
        }
        let v = place.points.len() as u32;
        self.zeros_shared(place, &p.powers(v)[..n], &q.powers(v)[..m], out)
    }

    /// What has to stay for two polynomials to have as many zeros in common.
    fn zeros_shared(
        &mut self,
        place: &mut Place,
        p: &[Poly],
        q: &[Poly],
        out: &mut Bag,
    ) -> Result<(), Stop> {
        let v = place.points.len() as u32;
        let key = (Poly::new(v, p.to_vec()), Poly::new(v, q.to_vec()));
        let all = match self.shared.get(&key) {
            Some(all) => all.clone(),
            None => {
                let all: Rc<[Poly]> = subresultants(p, q, self.budget)?.0.into();
                self.shared.insert(key, all.clone());
                all
            }
        };
        for x in all.iter().filter(|x| !x.is_zero()) {
            self.keep(x, out)?;
            if place.sign(x, self.budget)?.is_ne() {
                break;
            }
        }
        Ok(())
    }

    /// The values around `x`, after those of the place, with the same signs of all these.
    fn around(&mut self, place: &mut Place, x: Point, polys: Vec<Poly>) -> Result<Interval, Stop> {
        let v = place.points.len() as u32;
        let (own, below): (Vec<Poly>, Vec<Poly>) =
            polys.into_iter().partition(|p| p.last() == Some(v));
        let mut x = x;
        let mut ends: [Option<End>; 2] = [None, None];
        let mut at: Option<Poly> = None;
        let mut parts = Vec::with_capacity(own.len());
        for poly in own {
            let mut part = Part {
                poly,
                before: false,
                inside: false,
                after: false,
            };
            for mut root in place.roots(&part.poly, self.budget)?.unwrap_or_default() {
                let o = place.compare(&mut root, &mut x, self.budget)?;
                part.before |= o.is_le();
                part.after |= o.is_ge();
                if o.is_eq() {
                    if at.as_ref().is_none_or(|p| simpler(&part.poly, p).is_lt()) {
                        at = Some(part.poly.clone());
                    }
                    continue;
                }
                let end = &mut ends[usize::from(o.is_gt())];
                let nearer = match end {
                    None => true,
                    Some(end) => {
                        let near = place.compare(&mut root, &mut end.at, self.budget)?;
                        // Of the same, the polynomial that is less trouble.
                        near == o.reverse()
                            || near.is_eq() && simpler(&part.poly, &end.poly).is_lt()
                    }
                };
                if nearer {
                    *end = Some(End {
                        at: root,
                        closed: false,
                        poly: part.poly.clone(),
                    });
                }
            }
            parts.push(part);
        }
        if let Some(poly) = at {
            let end = End {
                at: x,
                closed: true,
                poly,
            };
            ends = [Some(end.clone()), Some(end)];
        }
        let [low, high] = ends;
        Ok(Interval {
            low,
            high,
            parts,
            below,
            names: [].into(),
        })
    }

    /// What the constraints on the variable after those of the place exclude.
    fn excluded(&mut self, place: &mut Place, all: &[&Constraint]) -> Result<Vec<Interval>, Stop> {
        let mut out = Vec::new();
        for c in all {
            self.exclude(place, c, &mut out)?;
        }
        Ok(out)
    }

    fn exclude(
        &mut self,
        place: &mut Place,
        c: &Constraint,
        out: &mut Vec<Interval>,
    ) -> Result<(), Stop> {
        let v = place.points.len() as u32;
        let factors = self.factors(&c.poly)?;
        let (own, below): (Vec<&Poly>, Vec<&Poly>) =
            factors.iter().partition(|p| p.last() == Some(v));
        let below: Vec<Poly> = below.into_iter().cloned().collect();
        // The zeros in order, each with the factors that have it.
        let mut zeros: Vec<(Point, Vec<usize>)> = Vec::new();
        for (k, p) in own.iter().enumerate() {
            let mut from = 0;
            for mut root in place.roots(p, self.budget)?.unwrap_or_default() {
                let mut at = zeros.len();
                let mut same = false;
                for (i, z) in zeros.iter_mut().enumerate().skip(from) {
                    let o = place.compare(&mut root, &mut z.0, self.budget)?;
                    if o.is_le() {
                        (at, same) = (i, o.is_eq());
                        break;
                    }
                }
                if same {
                    zeros[at].1.push(k);
                } else {
                    zeros.insert(at, (root, vec![k]));
                }
                from = at + 1;
            }
        }
        // Whether each zero is excluded, and what is between.
        let n = 2 * zeros.len() + 1;
        let mut wrong = Vec::with_capacity(n);
        for i in 0..n {
            let sign = if i % 2 == 1 {
                Ordering::Equal
            } else {
                let (before, after) = zeros.split_at_mut(i / 2);
                let (low, high) = (before.last_mut(), after.first_mut());
                let x = place.between(
                    low.map(|z| &mut z.0),
                    high.map(|z| &mut z.0),
                    None,
                    self.budget,
                )?;
                place.points.push(Point::Number(x));
                let sign = place.sign(&c.poly, self.budget);
                place.points.pop();
                sign?
            };
            wrong.push(!c.allows(sign));
        }
        let mut i = 0;
        while i < n {
            if !wrong[i] {
                i += 1;
                continue;
            }
            let first = i;
            while i < n && wrong[i] {
                i += 1;
            }
            // The zeros at its ends, whether it has them or not.
            let (low, high) = (first.checked_sub(1).map(|k| k / 2), i / 2);
            let end = |z: usize, closed: bool| {
                let (at, of) = &zeros[z];
                let polys = of.iter().map(|&k| own[k]);
                End {
                    at: at.clone(),
                    closed,
                    poly: polys
                        .min_by(|a, b| simpler(a, b))
                        .expect("a factor")
                        .clone(),
                }
            };
            let low = if first % 2 == 1 { Some(first / 2) } else { low };
            let high = if i % 2 == 0 {
                Some(i / 2 - 1)
            } else {
                Some(high).filter(|&h| h < zeros.len())
            };
            let mut parts: Vec<Part> = (own.iter())
                .map(|p| Part {
                    poly: (*p).clone(),
                    before: false,
                    inside: false,
                    after: false,
                })
                .collect();
            for (z, (_, of)) in zeros.iter().enumerate() {
                for &k in of {
                    let part = &mut parts[k];
                    let (before, after) =
                        (low.is_some_and(|l| z <= l), high.is_some_and(|h| z >= h));
                    part.before |= before;
                    part.after |= after;
                    part.inside |= !before && !after;
                }
            }
            out.push(Interval {
                low: low.map(|z| end(z, first % 2 == 1)),
                high: high.map(|z| end(z, i % 2 == 0)),
                parts,
                below: below.clone(),
                names: [c.name].into(),
            });
        }
        Ok(())
    }

    /// The order of two ends.
    fn order(
        &mut self,
        place: &mut Place,
        all: &mut [Interval],
        (i, upper): (usize, bool),
        (j, other): (usize, bool),
    ) -> Result<Ordering, Stop> {
        if (i, upper) == (j, other) {
            return Ok(Ordering::Equal);
        }
        let side = |i: &mut Interval, upper: bool| {
            let end = if upper { &mut i.high } else { &mut i.low };
            let at = &mut end.as_mut().expect("an end").at;
            std::mem::replace(at, Point::Number(Rat::ZERO))
        };
        let (mut a, mut b) = (side(&mut all[i], upper), side(&mut all[j], other));
        let o = place.compare(&mut a, &mut b, self.budget);
        for (k, upper, at) in [(i, upper, a), (j, other, b)] {
            let end = if upper {
                &mut all[k].high
            } else {
                &mut all[k].low
            };
            end.as_mut().expect("an end").at = at;
        }
        o
    }

    /// The first values that no interval has.
    fn gap(&mut self, place: &mut Place, all: &mut [Interval]) -> Result<Gap, Stop> {
        let mut cover: Vec<usize> = Vec::new();
        loop {
            self.budget.charge(all.len())?;
            let reached = cover.last().copied();
            // Of the intervals that begin before the last one ends, the one that goes on
            // furthest.
            let mut best: Option<usize> = None;
            let mut next: Option<usize> = None;
            for i in 0..all.len() {
                if let Some(r) = reached
                    && all[i].low.is_some()
                {
                    let o = self.order(place, all, (i, false), (r, true))?;
                    let closed = |e: &Option<End>| e.as_ref().is_some_and(|e| e.closed);
                    let meets = closed(&all[i].low) || closed(&all[r].high);
                    if o.is_gt() || o.is_eq() && !meets {
                        let first = match next {
                            None => true,
                            Some(n) => self.order(place, all, (i, false), (n, false))?.is_lt(),
                        };
                        if first {
                            next = Some(i);
                        }
                        continue;
                    }
                } else if reached.is_none() && all[i].low.is_some() {
                    let first = match next {
                        None => true,
                        Some(n) => {
                            let o = self.order(place, all, (i, false), (n, false))?;
                            let closed = |i: usize| all[i].low.as_ref().is_some_and(|e| e.closed);
                            o.is_lt() || o.is_eq() && closed(i) && !closed(n)
                        }
                    };
                    if first {
                        next = Some(i);
                    }
                    continue;
                }
                let further = match best.or(reached) {
                    None => true,
                    Some(b) => self.further(place, all, i, b)?,
                };
                if further {
                    best = Some(i);
                }
            }
            match best {
                None => return Ok(Gap::Between(reached, next)),
                Some(i) => {
                    cover.push(i);
                    if all[i].high.is_none() {
                        return Ok(Gap::None(cover));
                    }
                }
            }
        }
    }

    /// Whether one interval goes on further than another.
    fn further(
        &mut self,
        place: &mut Place,
        all: &mut [Interval],
        i: usize,
        j: usize,
    ) -> Result<bool, Stop> {
        if all[j].high.is_none() {
            // Of those without an end, one with fewer polynomials.
            return Ok(all[i].high.is_none() && all[i].parts.len() < all[j].parts.len());
        }
        if all[i].high.is_none() {
            return Ok(true);
        }
        let o = self.order(place, all, (i, true), (j, true))?;
        let closed = |k: usize| all[k].high.as_ref().is_some_and(|e| e.closed);
        Ok(o.is_gt() || o.is_eq() && closed(i) && !closed(j))
    }

    /// A value from a gap.
    fn inside(
        &mut self,
        place: &mut Place,
        all: &mut [Interval],
        low: Option<usize>,
        high: Option<usize>,
        near: Option<&Rat>,
    ) -> Result<Point, Stop> {
        if let (Some(l), Some(h)) = (low, high)
            && self.order(place, all, (l, true), (h, false))?.is_eq()
        {
            let end = all[l].high.as_ref().expect("an end");
            return Ok(end.at.clone());
        }
        let mut low = low.map(|l| all[l].high.as_ref().expect("an end").at.clone());
        let mut high = high.map(|h| all[h].low.as_ref().expect("a start").at.clone());
        let x = place.between(low.as_mut(), high.as_mut(), near, self.budget)?;
        Ok(Point::Number(x))
    }
}

/// The items at these places, in the order of these.
fn pick(all: Vec<Interval>, places: &[usize]) -> Vec<Interval> {
    let mut all: Vec<Option<Interval>> = all.into_iter().map(Some).collect();
    (places.iter())
        .map(|&i| all[i].take().expect("each once"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::super::big::Int;
    use super::*;

    struct Random(u64);

    impl Random {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = (self.0)
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(99);
            (self.0 >> 33) % n
        }

        /// A sum of a few products of variables.
        fn poly(&mut self, vars: u64, budget: &mut Budget<'_>) -> Poly {
            let mut sum = Poly::from(Int::from(self.below(5) as i64 - 2));
            for _ in 0..=self.below(3) {
                let mut p = Poly::from(Int::from(self.below(5) as i64 - 2));
                for _ in 0..=self.below(3) {
                    let x = Poly::variable(self.below(vars) as u32);
                    p = p.mul(&x, budget).unwrap();
                }
                sum = sum.add(&p);
            }
            sum
        }
    }

    const SIGNS: [[bool; 3]; 6] = [
        [true, false, false],
        [true, true, false],
        [false, true, false],
        [false, true, true],
        [false, false, true],
        [true, false, true],
    ];

    /// The sign of a polynomial at whole or half numbers.
    fn sign_at(p: &Poly, at: &[i64], budget: &mut Budget<'_>) -> Ordering {
        let number = |&x: &i64| Point::Number(Rat::new(x.into(), 2.into()));
        let mut place = Place {
            points: at.iter().map(number).collect(),
        };
        place.sign(p, budget).unwrap()
    }

    /// Wherever the signs are that [`Cells::surround`] names, the last variables have values
    /// with the signs of the polynomials they had.
    #[test]
    fn signs_around_a_point_are_enough_for_the_rest_to_exist() {
        let mut r = Random(5);
        let mut budget = Budget::unlimited();
        let (mut others, mut cubics) = (0, 0);
        for turn in 0..1200 {
            let vars = 2 + r.below(2);
            let keep = (1 + r.below(vars)).min(2);
            let mut polys: Vec<Poly> = (0..2 + r.below(2))
                .map(|_| r.poly(vars, &mut budget))
                .collect();
            if keep == 2 {
                // One of degree three, whose zeros move with the first number.
                let mut powers: Vec<Poly> = (0..3).map(|_| r.poly(1, &mut budget)).collect();
                powers.push(Poly::from(Int::ONE));
                polys[0] = Poly::new(1, powers);
            }
            let at: Vec<i64> = (0..vars).map(|_| r.below(9) as i64 - 4).collect();
            let number = |&x: &i64| Point::Number(Rat::new(x.into(), 2.into()));
            let mut place = Place {
                points: at.iter().map(number).collect(),
            };
            let signs: Vec<Ordering> = (polys.iter())
                .map(|p| sign_at(p, &at, &mut budget))
                .collect();
            let around = (Cells::new(&mut budget))
                .surround(&mut place, &polys, keep as usize)
                .unwrap();
            cubics += usize::from(around.iter().any(|(p, _)| {
                let v = p.last();
                v.is_some_and(|v| p.powers(v).len() > 3)
            }));
            let one = |o: Ordering| [o.is_lt(), o.is_eq(), o.is_gt()];
            for k in 0..17_i64.pow(keep as u32) {
                let there = [k % 17 - 8, k / 17 - 8];
                let there = &there[..keep as usize];
                if !(around.iter()).all(|(p, o)| sign_at(p, there, &mut budget) == *o) {
                    continue;
                }
                others += 1;
                let mut all: Vec<Constraint> = Vec::new();
                for (p, &o) in polys.iter().zip(&signs) {
                    all.push(Constraint {
                        poly: p.clone(),
                        signs: one(o),
                        name: 0,
                    });
                }
                for (v, &x) in (0..).zip(there) {
                    let line = vec![Poly::from(Int::from(-x)), Poly::from(Int::from(2))];
                    all.push(Constraint {
                        poly: Poly::new(v, line),
                        signs: one(Ordering::Equal),
                        name: 0,
                    });
                }
                let near = vec![None; vars as usize];
                let found = Cells::new(&mut budget).decide(&all, &near).unwrap();
                assert!(
                    matches!(found, Outcome::Point(_)),
                    "{turn}: {polys:?} at {at:?} gives {around:?}, not enough at {there:?}"
                );
            }
        }
        assert!(others > 10_000 && cubics > 50, "{others} {cubics}");
    }

    #[test]
    fn coverings_agree_with_points() {
        let mut r = Random(11);
        let mut budget = Budget::unlimited();
        let (mut points, mut roots, mut conflicts) = (0, 0, 0);
        for turn in 0..1500 {
            let vars = 1 + r.below(3);
            let all: Vec<Constraint> = (0..2 + r.below(4) as u32)
                .map(|name| Constraint {
                    poly: r.poly(vars, &mut budget),
                    signs: SIGNS[r.below(6) as usize],
                    name,
                })
                .collect();
            let near = vec![None; vars as usize];
            let found = Cells::new(&mut budget).decide(&all, &near).unwrap();
            match found {
                Outcome::Point(mut place) => {
                    points += 1;
                    roots += usize::from(place.points.iter().any(|p| p.number().is_none()));
                    for c in &all {
                        let sign = place.sign(&c.poly, &mut budget).unwrap();
                        assert!(c.allows(sign), "{turn}: {c:?} {place:?}");
                    }
                }
                Outcome::Conflict(names) => {
                    conflicts += 1;
                    let core: Vec<&Constraint> =
                        (names.iter()).map(|&n| &all[n as usize]).collect();
                    let n = 13_i64.pow(vars as u32);
                    for k in 0..n {
                        let at = [k % 13 - 6, k / 13 % 13 - 6, k / 169 - 6];
                        let at = &at[..vars as usize];
                        let mut fine =
                            (core.iter()).map(|c| c.allows(sign_at(&c.poly, at, &mut budget)));
                        assert!(!fine.all(|x| x), "{turn}: {core:?} {at:?}");
                    }
                }
            }
        }
        assert!(
            points > 500 && roots > 50 && conflicts > 300,
            "{points} {roots} {conflicts}"
        );
    }
}
