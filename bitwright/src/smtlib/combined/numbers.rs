//! Integers and products. The simplex works over fractions and takes a product for a
//! variable of its own, so both need lemmas where its values are off.

use super::Stop;
use super::big::{Int, Rat};
use super::engine::{Column, Engine, Lemma, Relevant, Round};
use super::simplex::{Cut, Delta, Simplex};
use super::terms::{Id, Op, Sort};
use crate::hash::{IdMap, IdSet};
use crate::{Expr, UnOp};

/// Products looked at in one round.
const PRODUCTS: usize = 12;
/// Other products with the same factor each is compared with.
const PEERS: usize = 48;
/// How many times as large as another factor one may be to be taken for a multiple of it.
const TIMES: i64 = 4;
/// How far apart the other factors of such a pair may be.
const STEPS: i64 = 1;
/// Values tried for a factor before its range is halved.
const TRIES: u32 = 2;
/// Values tried for a fraction: a solution that needs a root is only ever approached.
const FRACTIONS: u32 = 24;
/// Longer values of the factors, in bits, are such an approach, or a search without end
/// where they are integers.
const LONG: [u32; 2] = [256, 4096];
/// Fractions split in one round.
const SPLITS: usize = 8;
/// Cuts with larger numbers than this slow the simplex more than they help.
const CUT_BITS: u32 = 192;

/// A product by how large it would be with the values its factors have.
struct Sized {
    size: Rat,
    product: Id,
    factors: [(Id, Rat); 2],
}

impl Engine<'_, '_> {
    /// Asks for whole values of integer terms.
    pub(super) fn integers(&mut self, relevant: &Relevant, round: &mut Round) -> Result<(), Stop> {
        let mut broken: Vec<(Id, u32)> = Vec::new();
        for &t in &relevant.terms {
            if self.store.sort(t) == Sort::Int
                && let Some(c) = self.column_of(t)
                && !self.column_value(t).is_int()
            {
                broken.push((t, c));
            }
        }
        if broken.is_empty() {
            return Ok(());
        }
        if let Some(whys) = self.simplex.divisibility(&mut self.budget)? {
            let unless = self.reasons(&whys);
            round.lemmas.push(Lemma {
                any: Vec::new(),
                unless,
            });
            return Ok(());
        }
        broken.sort_unstable();
        if self.rounds.is_multiple_of(4) {
            for &(_, c) in broken.iter().take(4) {
                self.cut(c, round)?;
            }
        }
        for &(t, _) in broken.iter().take(SPLITS) {
            let v = self.column_value(t);
            let floor = self.store.number(v.floor().into(), Sort::Int);
            let e = self.store.compare(self.cx, t, floor, false)?;
            // Towards zero first: rounding one way only could follow an endless ray.
            let e = if v.is_negative() {
                self.cx.un(UnOp::Not, e)?
            } else {
                e
            };
            round.prefer.push(e);
        }
        Ok(())
    }

    fn cut(&mut self, c: u32, round: &mut Round) -> Result<(), Stop> {
        let Some(Cut { sum, bound, whys }) = self.simplex.cut(c) else {
            return Ok(());
        };
        let large = |x: &Rat| x.num().bits().max(x.den().bits()) > CUT_BITS;
        if large(&bound) || sum.iter().any(|(_, k)| large(k)) {
            return Ok(());
        }
        let mut items = Vec::new();
        for (v, k) in sum {
            match self.owners[v as usize] {
                Column::Term(t) => items.push((t, k)),
                Column::Row(r) => {
                    let row = &self.store.rows[r as usize].terms;
                    items.extend(row.iter().map(|(t, f)| (*t, f.mul(&k))));
                }
            }
        }
        let sum = self.store.sum(&items, bound.neg(), Sort::Real);
        let zero = self.store.number(Rat::ZERO, Sort::Real);
        let e = self.store.compare(self.cx, zero, sum, false)?;
        let unless = self.reasons(&whys);
        round.lemmas.push(Lemma {
            any: vec![e],
            unless,
        });
        Ok(())
    }

    pub(super) fn at_most(&mut self, x: Id, v: &Rat, strict: bool) -> Result<Expr, Stop> {
        let v = self.store.number(v.clone(), Sort::Real);
        Ok(self.store.compare(self.cx, x, v, strict)?)
    }

    pub(super) fn at_least(&mut self, x: Id, v: &Rat, strict: bool) -> Result<Expr, Stop> {
        let v = self.store.number(v.clone(), Sort::Real);
        Ok(self.store.compare(self.cx, v, x, strict)?)
    }

    fn denied(&mut self, e: Expr) -> Result<Expr, Stop> {
        Ok(self.cx.un(UnOp::Not, e)?)
    }

    /// The two factors of a product: of more than two, the first and the others.
    fn factors(&mut self, t: Id) -> Option<(Id, Id)> {
        let term = self.store.get(t);
        if term.op != Op::Product {
            return None;
        }
        let args = term.args.clone();
        Some(match &*args {
            &[x, y] => (x, y),
            [x, rest @ ..] => {
                let int = rest.iter().all(|&a| self.store.sort(a) == Sort::Int);
                let sort = if int { Sort::Int } else { Sort::Real };
                (*x, self.store.add(Op::Product, rest, sort))
            }
            [] => unreachable!("a product has factors"),
        })
    }

    /// Adds facts about products whose value is not that of their factors. Without `tries` no
    /// values are tried for a factor: there is no end to these.
    pub(super) fn products(
        &mut self,
        relevant: &Relevant,
        tries: bool,
        round: &mut Round,
    ) -> Result<(), Stop> {
        // The value of a product of many factors rests on that of a shorter one.
        let mut wanted = relevant.terms.clone();
        let mut seen = IdSet::default();
        let mut all = Vec::new();
        let mut i = 0;
        while let Some(&t) = wanted.get(i) {
            i += 1;
            if let Some((x, y)) = self.factors(t)
                && seen.insert(t)
            {
                // (Its value is that of all factors together.)
                self.budget.charge(self.store.get(t).args.len())?;
                all.push((t, x, y));
                wanted.push(y);
            }
        }
        let mut peers: IdMap<u32, Vec<(Id, Id)>> = IdMap::default();
        for &(t, x, y) in &all {
            peers.entry(x).or_default().push((y, t));
            if x != y {
                peers.entry(y).or_default().push((x, t));
            }
        }
        let mut sizes = Vec::with_capacity(all.len());
        for &(t, x, y) in &all {
            if self.store.sort(t) == Sort::Int
                && let (Some(a), Some(b)) = (self.guess(x), self.guess(y))
            {
                let size = a.mul(&b).abs();
                sizes.push(Sized {
                    size,
                    product: t,
                    factors: [(x, a), (y, b)],
                });
            }
        }
        sizes.sort_unstable_by(|p, q| (&p.size, p.product).cmp(&(&q.size, q.product)));
        let mut found = 0;
        for (t, x, y) in all {
            if found == PRODUCTS {
                break;
            }
            // Of reals all is decided in the end, so that is not worth as much to know.
            let int = self.store.sort(t) == Sort::Int;
            if self.product(t, x, y, &peers, round)?
                || int && self.dominated(t, &sizes, !tries, round)?
                || int && tries && self.related(t, [x, y], &peers, true, round)?
                || int && tries && x != y && self.related(t, [y, x], &peers, true, round)?
                || tries && self.try_factor(t, x, y, round)?
            {
                found += 1;
            }
        }
        Ok(())
    }

    /// A product is linear where a factor cannot be but one number.
    fn fixed(&mut self, p: Id, x: Id, y: Id, value: &Rat, round: &mut Round) -> Result<bool, Stop> {
        let Some(c) = self.column_of(x) else {
            return Ok(false);
        };
        let ends = [false, true].map(|upper| self.simplex.bound(c, upper).map(|b| b.0.clone()));
        let end = Delta::from(value.clone());
        if ends != [Some(end.clone()), Some(end)] {
            return Ok(false);
        }
        let number = self.store.number(value.clone(), self.store.sort(x));
        let is = self.store.same(self.cx, x, number)?;
        let not = self.denied(is)?;
        let line = self
            .store
            .sum(&[(y, value.clone())], Rat::ZERO, self.store.sort(p));
        let e = self.store.same(self.cx, p, line)?;
        round.lemma(vec![not, e]);
        Ok(true)
    }

    /// Two products with a common factor are as many times that apart as the other factors are.
    fn apart(
        &mut self,
        p: Id,
        c: Id,
        a: Id,
        peers: &[(Id, Id)],
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let (Some(factor), Some(v), Some(x)) = (self.guess(c), self.guess(p), self.guess(a)) else {
            return Ok(false);
        };
        self.budget.charge(peers.len().min(PEERS))?;
        for &(b, q) in peers.iter().take(PEERS) {
            let (Some(y), Some(w)) = (self.guess(b), self.guess(q)) else {
                continue;
            };
            let k = x.sub(&y);
            // Of factors far apart the distance says little about them.
            if q == p || !k.is_int() || k.num().abs() > Int::from(STEPS) {
                continue;
            }
            if v.sub(&w) == k.mul(&factor) {
                continue;
            }
            let sort = self.store.sort(a);
            let moved = self.store.sum(&[(b, Rat::ONE)], k.clone(), sort);
            let is = self.store.same(self.cx, a, moved)?;
            let not = self.denied(is)?;
            let sort = self.store.sort(p);
            let whole = self.store.sum(&[(q, Rat::ONE), (c, k)], Rat::ZERO, sort);
            let e = self.store.same(self.cx, p, whole)?;
            round.lemma(vec![not, e]);
            return Ok(true);
        }
        Ok(false)
    }

    /// A product with `k * b + m` is `k` times that with `b` and `m` times the other factor, for
    /// some factor `b` of other products. (That may be a new product. There would be no end to
    /// these if factors that only happen to have such values counted.) Without `all` only
    /// multiples count, where the simplex has it that they are.
    fn related(
        &mut self,
        p: Id,
        [c, a]: [Id; 2],
        peers: &IdMap<u32, Vec<(Id, Id)>>,
        all: bool,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let (Some(v), Some(x), Some(z)) = (self.guess(p), self.guess(a), self.guess(c)) else {
            return Ok(false);
        };
        let Some(column) = self.column_of(a) else {
            return Ok(false);
        };
        let sort = self.store.sort(a);
        let mut others: Vec<Id> = peers.keys().copied().collect();
        others.sort_unstable();
        self.budget.charge(others.len() * if all { 8 } else { 1 })?;
        let own = self.simplex.ways(column, all);
        for b in others {
            if b == a || self.store.sort(b) != sort || self.store.as_number(b).is_some() {
                continue;
            }
            let (Some(y), Some(other)) = (self.guess(b), self.column_of(b)) else {
                continue;
            };
            let others = self.simplex.ways(other, all);
            let k = if own[0].is_empty() && others[0].is_empty() && !y.is_zero() {
                // Both are what they are.
                x.div(&y)
            } else if let Some(k) = Simplex::relation(&own, &others) {
                k
            } else {
                continue;
            };
            if !k.is_int() || k.is_zero() || k.num().abs() > Int::from(TIMES) {
                continue;
            }
            let more = x.sub(&y.mul(&k));
            if !all && (k.is_one() || y.is_zero() || !more.is_zero()) {
                continue;
            }
            debug_assert!(sort != Sort::Int || more.is_int(), "integers in between");
            let q = self.store.product(c, b, self.store.sort(p));
            if (self.guess(q)).is_none_or(|w| v == w.mul(&k).add(&more.mul(&z))) {
                continue;
            }
            let as_many = self.store.sum(&[(b, k.clone())], more.clone(), sort);
            let is = self.store.same(self.cx, a, as_many)?;
            let not = self.denied(is)?;
            let items = [(q, k), (c, more)];
            let whole = self.store.sum(&items, Rat::ZERO, self.store.sort(p));
            let e = self.store.same(self.cx, p, whole)?;
            round.lemma(vec![not, e]);
            return Ok(true);
        }
        Ok(false)
    }

    /// Of two products with a common factor, the other factors decide which is greater.
    fn order(
        &mut self,
        p: Id,
        c: Id,
        a: Id,
        peers: &[(Id, Id)],
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let (Some(factor), Some(v), Some(x)) = (self.guess(c), self.guess(p), self.guess(a)) else {
            return Ok(false);
        };
        if factor.is_zero() {
            return Ok(false);
        }
        self.budget.charge(peers.len().min(PEERS))?;
        for &(b, q) in peers.iter().take(PEERS) {
            if q == p {
                continue;
            }
            let (Some(w), Some(y)) = (self.guess(q), self.guess(b)) else {
                continue;
            };
            // By size of the products, were the common factor positive.
            let ((p, a, v, x), (q, b, w, y)) = if (&x, a) <= (&y, b) {
                ((p, a, &v, &x), (q, b, &w, &y))
            } else {
                ((q, b, &w, &y), (p, a, &v, &x))
            };
            let up = !factor.is_negative();
            let strict = x < y;
            // Integers that differ do so by one at least, and the products by the factor.
            let whole = [a, b, c].iter().all(|&t| self.store.sort(t) == Sort::Int);
            let step = if whole { factor.abs() } else { Rat::ZERO };
            let (less, more) = if up { (v, w) } else { (w, v) };
            let wrong = if strict {
                let least = less.add(&step);
                if whole { least > *more } else { least >= *more }
            } else {
                v != w
            };
            if !wrong {
                continue;
            }
            // c > 0 and a < b give a * c < b * c, for integers a * c + c <= b * c, and the same
            // with the values equal.
            let zero = Rat::ZERO;
            let side = if up {
                self.at_most(c, &zero, false)?
            } else {
                self.at_least(c, &zero, false)?
            };
            if strict {
                let apart = self.store.compare(self.cx, b, a, false)?;
                let (mut less, more) = if up { (p, q) } else { (q, p) };
                if whole {
                    let one = if up { Rat::ONE } else { Rat::MINUS_ONE };
                    let items = [(less, Rat::ONE), (c, one)];
                    less = self.store.sum(&items, Rat::ZERO, Sort::Int);
                }
                let e = self.store.compare(self.cx, less, more, !whole)?;
                round.lemma(vec![side, apart, e]);
            } else {
                let is = self.store.same(self.cx, a, b)?;
                let not = self.denied(is)?;
                let e = self.store.same(self.cx, p, q)?;
                round.lemma(vec![not, e]);
            }
            return Ok(true);
        }
        Ok(false)
    }

    /// Of two products the one whose factors are both as large as those of the other, or larger,
    /// is as large as that, or larger. With `equal` only factors of the same value count.
    fn dominated(
        &mut self,
        p: Id,
        sizes: &[Sized],
        equal: bool,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let Some(at) = sizes.iter().position(|s| s.product == p) else {
            return Ok(false);
        };
        let Some(v) = self.guess(p) else {
            return Ok(false);
        };
        let own = &sizes[at];
        if v.abs() == own.size {
            return Ok(false);
        }
        let apart = |x: &Rat, y: &Rat| if equal { x != y } else { x.abs() > y.abs() };
        let from = at.saturating_sub(PEERS / 2);
        let near = &sizes[from..sizes.len().min(at + PEERS / 2)];
        self.budget.charge(near.len())?;
        for other in near {
            let Some(w) = self.guess(other.product).filter(|_| other.product != p) else {
                continue;
            };
            // Which of them has the lesser factors.
            for (less, u, more, w) in [(own, &v, other, &w), (other, &w, own, &v)] {
                let [a, b] = &less.factors;
                for (c, d) in [
                    (&more.factors[0], &more.factors[1]),
                    (&more.factors[1], &more.factors[0]),
                ] {
                    if apart(&a.1, &c.1) || apart(&b.1, &d.1) || u.abs() <= w.abs() {
                        continue;
                    }
                    // By their signs of now, 0 <= a <= c and 0 <= b <= d.
                    let mut any = Vec::with_capacity(5);
                    let sign = |x: &Rat| {
                        if x.is_negative() {
                            Rat::MINUS_ONE
                        } else {
                            Rat::ONE
                        }
                    };
                    for (x, y) in [(a, c), (b, d)] {
                        let (s, t) = (sign(&x.1), sign(&y.1));
                        let x = self.store.sum(&[(x.0, s)], Rat::ZERO, Sort::Real);
                        let y = self.store.sum(&[(y.0, t)], Rat::ZERO, Sort::Real);
                        any.push(self.at_most(x, &Rat::ZERO, true)?);
                        any.push(self.store.compare(self.cx, y, x, true)?);
                    }
                    let s = sign(&a.1).mul(&sign(&b.1));
                    let t = sign(&c.1).mul(&sign(&d.1));
                    let items = [(less.product, s), (more.product, t.neg())];
                    let apart = self.store.sum(&items, Rat::ZERO, Sort::Real);
                    any.push(self.at_most(apart, &Rat::ZERO, false)?);
                    round.lemma(any);
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Planes through the corners of the box the factors are bounded to now. The surface is on
    /// one side of each.
    fn envelope(&mut self, p: Id, x: Id, y: Id, round: &mut Round) -> Result<bool, Stop> {
        let (Some(cx), Some(cy)) = (self.column_of(x), self.column_of(y)) else {
            return Ok(false);
        };
        let (Some(v), Some(a), Some(b)) = (self.guess(p), self.guess(x), self.guess(y)) else {
            return Ok(false);
        };
        let below = v < a.mul(&b);
        let mut any = false;
        for upper in [false, true] {
            // (x - k) * (y - l) is not negative where both are bounded in the same
            // direction, not positive where in different ones.
            let (Some((k, i)), Some((l, j))) = (
                self.simplex.bound(cx, upper),
                self.simplex.bound(cy, upper == below),
            ) else {
                continue;
            };
            let (k, l) = (k.a.clone(), l.a.clone());
            let plane = a.mul(&l).add(&b.mul(&k)).sub(&k.mul(&l));
            if if below { v >= plane } else { v <= plane } {
                continue;
            }
            let items = [(x, l.clone()), (y, k.clone()), (p, Rat::MINUS_ONE)];
            let d = self.store.sum(&items, k.mul(&l).neg(), Sort::Real);
            let e = if below {
                self.at_most(d, &Rat::ZERO, false)?
            } else {
                self.at_least(d, &Rat::ZERO, false)?
            };
            let unless = self.reasons(&[i, j]);
            round.lemmas.push(Lemma {
                any: vec![e],
                unless,
            });
            any = true;
        }
        Ok(any)
    }

    /// The value of a term that may be new to the simplex, unless that is too long to use.
    fn guess(&self, t: Id) -> Option<Rat> {
        match (&self.store.get(t).op, self.column_of(t)) {
            (Op::Product, None) => {
                let args = self.store.get(t).args.iter();
                let values: Vec<Rat> = args.map(|&a| self.number_value(a)).collect();
                Rat::product(&values)
            }
            _ => Some(self.number_value(t)),
        }
    }

    /// Facts about `p = x * y` and other products that its value breaks. Whether there are any.
    fn product(
        &mut self,
        p: Id,
        x: Id,
        y: Id,
        peers: &IdMap<u32, Vec<(Id, Id)>>,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let (Some(v), Some(a), Some(b)) = (self.guess(p), self.guess(x), self.guess(y)) else {
            return Ok(false);
        };
        let real = a.mul(&b);
        if v == real {
            return Ok(false);
        }
        self.budget.charge(16)?;
        let zero = Rat::ZERO;
        if self.store.as_number(x).is_some() || self.store.as_number(y).is_some() {
            return Ok(false);
        }
        if a.is_zero() || b.is_zero() {
            let factor = if a.is_zero() { x } else { y };
            let z = self.store.number(zero, self.store.sort(factor));
            let is = self.store.same(self.cx, factor, z)?;
            let z = self.store.number(Rat::ZERO, self.store.sort(p));
            let e = self.store.same(self.cx, p, z)?;
            let not = self.denied(is)?;
            round.lemma(vec![not, e]);
            return Ok(true);
        }
        if v.sign() != real.sign() {
            // The signs of the factors decide that of the product.
            let mut any = Vec::with_capacity(3);
            for (t, w) in [(x, &a), (y, &b)] {
                any.push(if w.is_negative() {
                    self.at_least(t, &zero, false)?
                } else {
                    self.at_most(t, &zero, false)?
                });
            }
            any.push(if real.is_negative() {
                self.at_most(p, &zero, true)?
            } else {
                self.at_least(p, &zero, true)?
            });
            round.lemma(any);
            return Ok(true);
        }
        if self.fixed(p, x, y, &a, round)? || self.fixed(p, y, x, &b, round)? {
            return Ok(true);
        }
        if self.apart(p, x, y, &peers[&x], round)?
            || x != y && self.apart(p, y, x, &peers[&y], round)?
        {
            return Ok(true);
        }
        Ok(self.order(p, x, y, &peers[&x], round)?
            || x != y && self.order(p, y, x, &peers[&y], round)?
            || self.related(p, [x, y], peers, false, round)?
            || x != y && self.related(p, [y, x], peers, false, round)?
            || self.envelope(p, x, y, round)?)
    }

    /// Facts about `p = x * y` around the values the factors have now.
    fn try_factor(&mut self, p: Id, x: Id, y: Id, round: &mut Round) -> Result<bool, Stop> {
        let (Some(v), Some(a), Some(b)) = (self.guess(p), self.guess(x), self.guess(y)) else {
            return Ok(false);
        };
        let (real, zero) = (a.mul(&b), Rat::ZERO);
        let constant = |t: Id| self.store.as_number(t).is_some();
        if v == real || constant(x) || constant(y) {
            return Ok(false);
        }
        let sort = self.store.sort(p);
        // The product is linear once a factor is known. Trying a value finds models.
        let (factor, value, other) = if self.steady(x, &a) >= self.steady(y, &b) {
            (x, a.clone(), y)
        } else {
            (y, b.clone(), x)
        };
        let tries = self.tries.entry(factor).or_default();
        *tries += 1;
        let tries = *tries;
        let int = self.store.sort(factor) == Sort::Int;
        let bits = |v: &Rat| v.num().bits() + v.den().bits();
        if bits(&a) + bits(&b) > LONG[usize::from(int)] || !int && tries > FRACTIONS {
            return Ok(false);
        }
        // Where the simplex stops says little about a fraction, a simple one may do.
        let simple = (!int && !tries.is_multiple_of(2)).then(|| self.simple(factor, tries / 2));
        let value = simple.flatten().unwrap_or(value);
        let fixed = self.store.number(value.clone(), self.store.sort(factor));
        let is = self.store.same(self.cx, factor, fixed)?;
        let line = self.store.sum(&[(other, value.clone())], Rat::ZERO, sort);
        let e = self.store.same(self.cx, p, line)?;
        let not = self.denied(is)?;
        round.lemma(vec![not, e]);
        if x == y {
            let edge = a.abs();
            if v < real {
                // The parabola lies above its tangents.
                let two = Rat::from(2).mul(&a);
                let items = [(x, two), (p, Rat::MINUS_ONE)];
                let d = self.store.sum(&items, real.neg(), Sort::Real);
                let e = self.at_most(d, &zero, false)?;
                round.lemma(vec![e]);
            } else {
                let any = vec![
                    self.at_least(x, &edge, true)?,
                    self.at_most(x, &edge.neg(), true)?,
                    self.at_most(p, &real, false)?,
                ];
                round.lemma(any);
            }
        } else {
            // On each side of the point the surface lies above or below this plane.
            let items = [(x, b.clone()), (y, a.clone()), (p, Rat::MINUS_ONE)];
            let d = self.store.sum(&items, real.neg(), Sort::Real);
            let below = v < real;
            let plane = if below {
                self.at_most(d, &zero, false)?
            } else {
                self.at_least(d, &zero, false)?
            };
            for up in [false, true] {
                // The product is above the plane where both factors moved the same way.
                let first = if up {
                    self.at_least(x, &a, false)?
                } else {
                    self.at_most(x, &a, false)?
                };
                let second = if up == below {
                    self.at_least(y, &b, false)?
                } else {
                    self.at_most(y, &b, false)?
                };
                let (first, second) = (self.denied(first)?, self.denied(second)?);
                round.lemma(vec![first, second, plane]);
            }
        }
        // A factor whose values keep failing loses half of them at a time. That never ends
        // between fractions, so every other time one of them gets its chance.
        if tries > TRIES
            && (int || tries.is_multiple_of(2))
            && let Some(c) = self.column_of(factor)
            && let (Some((l, _)), Some((u, _))) =
                (self.simplex.bound(c, false), self.simplex.bound(c, true))
        {
            let middle = l.a.add(&u.a).mul(&Rat::from(2).recip());
            let middle = if self.simplex.is_int(c) {
                Rat::from(middle.floor())
            } else {
                middle
            };
            if middle < u.a {
                let e = self.at_most(factor, &middle, false)?;
                round.prefer.push(e);
                return Ok(true);
            }
        }
        if int {
            round.prefer.push(is);
        } else {
            round.attempts.push(is);
        }
        Ok(true)
    }

    /// One of the numbers with small denominators that the bounds of a term leave.
    fn simple(&self, t: Id, k: u32) -> Option<Rat> {
        let c = self.column_of(t)?;
        let end = |upper| self.simplex.bound(c, upper).map(|(b, _)| b.clone());
        let (low, high) = (end(false), end(true));
        let inside = |v: &Rat| {
            let v = Delta::from(v.clone());
            low.as_ref().is_none_or(|l| *l <= v) && high.as_ref().is_none_or(|h| v <= *h)
        };
        // From the bound nearest to zero, or from there, outwards.
        let start = match (&low, &high) {
            (Some(l), _) if !l.a.is_negative() => l.a.clone(),
            (_, Some(h)) if h.a.is_negative() => h.a.clone(),
            _ => Rat::ZERO,
        };
        let mut found = Vec::new();
        for d in 1..=4 {
            let by = Rat::from(d);
            let near = Rat::from(start.mul(&by).floor());
            for step in [1, -1, 0, 2, -2, 3] {
                let v = near.add(&Rat::from(step)).div(&by);
                if !v.is_zero() && inside(&v) && !found.contains(&v) {
                    found.push(v);
                }
            }
        }
        let k = k as usize % found.len().max(1);
        found.into_iter().nth(k)
    }

    /// How promising it is to fix this factor at its value: a bounded one runs out of values.
    fn steady(&self, t: Id, v: &Rat) -> (bool, bool, std::cmp::Reverse<u32>) {
        let bounded = self.column_of(t).is_some_and(|c| {
            self.simplex.bound(c, false).is_some() && self.simplex.bound(c, true).is_some()
        });
        let size = v.num().bits() + v.den().bits();
        (bounded, v.is_int(), std::cmp::Reverse(size))
    }
}
