//! Which positions lose a game ([`super::game`]) whatever its next variables are, as far as one
//! position shows: comparisons that hold in it, rid of these variables. For fractions the
//! nearest bound takes the place of a variable (Loos and Weispfenning), and for integers the
//! whole number next to it, once what repeats with the variable is told apart (Cooper).

use super::Stop;
use super::big::{Int, Rat};
use super::cells::Cells;
use super::game::Game;
use super::model::Value;
use super::place::Place;
use super::poly::Poly;
use super::quantifier::reach;
use super::reals::{self, Reader, degree_in};
use super::simplify::{Definitions, Item, Rewriter};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::{Expr, UnOp};
use std::cmp::Ordering;

/// A bound of a variable, with its value in the position.
#[derive(Clone)]
struct Edge {
    sum: Vec<(Id, Rat)>,
    constant: Rat,
    value: Rat,
    strict: bool,
}

/// Comparisons with a variable of the move, and those without.
struct Split {
    level: u32,
    open: Vec<Expr>,
    done: Vec<Expr>,
}

impl Game<'_, '_, '_> {
    /// Comparisons that hold in the position and do not mention the variables of the last move,
    /// `level`. Wherever they hold, some values of those make all of `all` hold.
    pub(super) fn project(&mut self, all: Vec<Expr>, level: u32) -> Result<Vec<Expr>, Stop> {
        let mut s = Split {
            level,
            open: Vec::new(),
            done: Vec::new(),
        };
        for e in all {
            self.sort_out(e, &mut s)?;
        }
        while let Some(t) = self.term_inside(&s, |op| matches!(op, Op::If(_)))? {
            self.choose_arm(t, &mut s)?;
        }
        while let Some(t) = self.floor_of_variable(&s)? {
            self.name_floor(t, &mut s)?;
        }
        if self.curved(&s)? {
            self.surround(&mut s)?;
        }
        for sort in [Sort::Real, Sort::Int] {
            while let Some(x) = self.next_variable(&s, sort)? {
                if sort == Sort::Real {
                    self.eliminate_fraction(x, &mut s)?;
                } else if !self.tell_period(x, &mut s)? {
                    self.eliminate_integer(x, &mut s)?;
                }
            }
        }
        debug_assert!(s.open.is_empty(), "a variable that is still there");
        // Whole quotients of sums that differ by a number are about the same thing. Said of one
        // of them, there are only so many ways for the rest.
        s.open = std::mem::take(&mut s.done);
        s.level = u32::MAX;
        while let Some(t) = self.shifted_quotient(&s) {
            self.take_shift(t, &mut s)?;
        }
        let mut out = s.open;
        out.extend(s.done);
        Ok(out)
    }

    /// Whether a comparison with a variable of the move has a product or quotient of terms, or
    /// a term whose value is no fraction.
    fn curved(&self, s: &Split) -> Result<bool, Stop> {
        for i in reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            let term = self.p.t.store.get(t);
            if matches!(term.op, Op::Product | Op::Divide)
                || term.sort == Sort::Real && matches!(self.value(t)?, Value::Real(_))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Takes the signs of polynomials around the position for all comparisons with a variable
    /// of the move.
    fn surround(&mut self, s: &mut Split) -> Result<(), Stop> {
        while let Some(t) = self.term_inside(s, |op| *op == Op::Divide)? {
            self.name_quotient(t, s)?;
        }
        let mut sums = Vec::with_capacity(s.open.len());
        let mut known: IdSet<Id> = IdSet::default();
        for &e in &s.open {
            let (items, constant, _) = self.inequality(e);
            known.extend(reals::unknowns(self.p.t.store, &items).0);
            sums.push((items, constant));
        }
        // The variables of the move come last, and those with high powers first.
        let mut known: Vec<Id> = known.into_iter().collect();
        known.sort_unstable();
        let mut reader = Reader::new(self.p.t.store, &known);
        let mut degrees = vec![0; known.len()];
        for (items, constant) in &sums {
            let p = reader.sum(items, constant, self.budget)?.0;
            for (v, d) in (0..).zip(&mut degrees) {
                *d = degree_in(&p, v).max(*d);
            }
        }
        let mut order = Vec::with_capacity(known.len());
        for (&t, d) in known.iter().zip(degrees) {
            let level = self.level(Item::Term(t))?;
            let free = matches!(self.p.t.store.get(t).op, Op::Variable(_) | Op::Witness(_));
            assert!(
                level < s.level || free,
                "a term of the move that others settle"
            );
            order.push((level, std::cmp::Reverse(d), t));
        }
        order.sort_unstable();
        let keep = order.iter().filter(|o| o.0 < s.level).count();
        let known: Vec<Id> = order.into_iter().map(|o| o.2).collect();
        let mut place = Place::default();
        for &t in &known {
            let v = self.value(t)?;
            let point = reals::point_of(&v, self.budget)?;
            place.points.push(point.expect("a number"));
        }
        let mut reader = Reader::new(self.p.t.store, &known);
        let mut polys = Vec::with_capacity(sums.len());
        for (items, constant) in &sums {
            polys.push(reader.sum(items, constant, self.budget)?.0.primitive());
        }
        let around = Cells::new(self.budget).surround(&mut place, &polys, keep)?;
        s.open.clear();
        for (p, sign) in around {
            let sum = self.written(&p, &known);
            let store = &mut *self.p.t.store;
            let less = store.negative(self.p.cx, sum, true)?;
            let most = store.negative(self.p.cx, sum, false)?;
            let all = match sign {
                Ordering::Less => [Some(less), None],
                Ordering::Greater => [Some(self.p.cx.un(UnOp::Not, most)?), None],
                Ordering::Equal => [Some(most), Some(self.p.cx.un(UnOp::Not, less)?)],
            };
            for e in all.into_iter().flatten() {
                self.sort_out(e, s)?;
            }
        }
        Ok(())
    }

    /// A polynomial as a term, with these for its variables.
    fn written(&mut self, p: &Poly, variables: &[Id]) -> Id {
        let store = &mut *self.p.t.store;
        let one = store.number(Rat::ONE, Sort::Real);
        let mut items = Vec::new();
        let mut stack = vec![(p, one)];
        while let Some((p, factor)) = stack.pop() {
            match p {
                Poly::Constant(k) => items.push((factor, Rat::from(k.clone()))),
                Poly::Powers(v, all) => {
                    let mut factor = factor;
                    for (i, p) in all.iter().enumerate() {
                        if i > 0 {
                            factor = store.product(factor, variables[*v as usize], Sort::Real);
                        }
                        if !p.is_zero() {
                            stack.push((p, factor));
                        }
                    }
                }
            }
        }
        store.sum(&items, Rat::ZERO, Sort::Real)
    }

    /// Takes a new variable for a quotient: that times the divisor is what was divided.
    fn name_quotient(&mut self, t: Id, s: &mut Split) -> Result<(), Stop> {
        let value = self.value(t)?;
        let z = self.p.t.store.witness(Sort::Real);
        self.set_level(z, s.level)?;
        self.position.set(z, value);
        let (x, y) = {
            let args = &self.p.t.store.get(t).args;
            (args[0], args[1])
        };
        self.replace(t, z, s)?;
        let (cx, store) = (&mut *self.p.cx, &mut *self.p.t.store);
        let p = store.product(y, z, Sort::Real);
        let rest = store.sum(&[(p, Rat::ONE), (x, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
        let most = store.negative(cx, rest, false)?;
        let less = store.negative(cx, rest, true)?;
        let least = cx.un(UnOp::Not, less)?;
        let below = store.negative(cx, y, true)?;
        let upto = store.negative(cx, y, false)?;
        let above = cx.un(UnOp::Not, upto)?;
        let side = if self.truth(below)? { below } else { above };
        if !self.truth(side)? {
            return Err(super::counterexample::unsure());
        }
        for e in [most, least, side] {
            self.sort_out(e, s)?;
        }
        Ok(())
    }

    /// A whole quotient of a sum with a constant.
    fn shifted_quotient(&self, s: &Split) -> Option<Id> {
        let store = &*self.p.t.store;
        let all = reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index())));
        all.into_iter().find_map(|i| match i {
            Item::Term(t) if store.get(t).op == Op::Quotient => {
                let (_, constant) = store.parts(store.get(t).args[0]);
                (!constant.is_zero()).then_some(t)
            }
            _ => None,
        })
    }

    /// `(x + shift) div size` is `x div size`, or one more if `x mod size` is large enough.
    fn take_shift(&mut self, t: Id, s: &mut Split) -> Result<(), Stop> {
        let store = &mut *self.p.t.store;
        let [x, by] = *store.get(t).args else {
            unreachable!("a quotient")
        };
        let size = store.as_number(by).expect("a number").clone();
        let (_, shift) = store.parts(x);
        let base = store.sum(&[(x, Rat::ONE)], shift.neg(), Sort::Int);
        let (whole, rest) = self.p.euclid(base, size.num());
        let carry = self.number(t)?.sub(&self.number(whole)?);
        // rest + shift - size < 0 if nothing is carried
        let store = &mut *self.p.t.store;
        let over = store.sum(&[(rest, Rat::ONE)], shift.sub(&size), Sort::Int);
        let mut e = store.negative(self.p.cx, over, true)?;
        if !carry.is_zero() {
            e = self.p.cx.un(UnOp::Not, e)?;
        }
        let new = self.p.t.store.sum(&[(whole, Rat::ONE)], carry, Sort::Int);
        self.replace(t, new, s)?;
        s.open.append(&mut s.done);
        if !s.open.contains(&e) && self.p.cx.as_const(e)?.is_none() {
            s.open.push(e);
        }
        Ok(())
    }

    fn sort_out(&mut self, e: Expr, s: &mut Split) -> Result<(), Stop> {
        debug_assert!(
            self.truth(e)?,
            "a comparison that does not hold in the position"
        );
        if self.p.cx.as_const(e)?.is_some() {
            return Ok(());
        }
        let (atom, _) = self.p.literal(e);
        let list = if self.level(Item::Expr(atom.index()))? < s.level {
            &mut s.done
        } else {
            // A symbol by itself can always have the value it has.
            match self.p.t.store.leaves.get(&atom.index()) {
                Some(&Leaf::Atom(a))
                    if matches!(self.p.t.store.atoms[a as usize].0, Atom::Below { .. }) => {}
                _ => return Ok(()),
            }
            &mut s.open
        };
        if !list.contains(&e) {
            list.push(e);
        }
        Ok(())
    }

    /// A term that the last move settles, one inside others first.
    fn term_inside(&mut self, s: &Split, wanted: impl Fn(&Op) -> bool) -> Result<Option<Id>, Stop> {
        let all = reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index())));
        self.budget.charge(all.len())?;
        for i in all {
            if let Item::Term(t) = i
                && wanted(&self.p.t.store.get(t).op)
                && self.level(i)? == s.level
            {
                return Ok(Some(t));
            }
        }
        Ok(None)
    }

    /// Replaces a term in all comparisons with a variable of the move.
    fn replace(&mut self, old: Id, new: Id, s: &mut Split) -> Result<(), Stop> {
        let open = std::mem::take(&mut s.open);
        let none = Definitions::default();
        let mut all = Vec::with_capacity(open.len());
        {
            let mut r = Rewriter::substitution(self.p.again(), &none, None, &[(old, new)])?;
            for e in open {
                all.push(r.expr(e)?);
            }
        }
        self.budget.charge(all.len())?;
        for e in all {
            self.sort_out(e, s)?;
        }
        Ok(())
    }

    /// A choice is the arm it takes, as long as what makes it take that holds.
    fn choose_arm(&mut self, t: Id, s: &mut Split) -> Result<(), Stop> {
        let term = self.p.t.store.get(t);
        let Op::If(c) = term.op else {
            unreachable!("a choice")
        };
        let (first, second) = (term.args[0], term.args[1]);
        let arm = if self.truth(c)? { first } else { second };
        // Of a condition, enough for its truth.
        let mut stack = vec![c];
        while let Some(e) = stack.pop() {
            let truth = self.truth(e)?;
            let n = self.p.cx.node(e.index());
            let parts = [n.a, n.b, n.c].map(|c| self.p.cx.handle(c));
            match n.op {
                _ if n.op == OpCode::Sym => {
                    let e = if truth {
                        e
                    } else {
                        self.p.cx.un(UnOp::Not, e)?
                    };
                    self.sort_out(e, s)?;
                }
                OpCode::Const => {}
                OpCode::And | OpCode::Or if truth != (n.op == OpCode::And) => {
                    let enough = self.truth(parts[0])? == truth;
                    stack.push(parts[usize::from(!enough)]);
                }
                OpCode::Select => {
                    let first = self.truth(parts[0])?;
                    stack.extend([parts[0], parts[if first { 1 } else { 2 }]]);
                }
                _ => stack.extend(n.children().map(|c| self.p.cx.handle(c))),
            }
        }
        self.replace(t, arm, s)
    }

    /// The whole part of a number that depends on a fraction the move chooses.
    fn floor_of_variable(&mut self, s: &Split) -> Result<Option<Id>, Stop> {
        let all = reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index())));
        let mut fractions: IdMap<Id, bool> = IdMap::default();
        for i in all {
            let Item::Term(t) = i else { continue };
            let term = self.p.t.store.get(t);
            let inside = term.args.iter().any(|a| fractions.get(a) == Some(&true));
            if inside && term.op == Op::Floor {
                return Ok(Some(t));
            }
            let own =
                matches!(term.op, Op::Variable(_) | Op::Witness(_)) && term.sort == Sort::Real;
            let own = own && self.level(i)? == s.level;
            fractions.insert(t, inside || own);
        }
        Ok(None)
    }

    /// Takes a new integer for a whole part, which says all about it.
    fn name_floor(&mut self, t: Id, s: &mut Split) -> Result<(), Stop> {
        let z = self.new_integer(self.number(t)?, s.level)?;
        let x = self.p.t.store.get(t).args[0];
        let store = &mut *self.p.t.store;
        let rest = store.sum(&[(z, Rat::ONE), (x, Rat::MINUS_ONE)], Rat::ZERO, Sort::Real);
        let least = store.negative(self.p.cx, rest, false)?;
        let over = store.sum(&[(rest, Rat::MINUS_ONE)], Rat::MINUS_ONE, Sort::Real);
        let most = store.negative(self.p.cx, over, true)?;
        self.replace(t, z, s)?;
        self.sort_out(least, s)?;
        self.sort_out(most, s)
    }

    fn new_integer(&mut self, value: Rat, level: u32) -> Result<Id, Stop> {
        let z = self.p.t.store.witness(Sort::Int);
        self.set_level(z, level)?;
        self.position.set(z, Value::Number(value));
        Ok(z)
    }

    /// The variable of the move that is the least trouble to get rid of.
    fn next_variable(&mut self, s: &Split, sort: Sort) -> Result<Option<Id>, Stop> {
        let mut variables = Vec::new();
        for i in reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index()))) {
            if let Item::Term(t) = i {
                let term = self.p.t.store.get(t);
                if matches!(term.op, Op::Variable(_) | Op::Witness(_))
                    && term.sort == sort
                    && self.level(i)? == s.level
                {
                    variables.push(t);
                }
            }
        }
        if variables.len() < 2 {
            return Ok(variables.pop());
        }
        let mut count: IdMap<Id, [usize; 2]> = IdMap::default();
        for &e in &s.open {
            let (sum, ..) = self.inequality(e);
            for (t, k) in sum {
                count.entry(t).or_default()[usize::from(k.is_negative())] += 1;
            }
        }
        let cost = |x: &Id| match count.get(x) {
            // It is in a whole part only.
            None => (usize::MAX, 0),
            Some(&[a, b]) if a == 0 || b == 0 => (0, 0),
            Some(&[a, b]) => (a.min(b), a + b),
        };
        Ok(variables.into_iter().min_by_key(cost))
    }

    /// A comparison as `sum + constant <= 0`, or below zero.
    fn inequality(&self, e: Expr) -> (Vec<(Id, Rat)>, Rat, bool) {
        let store = &*self.p.t.store;
        let (atom, holds) = self.p.literal(e);
        let Some(&Leaf::Atom(a)) = store.leaves.get(&atom.index()) else {
            unreachable!("a comparison")
        };
        let Atom::Below { row, bound, strict } = &store.atoms[a as usize].0 else {
            unreachable!("a comparison")
        };
        let row = &store.rows[*row as usize];
        if holds {
            return (row.terms.to_vec(), bound.neg(), *strict);
        }
        let sum = row.terms.iter().map(|(t, k)| (*t, k.neg())).collect();
        if row.int {
            // Above the bound is one more than it at least.
            (sum, bound.add(&Rat::ONE), false)
        } else {
            (sum, bound.clone(), !strict)
        }
    }

    /// The upper and lower bounds of a variable, and the other comparisons.
    fn bounds(&self, x: Id, open: &[Expr]) -> Result<([Vec<Edge>; 2], Vec<Expr>), Stop> {
        let (mut sides, mut rest) = ([Vec::new(), Vec::new()], Vec::new());
        let mut values: IdMap<Id, Rat> = IdMap::default();
        for &e in open {
            let (mut sum, constant, strict) = self.inequality(e);
            let Some(at) = sum.iter().position(|t| t.0 == x) else {
                rest.push(e);
                continue;
            };
            let factor = sum.remove(at).1;
            let by = factor.recip().neg();
            let constant = constant.mul(&by);
            let mut value = constant.clone();
            for (t, k) in &mut sum {
                *k = k.mul(&by);
                let v = match values.get(t) {
                    Some(v) => v,
                    None => values.entry(*t).or_insert(self.number(*t)?),
                };
                value = value.add(&v.mul(k));
            }
            sides[usize::from(factor.is_negative())].push(Edge {
                sum,
                constant,
                value,
                strict,
            });
        }
        Ok((sides, rest))
    }

    /// Which bound takes the place of a variable: the nearest of the side that has fewer, or
    /// one that is on both sides. The place of the side is that in [`Self::bounds`].
    fn nearest(sides: &[Vec<Edge>; 2], better: impl Fn(&Edge, &Edge) -> bool) -> (usize, usize) {
        let [upper, lower] = sides;
        for (i, l) in lower.iter().enumerate() {
            let same = |u: &Edge| u.constant == l.constant && u.sum == l.sum;
            if !l.strict && upper.iter().any(|u| !u.strict && same(u)) {
                return (1, i);
            }
        }
        let side = usize::from(lower.len() <= upper.len());
        let all = &sides[side];
        let best = (1..all.len()).fold(0, |b, i| if better(&all[i], &all[b]) { i } else { b });
        (side, best)
    }

    fn eliminate_fraction(&mut self, x: Id, s: &mut Split) -> Result<(), Stop> {
        let (sides, rest) = self.bounds(x, &s.open)?;
        s.open = rest;
        if sides.iter().any(Vec::is_empty) {
            return Ok(());
        }
        self.budget.charge(sides[0].len() + sides[1].len())?;
        let nearer = |a: &Edge, b: &Edge| match a.value.cmp(&b.value) {
            std::cmp::Ordering::Equal => a.strict && !b.strict,
            // (Bounds are compared among those of one side.)
            o => o.is_gt() == (sides[1].len() <= sides[0].len()),
        };
        let (side, best) = Self::nearest(&sides, nearer);
        let base = &sides[side][best];
        for (k, edges) in sides.iter().enumerate() {
            for (i, edge) in edges.iter().enumerate() {
                if (k, i) == (side, best) {
                    continue;
                }
                // The base is the nearest of its side, and does not pass the other side.
                let strict = if k == side {
                    edge.strict && !base.strict
                } else {
                    edge.strict || base.strict
                };
                let below = (k == side) == (side == 1);
                let (low, high) = if below { (edge, base) } else { (base, edge) };
                let e = self.ordered(low, high, strict)?;
                self.sort_out(e, s)?;
            }
        }
        Ok(())
    }

    /// `low <= high`, or `low < high`.
    fn ordered(&mut self, low: &Edge, high: &Edge, strict: bool) -> Result<Expr, Stop> {
        let mut items = low.sum.clone();
        items.extend(high.sum.iter().map(|(t, k)| (*t, k.neg())));
        let constant = low.constant.sub(&high.constant);
        let sum = self.p.t.store.sum(&items, constant, Sort::Real);
        Ok(self.p.t.store.negative(self.p.cx, sum, strict)?)
    }

    /// If a variable is in whole quotients, these repeat with it after some steps. Says how
    /// many whole periods the variable is and where in one, which leaves none in them.
    fn tell_period(&mut self, x: Id, s: &mut Split) -> Result<bool, Stop> {
        // How fast each term grows with the variable, whole parts taken for fractions.
        let mut rates: IdMap<Id, Rat> = IdMap::default();
        let mut period = Int::ONE;
        let mut inside = false;
        for i in reach(&self.p, s.open.iter().map(|e| Item::Expr(e.index()))) {
            let Item::Term(t) = i else { continue };
            let store = &*self.p.t.store;
            let term = store.get(t);
            let of = |a: &Id| rates.get(a).cloned().unwrap_or(Rat::ZERO);
            let rate = match &term.op {
                _ if t == x => Rat::ONE,
                Op::Sum(factors, _) => (term.args.iter().zip(factors))
                    .fold(Rat::ZERO, |sum, (a, k)| sum.add(&of(a).mul(k))),
                Op::Quotient => {
                    of(&term.args[0]).div(store.as_number(term.args[1]).expect("a number"))
                }
                Op::Floor => of(&term.args[0]),
                _ => Rat::ZERO,
            };
            if matches!(term.op, Op::Quotient | Op::Floor) && !rate.is_zero() {
                inside = true;
                let gcd = period.gcd(rate.den());
                period = period.mul(rate.den()).euclid(&gcd).0;
            }
            rates.insert(t, rate);
        }
        if !inside {
            return Ok(false);
        }
        let value = self.number(x)?;
        let (periods, place) = value.num().euclid(&period);
        let y = self.new_integer(periods.into(), s.level)?;
        let items = [(y, Rat::from(period))];
        let new = self.p.t.store.sum(&items, place.into(), Sort::Int);
        self.replace(x, new, s)?;
        Ok(true)
    }

    fn eliminate_integer(&mut self, x: Id, s: &mut Split) -> Result<(), Stop> {
        let (sides, rest) = self.bounds(x, &s.open)?;
        if sides.iter().any(Vec::is_empty) {
            s.open = rest;
            return Ok(());
        }
        // The first whole number from a bound on.
        let least = |e: &Edge| {
            if e.strict {
                Rat::from(e.value.floor()).add(&Rat::ONE)
            } else {
                Rat::from(e.value.ceil())
            }
        };
        let most = |e: &Edge| {
            if e.strict {
                Rat::from(e.value.ceil()).sub(&Rat::ONE)
            } else {
                Rat::from(e.value.floor())
            }
        };
        let nearer = |a: &Edge, b: &Edge| {
            if sides[1].len() <= sides[0].len() {
                least(a) > least(b)
            } else {
                most(a) < most(b)
            }
        };
        let (side, best) = Self::nearest(&sides, nearer);
        let base = &sides[side][best];
        // The whole number at or above `b` is `-floor(-b)`, and that above it `floor(b) + 1`.
        let flip = (side == 1) != base.strict;
        let sign = if flip { Rat::MINUS_ONE } else { Rat::ONE };
        let items: Vec<(Id, Rat)> = (base.sum.iter()).map(|(t, k)| (*t, k.mul(&sign))).collect();
        let whole = self.whole_part(&items, &base.constant.mul(&sign))?;
        let step = match (base.strict, side) {
            (false, _) => Rat::ZERO,
            (true, 1) => Rat::ONE,
            (true, _) => Rat::MINUS_ONE,
        };
        let new = self.p.t.store.sum(&[(whole, sign)], step, Sort::Int);
        self.replace(x, new, s)
    }

    /// The whole part of a sum.
    fn whole_part(&mut self, items: &[(Id, Rat)], constant: &Rat) -> Result<Id, Stop> {
        let store = &mut *self.p.t.store;
        if items.iter().any(|(t, _)| store.sort(*t) != Sort::Int) {
            let sum = store.sum(items, constant.clone(), Sort::Real);
            return Ok(self.p.floor(sum));
        }
        let mut size = constant.den().clone();
        for (_, k) in items {
            size = size.mul(k.den()).euclid(&size.gcd(k.den())).0;
        }
        let scale = Rat::from(size.clone());
        let items: Vec<(Id, Rat)> = items.iter().map(|(t, k)| (*t, k.mul(&scale))).collect();
        let sum = store.sum(&items, constant.mul(&scale), Sort::Int);
        Ok(if size.is_one() {
            sum
        } else {
            self.p.euclid(sum, &size).0
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::Budget;
    use super::super::sorts::Sorts;
    use super::super::terms::Store;
    use super::*;
    use crate::Context;
    use crate::testutil::Rng;

    /// Whether `sum + constant <= 0` for all of these, or below zero, has a solution for a
    /// variable: `(factor, rest, strict)` says that `factor * x + rest` is not positive.
    fn solvable(all: &[(Rat, Rat, bool)], int: bool) -> bool {
        let [mut low, mut high]: [Option<(Rat, bool)>; 2] = [None, None];
        for (k, rest, strict) in all {
            if k.is_zero() {
                if !(rest.is_negative() || !strict && rest.is_zero()) {
                    return false;
                }
                continue;
            }
            let mut end = (rest.neg().div(k), *strict);
            if int {
                // The last whole number on this side.
                let whole = if k.is_negative() {
                    Rat::from(end.0.ceil())
                } else {
                    Rat::from(end.0.floor())
                };
                if *strict && whole == end.0 {
                    let step = if k.is_negative() {
                        Rat::ONE
                    } else {
                        Rat::MINUS_ONE
                    };
                    end = (whole.add(&step), false);
                } else {
                    end = (whole, false);
                }
            }
            let side = if k.is_negative() { &mut low } else { &mut high };
            let nearer = side.as_ref().is_none_or(|old| {
                let further = if k.is_negative() {
                    end.0 > old.0
                } else {
                    end.0 < old.0
                };
                further || end.0 == old.0 && end.1
            });
            if nearer {
                *side = Some(end);
            }
        }
        match (low, high) {
            (Some(l), Some(h)) => l.0 < h.0 || l.0 == h.0 && !l.1 && !h.1,
            _ => true,
        }
    }

    /// Comparisons without a variable hold only where some value of it makes those with it
    /// hold, and they hold in the position they were made for.
    #[test]
    fn what_a_projection_says_is_enough_for_the_variable_to_exist() {
        let mut rng = Rng(61);
        let (mut made, mut held, mut failed) = (0, 0, 0);
        for round in 0..1500 {
            let int = round % 2 == 0;
            let sort = if int { Sort::Int } else { Sort::Real };
            let mut cx = Context::new();
            let mut store = Store::default();
            let truth = [true, false].map(|v| cx.bool(v).unwrap());
            store.truths = truth.map(|e| store.word(e, Sort::Bool));
            let mut sorts = Sorts::default();
            let mut budget = Budget::unlimited();
            let mut conflicts = u64::MAX;
            let p = super::super::read::Parts {
                cx: &mut cx,
                t: super::super::read::Terms {
                    store: &mut store,
                    sorts: &mut sorts,
                },
            };
            let mut game = Game::empty(p, &mut budget, &mut conflicts);
            // x belongs to the second move, y and z to the first.
            let names = [2, 1, 1].map(|level| {
                let t = game.p.t.store.witness(sort);
                game.set_level(t, level).unwrap();
                t
            });
            let mut small = |n: u64| Rat::from(rng.below(2 * n + 1) as i64 - n as i64);
            let at: Vec<Rat> = names.iter().map(|_| small(6)).collect();
            for (&t, v) in names.iter().zip(&at) {
                game.position.set(t, Value::Number(v.clone()));
            }
            // factors of x, y and z, a constant, and whether it is strict
            let mut all: Vec<([Rat; 3], Rat, bool)> = Vec::new();
            let mut literals = Vec::new();
            for _ in 0..2 + small(1).num().small().unwrap() + 2 {
                let k = [small(3), small(3), small(2)];
                let value = (k.iter().zip(&at)).fold(Rat::ZERO, |s, (k, v)| s.add(&k.mul(v)));
                // Between not at all and a little below zero in the position.
                let strict = !small(1).is_zero();
                let mut constant = value.neg().sub(&small(2).abs());
                if strict && value.add(&constant).is_zero() {
                    constant = constant.sub(&Rat::ONE);
                }
                let items: Vec<_> = names.iter().copied().zip(k.iter().cloned()).collect();
                let sum = game.p.t.store.sum(&items, constant.clone(), sort);
                literals.push(game.p.t.store.negative(game.p.cx, sum, strict).unwrap());
                all.push((k, constant, strict));
            }
            let out = game.project(literals, 2).unwrap();
            made += out.len();
            for &e in &out {
                assert!(game.truth(e).unwrap(), "not in its own position");
                assert!(game.level(Item::Expr(e.index())).unwrap() < 2);
            }
            for y in -9..=9 {
                for z in -9..=9 {
                    let step = if int { Rat::ONE } else { Rat::from(2).recip() };
                    let other = [y, z].map(|v| Rat::from(v).mul(&step));
                    for (&t, v) in names[1..].iter().zip(&other) {
                        game.position.set(t, Value::Number(v.clone()));
                    }
                    if !out.iter().all(|&e| game.truth(e).unwrap()) {
                        failed += 1;
                        continue;
                    }
                    held += 1;
                    let ends: Vec<_> = (all.iter())
                        .map(|(k, c, strict)| {
                            let rest = k[1].mul(&other[0]).add(&k[2].mul(&other[1])).add(c);
                            (k[0].clone(), rest, *strict)
                        })
                        .collect();
                    assert!(solvable(&ends, int), "{all:?} at {at:?}, but {other:?}");
                }
            }
        }
        assert!(
            made > 2000 && held > 20_000 && failed > 20_000,
            "{made} {held} {failed}"
        );
    }

    /// The same for two integers at once, where the second is in whole quotients once the first
    /// is gone, and for conditions and quotients that are there from the start.
    #[test]
    fn projections_of_two_integers_keep_what_repeats() {
        let mut rng = Rng(62);
        let (mut held, mut failed, mut quotients) = (0, 0, 0);
        for round in 0..700 {
            let mut cx = Context::new();
            let mut store = Store::default();
            let truth = [true, false].map(|v| cx.bool(v).unwrap());
            store.truths = truth.map(|e| store.word(e, Sort::Bool));
            let mut sorts = Sorts::default();
            let mut budget = Budget::unlimited();
            let mut conflicts = u64::MAX;
            let p = super::super::read::Parts {
                cx: &mut cx,
                t: super::super::read::Terms {
                    store: &mut store,
                    sorts: &mut sorts,
                },
            };
            let mut game = Game::empty(p, &mut budget, &mut conflicts);
            let names = [2, 2, 1].map(|level| {
                let t = game.p.t.store.witness(Sort::Int);
                game.set_level(t, level).unwrap();
                t
            });
            let mut small = |n: i64| rng.below(2 * n as u64 + 1) as i64 - n;
            let at: Vec<i64> = names.iter().map(|_| small(6)).collect();
            for (&t, &v) in names.iter().zip(&at) {
                game.position.set(t, Value::Number(v.into()));
            }
            // factors of x, y and z, a constant, and what the sum is divided by, if anything
            let mut all: Vec<([i64; 3], i64, i64)> = Vec::new();
            let mut literals = Vec::new();
            for _ in 0..4 {
                let k = [small(3), small(3), small(2)];
                let by = if small(3) == 0 { small(1) + 4 } else { 1 };
                let value: i64 = k.iter().zip(&at).map(|(k, v)| k * v).sum();
                let constant = -value - small(3).abs();
                let items: Vec<_> = (names.iter().copied())
                    .zip(k.iter().map(|&k| Rat::from(k)))
                    .collect();
                let store = &mut *game.p.t.store;
                let mut sum = store.sum(&items, constant.into(), Sort::Int);
                if by > 1 {
                    // floor(sum / by) <= 0, plus the first variable once more
                    let (q, _) = game.p.euclid(sum, &Int::from(by));
                    let items = [(q, Rat::ONE), (names[0], Rat::ONE)];
                    sum = (game.p.t.store).sum(&items, Rat::from(-at[0]), Sort::Int);
                }
                literals.push(game.p.t.store.negative(game.p.cx, sum, false).unwrap());
                all.push((k, constant, by));
            }
            let fits = |x: i64, y: i64, z: i64| {
                all.iter().all(|(k, c, by)| {
                    let sum = k[0] * x + k[1] * y + k[2] * z + c;
                    if *by > 1 {
                        sum.div_euclid(*by) + x - at[0] <= 0
                    } else {
                        sum <= 0
                    }
                })
            };
            assert!(fits(at[0], at[1], at[2]));
            let out = game.project(literals, 2).unwrap();
            for &e in &out {
                assert!(game.truth(e).unwrap(), "not in its own position");
                assert!(game.level(Item::Expr(e.index())).unwrap() < 2);
                let inside = reach(&game.p, [Item::Expr(e.index())]);
                quotients += usize::from(inside.iter().any(
                    |i| matches!(i, Item::Term(t) if game.p.t.store.get(*t).op == Op::Quotient),
                ));
            }
            for z in -12..=12 {
                game.position.set(names[2], Value::Number(z.into()));
                if !out.iter().all(|&e| game.truth(e).unwrap()) {
                    failed += 1;
                    continue;
                }
                held += 1;
                // Solutions are near where the lines meet.
                let mut near = (0..700i64 * 700).map(|n| {
                    let side = |k: i64| if k % 2 == 0 { k / 2 } else { -(k + 1) / 2 };
                    let ring = (n as f64).sqrt() as i64;
                    let rest = n - ring * ring;
                    let (a, b) = if rest <= ring {
                        (ring, rest)
                    } else {
                        (rest - ring - 1, ring)
                    };
                    (at[0] + side(a), at[1] + side(b))
                });
                let found = near.any(|(x, y)| fits(x, y, z));
                assert!(found, "round {round}: {all:?} at {at:?}, but {z}");
            }
        }
        assert!(
            held > 4000 && failed > 2000 && quotients > 100,
            "{held} {failed} {quotients}"
        );
    }
}
