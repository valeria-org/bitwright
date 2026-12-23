//! Rational witnesses and linear consequences of real products.
//!
//! The private linear problem retains every original assertion. A product
//! starts as a free column. Every added bound or guarded plane holds for
//! all real assignments satisfying its definition, including irrational
//! assignments. A contradiction in that relaxation or a polynomial
//! sign proof over asserted bounds can establish UNSAT. Rebuild every
//! live product before replaying a proposed SAT witness.

use super::super::{
    Assignment, Atom, BinOp, Context, DecidedBy, Error, Expr, Factors, Form, IdSet, Literal,
    Number, Problem, Rc, Solver, Theory, Trial, Unknown, Work, evaluate, product,
};
use super::{Relaxation, plane};
use crate::{BitVec, CmpOpExt, hash::IdMap};

type Result<T> = std::result::Result<T, Error>;

#[path = "real/cone.rs"]
mod cone;
#[path = "real/directions.rs"]
mod directions;
#[path = "real/field.rs"]
pub(in super::super) mod field;
#[path = "real/finite_power.rs"]
mod finite_power;
#[path = "real/interval.rs"]
mod interval;
#[path = "real/magnitude.rs"]
mod magnitude;
#[path = "real/quadratic.rs"]
mod quadratic;
#[path = "real/signed_square.rs"]
mod signed_square;
#[path = "real/sparse.rs"]
mod sparse;
#[path = "real/substitution.rs"]
mod substitution;
#[path = "real/univariate.rs"]
mod univariate;
#[path = "real/witness.rs"]
mod witness;
use magnitude::Magnitudes;

fn sqrt(n: Number) -> Option<Number> {
    let a = n.num.checked_isqrt()?;
    let b = n.den.isqrt();
    (a * a == n.num && b * b == n.den).then(|| Number::new(a, b))
}

fn unsupported(e: Error) -> Unknown {
    Unknown::Unsupported(e.to_string())
}

fn column(i: usize) -> Form {
    Form {
        row: Rc::from([(i as u32, Number::ONE)]),
        offset: Number::ZERO,
    }
}

fn value(f: &Form, values: &[Number]) -> Result<Number> {
    evaluate(&f.row, values)?.plus(f.offset)
}

// x = f, derived only from an asserted equality. These identities
// and all consequences stay private to the current check.
type Aliases = IdMap<u32, Form>;

// Explicit disjunctions of equalities to rational constants. The
// original disjunctions stay in the query, as do all other constraints.
type Domains = IdMap<u32, Vec<Number>>;

#[derive(Clone, Copy, Default)]
struct Range {
    lo: Option<Number>,
    hi: Option<Number>,
}

impl Range {
    /// To try x*y=p with a specified sign for x, intersect the range
    /// of |x| with the range of |p|/|y|. A midpoint avoids open endpoints.
    /// These intervals only propose a point. Failure says nothing about
    /// satisfiability, and even a boundary point is replayed in full.
    fn pair(self, other: Self, p: Number, negative: bool) -> Option<(Number, Number)> {
        let abs = |r: Self, negative: bool| {
            let (lo, hi) = if negative {
                (
                    r.hi.and_then(|v| v.negate().ok()),
                    r.lo.and_then(|v| v.negate().ok()),
                )
            } else {
                (r.lo, r.hi)
            };
            (lo.unwrap_or_default().max(Number::ZERO), hi)
        };
        let (mut lo, mut hi) = abs(self, negative);
        let (min, max) = abs(other, negative ^ (p.num < 0));
        let magnitude = if p.num < 0 { p.negate().ok()? } else { p };
        if let Some(y) = max {
            if y.num <= 0 {
                return None;
            }
            lo = lo.max(magnitude.divide(y).ok()?);
        }
        if min.num > 0 {
            let upper = magnitude.divide(min).ok()?;
            hi = Some(hi.map_or(upper, |v| v.min(upper)));
        }
        let x = if let Some(limit) = hi {
            if lo > limit {
                return None;
            }
            lo.plus(limit).ok()?.times(Number::new(1, 2)).ok()?
        } else {
            lo.plus(Number::ONE).ok()?
        };
        let x = if negative { x.negate().ok()? } else { x };
        Some((x, p.divide(x).ok()?))
    }

    /// Keep only unconditional single-column bounds. Closing a strict
    /// endpoint still gives a valid supporting plane. All the original
    /// strict comparisons remain in the linear problem.
    fn asserted(
        problem: Problem<'_>,
        roots: &[Expr],
        n: usize,
        magnitudes: &mut Magnitudes,
        (domains, guarded): (&mut Domains, Option<&mut Domains>),
        facts: &mut witness::Facts,
        work: &mut Work<'_>,
    ) -> std::result::Result<(Vec<Self>, Aliases), Unknown> {
        let mut ranges = vec![Self::default(); n];
        let mut aliases = Aliases::default();
        let mut pending = Vec::new();
        let mut seen = IdSet::default();
        let mut waiting = IdMap::<u64, Vec<Literal>>::default();
        let key = |Literal(id, positive)| u64::from(id) * 2 + u64::from(positive);
        let mut todo: Vec<_> = roots.iter().map(|e| Literal(e.index(), true)).collect();
        let mut scanned = false;
        loop {
            let Some(l) = todo.pop() else {
                // A tighter mandatory bound may already decide a guard
                // without the exact comparison occurring as a unit.
                // Inspect pending triggers once, then resume propagation.
                if scanned
                    || waiting.is_empty()
                    || waiting.len() > 128
                    || waiting.capacity() > 256
                    || work.limit.saturating_sub(work.propagations) < 4096
                {
                    break;
                }
                // Keep the witness search eligible even if this scan
                // resolves every remaining conditional comparison.
                facts.initial_bounds = Some(facts.bounds.len());
                scanned = true;
                work.charge(waiting.capacity())?;
                for &trigger in waiting.keys() {
                    let unit = Literal((trigger >> 1) as u32, trigger & 1 != 0);
                    let Some(a) = problem.bound(unit) else {
                        continue;
                    };
                    if a.row.len() > 8 {
                        continue;
                    }
                    work.charge(2 * a.row.len())?;
                    let form = Form {
                        row: a.row.clone(),
                        offset: Number::ZERO,
                    };
                    let r = Self::affine(&form, &ranges);
                    let edge = if a.lower { r.lo } else { r.hi };
                    if edge.is_some_and(|v| a.accepts(v.cmp(&a.bound))) {
                        todo.push(unit);
                    }
                }
                continue;
            };
            work.step()?;
            let l = problem.signed(l);
            let unit = key(l);
            if !seen.insert(unit) {
                continue;
            }
            if let Some(implied) = waiting.remove(&unit) {
                work.charge(implied.len())?;
                todo.extend(implied);
            }
            let mut clause = |a, b| {
                // Both the disjunction and the negation of the other
                // disjunct must be entailed by the current roots. Keep
                // pending implications for either traversal order.
                for (other, implied) in [(a, b), (b, a)] {
                    let trigger = key(problem.signed(other)) ^ 1;
                    if seen.contains(&trigger) {
                        todo.push(implied);
                    } else {
                        waiting.entry(trigger).or_default().push(implied);
                    }
                }
            };
            if let Some(pair) = problem.split(l, true) {
                if let Some(eq) = problem.equation(l) {
                    if let [(i, Number::ONE), (j, c)] = *eq.row
                        && let Ok(a) = c.negate()
                    {
                        aliases.insert(
                            i,
                            Form {
                                row: Rc::from([(j, a)]),
                                offset: eq.bound,
                            },
                        );
                    }
                    if n <= 256 && facts.equations.len() < 128 {
                        facts.equations.push(eq);
                    }
                }
                todo.extend(pair);
            } else if let Some([a, b]) = problem.split(l, false) {
                work.charge(2)?;
                clause(a, b);
                // Only a mandatory disequality permits dropping a factor.
                if n <= 128
                    && facts.exclusions.len() < 8
                    && let Some(eq) = problem.equation(Literal(l.0, !l.1))
                {
                    facts.exclusions.push(eq);
                }
                if let Some((v, choices)) = problem.domain(l, work) {
                    // A finite disjunction also supplies endpoints for
                    // the product envelope, before its branch is known.
                    let r = &mut ranges[v];
                    let (lo, hi) = (choices[0], *choices.last().expect("domain"));
                    r.lo = Some(r.lo.map_or(lo, |x| x.max(lo)));
                    r.hi = Some(r.hi.map_or(hi, |x| x.min(hi)));
                    // Bound the number of guarded definitions without
                    // discarding the endpoints of a longer domain.
                    if choices.len() <= 16 {
                        domains.insert(v as u32, choices);
                    }
                } else if guarded.is_some() && n <= 256 && pending.len() < 8 {
                    pending.push(l);
                }
            } else if let Some([a, b]) = problem.equivalence(l) {
                // a iff b supplies both implications. Do not select either
                // operand unless the other is already forced by the roots.
                work.charge(4)?;
                clause(a, Literal(b.0, !b.1));
                clause(Literal(a.0, !a.1), b);
            } else if let Some([test, yes, no]) = problem.conditional(l) {
                // For a negated ITE the polarity of both branches flips.
                // Neither outcome is mandatory until its guard is fixed.
                work.charge(4)?;
                clause(Literal(test.0, !test.1), yes);
                clause(test, no);
            } else if let Some(a) = problem.bound(l) {
                // Interval proofs consume these bounds. Keep only facts
                // entailed unconditionally by the current assertions.
                if n <= 256 && facts.bounds.len() < 128 {
                    facts.bounds.push(a.clone());
                }
                magnitudes.collect(
                    &a,
                    problem.t.products.as_ref().expect("products"),
                    &mut ranges,
                    work,
                )?;
                let [(i, Number::ONE)] = *a.row else {
                    continue;
                };
                let r = &mut ranges[i as usize];
                if a.lower {
                    r.lo = Some(r.lo.map_or(a.bound, |x| x.max(a.bound)));
                } else {
                    r.hi = Some(r.hi.map_or(a.bound, |x| x.min(a.bound)));
                }
            }
        }
        // An equality can also be split across two different roots.
        // Match both directions, including their exact threshold.
        let mut sides = std::collections::BTreeMap::new();
        for a in &facts.bounds {
            let [(i, Number::ONE), rest @ ..] = &*a.row else {
                continue;
            };
            if a.strict || !(1..=7).contains(&rest.len()) || aliases.contains_key(i) {
                continue;
            }
            work.charge(a.row.len())?;
            if *sides.entry((&a.row, a.bound)).or_insert(a.lower) != a.lower {
                let mut form = Form::default();
                if let Ok(terms) = rest
                    .iter()
                    .map(|&(j, c)| Ok((j, c.negate()?)))
                    .collect::<Result<Vec<_>>>()
                {
                    form.row = terms.into();
                    form.offset = a.bound;
                    aliases.insert(*i, form);
                }
            }
        }
        // A known-false guard may be buried inside a balanced disjunction.
        // Retry only after unit propagation, with no change to the ranges
        // or domains used to propose models or build the relaxation.
        if let Some(table) = guarded
            && !facts.bounds.is_empty()
            && (!pending.is_empty() || !domains.is_empty())
            && domains.len() < 8
            && work.limit.saturating_sub(work.propagations) >= 65_536
        {
            // Project unconditional enclosures through the product DAG.
            // Ignore missing endpoints and retain every boundary value,
            // even where an input inequality was strict.
            work.charge(ranges.len() + 16 * domains.len())?;
            let mut projected = ranges.clone();
            let products = problem.t.products.as_ref().expect("products");
            for (i, pair) in products.rows.iter().take(64) {
                let (x, y) = &**pair;
                if x.row.len() > 8 || y.row.len() > 8 {
                    continue;
                }
                work.charge(6 + x.row.len() + y.row.len())?;
                projected[*i as usize] =
                    interval::product(Self::affine(x, &projected), Self::affine(y, &projected));
            }
            let outside = |v: u32, c: Number| {
                let r = projected[v as usize];
                r.lo.is_some_and(|l| c < l) || r.hi.is_some_and(|h| c > h)
            };
            for (&v, options) in domains.iter() {
                if options.iter().any(|&c| outside(v, c)) && options.iter().any(|&c| !outside(v, c))
                {
                    if table.is_empty() {
                        table.clone_from(domains);
                    }
                    table
                        .get_mut(&v)
                        .expect("domain")
                        .retain(|&c| !outside(v, c));
                }
            }
            for l in pending {
                let excluded = |d| {
                    seen.contains(&(key(problem.signed(d)) ^ 1))
                        || problem.equation(d).is_some_and(
                            |eq| matches!(&*eq.row, [(v, Number::ONE)] if outside(*v, eq.bound)),
                        )
                };
                if let Some((v, choices)) = problem.domain_except(l, work, excluded)
                    && choices.len() <= 16
                    && !domains.contains_key(&(v as u32))
                {
                    if table.is_empty() {
                        table.clone_from(domains);
                    }
                    table.insert(v as u32, choices);
                    if table.len() == 8 {
                        break;
                    }
                }
            }
        }
        Ok((ranges, aliases))
    }

    fn affine(f: &Form, bounds: &[Self]) -> Self {
        let end = |lower: bool| {
            f.row.iter().try_fold(f.offset, |s, &(i, c)| {
                let r = bounds[i as usize];
                let v = if lower == (c.num > 0) { r.lo } else { r.hi }?;
                s.add_product(c, v).ok()
            })
        };
        Self {
            lo: end(true),
            hi: end(false),
        }
    }
}

impl Relaxation<true> {
    /// Compare a quotient with a rational constant using linear forms.
    /// For d > 0, n/d <= k iff n <= k*d. Reverse the order for d < 0.
    /// Both guards are inactive at zero, even for an equality or a tie.
    fn quotient_bounds(
        &mut self,
        quotients: &[(usize, &Form, &Form)],
        work: &mut Work<'_>,
        cap: usize,
    ) -> std::result::Result<(), Unknown> {
        if quotients.is_empty() {
            return Ok(());
        }
        let by_column: IdMap<_, _> = quotients
            .iter()
            .map(|&(i, n, d)| (i as u32, (n, d)))
            .collect();
        let zero = Form::default();
        for index in 0..self.atoms.len() {
            work.step()?;
            if self.cx.len().saturating_add(12) > cap {
                break;
            }
            let (a, test) = &self.atoms[index];
            let &[(i, Number::ONE)] = &*a.row else {
                continue;
            };
            let Some(&(n, d)) = by_column.get(&i) else {
                continue;
            };
            let (test, lower, strict) = (*test, a.lower, a.strict);
            work.charge(1 + n.row.len() + d.row.len())?;
            let Ok(kd) = d.scaled(a.bound) else { continue };
            // Missing an optional bound on rational overflow is safe.
            let (Ok(nonpositive), Ok(nonnegative), Ok(le), Ok(ge)) = (
                self.le(d, &zero),
                self.le(&zero, d),
                self.le(n, &kd),
                self.le(&kd, n),
            ) else {
                continue;
            };
            let (positive, negative) = if lower != strict { (ge, le) } else { (le, ge) };
            let bit = if strict {
                self.cx.not(test).map_err(unsupported)?
            } else {
                test
            };
            for (off, comparison) in [(nonpositive, positive), (nonnegative, negative)] {
                let same = self
                    .cx
                    .cmp(CmpOpExt::Eq, bit, comparison)
                    .map_err(unsupported)?;
                self.roots
                    .push(self.cx.bin(BinOp::Or, off, same).map_err(unsupported)?);
            }
        }
        Ok(())
    }

    /// The two non-strict signs together handle zero and both strict
    /// signs. For squares the only way to be nonpositive is at zero.
    fn sign_rules(&mut self, x: &Form, y: &Form, p: &Form) -> Result<()> {
        let zero = Form::default();
        let lo = self.le(p, &zero)?;
        let hi = self.le(&zero, p)?;
        let a = self.le(x, &zero)?;
        let b = self.le(&zero, x)?;
        if x == y {
            let at_zero = self.cx.bin(BinOp::And, a, b)?;
            self.roots.push(hi);
            self.roots.push(self.cx.cmp(CmpOpExt::Eq, lo, at_zero)?);
        } else {
            let c = self.le(y, &zero)?;
            let d = self.le(&zero, y)?;
            for (p_sign, first, second) in [(lo, d, c), (hi, c, d)] {
                let left = self.cx.bin(BinOp::And, a, first)?;
                let right = self.cx.bin(BinOp::And, b, second)?;
                let signs = self.cx.bin(BinOp::Or, left, right)?;
                self.roots.push(self.cx.cmp(CmpOpExt::Eq, p_sign, signs)?);
            }
        }
        Ok(())
    }

    /// When one factor ranges over a short list, its value fixes
    /// the product to an affine form. A complete two-way disjunction
    /// gives a single selector, shared by every product of that column.
    /// Both alternatives here require the original, asserted domain.
    fn piecewise(&mut self, f: &Form, other: &Form, p: &Form, domains: &Domains) -> Result<bool> {
        let &[(v, coefficient)] = &*f.row else {
            return Ok(false);
        };
        let Some(choices) = domains.get(&v) else {
            return Ok(false);
        };
        let variable = column(v as usize);
        let arm = |r: &mut Self, c| {
            let k = f.offset.add_product(coefficient, c)?;
            r.equal(p, &other.scaled(k)?)
        };
        if let &[lo, hi] = choices.as_slice() {
            let at = self.equal(&variable, &Form::constant(hi))?;
            let a = arm(self, hi)?;
            let b = arm(self, lo)?;
            self.roots.push(self.cx.select(at, a, b)?);
        } else {
            for &c in choices {
                let at = self.equal(&variable, &Form::constant(c))?;
                let product = arm(self, c)?;
                self.imply(at, product)?;
            }
        }
        Ok(true)
    }

    fn envelope(
        &mut self,
        x: &Form,
        y: &Form,
        p: &Form,
        bounds: &[Range],
        domains: &Domains,
        dense_squares: bool,
    ) -> Result<()> {
        let u = Range::affine(x, bounds);
        let v = Range::affine(y, bounds);
        for (f, r, other) in [(x, u, y), (y, v, x)] {
            if let Some(a) = r.lo
                && r.hi == Some(a)
            {
                let fixed = self.equal(p, &other.scaled(a)?)?;
                self.roots.push(fixed);
                return Ok(());
            }
            if f == other {
                break;
            }
        }
        let discrete = !domains.is_empty()
            && (self.piecewise(x, y, p, domains)? || self.piecewise(y, x, p, domains)?);
        if !discrete {
            // In a dense system of squares keep p >= 0 but defer
            // branching on p = 0 iff x = 0 until a point violates it.
            if dense_squares && x == y {
                let nonnegative = self.le(&Form::default(), p)?;
                self.roots.push(nonnegative);
            } else {
                self.sign_rules(x, y, p)?;
            }
        }
        // At endpoints a,b the sign of (x-a)*(y-b) is known, so
        // p - (a*y + b*x - a*b) has the same known sign.
        for (a, b, lower) in [
            (u.lo, v.lo, true),
            (u.hi, v.hi, true),
            (u.lo, v.hi, false),
            (u.hi, v.lo, false),
        ] {
            let (Some(a), Some(b)) = (a, b) else { continue };
            if x == y && !lower && a > b {
                continue;
            }
            let Ok(plane) = plane(x, y, a, b) else {
                continue;
            };
            let cut = if lower {
                self.le(&plane, p)?
            } else {
                self.le(p, &plane)?
            };
            self.roots.push(cut);
        }
        Ok(())
    }

    fn refine(
        &mut self,
        i: usize,
        pair: &Factors,
        values: &[Number],
        remaining: Option<&mut usize>,
    ) -> Result<bool> {
        let (x, y) = pair;
        let (a, b) = (value(x, values)?, value(y, values)?);
        let correct = a.times(b)?;
        let observed = values[i];
        if observed == correct {
            return Ok(false);
        }
        let p = column(i);
        // A separate identity for every square would preempt the
        // unconditional tangent and bypass the branch limit below.
        if remaining.is_none() {
            // A product can coincide with a factor exactly when that
            // factor is zero or the other is one. Add this equivalence only
            // when violated. In particular it links q*d = n and n = d,
            // without assuming that d is nonzero.
            for (factor, other, at, by) in [(x, y, a, b), (y, x, b, a)] {
                if (observed == at) != (at == Number::ZERO || by == Number::ONE) {
                    let same = self.equal(&p, factor)?;
                    let zero = self.equal(factor, &Form::default())?;
                    let one = self.equal(other, &Form::constant(Number::ONE))?;
                    let identity = self.cx.bin(BinOp::Or, zero, one)?;
                    self.roots.push(self.cx.cmp(CmpOpExt::Eq, same, identity)?);
                    return Ok(true);
                }
            }
        }
        if x == y && observed < correct {
            // The tangent of a square is a global lower bound.
            let tangent = self.le(&plane(x, y, a, b)?, &p)?;
            self.roots.push(tangent);
        } else {
            if let Some(left) = remaining {
                if *left == 0 {
                    return Ok(false);
                }
                *left -= 1;
            }
            self.separate(x, y, &p, a, b, observed < correct)?;
        }
        Ok(true)
    }
}

struct Check<'a> {
    cx: &'a mut Context,
    solver: &'a mut Solver,
    roots: &'a [Expr],
    atoms: &'a [(&'a Atom, Expr)],
    rows: Vec<(usize, &'a Factors)>,
    quotients: Vec<(usize, &'a Form, &'a Form)>,
}

impl Check<'_> {
    /// A relaxed point often fixes the product while leaving its factors
    /// free. Try setting one factor directly, or using a rational square
    /// root. This is only a witness proposal. Recompute the entire DAG
    /// and replay the query even if a later change undid an earlier one.
    fn adjust(&self, values: &mut [Number], trial: u32, bounds: &[Range]) -> Result<bool> {
        fn set(f: &Form, target: Number, values: &mut [Number]) -> Result<bool> {
            let &[(i, c)] = &*f.row else {
                return Ok(false);
            };
            let v = target.plus(f.offset.negate()?)?.divide(c)?;
            let changed = values[i as usize] != v;
            values[i as usize] = v;
            Ok(changed)
        }
        let negative = trial & 1 != 0;
        let mut changed = false;
        for &(i, (x, y)) in &self.rows {
            let p = values[i];
            if value(x, values)?.times(value(y, values)?)? == p {
                continue;
            }
            if x == y {
                if let Some(root) = sqrt(p) {
                    changed |= set(x, if negative { root.negate()? } else { root }, values)?;
                }
            } else if trial >= 2 && p != Number::ZERO {
                let a = Range::affine(x, bounds);
                let b = Range::affine(y, bounds);
                if let Some((u, v)) = a.pair(b, p, negative) {
                    changed |= set(x, u, values)?;
                    changed |= set(y, v, values)?;
                }
            } else {
                let (u, v) = if negative { (x, y) } else { (y, x) };
                let mut a = value(u, values)?;
                if a == Number::ZERO {
                    a = if negative {
                        Number::MINUS_ONE
                    } else {
                        Number::ONE
                    };
                    changed |= set(u, a, values)?;
                }
                changed |= set(v, p.divide(a)?, values)?;
            }
        }
        Ok(changed)
    }

    /// Correcting an unconstrained product can leave the entire query
    /// true. Rebuild nested products in creation order, compute every
    /// original comparison, and then check all roots and assumptions.
    fn accept(&mut self, values: &mut [Number], bools: &Assignment) -> Result<bool> {
        // Merge both streams by output column. A quotient can read an
        // earlier product and feed a later product, or vice versa.
        let mut products = self.rows.iter().copied().peekable();
        for &(j, n, d) in &self.quotients {
            while let Some((i, pair)) = products.next_if(|&(i, _)| i < j) {
                values[i] = product(pair, values)?;
            }
            let denominator = value(d, values)?;
            if denominator != Number::ZERO {
                values[j] = value(n, values)?.divide(denominator)?;
            }
        }
        for (i, pair) in products {
            values[i] = product(pair, values)?;
        }
        let mut assignment = bools.clone();
        assignment.reserve(self.atoms.len());
        for &(a, e) in self.atoms {
            let key = self
                .cx
                .symbol_key(self.cx.symbol_id(e)?.expect("comparison"))
                .expect("key");
            assignment.push((key.clone(), BitVec::from_bool(a.holds(values)?)));
        }
        Ok(self
            .solver
            .arithmetic_decision(self.cx, self.roots, Ok(assignment), DecidedBy::RealProducts)?
            .is_some())
    }
}

/// Last attempt to prove a polynomial contradiction. Keep division out
/// of the product expansion, and never rely on candidate assignments.
pub(in super::super) fn refute_products(
    cx: &Context,
    roots: &[Expr],
    theory: &Theory,
    live: &[bool],
    work: &mut Work<'_>,
) -> std::result::Result<bool, Unknown> {
    if live.len() > 512 || roots.len() > 64 || theory.real_quotients().any(|(i, _, _)| live[i]) {
        return Ok(false);
    }
    let Some(products) = &theory.products else {
        return Ok(false);
    };
    work.charge(products.rows.len())?;
    let rows: Vec<_> = products
        .rows
        .iter()
        .filter(|(i, _)| live[*i as usize])
        .map(|(i, pair)| (*i as usize, pair.as_ref()))
        .collect();
    substitution::lifted_refutation(Problem { cx, t: theory }, roots, live.len(), &rows, work)
}

/// A returned point has already passed arithmetic_decision. None is a
/// refutation and every resource or representational limit gives Unknown.
pub(in super::super) fn attempt(
    cx: &mut Context,
    solver: &mut Solver,
    roots: &[Expr],
    theory: &Theory,
    active: &[(&Atom, Expr)],
    live: &[bool],
    work: &mut Work<'_>,
) -> std::result::Result<Option<Vec<Number>>, Unknown> {
    let cfg = solver.config().prove;
    let probes = solver.config().probes.min(4);
    let n = live.len();
    let cap = cfg.max_nodes;
    if n > cap {
        return Err(Unknown::TooLarge { nodes: n });
    }
    work.charge(n + active.len() + roots.len() + theory.applications())?;
    let products = theory.products.as_ref().expect("products");
    let rows: Vec<_> = products
        .rows
        .iter()
        .filter(|(i, _)| live[*i as usize])
        .map(|(i, pair)| (*i as usize, pair.as_ref()))
        .collect();
    let mut r = Relaxation::<true>::new(cx, roots, active).map_err(unsupported)?;
    let mut magnitudes = Magnitudes::default();
    let mut domains = Domains::default();
    let mut facts = witness::Facts::default();
    let mut guarded = Domains::default();
    let (bounds, aliases) = Range::asserted(
        Problem { cx, t: theory },
        roots,
        n,
        &mut magnitudes,
        (&mut domains, Some(&mut guarded)),
        &mut facts,
        work,
    )?;
    if interval::refutes(&facts.bounds, &bounds, &rows, &mut r, work, cap)? {
        return Ok(None);
    }
    let mut derived = Vec::new();
    if univariate::refutes(&facts, &bounds, &rows, &mut derived, work)? {
        return Ok(None);
    }
    r.signed_squares(&rows, &bounds, &derived, work, cap)?;
    if quadratic::refutes(&facts.bounds, &bounds, products, work)? {
        return Ok(None);
    }
    // These proofs use only equations, inequalities and polynomial
    // products. Leave symbolic division to the existing relaxation.
    if !theory.real_quotients().any(|(i, _, _)| live[i])
        && (finite_power::refutes(&facts.bounds, &domains, live, &rows, work)?
            // Extra guarded axes can exceed a tuple cap, so always try
            // the original finite table independently first.
            || (!guarded.is_empty()
                && finite_power::refutes(&facts.bounds, &guarded, live, &rows, work)?)
            || cone::refutes(&facts, live, &rows, work)?
            || substitution::refutes(Problem { cx, t: theory }, roots, n, &rows, work)?)
    {
        return Ok(None);
    }
    let directions = std::mem::take(&mut magnitudes.directions);
    magnitudes.apply(&mut r, &rows, &bounds, work, cap)?;
    let mut question = Check {
        cx,
        solver,
        roots,
        atoms: active,
        rows,
        quotients: theory
            .real_quotients()
            .filter(|&(i, _, _)| live[i])
            .collect(),
    };
    let effort = n
        + question
            .quotients
            .iter()
            .map(|(_, x, y)| 1 + x.row.len() + y.row.len())
            .sum::<usize>()
        + r.cx.len()
        + active.iter().map(|(a, _)| a.row.len() + 1).sum::<usize>()
        + question
            .rows
            .iter()
            .map(|(_, (x, y))| 1 + x.row.len() + y.row.len())
            .sum::<usize>();
    if !directions.is_empty() && effort <= 50_000 {
        for trial in 0..probes {
            work.charge(effort.saturating_mul(2))?;
            let mut exact = vec![Number::ZERO; n];
            if directions.assign(&mut exact, trial).is_ok()
                && matches!(
                    question.accept(&mut exact, &Assignment::default()),
                    Ok(true)
                )
            {
                return Ok(Some(exact));
            }
        }
    }
    r.quotient_bounds(&question.quotients, work, cap)?;
    r.proportional(&question.rows, work, cap)?;
    let dense = question.rows.len() > 64 && question.rows.iter().all(|(_, (x, y))| x == y);
    let mut start = 0;
    for pass in 0..12 {
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        if r.cx.len() > cap {
            return Err(Unknown::TooLarge { nodes: r.cx.len() });
        }
        let (values, bools) = match r.solve(n, work, cap, cfg.max_conflicts)? {
            Trial::Infeasible => return Ok(None),
            Trial::Limit(why) => return Err(why),
            Trial::Point(values, bools) => (values, bools),
        };
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        work.charge(effort)?;
        let mut exact = values.clone();
        if question.accept(&mut exact, &bools).is_ok_and(|ok| ok) {
            return Ok(Some(exact));
        }
        // First keep one relaxed factor. Once the endpoint bounds
        // are active, try a compatible pair in either sign quadrant.
        if pass < 2 && effort <= 50_000 {
            for trial in 2 * pass..probes.min(2 * pass + 2) {
                work.charge(effort.saturating_mul(2))?;
                exact.copy_from_slice(&values);
                if matches!(question.adjust(&mut exact, trial, &bounds), Ok(true))
                    && matches!(question.accept(&mut exact, &bools), Ok(true))
                {
                    return Ok(Some(exact));
                }
            }
        }
        // Give the sign and envelope cuts a chance before a grid of
        // inequalities. Solve short equation chains immediately.
        if pass == u32::from(facts.equations.is_empty())
            && let Some(point) =
                facts.probe(&mut question, &values, &bools, &bounds, effort, work)?
        {
            return Ok(Some(point));
        }
        if pass == 0 {
            if r.root_bounds(&facts, &bounds, &question.rows, work, cap)? {
                return Ok(None);
            }
            r.quadratics(products, &aliases, &bounds, active.len(), work, cap)?;
        }
        let mut changed = false;
        // Preserve all unguarded tangents, but avoid branching on
        // every discrepancy at once in dense systems of squares.
        let mut remaining = 16;
        let rows = &question.rows;
        for (j, &(i, pair)) in rows[start..].iter().chain(&rows[..start]).enumerate() {
            let (x, y) = pair;
            work.charge(1 + x.row.len() + y.row.len())?;
            if pass == 0 {
                r.envelope(x, y, &column(i), &bounds, &domains, dense)
                    .map_err(unsupported)?;
                changed = true;
            } else {
                let previous = remaining;
                changed |= r
                    .refine(i, pair, &values, dense.then_some(&mut remaining))
                    .map_err(unsupported)?;
                if previous > 0 && remaining == 0 {
                    start = (start + j + 1) % rows.len();
                }
            }
            if r.cx.len() > cap {
                return Err(Unknown::TooLarge { nodes: r.cx.len() });
            }
        }
        if !changed {
            break;
        }
    }
    Err(Unknown::Unsupported(
        "incomplete real product refinement".into(),
    ))
}
