//! Feasibility of linear bounds over fractions of any size (the general simplex
//! of Dutertre and de Moura). Rows are permanent equations, so backtracking
//! only takes bounds back. A conflict names the bounds that make a row impossible.

use super::big::{Int, Rat};
use super::{Budget, Stop};
use crate::hash::IdSet;
use crate::prove::sat::Lit;
use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};

/// `a + b*epsilon` for a positive infinitesimal, ordered lexicographically: a
/// strict bound needs no tolerance.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Delta {
    pub(super) a: Rat,
    pub(super) b: Rat,
}

impl Delta {
    fn add_scaled(&self, k: &Rat, o: &Self) -> Self {
        Self {
            a: self.a.add(&k.mul(&o.a)),
            b: if o.b.is_zero() {
                self.b.clone()
            } else {
                self.b.add(&k.mul(&o.b))
            },
        }
    }

    fn sub(&self, o: &Self) -> Self {
        self.add_scaled(&Rat::MINUS_ONE, o)
    }

    fn scale(&self, k: &Rat) -> Self {
        Self {
            a: self.a.mul(k),
            b: self.b.mul(k),
        }
    }
}

impl Delta {
    pub(super) const ZERO: Self = Self {
        a: Rat::ZERO,
        b: Rat::ZERO,
    };

    pub(super) fn plus(&self, k: &Rat, o: &Self) -> Self {
        self.add_scaled(k, o)
    }
}

impl From<Rat> for Delta {
    fn from(a: Rat) -> Self {
        Self { a, b: Rat::ZERO }
    }
}

/// What a bound follows from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum Why {
    Lit(Lit),
    /// Two nodes of the equality graph are in one class.
    Same(u32, u32),
}

#[derive(Clone, Debug)]
struct Bound {
    value: Delta,
    why: Why,
}

const NONE: u32 = u32::MAX;
/// In place of the row of a sum that has none: without a bound it would only make each step
/// longer.
const ASLEEP: u32 = u32::MAX - 1;
/// How often [`Simplex::spread`] looks for values nothing else has.
const ROUNDS: usize = 8;
/// Variables it tries to move for one that others depend on.
const MOVERS: usize = 4;
/// Numbers it finds to be equal to that one.
const TIES: usize = 64;
/// Steps in which a sum without a bound keeps its row.
const IDLE: u8 = 4;

#[derive(Default)]
struct Var {
    value: Delta,
    /// Lower and upper.
    bounds: [Option<Bound>; 2],
    /// The row this variable is the basic one of.
    row: u32,
    /// Rows that may contain it as a nonbasic variable, possibly out of date.
    uses: Vec<u32>,
    /// These are sorted, and none is there twice.
    sorted: bool,
    int: bool,
    /// What a sum is the sum of: variables that are none themselves.
    sum: Box<[(u32, Rat)]>,
    /// Steps since the sum had a bound.
    idle: u8,
}

impl Var {
    fn used_by(&mut self, row: u32) {
        self.uses.push(row);
        self.sorted = false;
    }
}

/// `size` times a basic variable, as a sum of the others. All numbers are whole and have no
/// common divisor: fractions would each need a gcd of their own.
struct Row {
    basic: u32,
    size: Int,
    /// Sorted by variable, without zeros.
    terms: Vec<(u32, Int)>,
}

impl Row {
    fn factor(&self, v: u32) -> Option<&Int> {
        let i = self.terms.binary_search_by_key(&v, |t| t.0).ok()?;
        Some(&self.terms[i].1)
    }

    /// How many times as much the basic variable changes as another one.
    fn rate(&self, k: &Int) -> Rat {
        Rat::new(k.clone(), self.size.clone())
    }

    /// Removes what all numbers have in common.
    fn reduce(&mut self) {
        let least = self.terms.iter().map(|t| &t.1).min_by_key(|k| k.bits());
        let Some(least) = least else {
            self.size = Int::ONE;
            return;
        };
        let mut common = self.size.gcd(least);
        // Most often that divides all the others too, and these are the quotients.
        let mut new = Vec::with_capacity(self.terms.len());
        while !common.is_one() {
            let Some((v, k)) = self.terms.get(new.len()) else {
                self.size = self.size.exact(&common);
                self.terms = new;
                return;
            };
            match k.divided(&common) {
                Some(q) => new.push((*v, q)),
                None => {
                    common = common.gcd(k);
                    new.clear();
                }
            }
        }
    }
}

/// Variables with their factors.
type Sum = Vec<(u32, Rat)>;

/// What every integral solution satisfies: `sum >= bound`, under some bounds.
pub(super) struct Cut {
    pub(super) sum: Vec<(u32, Rat)>,
    pub(super) bound: Rat,
    pub(super) whys: Vec<Why>,
}

#[derive(Default)]
pub(super) struct Simplex {
    vars: Vec<Var>,
    rows: Vec<Row>,
    /// Places among the rows that none has.
    spare: Vec<u32>,
    undo: Vec<(u32, bool, Option<Bound>)>,
    /// Basic variables whose bounds may be violated.
    suspects: BTreeSet<u32>,
    /// Variables with a new bound since the caller last looked.
    pub(super) changed: Vec<u32>,
}

/// `j*a + k*b` for sorted rows. Calls `new` for each variable of `b` missing in `a`.
fn combine(
    a: &[(u32, Int)],
    j: &Int,
    b: &[(u32, Int)],
    k: &Int,
    mut new: impl FnMut(u32),
) -> Vec<(u32, Int)> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut p, mut q) = (0, 0);
    while p < a.len() || q < b.len() {
        let order = match (a.get(p), b.get(q)) {
            (Some(x), Some(y)) => x.0.cmp(&y.0),
            (Some(_), None) => core::cmp::Ordering::Less,
            _ => core::cmp::Ordering::Greater,
        };
        match order {
            core::cmp::Ordering::Less => {
                out.push((a[p].0, a[p].1.mul(j)));
                p += 1;
            }
            core::cmp::Ordering::Greater => {
                new(b[q].0);
                out.push((b[q].0, b[q].1.mul(k)));
                q += 1;
            }
            core::cmp::Ordering::Equal => {
                let c = a[p].1.mul(j).add(&b[q].1.mul(k));
                if !c.is_zero() {
                    out.push((a[p].0, c));
                }
                p += 1;
                q += 1;
            }
        }
    }
    out
}

/// How many words numbers take of so many bits.
fn words(bits: u32) -> usize {
    1 + bits as usize / 64
}

impl Simplex {
    pub(super) fn add_var(&mut self, int: bool) -> u32 {
        self.vars.push(Var {
            row: NONE,
            int,
            ..Var::default()
        });
        self.vars.len() as u32 - 1
    }

    /// A variable equal to a sum. Its terms are sorted by variable, without zeros.
    pub(super) fn add_row(&mut self, terms: &[(u32, Rat)]) -> u32 {
        let int = terms
            .iter()
            .all(|(v, c)| self.vars[*v as usize].int && c.is_int());
        let v = self.add_var(int);
        let mut sum: Vec<(u32, Rat)> = Vec::with_capacity(terms.len());
        for (u, c) in terms {
            match &*self.vars[*u as usize].sum {
                [] => sum.push((*u, c.clone())),
                parts => sum.extend(parts.iter().map(|(t, k)| (*t, k.mul(c)))),
            }
        }
        sum.sort_by_key(|t| t.0);
        sum.dedup_by(|new, old| {
            let same = new.0 == old.0;
            if same {
                old.1 = old.1.add(&new.1);
            }
            same
        });
        sum.retain(|t| !t.1.is_zero());
        let value = self.total(&sum);
        let var = &mut self.vars[v as usize];
        var.sum = sum.into();
        var.value = value;
        // (The sum of nothing is a constant, and stays in the tableau.)
        if var.sum.is_empty() {
            self.wake(v);
        } else {
            var.row = ASLEEP;
        }
        v
    }

    fn total(&self, sum: &[(u32, Rat)]) -> Delta {
        (sum.iter()).fold(Delta::default(), |total, (u, c)| {
            total.add_scaled(c, &self.vars[*u as usize].value)
        })
    }

    /// Gives a sum its row.
    fn wake(&mut self, v: u32) {
        let mut new = Row {
            basic: v,
            size: Int::ONE,
            terms: Vec::new(),
        };
        for (u, c) in &self.vars[v as usize].sum {
            let single = [(*u, Int::ONE)];
            let (part, size) = match self.vars[*u as usize].row {
                NONE => (&single[..], Int::ONE),
                row => {
                    let row = &self.rows[row as usize];
                    (&row.terms[..], row.size.clone())
                }
            };
            // sum / a + c * part / b
            let by = size.mul(c.den());
            let k = new.size.mul(c.num());
            new.terms = combine(&new.terms, &by, part, &k, |_| {});
            new.size = new.size.mul(&by);
            new.reduce();
        }
        let value = self.total(&self.vars[v as usize].sum);
        let r = self.spare.pop().unwrap_or(self.rows.len() as u32);
        for (u, _) in &new.terms {
            self.vars[*u as usize].used_by(r);
        }
        if r as usize == self.rows.len() {
            self.rows.push(new);
        } else {
            self.rows[r as usize] = new;
        }
        let var = &mut self.vars[v as usize];
        var.row = r;
        var.value = value;
        var.idle = 0;
    }

    /// Takes the row from a sum that has had no bound for a while.
    fn tire(&mut self, r: u32) -> bool {
        let row = &mut self.rows[r as usize];
        let x = &mut self.vars[row.basic as usize];
        if x.sum.is_empty() || x.bounds.iter().any(Option::is_some) {
            return false;
        }
        x.idle += 1;
        if x.idle <= IDLE {
            return false;
        }
        x.row = ASLEEP;
        row.basic = NONE;
        row.terms = Vec::new();
        self.spare.push(r);
        true
    }

    pub(super) fn value(&self, v: u32) -> Cow<'_, Delta> {
        let x = &self.vars[v as usize];
        if x.row == ASLEEP {
            Cow::Owned(self.total(&x.sum))
        } else {
            Cow::Borrowed(&x.value)
        }
    }

    /// The value, or that of a while ago for a sum that has no bound.
    pub(super) fn recent(&self, v: u32) -> &Delta {
        &self.vars[v as usize].value
    }

    pub(super) fn is_sum(&self, v: u32) -> bool {
        !self.vars[v as usize].sum.is_empty()
    }

    pub(super) fn is_int(&self, v: u32) -> bool {
        self.vars[v as usize].int
    }

    pub(super) fn bound(&self, v: u32, upper: bool) -> Option<(&Delta, Why)> {
        self.vars[v as usize].bounds[usize::from(upper)]
            .as_ref()
            .map(|b| (&b.value, b.why))
    }

    pub(super) fn mark(&self) -> usize {
        self.undo.len()
    }

    /// The assignment stays: it satisfies the weaker bounds of nonbasic
    /// variables, and `suspects` still names what is left to check.
    pub(super) fn backtrack(&mut self, mark: usize) {
        for (v, upper, old) in self.undo.drain(mark..).rev() {
            self.vars[v as usize].bounds[usize::from(upper)] = old;
        }
    }

    fn violation(&self, v: u32) -> Option<bool> {
        let x = &self.vars[v as usize];
        let beyond =
            |b: &Option<Bound>, side| b.as_ref().is_some_and(|b| x.value.cmp(&b.value) == side);
        if beyond(&x.bounds[0], core::cmp::Ordering::Less) {
            Some(false)
        } else if beyond(&x.bounds[1], core::cmp::Ordering::Greater) {
            Some(true)
        } else {
            None
        }
    }

    /// Adds a bound, or returns the two that contradict each other.
    pub(super) fn assert(
        &mut self,
        v: u32,
        upper: bool,
        value: &Delta,
        why: Why,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Why>>, Stop> {
        if self.vars[v as usize].row == ASLEEP {
            budget.charge(self.vars[v as usize].sum.len())?;
            self.wake(v);
        }
        let side = usize::from(upper);
        self.vars[v as usize].idle = 0;
        let x = &self.vars[v as usize];
        let stronger = |b: &Bound| {
            if upper {
                *value < b.value
            } else {
                *value > b.value
            }
        };
        if !x.bounds[side].as_ref().is_none_or(stronger) {
            return Ok(None);
        }
        if let Some(b) = &x.bounds[1 - side]
            && if upper {
                *value < b.value
            } else {
                *value > b.value
            }
        {
            return Ok(Some(vec![b.why, why]));
        }
        let moved = x.row == NONE
            && if upper {
                x.value > *value
            } else {
                x.value < *value
            };
        let target = moved.then(|| value.clone());
        let value = value.clone();
        let old = self.vars[v as usize].bounds[side].replace(Bound { value, why });
        self.undo.push((v, upper, old));
        self.changed.push(v);
        if let Some(target) = target {
            self.shift(v, target, budget)?;
        } else if self.vars[v as usize].row != NONE {
            self.suspects.insert(v);
        }
        Ok(None)
    }

    /// The rows that may contain the nonbasic variable `v`, once each. Takes the list.
    fn take_uses(&mut self, v: u32) -> Vec<u32> {
        let x = &mut self.vars[v as usize];
        let mut uses = std::mem::take(&mut x.uses);
        if !x.sorted {
            uses.sort_unstable();
            uses.dedup();
            x.sorted = true;
        }
        uses
    }

    /// Moves a nonbasic variable and every basic one that depends on it.
    fn shift(&mut self, v: u32, target: Delta, budget: &mut Budget<'_>) -> Result<(), Stop> {
        debug_assert_eq!(self.vars[v as usize].row, NONE, "others depend on it");
        let d = target.sub(&self.vars[v as usize].value);
        self.vars[v as usize].value = target;
        let mut uses = self.take_uses(v);
        uses.retain(|&r| {
            let row = &self.rows[r as usize];
            let Some(c) = row.factor(v) else {
                return false;
            };
            let x = &mut self.vars[row.basic as usize];
            x.value.a.add_part(c, &row.size, &d.a);
            if !d.b.is_zero() {
                x.value.b.add_part(c, &row.size, &d.b);
            }
            self.suspects.insert(row.basic);
            true
        });
        let done = budget.charge((uses.len() + 1) * words(d.a.bits()));
        self.vars[v as usize].uses = uses;
        done
    }

    /// Exchanges the basic variable of row `r` with `v`, one of its terms.
    fn pivot(&mut self, r: u32, v: u32, budget: &mut Budget<'_>) -> Result<(), Stop> {
        let Row { basic, size, terms } = &mut self.rows[r as usize];
        let old = std::mem::replace(basic, v);
        let at = terms.binary_search_by_key(&v, |t| t.0).expect("a term");
        // size * old = k * v + rest becomes k * v = size * old - rest.
        let k = terms.remove(at).1;
        let mut k = std::mem::replace(size, k);
        if size.is_negative() {
            *size = size.neg();
            k = k.neg();
        } else {
            for t in terms.iter_mut() {
                t.1 = t.1.neg();
            }
        }
        let place = terms.partition_point(|t| t.0 < old);
        terms.insert(place, (old, k));
        let (size, pivot) = (size.clone(), std::mem::take(terms));
        self.vars[old as usize].row = NONE;
        self.vars[old as usize].used_by(r);
        self.vars[v as usize].row = r;
        let uses = self.take_uses(v);
        let mut done = Ok(());
        for s in uses {
            if s == r {
                continue;
            }
            let row = &self.rows[s as usize];
            let Ok(at) = row.terms.binary_search_by_key(&v, |t| t.0) else {
                continue;
            };
            if self.tire(s) {
                continue;
            }
            let row = &mut self.rows[s as usize];
            let c = row.terms.remove(at).1;
            let vars = &mut self.vars;
            let common = c.gcd(&size);
            let (j, k) = (size.exact(&common), c.exact(&common));
            let long = words(j.bits().max(k.bits()).max(row.size.bits()));
            done = done.and(budget.charge((row.terms.len() + pivot.len()) * long));
            row.terms = combine(&row.terms, &j, &pivot, &k, |u| {
                vars[u as usize].used_by(s);
            });
            row.size = row.size.mul(&j);
            row.reduce();
        }
        self.rows[r as usize].terms = pivot;
        done
    }

    /// Sums of others that a variable is, but for a number, as far as they can still change:
    /// by its row, and with `all` by sums with a fixed value that it is part of. The first is
    /// empty if the bounds leave but one value.
    pub(super) fn ways(&self, v: u32, all: bool) -> Vec<Sum> {
        let x = &self.vars[v as usize];
        let row = |r: u32| &self.rows[r as usize];
        let rest = |r: &Row, by: &Int| -> Sum {
            let terms = r.terms.iter().filter(|t| t.0 != v && !self.is_fixed(t.0));
            terms
                .map(|(t, k)| (*t, Rat::new(k.clone(), by.clone())))
                .collect()
        };
        let mut out = Vec::new();
        match x.row {
            _ if self.is_fixed(v) => out.push(Vec::new()),
            NONE | ASLEEP => {
                out.push(vec![(v, Rat::ONE)]);
                if all {
                    let ties = x.uses.iter().take(TIES).map(|&r| row(r));
                    // (Some rows are without the variable by now, or without any.)
                    let ties = ties.filter_map(|r| r.factor(v).map(|k| (r, k)));
                    let ties = ties.filter(|(r, _)| self.is_fixed(r.basic));
                    out.extend(ties.take(MOVERS).map(|(r, k)| rest(r, &k.neg())));
                }
            }
            r => out.push(rest(row(r), &row(r).size)),
        }
        out
    }

    /// The `k` for which the bounds leave no other values than some with `u = k * v + m`, where
    /// `m` is what it is for those they have, by ways to write the two.
    pub(super) fn relation(u: &[Sum], v: &[Sum]) -> Option<Rat> {
        let pairs = u.iter().flat_map(|a| v.iter().map(move |b| (a, b)));
        for (a, b) in pairs.filter(|(a, b)| a.len() == b.len()) {
            let (Some(x), Some(y)) = (a.first(), b.first()) else {
                continue;
            };
            let k = x.1.div(&y.1);
            if (a.iter().zip(b)).all(|(x, y)| x.0 == y.0 && x.1 == y.1.mul(&k)) {
                return Some(k);
            }
        }
        None
    }

    /// Finds values within all bounds, or the bounds that rule them out.
    pub(super) fn check(&mut self, budget: &mut Budget<'_>) -> Result<Option<Vec<Why>>, Stop> {
        let mut pivots = 0u32;
        while let Some(&b) = self.suspects.first() {
            budget.charge(1)?;
            let Some(upper) = self.violation(b) else {
                self.suspects.pop_first();
                continue;
            };
            let r = self.vars[b as usize].row;
            if r == NONE {
                // It left the basis and moved to its bound then.
                self.suspects.pop_first();
                continue;
            }
            // Which nonbasic variables can still move in the needed direction?
            // Fill-in decides between them until cycling becomes possible.
            let bland = pivots > 200;
            let row = &self.rows[r as usize];
            budget.charge(row.terms.len())?;
            let mut best: Option<(usize, u32)> = None;
            for (v, c) in &row.terms {
                let x = &self.vars[*v as usize];
                let rises = c.is_negative() == upper;
                let free = x.bounds[usize::from(rises)].as_ref().is_none_or(|b| {
                    if rises {
                        x.value < b.value
                    } else {
                        x.value > b.value
                    }
                });
                if free && best.is_none_or(|(n, _)| !bland && x.uses.len() < n) {
                    best = Some((x.uses.len(), *v));
                }
            }
            let side = usize::from(upper);
            let Some((_, v)) = best else {
                let mut whys = vec![
                    self.vars[b as usize].bounds[side]
                        .as_ref()
                        .expect("violated")
                        .why,
                ];
                for (v, c) in &row.terms {
                    let at = usize::from(c.is_negative() == upper);
                    let bound = self.vars[*v as usize].bounds[at].as_ref();
                    whys.push(bound.expect("blocked").why);
                }
                return Ok(Some(whys));
            };
            let c = Rat::new(row.size.clone(), row.factor(v).expect("chosen").clone());
            let x = &self.vars[b as usize];
            let target = x.bounds[side].as_ref().expect("violated").value.clone();
            let step = target.sub(&x.value).scale(&c);
            let moved = self.vars[v as usize].value.add_scaled(&Rat::ONE, &step);
            self.shift(v, moved, budget)?;
            self.suspects.remove(&b);
            self.pivot(r, v, budget)?;
            self.suspects.insert(v);
            pivots += 1;
        }
        Ok(None)
    }

    /// Moves variables within their bounds so that these take different values where they
    /// can. Unrelated variables all start at zero, which says nothing about them.
    pub(super) fn spread(&mut self, wanted: &[u32], budget: &mut Budget<'_>) -> Result<(), Stop> {
        let mut count: HashMap<Rat, u32> = HashMap::with_capacity(wanted.len());
        for &c in wanted {
            *count.entry(self.value(c).a.clone()).or_default() += 1;
        }
        if count.len() == wanted.len() {
            return Ok(());
        }
        let among: IdSet<u32> = wanted.iter().copied().collect();
        // One that has moved can leave room for others.
        for _ in 0..ROUNDS {
            let mut moved = false;
            for (i, &c) in wanted.iter().enumerate() {
                if count[&self.value(c).a] == 1 {
                    continue;
                }
                for m in self.movers(c, budget)? {
                    budget.charge(self.vars[m as usize].uses.len())?;
                    if let Some(to) = self.free_step(m, i, &among, &mut count) {
                        self.shift(m, to, budget)?;
                        moved = true;
                        break;
                    }
                }
            }
            if !moved {
                break;
            }
        }
        Ok(())
    }

    fn is_fixed(&self, v: u32) -> bool {
        match &self.vars[v as usize].bounds {
            [Some(l), Some(u)] => l.value == u.value,
            _ => false,
        }
    }

    /// Nonbasic variables whose steps move this one. What has to stay equal moves together:
    /// a sum with a fixed value leaves the basis for that.
    fn movers(&mut self, v: u32, budget: &mut Budget<'_>) -> Result<Vec<u32>, Stop> {
        let mut movers = Vec::new();
        for _ in 0..TIES {
            movers.clear();
            match self.vars[v as usize].row {
                NONE => movers.push(v),
                r => {
                    let terms = self.rows[r as usize].terms.iter().map(|t| t.0);
                    movers.extend(terms.filter(|&t| !self.is_fixed(t)).take(MOVERS));
                }
            }
            let tied = movers.iter().find_map(|&m| {
                let rows = &self.vars[m as usize].uses;
                let tied = |&&r: &&u32| {
                    let row = &self.rows[r as usize];
                    row.factor(m).is_some() && self.is_fixed(row.basic)
                };
                Some((*rows.iter().find(tied)?, m))
            });
            let Some((r, m)) = tied else {
                return Ok(movers);
            };
            self.pivot(r, m, budget)?;
        }
        // Too many ties: it stays where it is.
        Ok(Vec::new())
    }

    /// How far a nonbasic variable can move down and up within all bounds, in steps of `unit`.
    /// `users` are the variables that move with it, and how fast.
    fn room(&self, v: u32, users: &[(Rat, u32)], unit: &Int) -> [Option<Int>; 2] {
        let one = (Rat::ONE, v);
        let unit = Rat::from(unit.clone());
        let mut room: [Option<Int>; 2] = [None, None];
        for (k, y) in users.iter().chain([&one]) {
            let y = &self.vars[*y as usize];
            for (side, bound) in y.bounds.iter().enumerate() {
                let Some(b) = bound else { continue };
                let left = b.value.sub(&y.value);
                let steps = left.a.div(&k.mul(&unit));
                let up = (side == 1) != k.is_negative();
                let whole = if up { steps.floor() } else { steps.ceil() };
                // (At the bound itself an infinitesimal can be in the way.)
                let blocked = steps.is_int()
                    && if side == 1 {
                        left.b.is_negative()
                    } else {
                        left.b > Rat::ZERO
                    };
                let whole = match (blocked, up) {
                    (false, _) => whole,
                    (true, true) => whole.sub(&Int::ONE),
                    (true, false) => whole.add(&Int::ONE),
                };
                let end = &mut room[usize::from(up)];
                let nearer = |old: &Int| if up { whole < *old } else { whole > *old };
                if end.as_ref().is_none_or(nearer) {
                    *end = Some(whole);
                }
            }
        }
        room
    }

    /// Another value for a nonbasic variable that keeps every bound and every integer, and
    /// leaves fewer of `among` with a value that others have. `count` says how many have it.
    fn free_step(
        &self,
        v: u32,
        salt: usize,
        among: &IdSet<u32>,
        count: &mut HashMap<Rat, u32>,
    ) -> Option<Delta> {
        let x = &self.vars[v as usize];
        let mut users: Vec<(Rat, u32)> = (x.uses.iter())
            .filter_map(|&r| {
                let row = &self.rows[r as usize];
                Some((row.rate(row.factor(v)?), row.basic))
            })
            .collect();
        users.sort_unstable_by_key(|u| u.1);
        users.dedup_by_key(|u| u.1);
        let mut unit = Int::ONE;
        for (k, y) in &users {
            if self.vars[*y as usize].int {
                unit = unit.mul(&Rat::new(k.den().clone(), unit.gcd(k.den())).floor());
            }
        }
        let [low, high] = self.room(v, &users, &unit);
        let zero = Int::ZERO;
        if low.as_ref().is_some_and(|l| *l >= zero) && high.as_ref().is_some_and(|h| *h <= zero) {
            return None;
        }
        let one = Rat::ONE;
        let moved: Vec<(&Rat, &Rat)> = ([(&one, v)].into_iter())
            .chain(users.iter().map(|(k, y)| (k, *y)))
            .filter(|(_, y)| among.contains(y))
            .map(|(k, y)| (k, &self.recent(y).a))
            .collect();
        let shared = moved.iter().filter(|(_, a)| count[*a] > 1).count();
        for (_, a) in &moved {
            *count.get_mut(*a).expect("counted") -= 1;
        }
        let far = Int::from(salt as i64 + 1);
        let wide = far.add(&Int::from(among.len() as i64));
        let mut steps: Vec<Int> = Vec::with_capacity(16);
        if high.is_none() {
            steps.extend([far.clone(), wide.clone()]);
        }
        if low.is_none() {
            steps.extend([far.neg(), wide.neg()]);
        }
        if let (Some(l), Some(h)) = (&low, &high) {
            // Places all over the range, not the same for each.
            const PLACES: i64 = 8;
            let width = h.sub(l);
            for k in 0..PLACES {
                let k = Int::from((k + salt as i64) % PLACES + 1);
                steps.push(l.add(&width.mul(&k).euclid(&PLACES.into()).0));
            }
        }
        steps.extend([1, -1, 2, -2, 3, -3].map(Int::from));
        let inside = |n: &Int| {
            !n.is_zero()
                && low.as_ref().is_none_or(|l| n >= l)
                && high.as_ref().is_none_or(|h| n <= h)
        };
        let found = steps.iter().filter(|n| inside(n)).find_map(|n| {
            let d = Rat::from(unit.mul(n));
            let new: Vec<Rat> = moved.iter().map(|(k, a)| a.add(&k.mul(&d))).collect();
            let mut taken: HashSet<&Rat> = HashSet::with_capacity(new.len());
            let still = (new.iter())
                .filter(|a| count.get(a).is_some_and(|&n| n > 0) || !taken.insert(a))
                .count();
            (still < shared).then(|| (x.value.add_scaled(&Rat::ONE, &d.into()), new))
        });
        let Some((to, new)) = found else {
            for (_, a) in moved {
                *count.get_mut(a).expect("counted") += 1;
            }
            return None;
        };
        for a in new {
            *count.entry(a).or_default() += 1;
        }
        Some(to)
    }

    /// A row that whole numbers cannot satisfy: what is fixed in it is no multiple of the
    /// coefficients of the others. One part may be a fraction. The others then leave it only
    /// evenly spaced values, and its bounds may have none between them.
    pub(super) fn divisibility(&self, budget: &mut Budget<'_>) -> Result<Option<Vec<Why>>, Stop> {
        'rows: for row in self.rows.iter().filter(|r| r.basic != NONE) {
            budget.charge(row.terms.len() + 1)?;
            let own = (row.basic, row.size.neg());
            // What the whole parts with no fixed value have in common.
            let mut step = Int::ZERO;
            let mut fixed = Rat::ZERO;
            let mut other: Option<(&Var, &Int)> = None;
            let mut whys = Vec::new();
            for (v, c) in row.terms.iter().chain([&own]) {
                let x = &self.vars[*v as usize];
                match &x.bounds {
                    [Some(l), Some(u)] if l.value == u.value => {
                        fixed = fixed.add(&l.value.a.mul(&c.clone().into()));
                        whys.extend([l.why, u.why]);
                    }
                    _ if x.int => step = step.gcd(c),
                    _ if other.is_none() => other = Some((x, c)),
                    _ => continue 'rows,
                }
            }
            if step.is_zero() {
                continue;
            }
            // The whole parts add up to any multiple of this, and to nothing else.
            let step = Rat::from(step);
            let Some((x, c)) = other else {
                if !fixed.div(&step).is_int() {
                    return Ok(Some(whys));
                }
                continue;
            };
            let [Some(low), Some(high)] = &x.bounds else {
                continue;
            };
            let c = Rat::from(c.clone());
            let (step, start) = (step.div(&c.abs()), fixed.neg().div(&c));
            let at = low.value.a.sub(&start).div(&step);
            let mut first = Rat::from(at.neg().floor().neg());
            if first == at && !low.value.b.is_zero() {
                first = first.add(&Rat::ONE);
            }
            let first = Delta::from(start.add(&step.mul(&first)));
            if first > high.value {
                whys.extend([low.why, high.why]);
                return Ok(Some(whys));
            }
        }
        Ok(None)
    }

    /// A Gomory mixed-integer cut from the row of the integral variable `v`,
    /// whose value is a fraction. `None` when a variable that matters is at no bound.
    pub(super) fn cut(&self, v: u32) -> Option<Cut> {
        let x = &self.vars[v as usize];
        if matches!(x.row, NONE | ASLEEP) {
            return None;
        }
        let row = &self.rows[x.row as usize];
        // Whole multiples of integers change nothing about the fraction, whatever they are.
        let whole = |u: u32, c: &Rat| self.vars[u as usize].int && c.is_int();
        let terms: Vec<(u32, Rat)> = row.terms.iter().map(|(u, k)| (*u, row.rate(k))).collect();
        let rest = (terms.iter())
            .filter(|(u, c)| !whole(*u, c))
            .fold(Delta::ZERO, |sum, (u, c)| {
                sum.plus(c, &self.vars[*u as usize].value)
            });
        let f = rest.a.sub(&rest.a.floor().into());
        if f.is_zero() || !rest.b.is_zero() {
            return None;
        }
        let g = Rat::ONE.sub(&f);
        let mut sum = Vec::with_capacity(row.terms.len());
        let mut bound = Rat::ONE;
        let mut whys = Vec::new();
        for (u, c) in &terms {
            if whole(*u, c) {
                continue;
            }
            let y = &self.vars[*u as usize];
            if let [Some(l), Some(h)] = &y.bounds
                && l.value == h.value
            {
                whys.extend([l.why, h.why]);
                continue;
            }
            // Write the variable as its distance from the bound it is at.
            let at = |b: &Option<Bound>| b.as_ref().filter(|b| b.value == y.value).cloned();
            let (b, sign) = match (at(&y.bounds[0]), at(&y.bounds[1])) {
                (Some(b), _) => (b, false),
                (_, Some(b)) => (b, true),
                _ => return None,
            };
            if !b.value.b.is_zero() {
                return None;
            }
            whys.push(b.why);
            let c = if sign { c.neg() } else { c.clone() };
            let k = if y.int && b.value.a.is_int() {
                let part = c.sub(&c.floor().into());
                if part.is_zero() {
                    continue;
                }
                if part <= g {
                    part.div(&g)
                } else {
                    Rat::ONE.sub(&part).div(&f)
                }
            } else if c.is_negative() {
                c.neg().div(&f)
            } else {
                c.div(&g)
            };
            let k = if sign { k.neg() } else { k };
            bound = bound.add(&k.mul(&b.value.a));
            sum.push((*u, k));
        }
        Some(Cut { sum, bound, whys })
    }

    /// A value for epsilon that keeps every bound.
    pub(super) fn epsilon(&self) -> Rat {
        let mut e = Rat::ONE;
        for x in &self.vars {
            for (i, b) in x.bounds.iter().enumerate() {
                let Some(b) = b else { continue };
                let gap = if i == 0 {
                    x.value.sub(&b.value)
                } else {
                    b.value.sub(&x.value)
                };
                if gap.b.is_negative() {
                    let most = gap.a.div(&gap.b.neg());
                    if most < e {
                        e = most;
                    }
                }
            }
        }
        // Strictly inside: a value on the limit itself could meet another one.
        e.div(&Rat::from(2))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    /// What is said to be a multiple of another variable and a number stays that wherever the
    /// variables move that still can.
    #[test]
    fn related_variables_move_together() {
        let mut rng = Rng(63);
        let mut found = 0;
        for _ in 0..3000 {
            let mut budget = Budget::unlimited();
            let mut s = Simplex::default();
            for _ in 0..4 {
                s.add_var(false);
            }
            for r in 0..3u32 {
                let mut k = |v: u32| (v, Rat::from([-2, -1, 1, 3][rng.below(4) as usize]));
                let row = s.add_row(&[k(r), k(r + 1)]);
                if rng.below(3) > 0 {
                    let at = Delta::from(Rat::from(rng.below(5) as i64 - 2));
                    for upper in [false, true] {
                        let clash = s.assert(row, upper, &at, Why::Lit(Lit(0)), &mut budget);
                        assert!(clash.unwrap().is_none());
                    }
                }
            }
            assert!(s.check(&mut budget).unwrap().is_none());
            let apart = |s: &Simplex, (u, v): (u32, u32), k: &Rat| {
                let (x, y) = (s.value(u).a.clone(), s.value(v).a.clone());
                x.sub(&y.mul(k))
            };
            let pairs = (0..7).flat_map(|u| (0..7).map(move |v| (u, v)));
            let known: Vec<_> = pairs
                .filter(|p| p.0 != p.1)
                .filter_map(|p| {
                    Some((
                        p,
                        Simplex::relation(&s.ways(p.0, true), &s.ways(p.1, true))?,
                    ))
                })
                .map(|(p, k)| (p, apart(&s, p, &k), k))
                .collect();
            found += known.len();
            for v in 0..7 {
                if s.vars[v as usize].row == NONE && !s.is_fixed(v) {
                    let to = s.value(v).a.add(&Rat::from(1 + rng.below(3) as i64));
                    s.shift(v, to.into(), &mut budget).unwrap();
                    assert!(s.check(&mut budget).unwrap().is_none());
                }
            }
            for (p, more, k) in known {
                assert!(apart(&s, p, &k) == more, "{p:?}");
            }
        }
        assert!(found > 3000, "{found}");
    }

    /// A row is only refuted when no whole numbers, with a fraction for the last variable,
    /// are within the bounds that it names.
    #[test]
    fn refuted_rows_have_no_solution_on_a_grid() {
        let mut rng = Rng(60);
        let (mut refuted, mut mixed) = (0, 0);
        for _ in 0..6000 {
            let mut budget = Budget::unlimited();
            let mut s = Simplex::default();
            for v in 0..3 {
                s.add_var(v < 2);
            }
            let ks = [2, 3, 4, 6, -2, -3, -4, 1];
            let mut pick = || Rat::from(ks[rng.below(8) as usize]);
            let terms: Vec<_> = (0..3).map(|v| (v, pick())).collect();
            let form = s.add_row(&terms);
            let mut bounds = Vec::new();
            // Narrow bounds on the sum and on the fraction, now and then on a whole part.
            for v in [form, 2, 0].into_iter().take(2 + rng.below(4) as usize / 3) {
                let low = Rat::new(Int::from(rng.below(9) as i64 - 4), Int::from(2));
                let width = Rat::new(Int::from(rng.below(3) as i64), Int::from(2));
                for (upper, a) in [(false, low.clone()), (true, low.add(&width))] {
                    let strict = !width.is_zero() && rng.below(2) == 0;
                    let b = match (strict, upper) {
                        (false, _) => Rat::ZERO,
                        (_, true) => Rat::MINUS_ONE,
                        _ => Rat::ONE,
                    };
                    let why = Why::Lit(Lit(bounds.len() as u32));
                    bounds.push((v, upper, strict, a.clone()));
                    let clash = s.assert(v, upper, &Delta { a, b }, why, &mut budget);
                    assert!(clash.unwrap().is_none());
                }
            }
            if s.check(&mut budget).unwrap().is_some() {
                continue;
            }
            let Some(whys) = s.divisibility(&mut budget).unwrap() else {
                continue;
            };
            refuted += 1;
            let named: Vec<_> = (whys.iter())
                .map(|w| {
                    let Why::Lit(l) = w else { unreachable!() };
                    &bounds[l.0 as usize]
                })
                .collect();
            mixed += usize::from(named.iter().any(|b| b.2));
            for k in 0..15 * 15 * 97 {
                let point = [
                    Rat::from(k % 15 - 7),
                    Rat::from(k / 15 % 15 - 7),
                    Rat::new(Int::from(k / 225 - 48), Int::from(12)),
                ];
                let value = |v: u32| {
                    if v == form {
                        (terms.iter())
                            .fold(Rat::ZERO, |t, (u, c)| t.add(&c.mul(&point[*u as usize])))
                    } else {
                        point[v as usize].clone()
                    }
                };
                let inside = named.iter().all(|(v, upper, strict, a)| {
                    let x = value(*v);
                    let good = if *upper { x < *a } else { x > *a };
                    good || !strict && x == *a
                });
                assert!(!inside, "{point:?} {terms:?} {named:?}");
            }
        }
        assert!(refuted > 200 && mixed > 50, "{refuted} {mixed}");
    }

    /// Every integer point within the bounds satisfies a cut, and the point it was made for
    /// does not.
    #[test]
    fn cuts_keep_every_integer_point() {
        let mut rng = Rng(59);
        let mut made = 0;
        for _ in 0..4000 {
            let mut budget = Budget::unlimited();
            let mut s = Simplex::default();
            for _ in 0..3 {
                s.add_var(true);
            }
            let mut forms = Vec::new();
            for _ in 0..1 + rng.below(3) {
                let terms: Vec<_> = (0..3)
                    .map(|v| {
                        (
                            v,
                            Rat::from([-5, -3, -2, 1, 2, 3, 4, 7][rng.below(8) as usize]),
                        )
                    })
                    .collect();
                forms.push((s.add_row(&terms), terms));
            }
            let mut bounds = Vec::new();
            for k in 0..4 {
                let v = rng.below(s.vars.len() as u64) as u32;
                let upper = rng.below(2) == 0;
                let value = Rat::from(rng.below(15) as i64 - 7);
                bounds.push((v, upper, value.clone()));
                let why = Why::Lit(Lit(k));
                let _ = s.assert(v, upper, &value.into(), why, &mut budget).unwrap();
            }
            if s.check(&mut budget).unwrap().is_some() {
                continue;
            }
            for v in 0..s.vars.len() as u32 {
                let Some(cut) = s.cut(v) else { continue };
                made += 1;
                let at = |value: &dyn Fn(u32) -> Rat| {
                    let sum =
                        (cut.sum.iter()).fold(Rat::ZERO, |sum, (u, k)| sum.add(&value(*u).mul(k)));
                    sum >= cut.bound
                };
                assert!(!at(&|u| s.value(u).a.clone()), "a cut that cuts nothing");
                for k in 0..13i64.pow(3) {
                    let point = [k % 13 - 6, k / 13 % 13 - 6, k / 169 - 6].map(Rat::from);
                    let value = |u: u32| match forms.iter().find(|f| f.0 == u) {
                        None => point[u as usize].clone(),
                        Some((_, terms)) => (terms.iter())
                            .fold(Rat::ZERO, |sum, (t, k)| sum.add(&point[*t as usize].mul(k))),
                    };
                    let inside = (bounds.iter()).all(|(v, upper, b)| {
                        let x = value(*v);
                        if *upper { x <= *b } else { x >= *b }
                    });
                    assert!(!inside || at(&value), "{point:?} is cut off");
                }
            }
        }
        assert!(made > 300, "{made} cuts");
    }

    /// Values that move apart stay within all bounds, and sums stay sums.
    #[test]
    fn spreading_keeps_bounds_sums_and_integers() {
        let mut rng = Rng(61);
        let mut apart = 0;
        for _ in 0..1200 {
            let mut budget = Budget::unlimited();
            let mut s = Simplex::default();
            // Sometimes a chain of numbers that have to stay equal, longer than one look goes.
            let chain = if rng.below(4) == 0 {
                TIES as u32 + 9
            } else {
                0
            };
            let n = 3 + rng.below(6) as u32 + chain;
            for v in 0..n {
                s.add_var(v % 3 != 0);
            }
            let mut sums = Vec::new();
            let mut bounds = Vec::new();
            for v in 1..chain {
                let terms = vec![(v - 1, Rat::ONE), (v, Rat::MINUS_ONE)];
                let sum = s.add_row(&terms);
                for upper in [false, true] {
                    let clash = s.assert(sum, upper, &Delta::ZERO, Why::Lit(Lit(99)), &mut budget);
                    assert!(clash.unwrap().is_none());
                    bounds.push((sum, upper, Rat::ZERO));
                }
                sums.push((sum, terms));
            }
            for _ in 0..rng.below(8) {
                let (a, b) = (rng.below(n.into()) as u32, rng.below(n.into()) as u32);
                if a == b {
                    continue;
                }
                let k = Rat::from([-1, -1, -1, 1, 2, -3][rng.below(6) as usize]);
                let mut terms = vec![(a, Rat::ONE), (b, k)];
                terms.sort_unstable_by_key(|t| t.0);
                sums.push((s.add_row(&terms), terms));
            }
            for k in 0..rng.below(10) as u32 {
                let v = rng.below(s.vars.len() as u64) as u32;
                // Often two that make an equation.
                let a = Rat::from(rng.below(3) as i64 - 1);
                for upper in [rng.below(3) > 0, rng.below(2) == 0] {
                    let why = Why::Lit(Lit(k));
                    let clash = s.assert(v, upper, &a.clone().into(), why, &mut budget);
                    if clash.unwrap().is_none() {
                        bounds.push((v, upper, a.clone()));
                    }
                }
            }
            if s.check(&mut budget).unwrap().is_some() {
                continue;
            }
            let whole = |s: &Simplex| (0..n).all(|v| v % 3 == 0 || s.value(v).a.is_int());
            if !whole(&s) {
                continue;
            }
            let wanted: Vec<u32> = (0..n).collect();
            let values = |s: &Simplex| -> HashSet<Rat> {
                wanted.iter().map(|&v| s.value(v).a.clone()).collect()
            };
            let before = values(&s).len();
            s.spread(&wanted, &mut budget).unwrap();
            assert!(values(&s).len() >= before);
            apart += values(&s).len() - before;
            assert!(whole(&s));
            for (v, upper, a) in &bounds {
                let x = &s.value(*v).a;
                assert!(if *upper { x <= a } else { x >= a }, "{x:?} past {a:?}");
            }
            for (v, terms) in &sums {
                let sum = (terms.iter()).fold(Rat::ZERO, |t, (u, c)| t.add(&s.value(*u).a.mul(c)));
                assert_eq!(sum, s.value(*v).a);
            }
        }
        assert!(apart > 800, "{apart}");
    }

    /// Checks the answers of random systems with backtracking: a feasible
    /// assignment satisfies every bound and row, and a refutation still holds
    /// when only the bounds it names are asserted.
    #[test]
    fn assignments_and_refutations_hold_for_random_systems() {
        let mut rng = Rng(3);
        let (mut feasible, mut refuted) = (0, 0);
        for _ in 0..400 {
            let mut budget = Budget::unlimited();
            let mut s = Simplex::default();
            let n = 2 + rng.below(4) as u32;
            for _ in 0..n {
                s.add_var(false);
            }
            let mut forms = Vec::new();
            for _ in 0..1 + rng.below(6) {
                let terms: Vec<_> = (0..n)
                    .filter_map(|v| {
                        let c = rng.below(7) as i64 - 3;
                        (c != 0).then(|| (v, Rat::from(c)))
                    })
                    .collect();
                if terms.is_empty() {
                    continue;
                }
                forms.push((s.add_row(&terms), terms));
            }
            let total = s.vars.len() as u64;
            // Bound k carries the literal k.
            let mut stack: Vec<(u32, bool, Delta)> = Vec::new();
            let mut marks = Vec::new();
            for _ in 0..30 {
                if !marks.is_empty() && rng.below(4) == 0 {
                    let (m, len) = marks.swap_remove(rng.below(marks.len() as u64) as usize);
                    marks.retain(|&(other, _)| other < m);
                    s.backtrack(m);
                    stack.truncate(len);
                }
                marks.push((s.mark(), stack.len()));
                let upper = rng.below(2) == 0;
                let strict = if rng.below(3) == 0 {
                    Rat::ONE
                } else {
                    Rat::ZERO
                };
                let value = Delta {
                    a: Rat::from(rng.below(13) as i64 - 6),
                    b: if upper { strict.neg() } else { strict },
                };
                let v = rng.below(total) as u32;
                stack.push((v, upper, value.clone()));
                let why = Why::Lit(Lit(stack.len() as u32 - 1));
                let mut conflict = s.assert(v, upper, &value, why, &mut budget).unwrap();
                if conflict.is_none() {
                    conflict = s.check(&mut budget).unwrap();
                }
                if let Some(whys) = conflict {
                    refuted += 1;
                    let mut t = Simplex::default();
                    for _ in 0..n {
                        t.add_var(false);
                    }
                    for (_, terms) in &forms {
                        t.add_row(terms);
                    }
                    let mut again = None;
                    for w in whys {
                        let Why::Lit(l) = w else { unreachable!() };
                        let (v, upper, value) = stack[l.0 as usize].clone();
                        again = again.or(t.assert(v, upper, &value, w, &mut budget).unwrap());
                    }
                    assert!(again.or(t.check(&mut budget).unwrap()).is_some());
                    let (m, len) = marks.pop().unwrap();
                    s.backtrack(m);
                    stack.truncate(len);
                } else {
                    feasible += 1;
                    let e = s.epsilon();
                    let value = |v: u32| {
                        let d = s.value(v);
                        d.a.add(&d.b.mul(&e))
                    };
                    for (v, terms) in &forms {
                        let sum = terms
                            .iter()
                            .fold(Rat::ZERO, |t, (u, c)| t.add(&c.mul(&value(*u))));
                        assert_eq!(sum, value(*v));
                    }
                    for (v, upper, b) in &stack {
                        let x = value(*v);
                        let strict = !b.b.is_zero();
                        let good = if *upper { x < b.a } else { x > b.a };
                        assert!(good || !strict && x == b.a);
                    }
                }
            }
        }
        assert!(feasible > 2_000 && refuted > 500, "{feasible} {refuted}");
    }
}
