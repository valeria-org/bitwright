//! Feasibility of linear bounds over fractions of any size (the general simplex
//! of Dutertre and de Moura). Rows are permanent equations, so backtracking
//! only takes bounds back. A conflict names the bounds that make a row impossible.

use super::big::{Int, Rat};
use super::{Budget, Stop};
use crate::hash::IdSet;
use crate::prove::sat::Lit;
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

#[derive(Default)]
struct Var {
    value: Delta,
    /// Lower and upper.
    bounds: [Option<Bound>; 2],
    /// The row this variable is the basic one of.
    row: u32,
    /// Rows that may contain it as a nonbasic variable, possibly out of date.
    uses: Vec<u32>,
    int: bool,
}

struct Row {
    basic: u32,
    /// Sorted by variable, without zeros.
    terms: Vec<(u32, Rat)>,
}

impl Row {
    fn coefficient(&self, v: u32) -> Option<&Rat> {
        let i = self.terms.binary_search_by_key(&v, |t| t.0).ok()?;
        Some(&self.terms[i].1)
    }
}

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
    undo: Vec<(u32, bool, Option<Bound>)>,
    /// Basic variables whose bounds may be violated.
    suspects: BTreeSet<u32>,
    /// Variables with a new bound since the caller last looked.
    pub(super) changed: Vec<u32>,
}

/// `a + k*b` for sorted rows. Calls `new` for each variable of `b` missing in `a`.
fn combine(
    a: &[(u32, Rat)],
    k: &Rat,
    b: &[(u32, Rat)],
    mut new: impl FnMut(u32),
) -> Vec<(u32, Rat)> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() || j < b.len() {
        let order = match (a.get(i), b.get(j)) {
            (Some(x), Some(y)) => x.0.cmp(&y.0),
            (Some(_), None) => core::cmp::Ordering::Less,
            _ => core::cmp::Ordering::Greater,
        };
        match order {
            core::cmp::Ordering::Less => {
                out.push(a[i].clone());
                i += 1;
            }
            core::cmp::Ordering::Greater => {
                new(b[j].0);
                out.push((b[j].0, k.mul(&b[j].1)));
                j += 1;
            }
            core::cmp::Ordering::Equal => {
                let c = a[i].1.add(&k.mul(&b[j].1));
                if !c.is_zero() {
                    out.push((a[i].0, c));
                }
                i += 1;
                j += 1;
            }
        }
    }
    out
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
        let r = self.rows.len() as u32;
        let mut sum: Vec<(u32, Rat)> = Vec::new();
        for (u, c) in terms {
            let single = [(*u, Rat::ONE)];
            let row = self.vars[*u as usize].row;
            let part = if row == NONE {
                &single[..]
            } else {
                &self.rows[row as usize].terms
            };
            sum = combine(&sum, c, part, |_| {});
        }
        let mut value = Delta::default();
        for (u, c) in &sum {
            let var = &mut self.vars[*u as usize];
            var.uses.push(r);
            value = value.add_scaled(c, &var.value);
        }
        self.rows.push(Row {
            basic: v,
            terms: sum,
        });
        let var = &mut self.vars[v as usize];
        var.row = r;
        var.value = value;
        v
    }

    pub(super) fn value(&self, v: u32) -> &Delta {
        &self.vars[v as usize].value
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
        value: Delta,
        why: Why,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Why>>, Stop> {
        let side = usize::from(upper);
        let x = &self.vars[v as usize];
        let stronger = |b: &Bound| {
            if upper {
                value < b.value
            } else {
                value > b.value
            }
        };
        if !x.bounds[side].as_ref().is_none_or(stronger) {
            return Ok(None);
        }
        if let Some(b) = &x.bounds[1 - side]
            && if upper {
                value < b.value
            } else {
                value > b.value
            }
        {
            return Ok(Some(vec![b.why, why]));
        }
        let moved = x.row == NONE
            && if upper {
                x.value > value
            } else {
                x.value < value
            };
        let target = moved.then(|| value.clone());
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

    /// The rows with the nonbasic variable `v`, once each. Takes the list.
    fn take_uses(&mut self, v: u32) -> Vec<u32> {
        let mut uses = std::mem::take(&mut self.vars[v as usize].uses);
        uses.sort_unstable();
        uses.dedup();
        uses.retain(|&r| self.rows[r as usize].coefficient(v).is_some());
        uses
    }

    /// Moves a nonbasic variable and every basic one that depends on it.
    fn shift(&mut self, v: u32, target: Delta, budget: &mut Budget<'_>) -> Result<(), Stop> {
        let d = target.sub(&self.vars[v as usize].value);
        self.vars[v as usize].value = target;
        let uses = self.take_uses(v);
        let done = budget.charge(uses.len() + 1);
        for &r in &uses {
            let row = &self.rows[r as usize];
            let c = row.coefficient(v).expect("current use");
            let b = row.basic;
            let x = &mut self.vars[b as usize];
            x.value = x.value.add_scaled(c, &d);
            self.suspects.insert(b);
        }
        self.vars[v as usize].uses = uses;
        done
    }

    /// Exchanges the basic variable of row `r` with `v`, one of its terms.
    fn pivot(&mut self, r: u32, v: u32, budget: &mut Budget<'_>) -> Result<(), Stop> {
        let Row { basic, terms } = &mut self.rows[r as usize];
        let old = std::mem::replace(basic, v);
        let at = terms.binary_search_by_key(&v, |t| t.0).expect("a term");
        let k = terms.remove(at).1.recip();
        let back = k.neg();
        for t in terms.iter_mut() {
            t.1 = t.1.mul(&back);
        }
        let place = terms.partition_point(|t| t.0 < old);
        terms.insert(place, (old, k));
        let pivot = std::mem::take(terms);
        self.vars[old as usize].row = NONE;
        self.vars[old as usize].uses.push(r);
        self.vars[v as usize].row = r;
        let uses = self.take_uses(v);
        let mut done = Ok(());
        for s in uses {
            if s == r {
                continue;
            }
            let row = &mut self.rows[s as usize];
            let at = row.terms.binary_search_by_key(&v, |t| t.0);
            let c = row.terms.remove(at.expect("current use")).1;
            done = done.and(budget.charge(row.terms.len() + pivot.len()));
            let vars = &mut self.vars;
            row.terms = combine(&row.terms, &c, &pivot, |u| vars[u as usize].uses.push(s));
        }
        self.rows[r as usize].terms = pivot;
        done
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
            let c = row.coefficient(v).expect("chosen").recip();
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
        for (i, &c) in wanted.iter().enumerate() {
            if count[&self.value(c).a] == 1 {
                continue;
            }
            let movers: Vec<u32> = match self.vars[c as usize].row {
                NONE => vec![c],
                r => {
                    let terms = self.rows[r as usize].terms.iter();
                    terms.take(4).map(|t| t.0).collect()
                }
            };
            for m in movers {
                budget.charge(self.vars[m as usize].uses.len())?;
                if let Some(to) = self.free_step(m, i, &among, &mut count) {
                    self.shift(m, to, budget)?;
                    break;
                }
            }
        }
        Ok(())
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
        let within = |x: &Var, d: &Rat| {
            let to = x.value.add_scaled(&Rat::ONE, &d.clone().into());
            x.bounds[0].as_ref().is_none_or(|b| to >= b.value)
                && x.bounds[1].as_ref().is_none_or(|b| to <= b.value)
        };
        let mut users: Vec<(&Rat, u32)> = (x.uses.iter())
            .filter_map(|&r| {
                let row = &self.rows[r as usize];
                Some((row.coefficient(v)?, row.basic))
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
        let one = Rat::ONE;
        let moved: Vec<(&Rat, &Rat)> = ([(&one, v)].into_iter())
            .chain(users.iter().copied())
            .filter(|(_, y)| among.contains(y))
            .map(|(k, y)| (k, &self.value(y).a))
            .collect();
        let shared = moved.iter().filter(|(_, a)| count[*a] > 1).count();
        for (_, a) in &moved {
            *count.get_mut(*a).expect("counted") -= 1;
        }
        let far = salt as i64 + 1;
        let wide = far + among.len() as i64;
        let steps = [far, -far, 1, -1, 2, -2, 3, -3, wide, -wide];
        let found = steps.into_iter().find_map(|n| {
            let d = Rat::from(unit.mul(&n.into()));
            let fits = within(x, &d)
                && (users.iter()).all(|(k, y)| within(&self.vars[*y as usize], &k.mul(&d)));
            if !fits {
                return None;
            }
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
        'rows: for row in &self.rows {
            budget.charge(row.terms.len() + 1)?;
            let own = (row.basic, Rat::MINUS_ONE);
            let mut whole: Vec<&Rat> = Vec::new();
            let mut fixed = Rat::ZERO;
            let mut other: Option<(&Var, &Rat)> = None;
            let mut whys = Vec::new();
            for (v, c) in row.terms.iter().chain([&own]) {
                let x = &self.vars[*v as usize];
                match &x.bounds {
                    [Some(l), Some(u)] if l.value == u.value => {
                        fixed = fixed.add(&c.mul(&l.value.a));
                        whys.extend([l.why, u.why]);
                    }
                    _ if x.int => whole.push(c),
                    _ if other.is_none() => other = Some((x, c)),
                    _ => continue 'rows,
                }
            }
            let mut scale = Int::ONE;
            for c in &whole {
                scale = scale.mul(&Rat::new(c.den().clone(), scale.gcd(c.den())).floor());
            }
            let gcd =
                (whole.iter()).fold(Int::ZERO, |g, c| g.gcd(c.mul(&scale.clone().into()).num()));
            if gcd.is_zero() {
                continue;
            }
            // The whole parts add up to any multiple of this, and to nothing else.
            let step = Rat::new(gcd, scale);
            let Some((x, c)) = other else {
                if !fixed.div(&step).is_int() {
                    return Ok(Some(whys));
                }
                continue;
            };
            let [Some(low), Some(high)] = &x.bounds else {
                continue;
            };
            let (step, start) = (step.div(&c.abs()), fixed.neg().div(c));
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
        if x.row == NONE {
            return None;
        }
        let row = &self.rows[x.row as usize];
        // Whole multiples of integers change nothing about the fraction, whatever they are.
        let whole = |u: u32, c: &Rat| self.vars[u as usize].int && c.is_int();
        let rest = (row.terms.iter())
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
        for (u, c) in &row.terms {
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
                    let clash = s.assert(v, upper, Delta { a, b }, why, &mut budget);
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
                let _ = s.assert(v, upper, value.into(), why, &mut budget).unwrap();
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
                let mut conflict = s.assert(v, upper, value, why, &mut budget).unwrap();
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
                        again = again.or(t.assert(v, upper, value, w, &mut budget).unwrap());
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
