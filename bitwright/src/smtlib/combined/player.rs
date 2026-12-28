//! One side of the game about a formula with quantifiers ([`super::game`]): a search for numbers
//! that satisfy formulas over linear comparisons. It is asked many times over, each time under
//! other assumptions, and keeps everything it learns.

use super::big::{Int, Rat};
use super::model::Value;
use super::reals::{self, Answer, Fact};
use super::simplex::{Cut, Delta, Simplex, Why};
use super::terms::{Atom, Id, Leaf, Op, Sort, Store};
use super::{Budget, Stop};
use crate::Context;
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::prove::sat::{self, Follow, Lit};
use crate::prove::{Limits, Unknown};
use std::collections::HashSet;

/// Cuts with larger numbers than this slow the simplex more than they help.
const CUT_BITS: u32 = 192;

/// A comparison of a column, by how the simplex has it if it holds and if it fails.
struct Bound {
    column: u32,
    upper: Delta,
    lower: Delta,
    /// Made to part the integers around a fraction.
    split: bool,
}

pub(super) struct Player {
    sat: sat::Solver,
    top: Lit,
    /// The literals of formulas.
    literals: IdMap<u32, Lit>,
    simplex: Simplex,
    columns: IdMap<Id, u32>,
    rows: IdMap<u32, u32>,
    /// The comparisons of each column, by strength.
    ladders: Vec<Vec<(Rat, bool, Lit)>>,
    /// By variable of the search.
    bounds: Vec<Option<Bound>>,
    /// Literals that can help to satisfy something. The simplex hears of no others: whatever
    /// else holds of the numbers does no harm.
    helpful: Vec<bool>,
    /// Formulas whose comparisons are marked so, with the truth wanted.
    marked: HashSet<(u32, bool)>,
    /// Literals that have to hold, helpful or not.
    assumed: Vec<bool>,
    trail: Vec<Lit>,
    marks: Vec<usize>,
    truth: Vec<bool>,
    epsilon: Rat,
    /// Fractions met where integers belong.
    fractions: u32,
    /// What each column is a multiple of: a term, or a row of the store.
    origins: Vec<Origin>,
    /// Whether there are products or quotients of terms. The simplex takes each for a number
    /// of its own, so it cannot tell which comparisons with them hold.
    multiplied: bool,
    /// Values of the last solution for what is multiplied.
    values: IdMap<Id, Value>,
}

#[derive(Clone, Copy)]
enum Origin {
    Term(Id),
    Row(u32),
    /// A sum that only the simplex uses.
    Own,
}

impl Player {
    pub(super) fn new() -> Self {
        let mut sat = sat::Solver::new();
        let top = Lit::pos(sat.new_var());
        sat.add_clause(&[top]);
        Self {
            sat,
            top,
            literals: IdMap::default(),
            simplex: Simplex::default(),
            columns: IdMap::default(),
            rows: IdMap::default(),
            ladders: Vec::new(),
            bounds: Vec::new(),
            helpful: Vec::new(),
            marked: HashSet::new(),
            assumed: Vec::new(),
            trail: Vec::new(),
            marks: Vec::new(),
            truth: Vec::new(),
            epsilon: Rat::ONE,
            fractions: 0,
            origins: Vec::new(),
            multiplied: false,
            values: IdMap::default(),
        }
    }

    /// Marks the comparisons that help this formula to have this truth.
    pub(super) fn want(&mut self, cx: &Context, store: &Store, e: u32, truth: bool) {
        let mut stack = vec![(e, truth)];
        while let Some((e, truth)) = stack.pop() {
            if !self.marked.insert((e, truth)) {
                continue;
            }
            let n = cx.node(e);
            if store.leaves.contains_key(&e) {
                let l = self.literal(cx, store, e);
                self.help(if truth { l } else { !l });
                continue;
            }
            match n.op {
                OpCode::Not => stack.push((n.a, !truth)),
                OpCode::And | OpCode::Or => stack.extend([(n.a, truth), (n.b, truth)]),
                OpCode::Select => {
                    stack.extend([(n.a, true), (n.a, false), (n.b, truth), (n.c, truth)]);
                }
                _ => stack.extend(n.children().flat_map(|c| [(c, true), (c, false)])),
            }
        }
    }

    fn help(&mut self, l: Lit) {
        let at = l.0 as usize;
        if self.helpful.len() <= at {
            self.helpful.resize(at + 1, false);
        }
        self.helpful[at] = true;
    }

    /// Takes the assignment back: only then can anything be added.
    fn reset(&mut self) {
        self.simplex.backtrack(0);
        self.trail.clear();
        self.marks.clear();
    }

    /// Adds a clause. `false` if nothing is left that satisfies all of them.
    pub(super) fn add(&mut self, clause: &[Lit]) -> bool {
        self.reset();
        self.sat.add_clause(clause)
    }

    fn column(&mut self, store: &Store, t: Id) -> u32 {
        *self.columns.entry(t).or_insert_with(|| {
            self.ladders.push(Vec::new());
            self.origins.push(Origin::Term(t));
            self.multiplied |= matches!(store.get(t).op, Op::Product | Op::Divide);
            self.simplex.add_var(store.sort(t) == Sort::Int)
        })
    }

    fn row(&mut self, store: &Store, row: u32) -> u32 {
        if let Some(&c) = self.rows.get(&row) {
            return c;
        }
        let terms = &store.rows[row as usize].terms;
        let mut sum: Vec<(u32, Rat)> = (terms.iter())
            .map(|(t, k)| (self.column(store, *t), k.clone()))
            .collect();
        sum.sort_unstable_by_key(|t| t.0);
        let c = self.sum(&sum, Origin::Row(row));
        self.rows.insert(row, c);
        c
    }

    fn sum(&mut self, sum: &[(u32, Rat)], origin: Origin) -> u32 {
        match sum {
            [(c, k)] if k.is_one() => *c,
            _ => {
                self.ladders.push(Vec::new());
                self.origins.push(origin);
                self.simplex.add_row(sum)
            }
        }
    }

    /// The literal that a column is at most `bound`, or below it.
    fn below(&mut self, column: u32, bound: &Rat, strict: bool) -> Lit {
        let int = self.simplex.is_int(column);
        let (bound, strict) = match (int, strict) {
            (false, _) => (bound.clone(), strict),
            (true, true) => (Rat::from(bound.ceil().sub(&Int::ONE)), false),
            (true, false) => (Rat::from(bound.floor()), false),
        };
        let ladder = &self.ladders[column as usize];
        let at = ladder.partition_point(|(b, s, _)| (b, !s) < (&bound, !strict));
        if let Some((b, s, l)) = ladder.get(at)
            && (b, *s) == (&bound, strict)
        {
            return *l;
        }
        let l = Lit::pos(self.sat.new_var());
        let (above, over) = match (int, strict) {
            (true, _) => (bound.add(&Rat::ONE), Rat::ZERO),
            (false, true) => (bound.clone(), Rat::ZERO),
            (false, false) => (bound.clone(), Rat::ONE),
        };
        let under = if strict { Rat::MINUS_ONE } else { Rat::ZERO };
        self.bounds.resize_with(l.var() as usize, || None);
        self.bounds.push(Some(Bound {
            column,
            upper: Delta {
                a: bound.clone(),
                b: under,
            },
            lower: Delta { a: above, b: over },
            split: false,
        }));
        // It implies the next weaker one.
        let before = at.checked_sub(1).map(|i| ladder[i].2);
        let after = ladder.get(at).map(|r| r.2);
        self.ladders[column as usize].insert(at, (bound, strict, l));
        if let Some(p) = before {
            self.sat.add_clause(&[!p, l]);
        }
        if let Some(n) = after {
            self.sat.add_clause(&[!l, n]);
        }
        l
    }

    /// The literal of a formula if it has one.
    pub(super) fn known(&self, e: u32) -> Option<Lit> {
        self.literals.get(&e).copied()
    }

    /// The literal of a formula over comparisons and Boolean symbols.
    pub(super) fn literal(&mut self, cx: &Context, store: &Store, e: u32) -> Lit {
        if let Some(l) = self.known(e) {
            return l;
        }
        self.reset();
        let mut stack = vec![e];
        while let Some(&e) = stack.last() {
            if self.literals.contains_key(&e) {
                stack.pop();
                continue;
            }
            let n = cx.node(e);
            let leaf = store.leaves.get(&e);
            let l = if let Some(v) = cx.const_val(e) {
                Some(if v.is_zero() { !self.top } else { self.top })
            } else if let Some(&Leaf::Atom(a)) = leaf
                && let Atom::Below { row, bound, strict } = &store.atoms[a as usize].0
            {
                let c = self.row(store, *row);
                Some(self.below(c, bound, *strict))
            } else if leaf.is_some() || n.op == OpCode::Sym {
                Some(Lit::pos(self.sat.new_var()))
            } else if matches!(n.op, OpCode::And | OpCode::Or) {
                self.junction(cx, store, e, &mut stack)
            } else {
                let parts: Vec<Option<Lit>> = n.children().map(|c| self.known(c)).collect();
                match parts.iter().copied().collect::<Option<Vec<Lit>>>() {
                    Some(parts) => Some(self.gate(n.op, &parts)),
                    None => {
                        stack.extend(n.children().filter(|c| self.known(*c).is_none()));
                        None
                    }
                }
            };
            if let Some(l) = l {
                self.literals.insert(e, l);
                stack.pop();
            }
        }
        self.literals[&e]
    }

    /// The literal of a conjunction or disjunction of any length, once all its parts have one.
    fn junction(
        &mut self,
        cx: &Context,
        store: &Store,
        e: u32,
        stack: &mut Vec<u32>,
    ) -> Option<Lit> {
        let op = cx.node(e).op;
        let mut open = vec![e];
        let mut seen: IdSet<u32> = IdSet::default();
        let mut parts = Vec::new();
        let mut missing = false;
        while let Some(x) = open.pop() {
            if !seen.insert(x) {
                continue;
            }
            let n = cx.node(x);
            let inner = x == e || self.known(x).is_none() && !store.leaves.contains_key(&x);
            if inner && n.op == op {
                open.extend(n.children());
            } else if let Some(l) = self.known(x) {
                parts.push(l);
            } else {
                stack.push(x);
                missing = true;
            }
        }
        if missing {
            return None;
        }
        parts.sort_unstable();
        parts.dedup();
        let l = Lit::pos(self.sat.new_var());
        // As a conjunction: a disjunction fails if all its parts do.
        let (whole, flip) = if op == OpCode::And {
            (l, false)
        } else {
            (!l, true)
        };
        let part = |p: Lit| if flip { !p } else { p };
        let mut all = vec![whole];
        for &p in &parts {
            self.sat.add_clause(&[!whole, part(p)]);
            all.push(!part(p));
        }
        self.sat.add_clause(&all);
        Some(l)
    }

    fn gate(&mut self, op: OpCode, parts: &[Lit]) -> Lit {
        match (op, parts) {
            (OpCode::Not, &[a]) => !a,
            (OpCode::Xor | OpCode::Ne, &[a, b]) => self.differ(a, b),
            (OpCode::Eq, &[a, b]) => !self.differ(a, b),
            (OpCode::Select, &[c, t, f]) => {
                let l = Lit::pos(self.sat.new_var());
                for clause in [
                    [!c, !t, l],
                    [!c, t, !l],
                    [c, !f, l],
                    [c, f, !l],
                    [!t, !f, l],
                    [t, f, !l],
                ] {
                    self.sat.add_clause(&clause);
                }
                l
            }
            _ => unreachable!("a formula the game takes"),
        }
    }

    fn differ(&mut self, a: Lit, b: Lit) -> Lit {
        let l = Lit::pos(self.sat.new_var());
        for clause in [[a, b, !l], [!a, !b, !l], [!a, b, l], [a, !b, l]] {
            self.sat.add_clause(&clause);
        }
        l
    }

    /// Looks for numbers that satisfy everything under these assumptions.
    pub(super) fn check(
        &mut self,
        store: &Store,
        assumed: &[Lit],
        conflicts: &mut u64,
        budget: &mut Budget<'_>,
    ) -> Result<bool, Stop> {
        budget.charge(assumed.len() + 1)?;
        self.assumed.clear();
        self.assumed.resize(2 * self.sat.num_vars() as usize, false);
        for l in assumed {
            self.assumed[l.0 as usize] = true;
        }
        loop {
            self.reset();
            let mut sat = std::mem::take(&mut self.sat);
            let c0 = sat.conflicts;
            let limits = Limits {
                conflicts: *conflicts,
                propagations: budget.left(),
            };
            let follower = Follower {
                player: self,
                assumed,
                budget,
                propagations: 0,
            };
            let answer = sat.solve_guided_under(assumed, limits, follower);
            *conflicts = conflicts.saturating_sub(sat.conflicts - c0);
            self.sat = sat;
            match answer? {
                sat::Answer::Unsat => return Ok(false),
                sat::Answer::Unknown => {
                    return Err(if budget.left() == 0 || *conflicts > 0 {
                        budget.spent()
                    } else {
                        Stop(Unknown::Budget {
                            conflicts: c0,
                            propagations: budget.used,
                        })
                    });
                }
                sat::Answer::Sat(truth) => {
                    if let Some(whys) = self.simplex.check(budget)? {
                        self.add(&denied(whys));
                    } else if self.whole(budget)? && self.curves(store, budget)? {
                        self.truth = truth;
                        self.epsilon = self.simplex.epsilon();
                        return Ok(true);
                    }
                }
            }
        }
    }

    /// Whether all integers have whole values. If not, there is a clause or comparison more.
    fn whole(&mut self, budget: &mut Budget<'_>) -> Result<bool, Stop> {
        let broken = (0..self.ladders.len() as u32).find(|&c| {
            if !self.simplex.is_int(c) || self.simplex.is_sum(c) {
                return false;
            }
            let v = self.simplex.value(c);
            !(v.a.is_int() && v.b.is_zero())
        });
        budget.charge(self.ladders.len())?;
        let Some(c) = broken else {
            return Ok(true);
        };
        if let Some(whys) = self.simplex.divisibility(budget)? {
            self.add(&denied(whys));
            return Ok(false);
        }
        self.fractions += 1;
        let v = self.simplex.value(c).a.clone();
        let large = |x: &Rat| x.num().bits().max(x.den().bits()) > CUT_BITS;
        if self.fractions.is_multiple_of(4)
            && let Some(Cut { sum, bound, whys }) = self.simplex.cut(c)
            && !large(&bound)
            && !sum.iter().any(|(_, k)| large(k))
        {
            let mut clause = denied(whys);
            self.reset();
            if !sum.is_empty() {
                let mut sum = sum;
                sum.sort_unstable_by_key(|t| t.0);
                let row = self.sum(&sum, Origin::Own);
                let l = !self.below(row, &bound, true);
                self.help(l);
                clause.push(l);
            }
            self.sat.add_clause(&clause);
        } else {
            self.reset();
            let l = self.below(c, &Rat::from(v.floor()), false);
            self.help(l);
            self.help(!l);
            let bound = self.bounds[l.var() as usize].as_mut();
            bound.expect("a comparison").split = true;
        }
        Ok(false)
    }

    /// Whether there are numbers for which the products are what they stand for. If not, there
    /// is a clause more.
    fn curves(&mut self, store: &Store, budget: &mut Budget<'_>) -> Result<bool, Stop> {
        self.values.clear();
        if !self.multiplied {
            return Ok(true);
        }
        let mut facts = Vec::new();
        for (i, &l) in (0..).zip(&self.trail) {
            let Some(Some(b)) = self.bounds.get(l.var() as usize) else {
                continue;
            };
            if !self.heard(l) {
                continue;
            }
            let bound = if l.is_neg() { &b.lower } else { &b.upper };
            let even = bound.b.is_zero();
            facts.push(Fact {
                items: match self.origins[b.column as usize] {
                    Origin::Term(t) => vec![(t, Rat::ONE)],
                    Origin::Row(r) => store.rows[r as usize].terms.to_vec(),
                    Origin::Own => continue,
                },
                bound: bound.a.clone(),
                signs: [!l.is_neg(), even, l.is_neg()],
                name: i,
            });
        }
        let epsilon = self.simplex.epsilon();
        let near = |t: Id| match self.columns.get(&t) {
            Some(&c) => {
                let v = self.simplex.value(c);
                v.a.add(&v.b.mul(&epsilon))
            }
            None => Rat::ZERO,
        };
        match reals::solve(store, &facts, &near, budget)? {
            Answer::Values(values) => {
                self.values.extend(values);
                Ok(true)
            }
            Answer::Conflict(names) => {
                let clause: Vec<Lit> = names.iter().map(|&i| !self.trail[i as usize]).collect();
                self.add(&clause);
                Ok(false)
            }
        }
    }

    /// Those of the assumptions that the last contradiction needs.
    pub(super) fn failed(&self) -> &[Lit] {
        self.sat.failed()
    }

    /// The truth of a formula in the last solution, if it has a literal.
    pub(super) fn holds(&self, e: u32) -> Option<bool> {
        let l = self.known(e)?;
        let v = if let Some(Some(b)) = self.bounds.get(l.var() as usize) {
            if self.multiplied {
                return None;
            }
            // (That the search has it otherwise can be of no interest.)
            let x = self.simplex.value(b.column);
            let v = x.a.add(&x.b.mul(&self.epsilon));
            if b.upper.b.is_zero() {
                v <= b.upper.a
            } else {
                v < b.upper.a
            }
        } else {
            *self.truth.get(l.var() as usize)?
        };
        Some(v != l.is_neg())
    }

    /// The numbers of the last solution.
    pub(super) fn numbers(&self) -> impl Iterator<Item = (Id, Value)> {
        let of = |(&t, &c): (&Id, &u32)| {
            let v = self.simplex.value(c);
            (t, Value::Number(v.a.add(&v.b.mul(&self.epsilon))))
        };
        let others = self.values.iter().map(|(&t, v)| (t, v.clone()));
        self.columns.iter().map(of).chain(others)
    }

    /// Whether the simplex is told of a literal.
    fn heard(&self, l: Lit) -> bool {
        let at = l.0 as usize;
        self.helpful.get(at) == Some(&true) || self.assumed.get(at) == Some(&true)
    }

    fn step(
        &mut self,
        trail: &[Lit],
        keep: usize,
        ready: bool,
        budget: &mut Budget<'_>,
    ) -> Result<Option<Vec<Lit>>, Stop> {
        let keep = keep.min(self.trail.len());
        if let Some(&mark) = self.marks.get(keep) {
            self.simplex.backtrack(mark);
            self.marks.truncate(keep);
        }
        self.trail.truncate(keep);
        self.trail.extend_from_slice(&trail[keep..]);
        for &l in &trail[self.marks.len()..] {
            self.marks.push(self.simplex.mark());
            let Some(Some(b)) = self.bounds.get(l.var() as usize) else {
                continue;
            };
            if !self.heard(l) {
                continue;
            }
            let upper = !l.is_neg();
            let value = if upper { &b.upper } else { &b.lower }.clone();
            let clash = self
                .simplex
                .assert(b.column, upper, value, Why::Lit(l), budget)?;
            if let Some(whys) = clash {
                return Ok(Some(denied(whys)));
            }
        }
        self.simplex.changed.clear();
        if !ready {
            return Ok(None);
        }
        Ok(self.simplex.check(budget)?.map(denied))
    }
}

/// The clause that not all of these bounds hold.
fn denied(whys: Vec<Why>) -> Vec<Lit> {
    let of = |w: &Why| match *w {
        Why::Lit(l) => !l,
        Why::Same(..) => unreachable!("no classes here"),
    };
    let mut out: Vec<Lit> = whys.iter().map(of).collect();
    out.sort_unstable();
    out.dedup();
    out
}

struct Follower<'p, 'b, 'w> {
    player: &'p mut Player,
    assumed: &'p [Lit],
    budget: &'b mut Budget<'w>,
    propagations: u64,
}

impl Follow<Stop> for Follower<'_, '_, '_> {
    fn step(
        &mut self,
        trail: &[Lit],
        retained: usize,
        _conflicts: u64,
        propagations: u64,
        _hint: &mut Option<Lit>,
    ) -> Result<Option<Vec<Lit>>, Stop> {
        self.budget
            .charge((propagations - self.propagations) as usize + 1)?;
        self.propagations = propagations;
        // One look at all assumptions together will do.
        let ready = trail.len() >= self.assumed.len();
        self.player.step(trail, retained, ready, self.budget)
    }

    /// The side of a comparison the numbers are on now cannot contradict them.
    fn phase(&mut self, v: sat::Var) -> Option<bool> {
        let b = self.player.bounds.get(v as usize)?.as_ref()?;
        if b.split {
            // Towards zero: rounding one way only could follow an endless ray.
            return Some(!b.upper.a.is_negative());
        }
        Some(*self.player.simplex.recent(b.column) <= b.upper)
    }
}
