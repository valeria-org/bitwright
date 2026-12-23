//! Refute small systems by eliminating one coordinate at a time.
//! All premises hold on the current branch. Branches may be weakened by
//! dropping a conjunct, but all disjuncts must be refuted. No trial value
//! or choice of a zero divisor can enter a certificate.
use super::sparse::{Key, Sparse};
use super::{Expr, Factors, Literal, Number, Problem, Unknown, Work};
use std::collections::BTreeMap;

#[path = "lifted.rs"]
mod lifted;
#[path = "residual.rs"]
mod residual;
#[path = "signed.rs"]
mod signed;

type Polynomial = Sparse<32, 12>;
const NEG: u8 = 1;
const ZERO: u8 = 2;
const POS: u8 = 4;
const ANY: u8 = NEG | ZERO | POS;
const CAP: usize = 128_000;

fn flip(s: u8, negative: bool) -> u8 {
    if negative {
        ((s & POS) >> 2) | (s & ZERO) | ((s & NEG) << 2)
    } else {
        s
    }
}

fn add(a: u8, b: u8) -> u8 {
    if a == ZERO {
        return b;
    }
    if b == ZERO {
        return a;
    }
    if (a & POS != 0 && b & NEG != 0) || (a & NEG != 0 && b & POS != 0) {
        ANY
    } else {
        ((a | b) & !ZERO) | (a & b & ZERO)
    }
}

// A sign mask includes every possible sign. Repeated factors with even
// powers cannot be negative, including when their sign is unknown.
fn product(key: &[u8], signs: &[u8]) -> u8 {
    let mut s = POS;
    for run in key.chunk_by(|x, y| x == y) {
        let x = signs[run[0] as usize];
        let mut v = (s | x) & ZERO;
        if x & POS != 0 || (x & NEG != 0 && run.len().is_multiple_of(2)) {
            v |= s;
        }
        if x & NEG != 0 && !run.len().is_multiple_of(2) {
            v |= flip(s, true);
        }
        s = v;
    }
    s
}

fn quotient(key: &[u8], factor: &[u8]) -> Option<Key> {
    if factor.len() >= key.len() {
        return (factor == key).then(Vec::new);
    }
    let mut v = key.to_vec();
    for x in factor {
        v.remove(v.iter().position(|y| y == x)?);
    }
    Some(v)
}

impl Polynomial {
    fn signs(&self, signs: &[u8]) -> u8 {
        self.0
            .iter()
            .fold(ZERO, |v, (k, c)| add(v, flip(product(k, signs), c.num < 0)))
    }
    fn cost(&self) -> usize {
        1 + self.0.keys().map(|t| 1 + t.len()).sum::<usize>()
    }

    // Test a scaled sum. An equality allows either sign of multiplier.
    // A strict inequality contributes strictness only with positive weight.
    fn cancel(
        &self,
        reverse: bool,
        strict: bool,
        other: &[Row],
        signs: &[u8],
        room: &mut usize,
        expired: &impl Fn() -> bool,
    ) -> Option<bool> {
        let Some((m, &a)) = self
            .0
            .iter()
            .find(|(t, c)| flip(product(t, signs), (c.num < 0) != reverse) & POS != 0)
        else {
            return Some(false);
        };
        let c = if reverse { a } else { a.negate().ok()? };
        for (i, r) in other.iter().enumerate() {
            if i.is_multiple_of(16) && expired() {
                return None;
            }
            *room = room.checked_sub(1)?;
            if r.p.0.len() < 2 || r.p.0.len() > self.0.len() + 2 {
                continue;
            }
            for (t, &b) in &r.p.0 {
                *room = room.checked_sub(1 + t.len())?;
                let Some(f) = quotient(m, t) else { continue };
                let negative = (b.num < 0) != (c.num < 0);
                let sign = flip(product(&f, signs), negative);
                if !r.equal && sign & NEG != 0 {
                    continue;
                }
                // Multiplying every term by the same monomial preserves
                // distinct keys. A positive coefficient on a new key
                // that can have positive sign makes this cancellation
                // inconclusive. Check one such term before forming a sum.
                if !f.is_empty() {
                    *room = room.checked_sub(r.p.0.len())?;
                    if let Some((u, _)) = r.p.0.iter().find(|(_, k)| (k.num < 0) == negative) {
                        *room = room.checked_sub(u.len() + f.len())?;
                        let mut key = [&u[..], &f[..]].concat();
                        key.sort_unstable();
                        if product(&key, signs) & POS != 0 && !self.0.contains_key(&key) {
                            continue;
                        }
                    }
                }
                let ratio = c.divide(b).ok()?;
                let mut z = Self::default();
                for (u, &k) in &self.0 {
                    z.add(u.clone(), if reverse { k.negate().ok()? } else { k }, room)?;
                }
                for (u, &k) in &r.p.0 {
                    z.add([&f[..], &u[..]].concat(), ratio.times(k).ok()?, room)?;
                }
                let allowed = if strict || (r.strict && sign == POS) {
                    POS
                } else {
                    ZERO | POS
                };
                if z.signs(signs) & allowed == 0 {
                    return Some(true);
                }
            }
        }
        Some(false)
    }

    // A nonzero common factor may be discarded from an equality.
    // For an inequality we must also know whether to reverse the sign.
    fn remove_common(&mut self, equal: bool, signs: &[u8], room: &mut usize) -> Option<()> {
        self.0.retain(|t, _| product(t, signs) != ZERO);
        if self.0.len() < 2 {
            return Some(());
        }
        let mut divisor = Vec::new();
        for run in self.0.keys().next()?.chunk_by(|a, b| a == b) {
            let x = run[0];
            if signs[x as usize] & ZERO != 0 || (!equal && !matches!(signs[x as usize], NEG | POS))
            {
                continue;
            }
            let n = self
                .0
                .keys()
                .map(|k| k.iter().filter(|&&v| v == x).count())
                .min()?;
            divisor.extend(std::iter::repeat_n(x, n));
        }
        if divisor.is_empty() {
            return Some(());
        }
        let negative = product(&divisor, signs) == NEG;
        let mut out = Self::default();
        for (t, &a) in &self.0 {
            out.add(
                quotient(t, &divisor)?,
                if negative { a.negate().ok()? } else { a },
                room,
            )?;
        }
        *self = out;
        Some(())
    }
}

#[derive(Clone)]
struct Row {
    p: Polynomial,
    strict: bool,
    equal: bool,
}

impl Row {
    // Temporarily restrict one sign at a time. If the overapproximation
    // excludes every allowed result, that sign cannot occur in a model.
    fn propagate(&mut self, signs: &mut [u8], room: &mut usize) -> Option<bool> {
        let cost = self.p.cost();
        *room = room.checked_sub(cost)?;
        self.p.remove_common(self.equal, signs, room)?;
        let allowed = if self.equal {
            ZERO
        } else if self.strict {
            POS
        } else {
            POS | ZERO
        };
        if self.p.signs(signs) & allowed == 0 {
            return Some(true);
        }
        if self.p.0.len() > 8 {
            return Some(false);
        }
        let mut vars: Vec<_> = self.p.0.keys().flatten().copied().collect();
        vars.sort_unstable();
        vars.dedup();
        for x in vars {
            let i = x as usize;
            let old = signs[i];
            if old.is_power_of_two() {
                continue;
            }
            *room = room.checked_sub(3 * cost)?;
            let mut possible = 0;
            for v in [NEG, ZERO, POS] {
                if old & v == 0 {
                    continue;
                }
                signs[i] = v;
                if self.p.signs(signs) & allowed != 0 {
                    possible |= v;
                }
            }
            if possible == 0 {
                return Some(true);
            }
            signs[i] = possible;
        }
        Some(false)
    }
}

struct Pivot {
    x: u8,
    numerator: Polynomial,
    denominator: Key,
    negative: bool,
}
impl Pivot {
    // Look for a single term c*m*x in an equation, with x absent
    // everywhere else and the monomial m provably nonzero.
    fn find(rows: &[Row], signs: &[u8], room: &mut usize) -> Option<Self> {
        let mut uses = vec![0usize; signs.len()];
        for row in rows {
            *room = room.checked_sub(row.p.cost())?;
            for k in row.p.0.keys() {
                for x in k.chunk_by(|a, b| a == b) {
                    uses[x[0] as usize] += 1;
                }
            }
        }
        // Favor sparse definitions with constant divisors. A
        // single replacement term cannot expand the other rows.
        let mut best = None;
        for r in rows {
            if !r.equal || r.p.0.len() < 2 {
                continue;
            }
            for (k, &a) in &r.p.0 {
                for &x in k {
                    let n = uses[x as usize];
                    *room = room.checked_sub(r.p.cost())?;
                    if n < 2 || r.p.0.keys().flatten().filter(|&&v| v == x).count() != 1 {
                        continue;
                    }
                    let m = quotient(k, &[x])?;
                    let s = product(&m, signs);
                    if !matches!(s, NEG | POS) {
                        continue;
                    }
                    let rank = (
                        r.p.0.len(),
                        m.len(),
                        if r.p.0.len() == 2 { usize::MAX - n } else { n },
                        x,
                    );
                    if best.as_ref().is_none_or(|(prev, _, _, _, _)| rank < *prev) {
                        best = Some((rank, &r.p, a, m, s));
                    }
                }
            }
        }
        let ((_, _, _, x), p, a, denominator, s) = best?;
        let mut numerator = Polynomial::default();
        for (k, &b) in &p.0 {
            if k.contains(&x) {
                continue;
            }
            let c = b.divide(a).ok()?;
            numerator.add(k.clone(), if s == NEG { c } else { c.negate().ok()? }, room)?;
        }
        Some(Self {
            x,
            numerator,
            denominator,
            negative: s == NEG,
        })
    }

    // x = N / D, with D=|m| strictly positive. Multiply the entire
    // row by D^degree, preserving strict and weak bounds in either sign.
    fn apply(&self, p: &mut Polynomial, room: &mut usize) -> Option<()> {
        let degree = |k: &Key| k.iter().filter(|&&v| v == self.x).count();
        let d = p.0.keys().map(degree).max().unwrap_or(0);
        if d == 0 {
            return Some(());
        }
        if d > 4 {
            return None;
        }
        let mut out = Polynomial::default();
        for (k, &a) in &p.0 {
            let e = degree(k);
            let mut rest: Key = k.iter().copied().filter(|&v| v != self.x).collect();
            for _ in e..d {
                rest.extend_from_slice(&self.denominator);
            }
            let mut tmp = Polynomial::default();
            let c = if self.negative && (d - e) % 2 == 1 {
                a.negate().ok()?
            } else {
                a
            };
            tmp.add(rest, c, room)?;
            for _ in 0..e {
                let mut y = Polynomial::default();
                for (u, &b) in &tmp.0 {
                    for (v, &c) in &self.numerator.0 {
                        y.add([&u[..], &v[..]].concat(), b.times(c).ok()?, room)?;
                    }
                }
                tmp = y;
            }
            for (m, c) in tmp.0 {
                out.add(m, c, room)?;
            }
        }
        *p = out;
        Some(())
    }
}

fn eliminate(
    mut rows: Vec<Row>,
    n: usize,
    room: &mut usize,
    expired: &impl Fn() -> bool,
) -> Option<bool> {
    let mut signs = vec![ANY; n];
    for _ in 0..16 {
        for _ in 0..5 {
            if expired() {
                return None;
            }
            *room = room.checked_sub(n)?;
            let old = signs.clone();
            for row in &mut rows {
                if row.propagate(&mut signs, room)? {
                    return Some(true);
                }
            }
            if signs == old {
                break;
            }
        }
        for r in &rows {
            if !(2..=16).contains(&r.p.0.len()) {
                continue;
            }
            if r.p.cancel(false, r.strict, &rows, &signs, room, expired)?
                || (r.equal && r.p.cancel(true, false, &rows, &signs, room, expired)?)
            {
                return Some(true);
            }
        }
        if expired() {
            return None;
        }
        if n <= 8 && rows.len() <= 16 && rows.iter().all(|r| !r.equal) {
            // With no equation left there is no further pivot. Keep a
            // share of the remaining budget for other branches and shifts.
            let cap = (*room / 4).min(8192);
            let mut left = cap;
            let result = residual::refutes(&rows, &signs, &mut left, expired);
            *room -= cap - left;
            return result;
        }
        let pivot = Pivot::find(&rows, &signs, room)?;
        for r in &mut rows {
            pivot.apply(&mut r.p, room)?;
        }
    }
    Some(false)
}

// If a*x+b*y >= 0, write x = -(b/a)*y + sign(a)*t with a new
// coordinate t >= 0. A strict premise gives t > 0. The second term
// may also be constant. Replace x in every row, including the premise,
// then restart sign propagation. Only then can t reuse x's index.
fn impossible(
    rows: Vec<Row>,
    n: usize,
    room: &mut usize,
    expired: &impl Fn() -> bool,
) -> Option<bool> {
    let mut shifts = Vec::new();
    if rows.len() <= 64 {
        *room = room.checked_sub(2 * rows.len())?;
        for r in &rows {
            if r.equal || r.p.0.len() != 2 {
                continue;
            }
            let mut terms = r.p.0.iter();
            let a = terms.next()?;
            let b = terms.next()?;
            for ((x, &c), (y, &d)) in [(a, b), (b, a)] {
                if let &[i] = &x[..]
                    && y.len() <= 1
                {
                    shifts.push((!y.is_empty(), !r.strict, i, c, y.clone(), d));
                }
            }
        }
    }
    if shifts.is_empty() {
        return eliminate(rows, n, room, expired);
    }
    // Try the original system first. Prefer simple endpoints and
    // strict inequalities. All attempts share the same work cap.
    let cost: usize = rows.iter().map(|r| r.p.cost()).sum();
    *room = room.checked_sub(cost)?;
    if eliminate(rows.clone(), n, room, expired) == Some(true) {
        return Some(true);
    }
    // Rank frequently occurring coordinates first. Moving an endpoint
    // to zero can expose common factors in several rows at once.
    *room = room.checked_sub(cost)?;
    let mut uses = vec![0usize; n];
    for r in &rows {
        for &v in r.p.0.keys().flatten() {
            uses[v as usize] += 1;
        }
    }
    shifts.sort_by_key(|s| (s.0, s.1, std::cmp::Reverse(uses[s.2 as usize])));
    for (_, _, x, c, y, d) in shifts.into_iter().take(4) {
        if expired() {
            return None;
        }
        let Ok(offset) = d.negate().and_then(|v| v.divide(c)) else {
            continue;
        };
        let mut numerator = Polynomial::default();
        numerator.add(y, offset, room)?;
        numerator.add(
            vec![x],
            if c.num > 0 {
                Number::ONE
            } else {
                Number::MINUS_ONE
            },
            room,
        )?;
        let t = Pivot {
            x,
            numerator,
            denominator: Vec::new(),
            negative: false,
        };
        *room = room.checked_sub(cost)?;
        let mut next = rows.clone();
        if next.iter_mut().all(|r| t.apply(&mut r.p, room).is_some())
            && eliminate(next, n, room, expired) == Some(true)
        {
            return Some(true);
        }
    }
    Some(false)
}

// If a bound or one of its mandatory conjuncts is impossible
// under the signs already established, only the other arm can hold.
// Unrepresentable bounds provide no evidence for pruning an arm.
fn forced(
    problem: &Problem<'_>,
    [a, b]: [Literal; 2],
    columns: &[Option<Polynomial>],
    rows: &[Row],
    n: usize,
    room: &mut usize,
) -> Option<Literal> {
    *room = room.checked_sub(n + rows.len())?;
    let mut signs = vec![ANY; n];
    for r in rows {
        if r.p.0.len() <= 2 && r.p.0.keys().all(|m| m.len() <= 1) {
            *room = room.checked_sub(r.p.cost())?;
            if r.clone().propagate(&mut signs, room)? {
                return None;
            }
        }
    }
    if signs.iter().all(|&s| s == ANY) {
        return None;
    }
    for (arm, other) in [(a, b), (b, a)] {
        let (first, second) = match problem.split(arm, true) {
            Some([x, y]) => (x, Some(y)),
            None => (arm, None),
        };
        for l in std::iter::once(first).chain(second) {
            *room = room.checked_sub(1)?;
            let Some(atom) = problem.bound(l) else {
                continue;
            };
            let Some(p) = Polynomial::asserted(&atom, columns, room) else {
                continue;
            };
            *room = room.checked_sub(p.cost())?;
            let allowed = if atom.strict { POS } else { POS | ZERO };
            if p.signs(&signs) & allowed == 0 {
                return Some(other);
            }
        }
    }
    None
}

// A known literal and a Boolean equality on the same branch can
// force an arithmetic premise in either polarity.
fn implied(problem: &Problem<'_>, l: Literal, Literal(known, value): Literal) -> Option<Literal> {
    let [a, b] = problem.equivalence(l)?;
    for (input, other) in [(a, b), (b, a)] {
        let Literal(i, sign) = problem.signed(input);
        if i == known {
            return Some(if sign == value {
                other
            } else {
                Literal(other.0, !other.1)
            });
        }
    }
    None
}

fn prove(
    problem: Problem<'_>,
    roots: &[Expr],
    n: usize,
    products: &[(usize, &Factors)],
    room: &mut usize,
    expired: &impl Fn() -> bool,
    finish: impl Fn(Vec<Row>, usize, &mut usize, &[Option<Polynomial>]) -> Option<bool>,
) -> Option<bool> {
    // Give each input its own key. Products are evaluated in creation
    // order, so a failed expansion leaves an absent column, never an
    // unrelated variable with the same key.
    *room = room.checked_sub(n + products.len())?;
    let mut columns = vec![None; n];
    let mut axes = 0u8;
    let mut next = products.iter().peekable();
    for (i, column) in columns.iter_mut().enumerate() {
        if next.next_if(|(j, _)| *j == i).is_none() {
            *column = Some(Sparse(BTreeMap::from([(vec![axes], Number::ONE)])));
            axes = axes.checked_add(1)?;
        }
    }
    if next.next().is_some() {
        return None;
    }
    for (position, &(i, pair)) in products.iter().enumerate() {
        if position.is_multiple_of(32) && expired() {
            return None;
        }
        columns[i] = Polynomial::multiply(pair, &columns, room);
    }
    let initial: Vec<_> = roots.iter().map(|e| Literal(e.index(), true)).collect();
    // Each pending branch inherits every remaining conjunct and every
    // predicate collected so far. The two sides of a disjunction are
    // independent. A failed side or a branch cap stops the whole proof.
    let mut branches = vec![(
        initial,
        Vec::<[Literal; 2]>::new(),
        Vec::<Row>::new(),
        Vec::<Literal>::new(),
    )];
    let mut count = 1;
    // Shared Boolean subtrees can expand repeatedly, even when every
    // conjunct is too wide to produce a row. Bound those visits and
    // poll by visit count, independently of variable polynomial costs.
    let mut visits = 0usize;
    'branches: while let Some((mut todo, mut choices, mut rows, mut guards)) = branches.pop() {
        while let Some(l) = todo.pop() {
            *room = room.checked_sub(1)?;
            visits += 1;
            if visits > 2048
                || todo.len() + choices.len() > 128
                || (visits.is_multiple_of(64) && expired())
            {
                return None;
            }
            let eq = problem.equation(l);
            let equal = eq.is_some();
            if let Some(a) = eq.or_else(|| problem.bound(l)) {
                // Ignoring an unrepresentable conjunct only weakens
                // this branch. Never consume a partially built row.
                if let Some(p) = Polynomial::asserted(&a, &columns, room) {
                    rows.push(Row {
                        p,
                        strict: a.strict,
                        equal,
                    });
                    if rows.len() > 128 {
                        return None;
                    }
                }
            } else if let Some(pair) = problem.split(l, true) {
                todo.extend(pair);
            } else if let Some(pair) = problem.split(l, false) {
                // Collect mandatory conjuncts before deciding on a split.
                choices.push(pair);
                if choices.len() > 8 {
                    return None;
                }
            } else if guards.len() < 16 {
                // Even an opaque Boolean condition cannot be both true
                // and false on a single branch. Keep sibling guards separate.
                let current @ Literal(id, positive) = problem.signed(l);
                *room = room.checked_sub(3 * guards.len() + 1)?;
                if let Some(other) = guards.iter().find(|g| g.0 == id) {
                    if other.1 != positive {
                        continue 'branches;
                    }
                    // A chain of Boolean aliases can be cyclic.
                    continue;
                }
                for &guard in &guards {
                    if let Some(next) = implied(&problem, current, guard) {
                        todo.push(next);
                    }
                    if let Some(next) = implied(&problem, guard, current) {
                        todo.push(next);
                    }
                }
                guards.push(current);
            }
        }
        if let Some([a, b]) = choices.pop() {
            if expired() {
                return None;
            }
            if axes <= 8 && rows.len() <= 16 && (!choices.is_empty() || count > 1) {
                let cap = (*room / 8).min(512);
                let mut left = cap;
                let unit = forced(&problem, [a, b], &columns, &rows, axes as usize, &mut left);
                *room -= cap - left;
                if let Some(unit) = unit {
                    branches.push((vec![unit], choices, rows, guards));
                    continue;
                }
            }
            count += 1;
            if count > 64 {
                return None;
            }
            *room = room.checked_sub(
                2 * choices.len() + guards.len() + rows.iter().map(|r| r.p.cost()).sum::<usize>(),
            )?;
            branches.push((vec![b], choices.clone(), rows.clone(), guards.clone()));
            branches.push((vec![a], choices, rows, guards));
        } else if !finish(rows, axes as usize, room, &columns)? {
            return Some(false);
        }
    }
    Some(true)
}

pub(super) fn refutes(
    problem: Problem<'_>,
    roots: &[Expr],
    n: usize,
    products: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if n > 512
        || n.saturating_sub(products.len()) > 48
        || roots.len() > 64
        || products.len() < 2
        || work.expired()
    {
        return Ok(false);
    }
    // Share one cap among all branches. Even a failed proof leaves
    // at least fifteen sixteenths of the caller's remaining allowance.
    let cap = (work.limit.saturating_sub(work.propagations) / 16).min(CAP as u64) as usize;
    if cap < 4096 {
        return Ok(false);
    }
    let mut room = cap;
    let timer = || work.expired();
    let result = prove(
        problem,
        roots,
        n,
        products,
        &mut room,
        &timer,
        |r, n, room, _| impossible(r, n, room, &timer),
    );
    work.charge(cap - room)?;
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(result == Some(true))
}

/// A linear relaxation is more expensive than the sparse proof. Run it
/// only after the usual witnesses and product refinements have failed.
/// Rebuild all branches from the input. A partial formula from the
/// earlier search cannot serve as a premise.
pub(super) fn lifted_refutation(
    problem: Problem<'_>,
    roots: &[Expr],
    n: usize,
    products: &[(usize, &Factors)],
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if n > 512
        || n.saturating_sub(products.len()) > 48
        || roots.len() > 64
        || products.is_empty()
        || work.expired()
    {
        return Ok(false);
    }
    let cap = work.limit.saturating_sub(work.propagations).min(4_000_000) as usize;
    if cap < 4096 {
        return Ok(false);
    }
    let mut room = cap;
    let expired = || work.expired();
    let result = prove(
        problem,
        roots,
        n,
        products,
        &mut room,
        &expired,
        |r, n, room, columns| {
            let cap = (*room / 4).min(300_000);
            if cap >= 8192 && n <= 12 && r.len() <= 32 {
                let mut left = cap;
                if let Some(projected) =
                    signed::project(&r, n, columns, products, &mut left, &expired)
                {
                    let budget = (left / 4).min(48_000);
                    let mut fast = budget;
                    let done = impossible(projected.clone(), n, &mut fast, &expired);
                    left -= budget - fast;
                    if done == Some(true)
                        || lifted::refute(&projected, n, &mut left, work.deadline) == Some(true)
                    {
                        *room -= cap - left;
                        return Some(true);
                    }
                }
                *room -= cap - left;
            }
            lifted::refute(&r, n, room, work.deadline)
        },
    );
    work.charge(cap - room)?;
    if work.expired() {
        return Err(Unknown::Deadline);
    }
    Ok(result == Some(true))
}
