//! SAT-only search in one isolated real extension. Equations supply
//! proposals. Every original comparison, assumption and Boolean assertion
//! is evaluated again, including equations we could not expand.

use super::super::sparse::Sparse;
use super::{
    ExactModel, ModelScalar as Value, Number, Open, Outcome, RealModel, Root, Sat, Search, Unknown,
    Work,
};

#[path = "cube_search.rs"]
mod cube_search;
#[path = "mixed_search.rs"]
mod mixed_search;
#[path = "projection.rs"]
mod projection;
use projection::Link;

type Source = Sparse<32, 10>;

// A univariate row after substituting all known coordinates. Before a
// generator is chosen, every coordinate is rational.
fn specialize(
    p: &Source,
    point: &[Option<Value>],
    field: Option<&Root>,
    room: &mut usize,
) -> Option<(Option<usize>, Vec<Value>)> {
    let mut x = None;
    let mut q = Vec::new();
    for (m, &k) in &p.0 {
        *room = room.checked_sub(1 + m.len())?;
        let mut c = Value::rational(k);
        let mut power = 0;
        for &i in m {
            if let Some(t) = point[i as usize] {
                c = if let Some(f) = field {
                    *room = room.checked_sub(f.cost())?;
                    f.times(c, t).ok()?
                } else {
                    Value::rational(c.as_rational()?.times(t.as_rational()?).ok()?)
                };
            } else {
                if *x.get_or_insert(i) != i {
                    return None;
                }
                power += 1;
            }
        }
        if q.len() <= power {
            q.resize(power + 1, Value::ZERO);
        }
        q[power] = q[power].add_scaled(Number::ONE, c).ok()?;
    }
    while q.last() == Some(&Value::ZERO) {
        q.pop();
    }
    Some((x.map(usize::from), q))
}

fn project(
    p: &Source,
    point: &[Option<Value>],
    field: Option<&Root>,
    room: &mut usize,
) -> Option<(usize, Vec<Value>)> {
    let (x, q) = specialize(p, point, field, room)?;
    Some((x?, q))
}

fn linear(
    rows: &[Source],
    point: &mut [Option<Value>],
    field: Option<&Root>,
    budget: &mut Trials,
    work: &Work<'_>,
) -> Option<()> {
    let room = &mut budget.room;
    loop {
        let mut changed = false;
        for p in rows {
            if *room < 32 || work.expired() {
                return None;
            }
            let Some((x, q)) = specialize(p, point, field, room) else {
                continue;
            };
            // Every row here is a mandatory equation. A nonzero
            // constant rules out just this proposed point. Avoid using
            // a Boolean replay slot on an incompatible pair of roots.
            let Some(x) = x else {
                if !q.is_empty() {
                    return None;
                }
                continue;
            };
            if let &[c, k] = &q[..] {
                let v = c.negate().ok()?;
                point[x] = Some(if let Some(f) = field {
                    *room = room.checked_sub(f.cost() * 10)?;
                    // A point may fail to fit while solving for a
                    // dependent coordinate, before Boolean replay.
                    f.divide(v, k)
                        .inspect_err(|_| budget.incomplete_replay = true)
                        .ok()?
                } else {
                    Value::rational(v.as_rational()?.divide(k.as_rational()?).ok()?)
                });
                changed = true;
            }
        }
        if !changed {
            return Some(());
        }
    }
}

// Linear substitutions can leave a single unresolved square. Try
// differences of known coordinates before giving up on this extension.
// The candidate must square to the requested value exactly.
fn square(
    field: &Root,
    q: &[Value],
    known: &[Value],
    room: &mut usize,
    work: &Work<'_>,
) -> Option<[Value; 2]> {
    let &[c, b, a] = q else { return None };
    *room = room.checked_sub(24 * field.cost())?;
    let h = field
        .divide(b.negate().ok()?, a.add_scaled(Number::ONE, a).ok()?)
        .ok()?;
    let s = field
        .times(h, h)
        .ok()?
        .add_scaled(Number::MINUS_ONE, field.divide(c, a).ok()?)
        .ok()?;
    let pair = |t| {
        Some([
            h.add_scaled(Number::ONE, t).ok()?,
            h.add_scaled(Number::MINUS_ONE, t).ok()?,
        ])
    };
    if let Some(q) = s.as_rational().and_then(super::super::sqrt) {
        return pair(Value::rational(q));
    }
    for (i, &x) in known.iter().enumerate() {
        if work.expired() {
            return None;
        }
        for &y in &known[..i] {
            *room = room.checked_sub(field.cost() + 1)?;
            let Some(t) = x.add_scaled(Number::MINUS_ONE, y).ok() else {
                continue;
            };
            if field.times(t, t).ok() == Some(s) {
                return pair(t);
            }
        }
    }
    // A shifted or scaled companion can already lie in this field.
    if let Some(t) = field.companion_root(s) {
        *room = room.checked_sub(field.cost())?;
        if field.times(t, t).ok() == Some(s) {
            return pair(t);
        }
    }
    // For rational targets try removing the constant part of a
    // known coordinate. In the product basis a shifted radical has
    // this form. Check both the scale and the reconstructed root.
    let centered = s.as_rational().is_some();
    for &x in known {
        if x.as_rational().is_some() {
            continue;
        }
        if work.expired() {
            return None;
        }
        *room = room.checked_sub(2 * field.cost() + 16)?;
        let x = if centered {
            let mut c = x.coefficients();
            c[0] = Number::ZERO;
            Value::from_coordinates(c)
        } else {
            x
        };
        if let Ok(xx) = field.times(x, x)
            && let Some(k) = s.rational_ratio(xx).and_then(super::super::sqrt)
            && let Ok(t) = Value::ZERO.add_scaled(k, x)
            && field.times(t, t).ok() == Some(s)
        {
            return pair(t);
        }
    }
    None
}

struct Trials {
    room: usize,
    before: usize,
    remaining: usize,
    incomplete_replay: bool,
}

impl Trials {
    fn charge(&mut self, work: &mut Work<'_>) -> Result<(), Unknown> {
        work.charge(self.before - self.room)?;
        self.before = self.room;
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        Ok(())
    }
}

fn candidate(
    mixed: &mut mixed_search::Proposals,
    p: &Source,
    base: &[Option<Value>],
    room: &mut usize,
) -> Option<(usize, Vec<Number>)> {
    let (x, q) = project(p, base, None, room)?;
    let coefficients: Vec<_> = q
        .into_iter()
        .skip_while(|v| *v == Value::ZERO)
        .map(|v| v.as_rational().expect("rational projection"))
        .collect();
    mixed.record(x, &coefficients);
    (coefficients.len() >= 4).then_some((x, coefficients))
}

impl Search<'_> {
    pub(super) fn extensions(
        &mut self,
        n: usize,
        remaining: usize,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        match self.tower(n, remaining, work)? {
            Open if !self.direct => self.algebraic(n, remaining, work),
            answer => Ok(answer),
        }
    }

    fn point(
        &mut self,
        f: &Root,
        point: &[Option<Value>],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        let Some(left) = budget.room.checked_sub(self.cost * f.cost()) else {
            return Ok(Open);
        };
        if budget.remaining == 0 {
            return Ok(Open);
        }
        budget.remaining -= 1;
        budget.room = left;
        budget.charge(work)?;
        let values = point.iter().map(|x| x.unwrap_or_default()).collect();
        // Unresolved coordinates receive a proposal of zero. Failure
        // rejects only this single proposal, including in the case
        // where replay excludes every Boolean valuation of the point.
        let deadline = work.deadline;
        let stopped = || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        match self.replay(
            values,
            Value::row,
            |a, b| f.times(a, b),
            |a, v| Some(a.accepts(f.compare_until(v, Value::rational(a.bound), stopped).ok()?)),
            |values| Some(RealModel::Exact(Box::new(ExactModel::root(*f, values)))),
            work,
        )? {
            Sat(m) => Ok(Sat(m)),
            Open => {
                budget.incomplete_replay = true;
                Ok(Open)
            }
            super::Refuted => Ok(Open),
        }
    }

    fn complete(
        &mut self,
        f: &Root,
        mut point: Vec<Option<Value>>,
        rows: &[Source],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        // A known interval for a generator can discard an unsuitable
        // root before projecting every other coordinate.
        for bound in &self.facts.bounds {
            let &[(i, k)] = &bound.row[..] else { continue };
            let Some(v) = point[i as usize] else { continue };
            let Some(left) = budget.room.checked_sub(f.cost() + 1) else {
                return Ok(Open);
            };
            budget.room = left;
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            let order = Value::ZERO.add_scaled(k, v).and_then(|lhs| {
                f.compare_until(lhs, Value::rational(bound.bound), || work.expired())
            });
            if order.is_ok_and(|cmp| !bound.accepts(cmp)) {
                return Ok(Open);
            }
        }
        if linear(rows, &mut point, Some(f), budget, work).is_none() {
            return Ok(Open);
        }
        let missing = self.axes.iter().filter(|&&i| point[i].is_none()).count();
        if (1..=4).contains(&missing) {
            let known: Vec<_> = std::iter::once(Value::ZERO)
                .chain(point.iter().flatten().copied())
                .collect();
            for p in rows {
                if budget.room < 100 || budget.remaining == 0 {
                    break;
                }
                if work.expired() {
                    return Err(Unknown::Deadline);
                }
                let Some((x, q)) = project(p, &point, Some(f), &mut budget.room) else {
                    continue;
                };
                let Some([a, b]) = square(f, &q, &known, &mut budget.room, work) else {
                    continue;
                };
                for v in [a, b] {
                    let mut trial = point.clone();
                    trial[x] = Some(v);
                    if linear(rows, &mut trial, Some(f), budget, work).is_some()
                        && let Sat(m) = self.point(f, &trial, budget, work)?
                    {
                        return Ok(Sat(m));
                    }
                    if a == b {
                        break;
                    }
                }
                return Ok(Open);
            }
        }
        self.point(f, &point, budget, work)
    }

    fn attempt(
        &mut self,
        (x, coefficients): (usize, &[Number]),
        rows: &[Source],
        base: &[Option<Value>],
        budget: &mut Trials,
        work: &mut Work<'_>,
    ) -> Result<Option<RealModel>, Unknown> {
        let Some(roots) = Root::isolate(coefficients.to_vec(), &mut budget.room) else {
            return Ok(None);
        };
        for f in roots {
            if budget.remaining == 0 || budget.room < 256 {
                return Ok(None);
            }
            let mut point = base.to_vec();
            point[x] = Some(Value::basis(0));
            if let Sat(m) = self.complete(&f, point, rows, budget, work)? {
                return Ok(Some(m));
            }
        }
        if budget.remaining == 0 || budget.room < 4096 {
            return Ok(None);
        }
        for q in rows {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            let Some(link) = Link::project(coefficients, x, q, base, &mut budget.room) else {
                continue;
            };
            let Some(fields) = Root::isolate(link.equation.clone(), &mut budget.room) else {
                continue;
            };
            for f in fields {
                if budget.remaining == 0 || budget.room < 256 {
                    return Ok(None);
                }
                let mut point = base.to_vec();
                if link.assign(&mut point, x, &f, &mut budget.room).is_some()
                    && let Sat(m) = self.complete(&f, point, rows, budget, work)?
                {
                    return Ok(Some(m));
                }
            }
        }

        Ok(None)
    }

    pub(super) fn algebraic(
        &mut self,
        n: usize,
        remaining: usize,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if self.direct
            || self.axes.len() > 24
            || self.facts.equations.len() > 64
            || self.rows.len() < 2
        {
            return Ok(Open);
        }
        let cap = ((work.limit.saturating_sub(work.propagations) / 8).min(1_000_000)) as usize;
        if cap < 4096 {
            return Ok(Open);
        }
        let mut budget = Trials {
            room: cap,
            before: cap,
            remaining: remaining.min(32),
            incomplete_replay: false,
        };
        let optional = self.axes.len() <= 4 && self.atoms.len() <= 48;
        if !optional && self.facts.equations.is_empty() {
            return Ok(Open);
        }
        let columns = self.columns::<10>(n, &mut budget.room);
        let rows: Vec<_> = self
            .facts
            .equations
            .iter()
            .filter_map(|a| Source::asserted(a, &columns, &mut budget.room))
            .collect();
        let mut base = vec![None; n];
        if (!optional && !rows.iter().any(|r| r.0.keys().any(|k| k.len() >= 3)))
            || linear(&rows, &mut base, None, &mut budget, work).is_none()
        {
            budget.charge(work)?;
            return Ok(Open);
        }
        let mut mixed = mixed_search::Proposals::default();
        let mut deferred = Vec::new();
        for p in &rows {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            if budget.remaining == 0 || budget.room < 256 {
                break;
            }
            let Some((x, q)) = candidate(&mut mixed, p, &base, &mut budget.room) else {
                continue;
            };
            if let Some(model) = self.attempt((x, &q), &rows, &base, &mut budget, work)? {
                return Ok(Sat(model));
            }
            if deferred.len() < 8 && q.len() > 4 {
                deferred.push((x, q));
            }
        }

        // Boundaries of guarded comparisons can propose values even if
        // no equation is mandatory. Never use these as substitutions or
        // bounds on other branches. Replay decides whether the whole
        // Boolean expression holds at a proposed point.
        if optional {
            let mut attempted = Vec::new();
            for &(a, _) in self.atoms {
                if work.expired() {
                    return Err(Unknown::Deadline);
                }
                if budget.remaining == 0 || budget.room < 4096 {
                    break;
                }
                if self
                    .facts
                    .equations
                    .iter()
                    .any(|e| e.row == a.row && e.bound == a.bound)
                {
                    continue;
                }
                let Some(offset) = a.bound.negate().ok() else {
                    continue;
                };
                let Some(p) = Source::affine(&a.row, offset, &columns, &mut budget.room) else {
                    continue;
                };
                let Some(proposal) = candidate(&mut mixed, &p, &base, &mut budget.room) else {
                    continue;
                };
                // Keep recording the remaining boundary polynomials. A
                // companion may occur after the last direct attempt.
                if attempted.len() == 8 || attempted.contains(&proposal) {
                    continue;
                }
                if let Some(model) =
                    self.attempt((proposal.0, &proposal.1), &rows, &base, &mut budget, work)?
                {
                    return Ok(Sat(model));
                }
                attempted.push(proposal);
            }
            deferred.extend(attempted.into_iter().filter(|(_, q)| q.len() > 4));
        }

        for (x, q) in deferred {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            if budget.remaining == 0 || budget.room < 4096 {
                break;
            }
            for factor in Root::factors(&q, &mut budget.room) {
                mixed.record(x, &factor);
                if let Some(model) = self.attempt((x, &factor), &rows, &base, &mut budget, work)? {
                    return Ok(Sat(model));
                }
            }
        }
        if let Sat(m) = self.cube_points(&rows, &base, &mut budget, work)? {
            return Ok(Sat(m));
        }
        // This last search can pair eight sources with eight partners.
        // Extend only its replay limit, retaining the shared work cap.
        budget.remaining += remaining.min(64) - remaining.min(32);
        if let Sat(m) = self.mixed_points(mixed, &rows, &base, &mut budget, work)? {
            return Ok(Sat(m));
        }
        budget.charge(work)?;
        Ok(Open)
    }
}
