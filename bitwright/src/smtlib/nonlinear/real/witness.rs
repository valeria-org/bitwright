//! Try exact rational assignments before spending more work on cuts.
//! For equations, propagate linear or quadratic roots after substituting
//! the already chosen coordinates. For inequalities, sample balanced
//! grids of small rationals and interval interiors. These are witness
//! proposals only. Neither exhaustion nor a non-square proves anything.

#[path = "crossings.rs"]
mod crossings;

#[path = "completion.rs"]
mod completion;

use super::{Assignment, Atom, Check, Form, Number, Range, Unknown, Work, product, sqrt};

#[derive(Default)]
pub(super) struct Facts {
    pub(super) equations: Vec<Atom>,
    pub(super) exclusions: Vec<Atom>,
    pub(super) bounds: Vec<Atom>,
    pub(super) initial_bounds: Option<usize>,
}

/// A constant or a polynomial in exactly one as yet unknown coordinate.
/// Column zero is reserved for constants, with both higher terms zero.
#[derive(Clone, Copy, Default)]
struct Polynomial {
    variable: u32,
    coefficients: [Number; 3],
}

impl Polynomial {
    fn include(&mut self, other: Self) -> Option<()> {
        if self.variable == 0 {
            self.variable = other.variable;
        }
        (other.variable == 0 || other.variable == self.variable).then_some(())
    }

    fn affine(row: &[(u32, Number)], offset: Number, cells: &[Option<Self>]) -> Option<Self> {
        let mut p = Self::default();
        p.coefficients[0] = offset;
        for &(i, c) in row {
            let term = cells[i as usize]?;
            p.include(term)?;
            for (v, t) in p.coefficients.iter_mut().zip(term.coefficients) {
                *v = v.add_product(c, t).ok()?;
            }
        }
        if p.coefficients[1..] == [Number::ZERO; 2] {
            p.variable = 0;
        }
        Some(p)
    }

    fn multiply(x: &Form, y: &Form, cells: &[Option<Self>]) -> Option<Self> {
        let a = Self::affine(&x.row, x.offset, cells)?;
        let b = Self::affine(&y.row, y.offset, cells)?;
        let mut p = Self::default();
        p.include(a)?;
        p.include(b)?;
        for (i, u) in a.coefficients.into_iter().enumerate() {
            for (j, v) in b.coefficients.into_iter().enumerate() {
                if u != Number::ZERO && v != Number::ZERO {
                    let k = p.coefficients.get_mut(i + j)?;
                    *k = k.add_product(u, v).ok()?;
                }
            }
        }
        if p.coefficients[1..] == [Number::ZERO; 2] {
            p.variable = 0;
        }
        Some(p)
    }

    fn roots(self) -> Option<Vec<Number>> {
        let [c, b, a] = self.coefficients;
        if a == Number::ZERO {
            return Some(vec![c.negate().ok()?.divide(b).ok()?]);
        }
        let d = b
            .times(b)
            .ok()?
            .add_product(c, Number::integer(-4).times(a).ok()?)
            .ok()?;
        let root = sqrt(d)?;
        let den = a.plus(a).ok()?;
        let at = |r| b.negate().ok()?.plus(r).ok()?.divide(den).ok();
        let mut roots = vec![at(root)?];
        if root != Number::ZERO {
            roots.push(at(root.negate().ok()?)?);
        }
        Some(roots)
    }
}

struct Axis {
    id: usize,
    seeds: Vec<Number>,
}

impl Facts {
    fn allows(&self, v: usize, x: Number) -> bool {
        self.bounds.iter().all(|a| {
            let &[(i, Number::ONE)] = &*a.row else {
                return true;
            };
            i as usize != v
                || if x == a.bound {
                    !a.strict
                } else {
                    (x > a.bound) == a.lower
                }
        })
    }

    fn seeds(&self, v: usize, r: Range, current: Number) -> Vec<Number> {
        let mut seeds = Vec::new();
        let add = |seeds: &mut Vec<Number>, x: Number| {
            if !seeds.contains(&x) && self.allows(v, x) {
                seeds.push(x);
            }
        };
        add(&mut seeds, Number::ZERO);
        add(&mut seeds, Number::ONE);
        if self.equations.is_empty() {
            add(&mut seeds, Number::MINUS_ONE);
            // A product can force the finite endpoint of a half-line.
            // Keep it reachable before enumerating interior fractions.
            if let (Some(edge), None) | (None, Some(edge)) = (r.lo, r.hi) {
                add(&mut seeds, edge);
            }
            if let (Some(a), Some(b)) = (r.lo, r.hi) {
                if let Ok(mid) = a.plus(b).and_then(|s| s.times(Number::new(1, 2))) {
                    add(&mut seeds, mid);
                }
                add(&mut seeds, a);
                add(&mut seeds, b);
                // Keep narrow intervals cheap in the Cartesian grid.
                // Any midpoint, boundary and small integers that fit
                // have already been proposed.
                if a.negate()
                    .and_then(|v| b.plus(v))
                    .is_ok_and(|w| w < Number::new(1, 8))
                    && !seeds.is_empty()
                {
                    return seeds;
                }
                for d in [8, 16] {
                    for (u, w) in [(a, b), (b, a)] {
                        if let Ok(x) = u
                            .times(Number::new(d - 1, d))
                            .and_then(|s| s.add_product(w, Number::new(1, d)))
                        {
                            add(&mut seeds, x);
                        }
                    }
                }
            }
            for (a, b) in [
                (1, 2),
                (1, 4),
                (2, 1),
                (3, 1),
                (4, 1),
                (8, 1),
                (3, 4),
                (5, 4),
                (3, 2),
                (1, 8),
                (7, 8),
            ] {
                add(&mut seeds, Number::new(a, b));
                add(&mut seeds, Number::new(-a, b));
            }
            // Dyadic points approaching either unit endpoint.
            for shift in [4, 6, 8, 10, 12, 16] {
                let d = 1i128 << shift;
                add(&mut seeds, Number::new(d - 1, d));
                add(&mut seeds, Number::new(1 - d, d));
            }
        } else {
            // Small fractions, including slopes and coordinates of
            // rational points on the unit circle.
            for (a, b) in [
                (1, 2),
                (3, 4),
                (4, 3),
                (5, 4),
                (3, 5),
                (4, 5),
                (9, 25),
                (16, 25),
                (12, 25),
                (2, 1),
                (3, 2),
                (2, 3),
                (-1, 1),
                (-1, 2),
                (-3, 4),
                (-4, 3),
                (3, 8),
                (5, 8),
                (1, 4),
                (-2, 1),
                (-3, 2),
                (-2, 3),
                (3, 1),
                (-3, 1),
                (1, 3),
                (-1, 3),
            ] {
                add(&mut seeds, Number::new(a, b));
            }
        }
        // Open half-lines have no midpoint. Also try rational points
        // close to an asserted endpoint after the small common seeds.
        for (end, sign) in [(r.lo, 1), (r.hi, -1)] {
            if let Some(edge) = end
                && !self.allows(v, edge)
            {
                for shift in [4, 8, 12] {
                    if let Ok(x) = edge.plus(Number::new(sign, 1i128 << shift)) {
                        add(&mut seeds, x);
                    }
                }
            }
        }
        add(&mut seeds, current);
        seeds
    }

    /// The zero set of a product can lie on the boundary of an affine
    /// constraint. A coordinate grid can miss that entire face, especially
    /// for a slanted plane or a non-dyadic endpoint. Try one closed bound
    /// at equality while respecting all the other affine bounds. As with
    /// every proposal, rebuild the products and check the original query.
    fn boundary(
        &self,
        question: &mut Check<'_>,
        active: &[bool],
        bools: &Assignment,
        cost: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Number>>, Unknown> {
        use crate::smtlib::import::arithmetic::linear;
        let n = active.len();
        if self.bounds.len() > 32
            || question.rows.is_empty()
            || !question.quotients.is_empty()
            || !self.bounds.iter().any(|a| !a.strict)
        {
            return Ok(None);
        }
        let cap = (work.limit.saturating_sub(work.propagations) / 64).min(8192);
        if cap <= (cost * 2) as u64 {
            return Ok(None);
        }
        let mut trial = Work::new(cap, work.deadline);
        let mut affine: Vec<_> = self
            .bounds
            .iter()
            .filter(|a| !a.row.is_empty() && a.row.iter().all(|&(i, _)| active[i as usize]))
            .cloned()
            .collect();
        if affine.is_empty() {
            return Ok(None);
        }
        let mut result = None;
        for i in 0..affine.len() {
            let a = &affine[i];
            if a.strict {
                continue;
            }
            let opposite = Atom {
                lower: !a.lower,
                ..a.clone()
            };
            affine.push(opposite);
            if trial.charge(cost).is_err() {
                break;
            }
            let point = linear::real_point(n, &affine, &mut trial);
            affine.pop();
            if let Some(mut point) = point
                && matches!(question.accept(&mut point, bools), Ok(true))
            {
                result = Some(point);
                break;
            }
        }
        work.charge(trial.propagations as usize)?;
        Ok(result)
    }

    pub(super) fn probe(
        &self,
        question: &mut Check<'_>,
        point: &[Number],
        bools: &Assignment,
        bounds: &[Range],
        cost: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Number>>, Unknown> {
        let probes = question.solver.config().probes.min(4) as usize;
        let n = point.len();
        if probes == 0 || n > 256 || self.bounds.is_empty() || question.atoms.len() > 128 {
            return Ok(None);
        }
        // This is optional search. Reserve most of the remaining
        // propagation budget for the linear decision procedure.
        let budget = (work.limit.saturating_sub(work.propagations) / 8).min(150_000) as usize;
        if cost > 4096 || budget / cost < 2 {
            return Ok(None);
        }
        let mut active = vec![false; n];
        let mut squares = vec![0; n];
        let mut count = vec![0usize; n];
        for &(a, _) in question.atoms {
            for &(v, _) in &*a.row {
                active[v as usize] = true;
            }
        }
        for &(i, (x, y)) in &question.rows {
            for &(v, _) in x.row.iter().chain(y.row.iter()) {
                active[v as usize] = true;
            }
            if x == y
                && let &[(v, _)] = &*x.row
            {
                squares[i] = v as usize;
            }
        }
        for &(i, _) in &question.rows {
            active[i] = false;
        }
        for a in &self.equations {
            for &(v, _) in &*a.row {
                count[squares[v as usize]] += 1;
            }
        }
        let grid = self.equations.is_empty();
        let mut vars: Vec<_> = (1..n).filter(|&v| active[v]).collect();
        if grid
            && vars.len() <= 12
            && let Some(candidate) = self.boundary(question, &active, bools, cost, work)?
        {
            return Ok(Some(candidate));
        }
        if !grid && vars.len() > 12 {
            return self.complete(question, &vars, bounds, bools, cost, work);
        }
        if vars.is_empty() || vars.len() > if grid { 5 } else { 12 } {
            return Ok(None);
        }
        work.charge(cost)?;
        // Seed the most frequent square of a free coordinate first.
        vars.sort_by_key(|&v| {
            (
                count[v] == 0,
                bounds[v].lo.is_some() || bounds[v].hi.is_some(),
                std::cmp::Reverse(count[v]),
            )
        });
        let mut axes: Vec<_> = vars
            .into_iter()
            .map(|id| Axis {
                id,
                seeds: self.seeds(id, bounds[id], point[id]),
            })
            .collect();
        if grid {
            axes.sort_by_key(|a| a.seeds.len());
        }
        let remaining = (probes * if grid { 128 } else { 32 }).min(budget / cost - 1);
        // A failed mandatory bound can only be repaired by changing
        // a coordinate it depends on. A grid has at most four axes.
        let mut masks = Vec::new();
        if grid {
            let mut columns = vec![0u8; n];
            for (j, a) in axes.iter().enumerate() {
                columns[a.id] = 1 << j;
            }
            for &(i, (x, y)) in &question.rows {
                columns[i] = x
                    .row
                    .iter()
                    .chain(y.row.iter())
                    .fold(0, |m, &(j, _)| m | columns[j as usize]);
            }
            for a in &self.bounds {
                masks.push(a.row.iter().fold(0, |m, &(j, _)| m | columns[j as usize]));
            }
        }
        let mut search = Search {
            question,
            facts: self,
            bools,
            axes,
            cells: vec![None; n],
            values: point.to_vec(),
            fixed: vec![false; n],
            masks,
            remaining,
            repairs: ((budget / cost - 1 - remaining) / 2).min(probes * 64),
            cost,
        };
        let found = if grid {
            (search.axes.len() <= 4 && search.grid(work)?) || search.crossings(bounds, work)?
        } else {
            search.visit(work)? || search.retry(work)?
        };
        if !found && !grid && search.axes.len() >= 4 {
            let inputs: Vec<_> = search.axes.iter().map(|a| a.id).collect();
            return self.complete(search.question, &inputs, bounds, bools, cost, work);
        }
        Ok(found.then_some(search.values))
    }
}

struct Search<'a, 'b> {
    question: &'a mut Check<'b>,
    facts: &'a Facts,
    bools: &'a Assignment,
    axes: Vec<Axis>,
    cells: Vec<Option<Polynomial>>,
    values: Vec<Number>,
    fixed: Vec<bool>,
    masks: Vec<u8>,
    remaining: usize,
    repairs: usize,
    cost: usize,
}

impl Search<'_, '_> {
    // Give higher-degree equations a second chance after ordinary
    // propagation and sampling. Keep every suggested boundary local
    // to this replay, including those from inactive disjunctions.
    fn retry(&mut self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        let remaining = (self.remaining + 2 * self.repairs).min(32);
        if self.axes.len() > 4
            || self.values.len() > 128
            || self.question.rows.len() < 2
            || remaining <= self.axes.len()
            || work.limit.saturating_sub(work.propagations) < 131_072
        {
            return Ok(false);
        }
        let Some((i, roots)) =
            super::univariate::proposals(self.facts, self.values.len(), &self.question.rows, work)?
        else {
            return Ok(false);
        };
        let Some(axis) = self.axes.iter_mut().find(|a| a.id == i) else {
            return Ok(false);
        };
        axis.seeds = roots;
        work.charge(4 * self.cost)?;
        for axis in &mut self.axes {
            if axis.id == i {
                continue;
            }
            for v in self
                .question
                .atoms
                .iter()
                .filter_map(|(a, _)| {
                    (a.row.as_ref() == [(axis.id as u32, Number::ONE)]).then_some(a.bound)
                })
                .take(4)
            {
                if !axis.seeds.contains(&v) {
                    axis.seeds.insert(0, v);
                }
            }
        }
        self.remaining = remaining;
        self.visit(work)
    }

    fn products(&mut self) -> bool {
        for &(i, pair) in &self.question.rows {
            let Ok(v) = product(pair, &self.values) else {
                return false;
            };
            self.values[i] = v;
        }
        true
    }

    fn trial(&mut self) -> bool {
        // Reject points cheaply on mandatory comparisons. A surviving
        // point must still pass every original Boolean root.
        self.products()
            && self
                .facts
                .bounds
                .iter()
                .all(|a| matches!(a.holds(&self.values), Ok(true)))
            && matches!(self.question.accept(&mut self.values, self.bools), Ok(true))
    }

    fn specialize(&mut self, only: Option<usize>) {
        for a in &self.axes {
            let mut p = Polynomial::default();
            if self.fixed[a.id] || only.is_some_and(|id| id != a.id) {
                p.coefficients[0] = self.values[a.id];
            } else {
                p.variable = a.id as u32;
                p.coefficients[1] = Number::ONE;
            }
            self.cells[a.id] = Some(p);
        }
        for &(i, (x, y)) in &self.question.rows {
            self.cells[i] = Polynomial::multiply(x, y, &self.cells);
        }
    }

    fn choose(&mut self, free: usize) -> Option<(usize, Vec<Number>)> {
        self.specialize(None);
        for a in &self.facts.equations {
            let Some(p) = Polynomial::affine(&a.row, a.bound.negate().ok()?, &self.cells) else {
                continue;
            };
            if p.variable != 0 {
                return Some((p.variable as usize, p.roots()?));
            }
            if p.coefficients[0] != Number::ZERO {
                return None;
            }
        }
        let a = &self.axes[free];
        let mut seeds = a.seeds.clone();
        // When equation propagation leaves only one coordinate, its
        // inequalities may already define a narrow rational interval.
        if self.axes[free + 1..]
            .iter()
            .all(|other| self.fixed[other.id])
            && let Some(x) = self.slice(a.id)
            && !seeds.contains(&x)
        {
            seeds.insert(0, x);
        }
        Some((a.id, seeds))
    }

    fn visit(&mut self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        if self.remaining == 0 {
            return Ok(false);
        }
        self.remaining -= 1;
        work.charge(self.cost)?;
        let Some(free) = self.axes.iter().position(|a| !self.fixed[a.id]) else {
            return Ok(self.trial());
        };
        let Some((v, choices)) = self.choose(free) else {
            return Ok(false);
        };
        self.fixed[v] = true;
        for x in choices {
            if self.remaining == 0 {
                break;
            }
            if self.facts.allows(v, x) {
                self.values[v] = x;
                if self.visit(work)? {
                    return Ok(true);
                }
            }
        }
        self.fixed[v] = false;
        Ok(false)
    }

    /// With every other coordinate frozen, intersect the affine bounds
    /// and convex quadratic sublevel sets with exact rational endpoints.
    /// Other constraints still participate in the final replay.
    fn slice(&self, v: usize) -> Option<Number> {
        let mut slice = Range::default();
        let mut vertex = None;
        for a in &self.facts.bounds {
            let Ok(offset) = a.bound.negate() else {
                continue;
            };
            let Some(p) = Polynomial::affine(&a.row, offset, &self.cells) else {
                continue;
            };
            if p.variable == 0 {
                continue;
            }
            let [_, b, c] = p.coefficients;
            if c != Number::ZERO && a.lower != (c.num < 0) {
                continue;
            }
            let Some(roots) = p.roots() else {
                // A quadratic with irrational roots can still have a
                // rational extremum strictly inside the feasible region.
                if c != Number::ZERO {
                    vertex = b
                        .negate()
                        .and_then(|d| c.plus(c).and_then(|t| d.divide(t)))
                        .ok();
                }
                continue;
            };
            let (first, last) = (*roots.first()?, *roots.last()?);
            let lo = first.min(last);
            let hi = first.max(last);
            if c != Number::ZERO || a.lower == (b.num > 0) {
                slice.lo = Some(slice.lo.map_or(lo, |x| x.max(lo)));
            }
            if c != Number::ZERO || a.lower != (b.num > 0) {
                slice.hi = Some(slice.hi.map_or(hi, |x| x.min(hi)));
            }
        }
        let x = self.values[v];
        // A dyadic step keeps denominators small. On narrow intervals
        // where this would overshoot, use the exact midpoint.
        let step = 1i128 << [2, 4, 8, 12][self.remaining % 4];
        if let Some(lo) = slice.lo
            && x <= lo
            && let Ok(y) = lo.plus(Number::new(1, step))
            && slice.hi.is_none_or(|hi| y < hi)
        {
            return Some(y);
        }
        if let Some(hi) = slice.hi
            && x >= hi
            && let Ok(y) = hi.plus(Number::new(-1, step))
            && slice.lo.is_none_or(|lo| y > lo)
        {
            return Some(y);
        }
        let Some((lo, hi)) = slice.lo.zip(slice.hi) else {
            return vertex;
        };
        if lo > hi {
            return None;
        }
        if lo == hi {
            return Some(lo);
        }
        lo.plus(hi).ok()?.times(Number::new(1, 2)).ok()
    }

    fn grid_trial(&mut self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        if !self.products() {
            return Ok(false);
        }
        let mut possible = u8::MAX;
        for (a, &mask) in self.facts.bounds.iter().zip(&self.masks) {
            if !matches!(a.holds(&self.values), Ok(true)) {
                possible &= mask;
                if possible == 0 {
                    return Ok(false);
                }
            }
        }
        if possible == u8::MAX {
            return Ok(matches!(
                self.question.accept(&mut self.values, self.bools),
                Ok(true)
            ));
        }
        if self.repairs == 0 {
            return Ok(false);
        }
        self.repairs -= 1;
        work.charge(2 * self.cost)?;
        let axis = (u8::BITS - 1 - possible.leading_zeros()) as usize;
        let v = self.axes[axis].id;
        self.specialize(Some(v));
        let Some(x) = self.slice(v) else {
            return Ok(false);
        };
        let saved = std::mem::replace(&mut self.values[v], x);
        if self.trial() {
            return Ok(true);
        }
        self.values[v] = saved;
        Ok(false)
    }

    /// Enumerate points by largest seed index. The first coordinate
    /// achieving that index uniquely owns each tuple.
    fn grid(&mut self, work: &mut Work<'_>) -> Result<bool, Unknown> {
        for level in 0..self.axes.iter().map(|a| a.seeds.len()).max().unwrap_or(0) {
            for first in 0..self.axes.len() {
                if self.axes[first].seeds.len() > level && self.tuples(0, first, level, work)? {
                    return Ok(true);
                }
                if self.remaining == 0 {
                    return Ok(false);
                }
            }
        }
        Ok(false)
    }

    fn tuples(
        &mut self,
        pos: usize,
        first: usize,
        level: usize,
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        if pos == self.axes.len() {
            self.remaining -= 1;
            work.charge(self.cost)?;
            return self.grid_trial(work);
        }
        let start = if pos == first { level } else { 0 };
        let end = (level + usize::from(pos >= first)).min(self.axes[pos].seeds.len());
        let v = self.axes[pos].id;
        for index in start..end {
            if self.remaining == 0 {
                break;
            }
            self.values[v] = self.axes[pos].seeds[index];
            if self.tuples(pos + 1, first, level, work)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}
