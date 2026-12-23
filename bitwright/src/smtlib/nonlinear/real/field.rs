//! Exact bounded search in quadratic extensions. After substitution,
//! a mandatory univariate linear or quadratic equation gives a finite,
//! exhaustive set of choices. A sampled coordinate, an inexpressible
//! root or a stopped search instead leaves that branch open.

use super::super::super::super::{
    Error, ExactModel, Field, ModelScalar, Root, Scalar, Tower, TowerValue,
};
use super::super::super::RealModel;
use super::{
    Atom, BitVec, Context, DecidedBy, Domains, Expr, Factors, Form, Magnitudes, Number, Problem,
    Range, Solver, Theory, Unknown, Work, unsupported, witness::Facts,
};
use crate::{Bounded, SymbolKey, Width, solve::Status};

pub(in super::super::super) enum Outcome {
    Sat(RealModel),
    Refuted,
    Open,
}

use Outcome::{Open, Refuted, Sat};

#[path = "root_search.rs"]
mod root_search;
#[path = "sections.rs"]
mod sections;
#[path = "tower_search.rs"]
mod tower_search;

#[derive(Clone, Copy)]
struct Poly {
    variable: Option<usize>,
    coeff: [Scalar; 3],
}

impl Poly {
    fn constant(x: Scalar) -> Self {
        Self {
            variable: None,
            coeff: [x, Scalar::ZERO, Scalar::ZERO],
        }
    }
    fn unknown(i: usize) -> Self {
        Self {
            variable: Some(i),
            coeff: [Scalar::ZERO, Scalar::ONE, Scalar::ZERO],
        }
    }
    fn trim(mut self) -> Self {
        if self.coeff[1..] == [Scalar::ZERO, Scalar::ZERO] {
            self.variable = None
        }
        self
    }
    fn include(&mut self, other: Self) -> Option<()> {
        self.variable = self.variable.or(other.variable);
        (other.variable.is_none() || self.variable == other.variable).then_some(())
    }
    fn add(mut self, other: Self, k: Number) -> Option<Self> {
        self.include(other)?;
        for (u, v) in self.coeff.iter_mut().zip(other.coeff) {
            *u = u.add_scaled(k, v).ok()?
        }
        Some(self.trim())
    }
    fn product(mut self, other: Self, f: Field) -> Option<Self> {
        self.include(other)?;
        let mut out = [Scalar::ZERO; 3];
        for (i, &u) in self.coeff.iter().enumerate() {
            if u == Scalar::ZERO {
                continue;
            }
            for (j, &v) in other.coeff.iter().enumerate() {
                if v == Scalar::ZERO {
                    continue;
                }
                let c = out.get_mut(i + j)?;
                *c = c.plus(f.times(u, v).ok()?).ok()?;
            }
        }
        self.coeff = out;
        Some(self.trim())
    }
    fn affine(row: &[(u32, Number)], offset: Number, columns: &[Option<Self>]) -> Option<Self> {
        let mut p = Self::constant(Scalar::rational(offset));
        for &(i, k) in row {
            p = p.add(columns[i as usize]?, k)?;
        }
        Some(p)
    }

    /// None means unknown. For a quadratic, only a strictly negative
    /// completed square excludes all roots. Every nonempty quadratic
    /// result includes both signs, coincident only at zero.
    fn roots(self, field: Option<Field>) -> Option<(Option<Field>, Vec<Scalar>)> {
        let [c, b, a] = self.coeff;
        let f = active(field);
        if a == Scalar::ZERO {
            return Some((field, vec![f.divide(c.negate().ok()?, b).ok()?]));
        }
        let h = f.divide(b.negate().ok()?, a.plus(a).ok()?).ok()?;
        let square = f
            .times(h, h)
            .ok()?
            .add_scaled(Number::MINUS_ONE, f.divide(c, a).ok()?)
            .ok()?;
        if f.compare(square, Scalar::ZERO).is_lt() {
            return Some((field, Vec::new()));
        }
        let basis = field.or_else(|| Field::new(square.a));
        let f = active(basis);
        let u = f.square_root(square)?;
        if f.times(u, u).ok()? != square {
            return None;
        }
        let mut out = vec![h.plus(u).ok()?];
        if u != Scalar::ZERO {
            out.push(h.add_scaled(Number::MINUS_ONE, u).ok()?)
        }
        Some((basis, out))
    }
}

// Until an irrational root is needed all coefficients are rational, so
// the temporary arithmetic field has no effect on any calculation.
pub(super) fn active(field: Option<Field>) -> Field {
    field.unwrap_or_else(|| Field::new(Number::integer(2)).expect("nonsquare"))
}

// A pair of affine images of squares sharing one coordinate.
// These are only sample generators. Their signs and scales need
// not match, because every candidate goes through exact replay.
#[derive(Clone, Copy)]
struct Squares {
    lo: Scalar,
    hi: Scalar,
    scale: Scalar,
}

impl Squares {
    /// Write a linear/quadratic relation as x = origin + scale (y+h)².
    fn relation(eq: &Atom, columns: &[Option<Poly>], f: Field) -> Option<(usize, Scalar, Scalar)> {
        let &[a, b] = &*eq.row else {
            return None;
        };
        let term =
            |(i, k): (u32, Number)| Poly::constant(Scalar::ZERO).add(columns[i as usize]?, k);
        let (mut u, mut v) = (term(a)?, term(b)?);
        if u.coeff[2] != Scalar::ZERO {
            core::mem::swap(&mut u, &mut v);
        }
        let x = u.variable?;
        let [c, k, z] = u.coeff;
        let [d, b, a] = v.coeff;
        if x == v.variable? || z != Scalar::ZERO || a == Scalar::ZERO {
            return None;
        }
        let scale = f.divide(a.negate().ok()?, k).ok()?;
        let value = Scalar::rational(eq.bound)
            .add_scaled(Number::MINUS_ONE, c.plus(d).ok()?)
            .ok()?;
        let correction = f.divide(f.times(b, b).ok()?, a).ok()?;
        let origin = f
            .divide(value.add_scaled(Number::new(1, 4), correction).ok()?, k)
            .ok()?;
        Some((x, origin, scale))
    }

    fn extend(&mut self, x: Scalar, f: Field) {
        if f.compare(x, self.lo).is_lt() {
            self.lo = x;
        }
        if f.compare(x, self.hi).is_gt() {
            self.hi = x;
        }
    }

    /// Round the square root of the normalized interval midpoint,
    /// then map the square of that rational back to the original axis.
    /// This proposes an exact point even in narrow translated ranges.
    fn interior(self, f: Field, limits: Limits) -> Option<Scalar> {
        let middle = Scalar::ZERO
            .add_scaled(Number::new(1, 2), limits.lo?.plus(limits.hi?).ok()?)
            .ok()?;
        let offset = middle.add_scaled(Number::MINUS_ONE, self.lo).ok()?;
        let v = f.divide(offset, self.scale).ok()?;
        if v.b != Number::ZERO {
            return None;
        }
        let root = super::interval::root(v.a, true)?;
        self.lo.add_scaled(root.times(root).ok()?, self.scale).ok()
    }

    fn samples(self, f: Field, limits: Limits, mut add: impl FnMut(Scalar)) {
        if self.lo == self.hi {
            // Start with a few small rational offsets from the vertex.
            for (p, q) in [(0, 1), (1, 1), (1, 2), (3, 2), (3, 4), (5, 4)] {
                if let Ok(x) = self.lo.add_scaled(Number::new(p * p, q * q), self.scale) {
                    add(x);
                }
            }
            if let Some(x) = self.interior(f, limits) {
                add(x);
            }
            return;
        }
        // Normalize the two extreme origins to ±1. For a rational
        // unit vector (p, q), 1 ± 2pq are squares. At u = 1/(2pq),
        // u and u ± 1 all have square roots in one quadratic field.
        // For t = p² − q², both 1 ± t are twice a rational square.
        let Ok(width) = self.hi.add_scaled(Number::MINUS_ONE, self.lo) else {
            return;
        };
        for (a, b) in [(3, 4), (5, 12)] {
            let d = a * a + b * b;
            let n = 2 * a * b;
            for (p, q) in [(n, d), (d, n), (b * b - a * a, d)] {
                for k in [p, -p] {
                    if let Ok(x) = self.lo.add_scaled(Number::new(q + k, 2 * q), width) {
                        add(x);
                    }
                }
            }
        }
    }
}

#[derive(Default, Clone, Copy)]
struct Limits {
    lo: Option<Scalar>,
    hi: Option<Scalar>,
}

impl Limits {
    fn tighten(&mut self, lower: bool, x: Scalar, f: Field) {
        let e = if lower { &mut self.lo } else { &mut self.hi };
        if e.is_none_or(|v| f.compare(x, v).is_gt() == lower) {
            *e = Some(x)
        }
    }
    fn seeds(self, f: Field, relation: Option<Squares>) -> Vec<Scalar> {
        let mut v = vec![];
        let mut add = |p| {
            if self.lo.is_none_or(|lo| !f.compare(p, lo).is_lt())
                && self.hi.is_none_or(|hi| !f.compare(p, hi).is_gt())
                && !v.contains(&p)
            {
                v.push(p)
            }
        };
        if let (Some(a), Some(b)) = (self.lo, self.hi)
            && let Ok(u) = a
                .plus(b)
                .and_then(|v| Scalar::ZERO.add_scaled(Number::new(1, 2), v))
        {
            add(u)
        }
        for x in [self.lo, self.hi].into_iter().flatten() {
            add(x)
        }
        for (n, d) in [
            (0, 1),
            (1, 1),
            (-1, 1),
            (1, 2),
            (-1, 2),
            (1, 4),
            (3, 4),
            (2, 1),
            (-2, 1),
            (3, 2),
            (-3, 2),
            (1, 3),
            (2, 3),
            (4, 3),
            (5, 4),
            (9, 8),
            (3, 1),
            (-3, 1),
        ] {
            add(Scalar::rational(Number::new(n, d)))
        }
        if let Some(s) = relation {
            s.samples(f, self, add);
        }
        v
    }
}

// A mandatory equation a*x + b*y = c gives y = scale*x + offset.
// Use these equations only to express several unassigned coordinates
// through one of them. A cycle can retain additional constraints, so
// every equality is still tested after applying the substitutions.
struct Link {
    to: usize,
    scale: Number,
    offset: Number,
}

impl Link {
    fn build(facts: &Facts, free: &[bool], cost: &mut usize) -> Vec<Vec<Self>> {
        let mut edges = Vec::new();
        for eq in &facts.equations {
            let &[(x, a), (y, b)] = &*eq.row else {
                continue;
            };
            if !free[x as usize] || !free[y as usize] {
                continue;
            }
            for (u, a, v, b) in [(x, a, y, b), (y, b, x, a)] {
                if b == Number::ZERO {
                    continue;
                }
                let (Ok(scale), Ok(offset)) =
                    (a.divide(b).and_then(Number::negate), eq.bound.divide(b))
                else {
                    continue;
                };
                if edges.is_empty() {
                    edges.resize_with(free.len(), Vec::new);
                }
                edges[u as usize].push(Self {
                    to: v as usize,
                    scale,
                    offset,
                });
                *cost += 1;
            }
        }
        edges
    }

    fn apply(&self, from: Poly) -> Option<Poly> {
        Poly::constant(Scalar::rational(self.offset)).add(from, self.scale)
    }
}

struct Search<'a> {
    cx: &'a mut Context,
    solver: &'a mut Solver,
    roots: &'a [Expr],
    atoms: &'a [(&'a Atom, Expr)],
    booleans: Vec<SymbolKey>,
    rows: Vec<(usize, &'a Factors)>,
    axes: Vec<usize>,
    links: Vec<Vec<Link>>,
    facts: Facts,
    cost: usize,
    remaining: usize,
    direct: bool,
    forced_only: bool,
}

impl Search<'_> {
    /// Rebuild the components after each branch. Once one coordinate
    /// is assigned, keep its edges as equations so they can force
    /// assignments to its neighbors on the next visit.
    fn connect(&self, point: &[Option<Scalar>], columns: &mut [Option<Poly>]) {
        if self.links.is_empty() {
            return;
        }
        let mut seen = vec![false; point.len()];
        let mut stack = Vec::new();
        for &root in &self.axes {
            if point[root].is_some() || seen[root] {
                continue;
            }
            seen[root] = true;
            stack.push(root);
            while let Some(i) = stack.pop() {
                let from = columns[i].expect("an axis precedes all products");
                for link in &self.links[i] {
                    let j = link.to;
                    if point[j].is_some() || seen[j] {
                        continue;
                    }
                    if let Some(q) = link.apply(from) {
                        columns[j] = Some(q);
                        seen[j] = true;
                        stack.push(j);
                    }
                }
            }
        }
    }

    /// Recompute every live product independently of polynomial search.
    /// A complete leaf requires the original assertions and assumptions
    /// to be false for every assignment of the remaining Boolean symbols.
    fn validate(
        &mut self,
        point: &[Option<Scalar>],
        basis: Option<Field>,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        let field = active(basis);
        let values: Vec<_> = point.iter().map(|x| x.unwrap_or_default()).collect();
        self.replay(
            values,
            Scalar::row,
            |x, y| field.times(x, y),
            |a, v| Some(a.accepts(field.compare(v, Scalar::rational(a.bound)))),
            |values| {
                // Preserve rational models and the original low-cost
                // arithmetic until an irrational witness is accepted.
                if values.iter().all(|v| v.b == Number::ZERO) {
                    Some(RealModel::Rational(
                        values.into_iter().map(|v| v.a).collect(),
                    ))
                } else {
                    basis.map(|f| {
                        RealModel::Exact(Box::new(ExactModel::tower(
                            Tower::simple(f),
                            values.into_iter().map(TowerValue::low),
                        )))
                    })
                }
            },
            work,
        )
    }

    fn replay<T: Copy>(
        &mut self,
        mut values: Vec<T>,
        row: impl Fn(&[(u32, Number)], &[T], Number) -> Result<T, Error>,
        times: impl Fn(T, T) -> Result<T, Error>,
        accepts: impl Fn(&Atom, T) -> Option<bool>,
        model: impl FnOnce(Vec<T>) -> Option<RealModel>,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        for &(i, (a, b)) in &self.rows {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            let at = |x: &Form| row(&x.row, &values, x.offset);
            let Ok(y) = at(a).and_then(|u| times(u, at(b)?)) else {
                return Ok(Open);
            };
            values[i] = y;
        }
        let mut assignment = Vec::with_capacity(self.atoms.len() + self.booleans.len());
        for &(a, e) in self.atoms {
            let key = self
                .cx
                .symbol_key(
                    self.cx
                        .symbol_id(e)
                        .map_err(unsupported)?
                        .expect("comparison"),
                )
                .expect("key");
            let Ok(v) = row(&a.row, &values, Number::ZERO) else {
                return Ok(Open);
            };
            let Some(ok) = accepts(a, v) else {
                return Ok(Open);
            };
            assignment.push((key.clone(), BitVec::from_bool(ok)));
        }
        for bits in 0..1usize << self.booleans.len() {
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            work.charge(self.cost)?;
            assignment.truncate(self.atoms.len());
            for (i, key) in self.booleans.iter().enumerate() {
                assignment.push((key.clone(), BitVec::from_bool(bits & (1 << i) != 0)));
            }
            if self
                .cx
                .eval(self.roots, assignment.as_slice())
                .map_err(unsupported)?
                .iter()
                .any(|v| v.is_zero())
            {
                continue;
            }
            if work.expired() {
                return Err(Unknown::Deadline);
            }
            let Some(model) = model(values) else {
                return Ok(Open);
            };
            if matches!(
                self.solver
                    .arithmetic_decision(
                        self.cx,
                        self.roots,
                        Ok(assignment),
                        DecidedBy::RealProducts,
                    )
                    .map_err(unsupported)?,
                Some(Status::Sat)
            ) {
                return Ok(Sat(model));
            }
            return Ok(Open);
        }
        Ok(Refuted)
    }

    // An expanded polynomial with a mandatory nonzero factor can
    // leave a quadratic even when the ordinary projection exceeds
    // degree two. Recover the hints here only for one unresolved axis,
    // keeping them local to this check and out of the refutation path.
    fn residual(&mut self, ranges: &[Range], work: &mut Work<'_>) -> Result<Outcome, Unknown> {
        let &[axis] = &self.axes[..] else {
            return Ok(Open);
        };
        if self.facts.exclusions.is_empty()
            || work.limit.saturating_sub(work.propagations) < 131_072
        {
            return Ok(Open);
        }
        let mut hints = Vec::new();
        if super::univariate::refutes(&self.facts, ranges, &self.rows, &mut hints, work)? {
            return Ok(Open);
        }
        let Some((_, center, d)) = hints.into_iter().find(|&(i, _, _)| i as usize == axis) else {
            return Ok(Open);
        };
        work.charge(ranges.len() + 64)?;
        let basis = Field::new(d);
        let Some(u) = active(basis).root(d) else {
            return Ok(Open);
        };
        let mut point = vec![None; ranges.len()];
        for k in [Number::ONE, Number::MINUS_ONE] {
            work.charge(self.cost)?;
            let Ok(x) = Scalar::rational(center).add_scaled(k, u) else {
                continue;
            };
            point[axis] = Some(x);
            // Replay every comparison and the whole Boolean formula.
            // Neither rejecting a sign nor exhausting them proves UNSAT.
            if let Sat(m) = self.validate(&point, basis, work)? {
                return Ok(Sat(m));
            }
            if u == Scalar::ZERO {
                break;
            }
        }
        Ok(Open)
    }

    fn sample(
        &self,
        next: usize,
        columns: &[Option<Poly>],
        limits: Limits,
        f: Field,
    ) -> (usize, Vec<Scalar>) {
        let mut squares: Vec<Option<Squares>> = vec![None; columns.len()];
        for eq in &self.facts.equations {
            if let Some((x, origin, scale)) = Squares::relation(eq, columns, f) {
                squares[x]
                    .get_or_insert(Squares {
                        lo: origin,
                        hi: origin,
                        scale,
                    })
                    .extend(origin, f);
            }
        }
        // A shared coordinate specializes multiple square equations.
        // Only use the previously collected limits on their own axis.
        for &i in &self.axes {
            if let Some(s) = squares[i]
                && s.lo != s.hi
            {
                let bounds = if i == next { limits } else { Limits::default() };
                return (i, bounds.seeds(f, Some(s)));
            }
        }
        (next, limits.seeds(f, squares[next]))
    }

    fn visit(
        &mut self,
        point: &mut [Option<Scalar>],
        field: Option<Field>,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        self.remaining -= 1;
        work.charge(self.cost)?;
        let Some(&next) = self.axes.iter().find(|&&i| point[i].is_none()) else {
            return self.validate(point, field, work);
        };
        let f = active(field);
        let mut columns: Vec<_> = point
            .iter()
            .enumerate()
            .map(|(i, x)| Some(x.map_or_else(|| Poly::unknown(i), Poly::constant)))
            .collect();
        self.connect(point, &mut columns);
        for &(i, (a, b)) in &self.rows {
            let term = |x: &Form| Poly::affine(&x.row, x.offset, &columns);
            columns[i] = term(a).and_then(|u| u.product(term(b)?, f));
        }
        let mut limits = Limits::default();
        for a in &self.facts.bounds {
            let Some(p) = Poly::affine(&a.row, Number::ZERO, &columns) else {
                continue;
            };
            if p.variable.is_none() {
                if !a.accepts(f.compare(p.coeff[0], Scalar::rational(a.bound))) {
                    return Ok(Refuted);
                }
            } else if !self.direct
                && p.variable == Some(next)
                && p.coeff[2] == Scalar::ZERO
                && let Ok(v) = Scalar::rational(a.bound).add_scaled(Number::MINUS_ONE, p.coeff[0])
                && let Ok(edge) = f.divide(v, p.coeff[1])
            {
                limits.tighten(
                    a.lower == f.compare(p.coeff[1], Scalar::ZERO).is_gt(),
                    edge,
                    f,
                );
            }
        }
        let mut choice = None;
        let mut best = (true, usize::MAX);
        for eq in &self.facts.equations {
            let Some(p) = Poly::affine(&eq.row, Number::ZERO, &columns) else {
                continue;
            };
            let Some(i) = p.variable else {
                if p.coeff[0] != Scalar::rational(eq.bound) {
                    return Ok(Refuted);
                }
                continue;
            };
            let Some((basis, roots)) = p
                .add(
                    Poly::constant(Scalar::rational(eq.bound)),
                    Number::MINUS_ONE,
                )
                .and_then(|q| q.roots(field))
            else {
                return Ok(Open);
            };
            if roots.is_empty() {
                return Ok(Refuted);
            }
            // Before rational search, branch first on a mandatory
            // equation that has no rational root. After that, no
            // existing rational model could have satisfied the query.
            if self.direct && basis.is_none() {
                continue;
            }
            let score = (field.is_none() && basis.is_some(), roots.len());
            if score < best {
                choice = Some((i, basis, roots));
                best = score;
            }
        }
        // A sample may find a model. Even if every sample failed,
        // other real values would still be possible. For an equation,
        // require an independent refutation of every actual root.
        if (self.direct || self.forced_only) && choice.is_none() {
            return Ok(Open);
        }
        let mut complete = choice.is_some();
        let (i, basis, roots) = choice.unwrap_or_else(|| {
            let (i, roots) = self.sample(next, &columns, limits, f);
            (i, field, roots)
        });
        if !self.axes.contains(&i) || point[i].is_some() {
            return Ok(Open);
        }
        for value in roots {
            if self.remaining == 0 {
                return Ok(Open);
            }
            point[i] = Some(value);
            let answer = self.visit(point, basis, work)?;
            point[i] = None;
            match answer {
                Sat(_) => return Ok(answer),
                Open => complete = false,
                Refuted => {}
            }
        }
        Ok(if complete { Refuted } else { Open })
    }
}

// A cheap scheduling hint only. Look for an atom that could give
// a quadratic in one coordinate before substitution. In particular,
// a plain square at a rational square threshold has rational roots.
// The later projection still requires an entailed equation.
fn direct_candidate(theory: &Theory, atoms: &[(&Atom, Expr)]) -> bool {
    let rows = &theory.products.as_ref().expect("products").rows;
    atoms.iter().any(|(a, _)| {
        let Some((&(i, k), rest)) = a.row.split_last() else {
            return false;
        };
        let Ok(at) = rows.binary_search_by_key(&i, |&(v, _)| v) else {
            return false;
        };
        let (x, y) = rows[at].1.as_ref();
        let (&[(u, _)], &[(v, _)]) = (&*x.row, &*y.row) else {
            return false;
        };
        if u != v {
            return false;
        }
        match rest {
            [] if x == y && k == Number::ONE => a.bound.num > 0 && super::sqrt(a.bound).is_none(),
            [] => true,
            [(j, _)] => *j == u,
            _ => false,
        }
    })
}

pub(in super::super::super) fn solve<const DIRECT: bool>(
    cx: &mut Context,
    solver: &mut Solver,
    roots: &[Expr],
    theory: &Theory,
    atoms: &[(&Atom, Expr)],
    live: &[bool],
    work: &mut Work<'_>,
) -> Result<Outcome, Unknown> {
    let n = live.len();
    let remaining = solver.config().probes.min(4) as usize * 64;
    if remaining == 0 || n > 256 || atoms.len() > 128 || roots.len() > 256 {
        return Ok(Open);
    }
    // Only the original small cases can establish a direct refutation.
    // Two observed squares are a cheap scheduling hint for a larger
    // determined system. A model still requires exact replay.
    let small = DIRECT
        && n <= 64
        && atoms.len() <= 64
        && roots.len() <= 128
        && direct_candidate(theory, atoms);
    if DIRECT
        && !small
        && theory
            .products
            .as_ref()
            .expect("products")
            .rows
            .iter()
            .filter(|(i, p)| live[*i as usize] && p.0 == p.1)
            .take(2)
            .count()
            < 2
    {
        return Ok(Open);
    }
    // Every Boolean valuation needs a replay of the original DAG.
    // Charge its size even if many gates share just a few atoms.
    let Bounded::Exact(nodes) = cx.dag_size(roots, 4096).map_err(unsupported)? else {
        return Ok(Open);
    };
    let mut booleans = Vec::new();
    for id in cx.symbols_in(roots).map_err(unsupported)? {
        if !theory.by_symbol.contains_key(&id) {
            if booleans.len() >= 3 || cx.symbol_width(id) != Some(Width::W1) {
                return Ok(Open);
            }
            booleans.push(cx.symbol_key(id).expect("live key").clone());
        }
    }
    let mut occurrences = vec![0usize; n];
    let mut cost = n + atoms.len() + roots.len() + nodes as usize;
    let mut add = |row: &[(u32, Number)]| {
        cost += row.len();
        for &(i, _) in row {
            occurrences[i as usize] += 1;
        }
    };
    for &(a, _) in atoms {
        add(&a.row);
    }
    let mut free = live.to_vec();
    let mut rows = Vec::new();
    for (i, p) in &theory.products.as_ref().expect("products").rows {
        let i = *i as usize;
        if live[i] {
            free[i] = false;
            add(&p.0.row);
            add(&p.1.row);
            rows.push((i, p.as_ref()));
        }
    }
    let mut axes: Vec<_> = (1..n).filter(|&i| free[i]).collect();
    if axes.is_empty() || axes.len() > 32 || cost > 4096 {
        return Ok(Open);
    }
    axes.sort_by_key(|&i| std::cmp::Reverse((occurrences[i], i)));
    let mut facts = Facts::default();
    let mut magnitudes = Magnitudes::default();
    let (ranges, _) = Range::asserted(
        Problem { cx, t: theory },
        roots,
        n,
        &mut magnitudes,
        (&mut Domains::default(), None),
        &mut facts,
        work,
    )?;
    if (DIRECT && facts.equations.len() < axes.len())
        || (facts.equations.is_empty() && axes.len() > 4)
    {
        return Ok(Open);
    }
    let mut search = Search {
        links: Link::build(&facts, &free, &mut cost),
        cx,
        solver,
        roots,
        atoms,
        booleans,
        rows,
        axes,
        facts,
        cost,
        remaining: if DIRECT { remaining.min(64) } else { remaining },
        direct: DIRECT,
        forced_only: false,
    };
    if search.axes.len() > 16 || (DIRECT && !small) {
        return search.extensions(n, remaining, work);
    }
    if search.facts.equations.is_empty() {
        return match search.interior(&ranges, work)? {
            Open => search.algebraic(n, remaining, work),
            answer => Ok(answer),
        };
    }
    match search.visit(&mut vec![None; n], None, work)? {
        Refuted if work.expired() => Err(Unknown::Deadline),
        // Dormant quotient tables are supported for model completion
        // only. Keep refutations in the pure polynomial fragment.
        Refuted if theory.applications() != 0 => Ok(Open),
        Open if DIRECT => search.extensions(n, remaining, work),
        Open => {
            if !magnitudes.directions.is_empty() {
                work.charge(search.cost + search.rows.len() * n)?;
                magnitudes.directions.orient(n, &search.rows);
                let mut point = vec![None; n];
                for c in [Number::new(1, 2), Number::new(2, 3), Number::new(1, 3)] {
                    let Some(basis) = magnitudes.directions.plane(&mut point, c) else {
                        break;
                    };
                    work.charge(search.cost)?;
                    // Arbitrary orientations never exclude a real model.
                    if let Sat(m) = search.validate(&point, Some(basis), work)? {
                        return Ok(Sat(m));
                    }
                }
            }
            search.remaining = remaining / 4;
            if let Sat(m) = search.sections(n, work)? {
                return Ok(Sat(m));
            }
            if let Sat(m) = search.residual(&ranges, work)? {
                return Ok(Sat(m));
            }
            search.extensions(n, remaining, work)
        }
        other => Ok(other),
    }
}
