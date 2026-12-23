//! Small exact sections of underdetermined polynomial systems. These
//! equations guide sampling only. Every reported model must pass the
//! original product and Boolean replay, including all omitted rows.

use super::super::sparse::Sparse;
use super::*;
use std::collections::{BTreeMap, BTreeSet};

type Row = Sparse<32, 4>;
type Power = (usize, usize);

/// Eliminate mixed monomials before pure powers. Treating monomials as
/// independent columns can reveal affine relations between powers without
/// any premise about the signs or nonzeroness of the original coordinates.
fn reduce(rows: &mut [Row], room: &mut usize) -> Option<()> {
    let keys: BTreeSet<_> = rows
        .iter()
        .flat_map(|p| p.0.keys().filter(|k| !k.is_empty()).cloned())
        .collect();
    let mut keys: Vec<_> = keys.into_iter().collect();
    keys.sort_by_key(|k| (k.first() == k.last(), std::cmp::Reverse(k.len())));
    let mut first = 0;
    for key in keys {
        *room = room.checked_sub(rows.len())?;
        let Some(j) = (first..rows.len())
            .filter(|&j| rows[j].0.contains_key(&key))
            .min_by_key(|&j| rows[j].0.len())
        else {
            continue;
        };
        let row = rows[j].clone();
        let k = row.0[&key];
        for (i, p) in rows.iter_mut().enumerate() {
            if i == j {
                continue;
            }
            if let Some(&v) = p.0.get(&key) {
                let a = v.divide(k).ok()?.negate().ok()?;
                for (term, &b) in &row.0 {
                    p.add(term.clone(), a.times(b).ok()?, room)?;
                }
            }
        }
        rows.swap(first, j);
        first += 1;
        if first == rows.len() {
            break;
        }
    }
    Some(())
}

fn power(k: &[u8]) -> Option<Power> {
    let &x = k.first()?;
    (k.last() == Some(&x)).then_some((x as usize, k.len()))
}

// x^power = a*t + b for one shared parameter t.
#[derive(Clone, Copy)]
struct Image {
    x: usize,
    a: Number,
    b: Number,
}

impl Image {
    fn new((x, k): (usize, Number), v: Number, rhs: Number) -> Option<Self> {
        Some(Self {
            x,
            a: v.negate().ok()?.divide(k).ok()?,
            b: rhs.divide(k).ok()?,
        })
    }
    fn at(self, t: Number) -> Option<Number> {
        self.b.add_product(self.a, t).ok()
    }
    fn inverse(self, y: Number) -> Option<Number> {
        y.plus(self.b.negate().ok()?).ok()?.divide(self.a).ok()
    }
}

fn images(rows: &[Row], degree: usize) -> BTreeMap<Power, Vec<Image>> {
    let mut out: BTreeMap<Power, Vec<Image>> = BTreeMap::new();
    for row in rows {
        let rhs = row.0.get(&Vec::new()).copied().unwrap_or_default();
        let Ok(rhs) = rhs.negate() else { continue };
        let mut terms = row.0.iter().filter(|(k, _)| !k.is_empty());
        let (Some((i, &a)), Some((j, &b)), None) = (terms.next(), terms.next(), terms.next())
        else {
            continue;
        };
        let (Some(x), Some(y)) = (power(i), power(j)) else {
            continue;
        };
        for ((var, d), k, p, v) in [(x, a, y, b), (y, b, x, a)] {
            if d == degree
                && var != p.0
                && let Some(f) = Image::new((var, k), v, rhs)
            {
                out.entry(p).or_default().push(f)
            }
        }
    }
    for (&(x, d), g) in &mut out {
        if d == degree {
            g.push(Image {
                x,
                a: Number::ONE,
                b: Number::ZERO,
            })
        }
    }
    out
}

/// Only a perfect rational cube supplies an anchor. A negative argument
/// has the negative of the positive cube root.
fn cube(x: Number) -> Option<Number> {
    fn exact(n: i128) -> Option<i128> {
        let mut lo = 0i128;
        let mut hi = 1i128 << 43;
        while lo < hi {
            let m = (lo + hi) / 2;
            if (m * m).checked_mul(m).is_some_and(|p| p < n) {
                lo = m + 1;
            } else {
                hi = m;
            }
        }
        ((lo * lo).checked_mul(lo)? == n).then_some(lo)
    }
    Some(Number::new(
        exact(x.num.checked_abs()?)? * x.num.signum(),
        exact(x.den)?,
    ))
}

/// Given x³ = a*t+b and y³ = c*t+d, eliminate t and write
/// x³ − (a/c)y³ = r³. Intersect the curve with y=k(x-r).
/// Removing the known root x=r leaves an ordinary quadratic.
fn secant(x: Image, y: Image, k: Number) -> Option<(Number, Poly)> {
    let r = cube(x.at(y.inverse(Number::ZERO)?)?)?;
    if r == Number::ZERO {
        return None;
    }
    let t =
        x.a.divide(y.a)
            .ok()?
            .times(k)
            .ok()?
            .times(k)
            .ok()?
            .times(k)
            .ok()?;
    let a = Number::ONE.plus(t.negate().ok()?).ok()?;
    let b = Number::ONE
        .add_product(Number::integer(2), t)
        .ok()?
        .times(r)
        .ok()?;
    let c = a.times(r).ok()?.times(r).ok()?;
    Some((
        r,
        Poly {
            variable: Some(x.x),
            coeff: [c, b, a].map(Scalar::rational),
        },
    ))
}

/// Complete a monomial equation after assigning all factors except
/// one coordinate. A rational cube can force another rational column.
fn monomial(row: &Row, point: &[Option<Scalar>]) -> Option<(usize, Number)> {
    let mut terms = row.0.iter().filter(|(k, _)| !k.is_empty());
    let (Some((key, &k)), None) = (terms.next(), terms.next()) else {
        return None;
    };
    let mut rhs = row.0.get(&Vec::new())?.negate().ok()?.divide(k).ok()?;
    let mut index = None;
    let mut degree = 0;
    for &i in key {
        let i = i as usize;
        if let Some(x) = point[i] {
            if x.b != Number::ZERO || x.a == Number::ZERO {
                return None;
            }
            rhs = rhs.divide(x.a).ok()?;
        } else {
            if index.is_some_and(|j| j != i) {
                return None;
            }
            index = Some(i);
            degree += 1;
        }
    }
    let value = match degree {
        1 => rhs,
        2 => super::super::sqrt(rhs)?,
        3 => cube(rhs)?,
        _ => return None,
    };
    Some((index?, value))
}

fn ordinary(r: Range) -> Option<Number> {
    match (r.lo, r.hi) {
        (Some(a), Some(b)) => a.plus(b).ok()?.times(Number::new(1, 2)).ok(),
        (Some(a), None) if a >= Number::ONE => a.plus(Number::ONE).ok(),
        (Some(_), None) => Some(Number::ONE),
        (None, Some(a)) if a <= Number::MINUS_ONE => a.plus(Number::MINUS_ONE).ok(),
        (None, Some(_)) => Some(Number::MINUS_ONE),
        _ => Some(Number::ZERO),
    }
}

/// For high powers near a rational endpoint, powers of a quadratic
/// number can need much shorter denominators than powers of the endpoint.
/// Round its square to the requested side and take the signed square root.
fn dyadic(b: Number, lower: bool, bits: u32) -> Option<(Field, Scalar)> {
    let q = 1i128 << bits;
    let x = b.times(b).ok()?.times(Number::integer(q)).ok()?;
    let n = if lower == (b.num > 0) {
        x.floor().checked_add(1)?
    } else {
        x.floor() - i128::from(x.den == 1)
    };
    let d = Number::new(n, q);
    let f = Field::new(d)?;
    let v = f.root(d)?;
    Some((f, if b.num > 0 { v } else { v.negate().ok()? }))
}

fn specialize(rows: &[Row], fixed: &[Option<Scalar>], room: &mut usize) -> Option<Vec<Row>> {
    let mut out = Vec::new();
    for row in rows {
        let mut r = Row::default();
        for (key, &c) in &row.0 {
            let mut k = Vec::new();
            let mut a = c;
            for &i in key {
                if let Some(v) = fixed[i as usize] {
                    a = a.times(v.a).ok()?;
                } else {
                    k.push(i)
                }
            }
            r.add(k, a, room)?;
        }
        if !r.0.is_empty() {
            out.push(r);
        }
    }
    reduce(&mut out, room)?;
    Some(out)
}

fn paired(point: &mut [Option<Scalar>], g: &[Image], v: Number) -> Option<Option<Field>> {
    let mut basis = None;
    for &f in g {
        let s = f.at(v)?;
        basis = basis.or_else(|| Field::new(s));
        point[f.x] = Some(active(basis).root(s)?);
    }
    Some(basis)
}

impl Search<'_> {
    pub(super) fn interior(
        &mut self,
        ranges: &[Range],
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if self.rows.len() < 4 {
            return Ok(Open);
        }
        work.charge(self.cost)?;
        let mut point = vec![None; ranges.len()];
        for &i in &self.axes {
            let Some(v) = ordinary(ranges[i]) else {
                return Ok(Open);
            };
            point[i] = Some(Scalar::rational(v));
        }
        let mut edges = Vec::new();
        for a in &self.facts.bounds {
            if a.row.len() > self.axes.len() {
                continue;
            }
            for &(i, k) in &*a.row {
                let Some(old) = point[i as usize] else {
                    continue;
                };
                let value = a
                    .row
                    .iter()
                    .filter(|(j, _)| i != *j)
                    .try_fold(a.bound, |b, &(j, v)| {
                        b.add_product(v.negate().ok()?, point[j as usize]?.a).ok()
                    });
                if let Some(b) = value.and_then(|x| x.divide(k).ok())
                    && b.den > 4096
                {
                    edges.push((i as usize, b, a.lower == (k.num > 0), old));
                }
            }
        }
        for (i, b, lower, old) in edges.into_iter().take(8) {
            for bits in [16, 20, 24, 12] {
                work.charge(self.cost)?;
                if let Some((basis, v)) = dyadic(b, lower, bits) {
                    point[i] = Some(v);
                    if let Sat(m) = self.validate(&point, Some(basis), work)? {
                        return Ok(Sat(m));
                    }
                    point[i] = Some(old);
                }
            }
        }
        Ok(Open)
    }

    pub(super) fn columns<const D: usize>(
        &self,
        n: usize,
        room: &mut usize,
    ) -> Vec<Option<Sparse<32, D>>> {
        let mut columns = vec![None; n];
        for &x in &self.axes {
            let mut r = Sparse::<32, D>::default();
            r.0.insert(vec![x as u8], Number::ONE);
            columns[x] = Some(r);
        }
        for &(i, p) in &self.rows {
            columns[i] = Sparse::<32, D>::multiply(p, &columns, room)
        }
        columns
    }

    pub(super) fn rows<const D: usize>(&self, n: usize, room: &mut usize) -> Vec<Sparse<32, D>> {
        let columns = self.columns(n, room);
        self.facts
            .equations
            .iter()
            .filter_map(|a| Sparse::<32, D>::asserted(a, &columns, room))
            .collect()
    }

    fn cubes(
        &mut self,
        rows: &[Row],
        point: &mut [Option<Scalar>],
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        for g in images(rows, 3).values() {
            for &x in g {
                for &y in g {
                    if x.x == y.x {
                        continue;
                    }
                    for k in [
                        Number::integer(2),
                        Number::integer(-2),
                        Number::new(3, 2),
                        Number::integer(3),
                    ] {
                        work.charge(96)?;
                        let Some((r, q)) = secant(x, y, k) else {
                            continue;
                        };
                        let Some((basis, roots)) = q.roots(None) else {
                            continue;
                        };
                        for a in roots {
                            if self.remaining == 0 {
                                return Ok(Open);
                            }
                            let Some(b) = k
                                .negate()
                                .and_then(|v| v.times(r))
                                .ok()
                                .and_then(|c| Scalar::rational(c).add_scaled(k, a).ok())
                            else {
                                continue;
                            };
                            point.fill(None);
                            point[x.x] = Some(a);
                            point[y.x] = Some(b);
                            if let Sat(m) = self.visit(point, basis, work)? {
                                return Ok(Sat(m));
                            }
                        }
                    }
                }
            }
        }
        Ok(Open)
    }

    /// Parametrize x³ = a*y² with x = a*t² and y = a*t³.
    /// Vary t across independent equations to allow strict orderings.
    fn power_curves(
        &mut self,
        rows: &[Row],
        point: &mut [Option<Scalar>],
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        let mut pairs = Vec::new();
        for ((y, d), g) in images(rows, 3) {
            if d == 2 {
                pairs.extend(
                    g.into_iter()
                        .filter(|u| u.b == Number::ZERO)
                        .map(|u| (u, y)),
                );
            }
        }
        if pairs.is_empty() {
            return Ok(Open);
        }
        for trial in 0..4 {
            if self.remaining == 0 {
                break;
            }
            point.fill(None);
            for (j, &(x, y)) in pairs.iter().enumerate() {
                let t = if (j + trial) % 2 == 0 {
                    Number::ONE
                } else if trial < 2 {
                    Number::new(1, 2)
                } else {
                    Number::integer(2)
                };
                if let Ok(a) = x.a.times(t).and_then(|v| v.times(t))
                    && let Ok(b) = a.times(t)
                {
                    point[x.x] = Some(Scalar::rational(a));
                    point[y] = Some(Scalar::rational(b));
                }
            }
            work.charge(rows.len() * 96)?;
            for row in rows {
                if let Some((i, v)) = monomial(row, point) {
                    point[i] = Some(Scalar::rational(v))
                }
            }
            if let Sat(m) = self.visit(point, None, work)? {
                return Ok(Sat(m));
            }
        }
        Ok(Open)
    }

    fn squares(
        &mut self,
        rows: &[Row],
        point: &mut [Option<Scalar>],
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        for (&(t, d), g) in &images(rows, 2) {
            if g.len() < 3 || d > 2 {
                continue;
            }
            // Instead of guessing t directly, choose a short rational
            // length on a member of its family. Other squared lengths
            // may have irrational roots in a common quadratic field.
            for q in 1..=16 {
                for p in 1..=2 * q {
                    if super::super::super::super::super::gcd(p, q) != 1 {
                        continue;
                    }
                    let sample = Number::new(p * p, q * q);
                    'anchor: for &anchor in g {
                        if self.remaining == 0 {
                            return Ok(Open);
                        }
                        work.charge(1 + g.len())?;
                        let Some(v) = anchor.inverse(sample) else {
                            continue;
                        };
                        point.fill(None);
                        if d == 1 {
                            point[t] = Some(Scalar::rational(v));
                        }
                        let Some(basis) = paired(point, g, v) else {
                            continue 'anchor;
                        };
                        if let Sat(m) = self.visit(point, basis, work)? {
                            return Ok(Sat(m));
                        }
                    }
                }
            }
        }
        Ok(Open)
    }

    /// Setting a coordinate to zero eliminates every mixed term that
    /// contains it. Newly exposed affine links and related square roots
    /// then leave only forced equations for the ordinary search.
    fn anchors(&mut self, rows: &[Row], n: usize, work: &mut Work<'_>) -> Result<Outcome, Unknown> {
        if self.axes.len() > 12 || rows.len() + 2 < self.axes.len() || rows.len() < 3 {
            return Ok(Open);
        }
        self.forced_only = true;
        let mut fixed = vec![None; n];
        let mut mixed = vec![0usize; n];
        let mut squared = vec![false; n];
        for row in rows {
            if let Some((i, v)) = monomial(row, &fixed)
                && row.0.keys().all(|k| k.len() <= 1)
            {
                fixed[i] = Some(Scalar::rational(v));
            }
            for k in row.0.keys() {
                if let [a, b] = k.as_slice() {
                    if a == b {
                        squared[*a as usize] = true
                    } else {
                        mixed[*a as usize] += 1;
                        mixed[*b as usize] += 1
                    }
                }
            }
        }
        let mut axes = self.axes.clone();
        axes.retain(|&i| fixed[i].is_none() && squared[i]);
        axes.sort_by_key(|&i| std::cmp::Reverse(mixed[i]));
        let mut point = fixed.clone();
        if fixed.iter().any(Option::is_some) {
            for &i in &axes {
                if self.remaining == 0 {
                    return Ok(Open);
                }
                if mixed[i] == 0 {
                    point.clone_from(&fixed);
                    point[i] = Some(Scalar::ONE);
                    if let Sat(m) = self.visit(&mut point, None, work)? {
                        return Ok(Sat(m));
                    }
                }
            }
        }
        for i in axes {
            if self.remaining == 0 || mixed[i] == 0 {
                break;
            }
            let mut anchor = fixed.clone();
            anchor[i] = Some(Scalar::ZERO);
            let mut room = 4096;
            let special = specialize(rows, &anchor, &mut room);
            work.charge(4096 - room)?;
            let Some(special) = special else { continue };
            self.links.clear();
            for ((x, d), g) in images(&special, 1) {
                if d != 1 {
                    continue;
                }
                if self.links.is_empty() {
                    self.links.resize_with(n, Vec::new)
                }
                for f in g {
                    if x != f.x {
                        self.links[x].push(Link {
                            to: f.x,
                            scale: f.a,
                            offset: f.b,
                        });
                    }
                }
            }
            if !self.links.is_empty()
                && let Sat(m) = self.visit(&mut anchor, None, work)?
            {
                return Ok(Sat(m));
            }
            for ((_, d), g) in images(&special, 2) {
                if d != 2 || g.len() < 2 {
                    continue;
                }
                for q in 2..=4 {
                    if self.remaining == 0 {
                        return Ok(Open);
                    }
                    point.clone_from(&anchor);
                    if let Some(basis) = paired(&mut point, &g, Number::new(1, q))
                        && let Sat(m) = self.visit(&mut point, basis, work)?
                    {
                        return Ok(Sat(m));
                    }
                }
            }
        }
        Ok(Open)
    }

    pub(super) fn sections(&mut self, n: usize, work: &mut Work<'_>) -> Result<Outcome, Unknown> {
        if self.axes.len() < 2 || self.facts.equations.len() > 20 || self.rows.len() > 64 {
            return Ok(Open);
        }
        work.charge(self.cost)?;
        const ROOM: usize = 8192;
        let mut room = ROOM;
        let mut rows = self.rows(n, &mut room);
        let reduced = reduce(&mut rows, &mut room).is_some();
        work.charge(ROOM - room)?;
        if !reduced {
            return Ok(Open);
        }
        let mut point = vec![None; n];
        if let Sat(m) = self.cubes(&rows, &mut point, work)? {
            return Ok(Sat(m));
        }
        if let Sat(m) = self.power_curves(&rows, &mut point, work)? {
            return Ok(Sat(m));
        }
        if let Sat(m) = self.squares(&rows, &mut point, work)? {
            return Ok(Sat(m));
        }
        self.anchors(&rows, n, work)
    }
}
