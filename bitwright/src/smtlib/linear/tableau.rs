//! Incremental feasibility simplex. Basic variables are sparse linear
//! combinations of nonbasic ones. A pivot only rewrites these permanent
//! equalities, so backtracking need only relax trailed bounds. Every
//! conflict names the exact bounds that make one row impossible.

#[path = "cuts.rs"]
mod cuts;
use super::{Number, Result, Work};
use crate::prove::sat::Lit;
use std::collections::BTreeSet;

/// a + b*epsilon with an infinitesimal positive epsilon. Lexicographic
/// comparison handles strict real bounds without a tolerance.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Value {
    a: Number,
    b: Number,
}

impl Value {
    fn difference(self, other: Self) -> Result<Self> {
        Ok(Self {
            a: self.a.plus(other.a.negate()?)?,
            b: self.b.plus(other.b.negate()?)?,
        })
    }
    fn add_multiple(self, factor: Number, other: Self) -> Result<Self> {
        Ok(Self {
            a: self.a.add_product(factor, other.a)?,
            b: if other.b.num == 0 {
                self.b
            } else {
                self.b.add_product(factor, other.b)?
            },
        })
    }
    fn divide(self, c: Number) -> Result<Self> {
        Ok(Self {
            a: self.a.divide(c)?,
            b: self.b.divide(c)?,
        })
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Bound {
    var: usize,
    lower: bool,
    value: Value,
}

impl Bound {
    pub(super) fn direction(self) -> (usize, bool) {
        (self.var, self.lower)
    }

    pub(super) fn weaker(self, other: Self) -> bool {
        debug_assert_eq!(self.direction(), other.direction());
        if self.lower {
            self.value <= other.value
        } else {
            self.value >= other.value
        }
    }

    pub(super) fn new(var: usize, lower: bool, number: Number, strict: bool) -> Self {
        let b = if !strict {
            Number::ZERO
        } else if lower {
            Number::ONE
        } else {
            Number::MINUS_ONE
        };
        Self {
            var,
            lower,
            value: Value { a: number, b },
        }
    }
}

#[derive(Clone, Copy)]
struct Limit {
    value: Value,
    reason: Lit,
}

struct Undo {
    at: usize,
    var: usize,
    lower: bool,
    old: Option<Limit>,
}

type Terms = Vec<(usize, Number)>;
struct Row {
    basic: usize,
    terms: Terms,
}

/// Every pivot moves a whole column and adds/removes individual
/// entries from the other columns. Store membership in a growable
/// bitmap for the first 4096 rows, then sparsely so a huge diagonal
/// matrix still takes linear space. Iteration stays in row order.
#[derive(Default)]
struct Column {
    words: Vec<u64>,
    rest: BTreeSet<usize>,
    len: usize,
}

impl Column {
    const PREFIX: usize = 4096;

    fn insert(&mut self, r: usize) {
        if r < Self::PREFIX {
            let at = r / 64;
            if at >= self.words.len() {
                self.words.resize(at + 1, 0);
            }
            let mask = 1u64 << (r % 64);
            debug_assert_eq!(self.words[at] & mask, 0);
            self.words[at] |= mask;
        } else {
            let fresh = self.rest.insert(r);
            debug_assert!(fresh);
        }
        self.len += 1;
    }

    fn remove(&mut self, r: usize) {
        if r < Self::PREFIX {
            let mask = 1u64 << (r % 64);
            debug_assert_ne!(self.words[r / 64] & mask, 0);
            self.words[r / 64] &= !mask;
        } else {
            let present = self.rest.remove(&r);
            debug_assert!(present);
        }
        self.len -= 1;
    }

    fn rows(&self) -> impl Iterator<Item = usize> + '_ {
        self.words
            .iter()
            .enumerate()
            .flat_map(|(i, &bits)| {
                let mut word = bits;
                std::iter::from_fn(move || {
                    if word == 0 {
                        return None;
                    }
                    let at = word.trailing_zeros();
                    word &= word - 1;
                    Some(i * 64 + at as usize)
                })
            })
            .chain(self.rest.iter().copied())
    }
}

#[derive(Default)]
pub(super) struct Tableau {
    rows: Vec<Row>,
    basic: Vec<Option<usize>>,
    columns: Vec<Column>,
    scratch: Terms,
    values: Vec<Value>,
    bounds: Vec<[Option<Limit>; 2]>,
    undo: Vec<Undo>,
    pending: BTreeSet<usize>,
    processed: usize,
}

impl Tableau {
    pub(super) fn new(n: usize) -> Self {
        let mut t = Self::default();
        for _ in 0..n {
            t.add_var();
        }
        t
    }

    fn add_var(&mut self) -> usize {
        let v = self.values.len();
        self.values.push(Value::default());
        self.basic.push(None);
        self.columns.push(Column::default());
        self.bounds.push([None, None]);
        v
    }

    /// The input is normalized and shared across all bounds on this
    /// form. A single variable needs no extra slack or row.
    pub(super) fn add_row(&mut self, terms: &[(u32, Number)]) -> usize {
        if let &[(v, Number::ONE)] = terms {
            return v as usize;
        }
        let v = self.add_var();
        let r = self.rows.len();
        self.basic[v] = Some(r);
        let terms = terms
            .iter()
            .map(|&(x, c)| {
                let x = x as usize;
                self.columns[x].insert(r);
                (x, c)
            })
            .collect();
        self.rows.push(Row { basic: v, terms });
        v
    }

    /// Both bounds are premises when a row is treated as an equation.
    pub(super) fn fixed(&self, v: usize) -> Option<(Number, [Lit; 2])> {
        let [Some(a), Some(b)] = self.bounds[v] else {
            return None;
        };
        (a.value == b.value && a.value.b == Number::ZERO)
            .then_some((a.value.a, [a.reason, b.reason]))
    }

    fn violation(&self, v: usize) -> Option<(bool, Limit)> {
        let [upper, lower] = self.bounds[v];
        if let Some(l) = lower
            && self.values[v] < l.value
        {
            return Some((true, l));
        }
        if let Some(u) = upper
            && self.values[v] > u.value
        {
            return Some((false, u));
        }
        None
    }

    /// Change one nonbasic variable and keep every row equality true.
    fn adjust(&mut self, v: usize, delta: Value, work: &mut Work<'_>) -> Result<()> {
        work.charge(self.columns[v].len + 1)?;
        self.values[v] = self.values[v].add_multiple(Number::ONE, delta)?;
        for r in self.columns[v].rows() {
            let row = &self.rows[r];
            let j = row
                .terms
                .binary_search_by_key(&v, |&(x, _)| x)
                .expect("column entry");
            let x = row.basic;
            self.values[x] = self.values[x].add_multiple(row.terms[j].1, delta)?;
            if self.violation(x).is_some() {
                self.pending.insert(x);
            }
        }
        Ok(())
    }

    fn constrain(
        &mut self,
        b: Bound,
        lit: Lit,
        at: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Lit>>> {
        let Bound {
            var: v,
            lower,
            value,
        } = b;
        let old = self.bounds[v][lower as usize];
        if old.is_some_and(|x| {
            if lower {
                x.value >= value
            } else {
                x.value <= value
            }
        }) {
            return Ok(None);
        }
        if let Some(other) = self.bounds[v][!lower as usize]
            && if lower {
                other.value < value
            } else {
                other.value > value
            }
        {
            return Ok(Some(vec![!lit, !other.reason]));
        }
        self.undo.push(Undo {
            at,
            var: v,
            lower,
            old,
        });
        self.bounds[v][lower as usize] = Some(Limit { value, reason: lit });
        if let Some((_, target)) = self.violation(v) {
            if self.basic[v].is_some() {
                self.pending.insert(v);
            } else {
                self.adjust(v, target.value.difference(self.values[v])?, work)?;
            }
        }
        Ok(None)
    }

    /// Substitute the entering variable's new row everywhere it occurs.
    /// Both argument rows are sorted. Maintain column membership at the
    /// same time as merging, touching no unrelated rows.
    /// Keep this loop separate from pivot bookkeeping so the scalar
    /// multiply-add can be inlined at each common column.
    #[inline(never)]
    fn substitute(
        &mut self,
        r: usize,
        x: usize,
        expr: &[(usize, Number)],
        work: &mut Work<'_>,
    ) -> Result<()> {
        let row = &mut self.rows[r].terms;
        work.charge(row.len() + expr.len())?;
        let ix = row
            .binary_search_by_key(&x, |&(v, _)| v)
            .expect("column entry");
        let factor = row[ix].1;
        let merged = &mut self.scratch;
        merged.clear();
        merged.reserve(row.len().max(expr.len()));
        let mut i = 0;
        for &(v, c) in expr {
            while i < row.len() && row[i].0 < v {
                if i != ix {
                    merged.push(row[i]);
                }
                i += 1;
            }
            let k;
            if i < row.len() && row[i].0 == v {
                k = row[i].1.accumulate(factor, c)?;
                i += 1;
                if k == Number::ZERO {
                    self.columns[v].remove(r);
                    continue;
                }
            } else {
                k = factor.times(c)?;
                self.columns[v].insert(r);
            }
            merged.push((v, k));
        }
        if ix >= i {
            merged.extend_from_slice(&row[i..ix]);
            i = ix + 1;
        }
        merged.extend_from_slice(&row[i..]);
        std::mem::swap(row, merged);
        Ok(())
    }

    fn pivot(
        &mut self,
        r: usize,
        x: usize,
        coefficient: Number,
        target: Value,
        work: &mut Work<'_>,
    ) -> Result<()> {
        let y = self.rows[r].basic;
        // Move y exactly to its bound. The entering x may now violate
        // a bound, but becomes basic and can be repaired in turn.
        let delta = target.difference(self.values[y])?.divide(coefficient)?;
        self.adjust(x, delta, work)?;
        let mut expr = std::mem::take(&mut self.rows[r].terms);
        work.charge(expr.len())?;
        let inv = Number::ONE.divide(coefficient)?;
        let neg = inv.negate()?;
        // Only one variable changes. Move that entry to its ordered
        // position instead of sorting every coefficient on each pivot.
        let ix = expr
            .binary_search_by_key(&x, |&(v, _)| v)
            .expect("entering column");
        expr.remove(ix);
        if neg != Number::ONE {
            for (_, c) in &mut expr {
                *c = c.times(neg)?;
            }
        }
        let iy = expr.partition_point(|&(v, _)| v < y);
        expr.insert(iy, (y, inv));
        self.columns[y].insert(r);
        let column = std::mem::take(&mut self.columns[x]);
        for j in column.rows() {
            if j != r {
                self.substitute(j, x, &expr, work)?;
            }
        }
        self.rows[r] = Row {
            basic: x,
            terms: expr,
        };
        self.basic[y] = None;
        self.basic[x] = Some(r);
        if self.violation(x).is_some() {
            self.pending.insert(x);
        }
        Ok(())
    }

    /// Favor a large violation in a short row. The approximate score is
    /// only a priority. Both feasibility and every explanation still use
    /// exact arithmetic, including strict bounds. Restrict the scan so
    /// choosing a pivot stays cheap on large systems.
    fn pop_pending(&mut self, rank: bool, work: &mut Work<'_>) -> Result<Option<usize>> {
        if !rank || self.pending.len() < 2 {
            return Ok(self.pending.pop_first());
        }
        const WINDOW: usize = 16;
        work.charge(self.pending.len().min(WINDOW))?;
        let score = |&&z: &&usize| {
            let Some((_, bound)) = self.violation(z) else {
                // Discard stale entries before scoring more rows.
                return (std::cmp::Reverse(u64::MAX), 0);
            };
            let r = self.basic[z].expect("nonbasic values are in bounds");
            let len = self.rows[r].terms.len();
            let approx = |n: Number| n.num as f64 / n.den as f64;
            let gap = (approx(self.values[z].a) - approx(bound.value.a)).abs();
            let magnitude = gap / (len + 1) as f64;
            // Positive finite scores have the same ordering as their bits.
            (std::cmp::Reverse(magnitude.to_bits()), len)
        };
        let z = *self
            .pending
            .iter()
            .take(WINDOW)
            .min_by_key(score)
            .expect("pending variables");
        self.pending.remove(&z);
        Ok(Some(z))
    }

    fn repair(&mut self, work: &mut Work<'_>) -> Result<Option<Vec<Lit>>> {
        // On larger tableaux choose sparse columns first to limit
        // fill-in. Switch to Bland's rule for both variables after
        // a bounded number of pivots to avoid cycling on ties.
        let mut sparse = if self.rows.len() >= 64 {
            self.values.len() * 2
        } else {
            0
        };
        while let Some(y) = self.pop_pending(sparse > 0, work)? {
            work.step()?;
            let Some((increase, target)) = self.violation(y) else {
                continue;
            };
            let r = self.basic[y].expect("nonbasic values are in bounds");
            let terms = &self.rows[r].terms;
            work.charge(terms.len())?;
            let blocked = |&(x, c): &(usize, Number)| {
                let want_increase = increase == (c.num > 0);
                self.bounds[x][!want_increase as usize].filter(|b| self.values[x] == b.value)
            };
            let mut candidates = terms.iter().filter(|e| blocked(e).is_none());
            let entering = if sparse > 0 {
                sparse -= 1;
                candidates.min_by_key(|&&(x, c)| {
                    let want_increase = increase == (c.num > 0);
                    (
                        self.bounds[x][!want_increase as usize].is_some(),
                        self.columns[x].len,
                        c.den != 1,
                        c.num.unsigned_abs(),
                    )
                })
            } else {
                candidates.next()
            };
            if let Some(&(x, c)) = entering {
                self.pivot(r, x, c, target.value, work)?;
            } else {
                // In the required direction every nonbasic variable is
                // already at its extremum. The weighted sum cannot attain
                // the requested bound, even if all other limits are dropped.
                let mut reason = Vec::with_capacity(terms.len() + 1);
                reason.push(!target.reason);
                reason.extend(terms.iter().map(|e| !blocked(e).unwrap().reason));
                self.pending.insert(y);
                return Ok(Some(reason));
            }
        }
        Ok(None)
    }

    pub(super) fn check(
        &mut self,
        trail: &[Lit],
        keep: usize,
        bounds: &[Option<Bound>],
        work: &mut Work<'_>,
    ) -> Result<Option<Vec<Lit>>> {
        self.processed = self.processed.min(keep);
        while self.undo.last().is_some_and(|u| u.at >= self.processed) {
            let u = self.undo.pop().unwrap();
            self.bounds[u.var][u.lower as usize] = u.old;
        }
        work.charge(trail.len() - self.processed)?;
        while self.processed < trail.len() {
            let lit = trail[self.processed];
            if let Some(b) = bounds[lit.0 as usize]
                && let Some(conflict) = self.constrain(b, lit, self.processed, work)?
            {
                return Ok(Some(conflict));
            }
            self.processed += 1;
        }
        self.repair(work)
    }

    /// Prefer splitting the most fractional Boolean column, toward the
    /// nearer endpoint. If the relaxation is integral, preserve it by
    /// following its values on columns not yet fixed by SAT.
    pub(super) fn branch(&self, controls: &[(usize, Lit)]) -> Option<Lit> {
        let mut best = None;
        let mut score = Number::ZERO;
        for &(x, l) in controls {
            let [upper, lower] = self.bounds[x];
            if upper.is_some_and(|b| b.value.a == Number::ZERO)
                || lower.is_some_and(|b| b.value.a == Number::ONE)
            {
                continue;
            }
            let v = self.values[x].a;
            debug_assert!(Number::ZERO <= v && v <= Number::ONE);
            let d = v.den - v.num;
            let gap = Number {
                num: v.num.min(d),
                den: v.den,
            };
            if best.is_none() || gap > score {
                score = gap;
                best = Some(if v.num > d { l } else { !l });
            }
        }
        best
    }

    pub(super) fn fractional(&self, n: usize) -> Option<(usize, Number)> {
        self.values[..n]
            .iter()
            .enumerate()
            .find_map(|(i, x)| (x.a.den != 1).then_some((i, x.a)))
    }

    /// Choose a concrete positive epsilon. For each bound with positive
    /// rational slack a but negative slope b, epsilon <= a/(-b) suffices.
    /// All other satisfied bounds are safe at any positive epsilon.
    pub(super) fn model(&self, n: usize, real: bool) -> Result<Vec<Number>> {
        let mut epsilon = Number::ONE;
        if real {
            for (&v, pair) in self.values.iter().zip(&self.bounds) {
                for (i, bound) in pair.iter().enumerate() {
                    let Some(b) = bound else {
                        continue;
                    };
                    let slack = if i == 0 {
                        b.value.difference(v)?
                    } else {
                        v.difference(b.value)?
                    };
                    debug_assert!(slack >= Value::default());
                    if slack.b.num < 0 {
                        epsilon = epsilon.min(slack.a.divide(slack.b.negate()?)?);
                    }
                }
            }
        }
        // A smaller positive epsilon preserves all strict inequalities.
        // Prefer a unit fraction so its numerator cannot amplify a large
        // coefficient during model construction.
        if epsilon.num > 1 {
            let den = epsilon.den / epsilon.num + i128::from(epsilon.den % epsilon.num != 0);
            epsilon = Number::new(1, den);
        }
        debug_assert!(epsilon > Number::ZERO);
        self.values[..n]
            .iter()
            .map(|x| Ok(x.a.add_product(x.b, epsilon)?))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    /// A*x + B*y <= c (or strict). Independent Fourier-Motzkin
    /// elimination checks even unbounded regions and open endpoints.
    #[derive(Debug, Clone, Copy)]
    struct HalfPlane(i128, i128, i128, bool);

    fn feasible(mut p: Vec<HalfPlane>) -> bool {
        for _ in 0..2 {
            let mut next = Vec::new();
            for &HalfPlane(a, b, c, s) in &p {
                if a == 0 {
                    next.push(HalfPlane(b, 0, c, s));
                } else if a > 0 {
                    for &HalfPlane(x, y, z, t) in &p {
                        if x < 0 {
                            next.push(HalfPlane(a * y - x * b, 0, a * z - x * c, s || t));
                        }
                    }
                }
            }
            p = next;
        }
        p.iter()
            .all(|&HalfPlane(a, b, c, s)| a == 0 && b == 0 && (c > 0 || c == 0 && !s))
    }

    #[test]
    fn reversible_pivots_and_conflict_reasons_match_projection() {
        let mut rng = Rng(8107123);
        let mut work = Work::new(u64::MAX, None);
        for _ in 0..320 {
            let mut tab = Tableau::new(3);
            let mut atoms = Vec::new();
            let mut bounds = Vec::new();
            for _ in 0..12 {
                let (mut a, b, c) = (
                    rng.below(7) as i128 - 3,
                    rng.below(7) as i128 - 3,
                    rng.below(13) as i128 - 6,
                );
                if a == 0 && b == 0 {
                    a = 1;
                }
                let strict = rng.below(2) == 0;
                let terms: Vec<_> = [(1, Number::integer(a)), (2, Number::integer(b))]
                    .into_iter()
                    .filter(|&(_, c)| c != Number::ZERO)
                    .collect();
                let var = tab.add_row(&terms);
                atoms.push(HalfPlane(a, b, c, strict));
                atoms.push(HalfPlane(-a, -b, -c, !strict));
                bounds.push(Some(Bound::new(var, false, Number::integer(c), strict)));
                bounds.push(Some(Bound::new(var, true, Number::integer(c), !strict)));
            }
            let mut trail = Vec::new();
            for _ in 0..64 {
                let keep = rng.below(1 + trail.len() as u64) as usize;
                trail.truncate(keep);
                let len = keep + 1 + rng.below((12 - keep).max(1) as u64) as usize;
                while trail.len() < len.min(12) {
                    let lit = Lit::new(trail.len() as u32, rng.below(2) == 1);
                    trail.push(lit);
                }
                let subset = |lits: &[Lit]| {
                    lits.iter()
                        .map(|&l| atoms[l.0 as usize])
                        .collect::<Vec<_>>()
                };
                let result = tab.check(&trail, keep, &bounds, &mut work).unwrap();
                assert_eq!(
                    result.is_none(),
                    feasible(subset(&trail)),
                    "{trail:?} {atoms:?}"
                );
                if let Some(reason) = result {
                    let core: Vec<_> = reason.into_iter().map(|l| !l).collect();
                    assert!(core.iter().all(|l| trail.contains(l)));
                    assert!(!feasible(subset(&core)), "{core:?} {atoms:?}");
                } else {
                    let model = tab.model(3, true).unwrap();
                    for HalfPlane(a, b, c, s) in subset(&trail) {
                        let lhs = model[1]
                            .times(Number::integer(a))
                            .unwrap()
                            .plus(model[2].times(Number::integer(b)).unwrap())
                            .unwrap();
                        let rhs = Number::integer(c);
                        assert!(lhs < rhs || !s && lhs == rhs);
                    }
                }
            }
        }
    }
}
