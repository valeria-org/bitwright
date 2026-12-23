//! Bounded witness proposals for determined systems with two successive
//! square roots. Project small mandatory equations after each assignment.
//! Missing equations, dropped monomials, and unsuccessful branches are all
//! harmless here: only the independent replay of a complete point can
//! answer the query. This search never establishes UNSAT.

use super::super::sparse::Sparse;
use super::{Field, Number, Open, Outcome, Sat, Search, Tower, TowerValue as Value, Unknown, Work};
use std::collections::{BTreeMap, BTreeSet};

type Source = Sparse<32, 8>;
type Key = (u8, u8);

// Constant (0,0), linear (0,i), or quadratic (i,j) with i <= j.
#[derive(Clone, Default)]
struct Row(BTreeMap<Key, Value>);

struct Choice {
    axis: usize,
    basis: Option<Tower>,
    values: Vec<Value>,
}

fn active(basis: Option<Tower>) -> Tower {
    basis.unwrap_or_else(|| Tower::simple(super::active(None)))
}

impl Row {
    fn add(&mut self, k: Key, c: Value) -> Option<()> {
        let v = self.0.get(&k).copied().unwrap_or_default().plus(c).ok()?;
        if v == Value::ZERO {
            self.0.remove(&k);
        } else {
            self.0.insert(k, v);
        }
        (self.0.len() <= 32).then_some(())
    }

    fn specialize(p: &Source, point: &[Option<Value>], f: Tower) -> Option<Self> {
        let mut row = Self::default();
        for (monomial, &k) in &p.0 {
            let mut key = (0, 0);
            let mut v = Value::rational(k);
            for &i in monomial {
                if let Some(x) = point[i as usize] {
                    v = f.times(v, x).ok()?;
                    if v == Value::ZERO {
                        break;
                    }
                } else if key.0 == 0 {
                    key = (key.1, i);
                } else {
                    // Retry higher powers after further assignments.
                    return None;
                }
            }
            row.add(key, v)?;
        }
        Some(row)
    }

    fn cancel(&mut self, k: Key, other: &Self, f: Tower, room: &mut usize) -> Option<()> {
        if let Some(&v) = self.0.get(&k) {
            *room = room.checked_sub(1 + other.0.len())?;
            let a = f.divide(v, other.0[&k]).ok()?.negate().ok()?;
            for (&t, &b) in &other.0 {
                self.add(t, f.times(a, b).ok()?)?;
            }
        }
        Some(())
    }

    fn roots(&self, basis: Option<Tower>) -> Option<Choice> {
        let f = active(basis);
        let x = self.0.keys().find(|k| k.1 != 0)?.1;
        if !self
            .0
            .keys()
            .all(|&(i, j)| (i == 0 || i == x) && (j == 0 || j == x))
        {
            return None;
        }
        let [c, b, a] =
            [(0, 0), (0, x), (x, x)].map(|k| self.0.get(&k).copied().unwrap_or_default());
        let axis = x as usize;
        if a == Value::ZERO {
            let value = f.divide(c.negate().ok()?, b).ok()?;
            return Some(Choice {
                axis,
                basis,
                values: vec![value],
            });
        }
        let h = f.divide(b.negate().ok()?, a.plus(a).ok()?).ok()?;
        let square = f
            .times(h, h)
            .ok()?
            .add_scaled(Number::MINUS_ONE, f.divide(c, a).ok()?)
            .ok()?;
        if f.compare(square, Value::ZERO).is_lt() {
            return Some(Choice {
                axis,
                basis,
                values: Vec::new(),
            });
        }
        // Until an irrational has occurred the arithmetic field is a
        // placeholder. Choose the first field from this rational root.
        let basis = basis.or_else(|| Field::new(square.as_rational()?).map(Tower::simple));
        let (f, t) = active(basis).root(square)?;
        let mut values = vec![h.plus(t).ok()?];
        if t != Value::ZERO {
            values.push(h.add_scaled(Number::MINUS_ONE, t).ok()?);
        }
        Some(Choice {
            axis,
            basis: basis.map(|_| f),
            values,
        })
    }
}

// Eliminate mixed monomials first. If a pair of rows still has a shared
// linear coordinate, cancelling it directly can isolate a quadratic.
fn choose(rows: &mut [Row], basis: Option<Tower>, room: &mut usize) -> Option<Choice> {
    let f = active(basis);
    let pick = |rows: &[Row]| {
        let mut choice = None;
        for row in rows {
            if let Some(c) = row.roots(basis) {
                if c.values.len() < 2 {
                    return Some(c);
                }
                if choice.is_none() {
                    choice = Some(c);
                }
            }
        }
        choice
    };
    if let Some(c) = pick(rows) {
        return Some(c);
    }
    let keys: BTreeSet<_> = rows
        .iter()
        .flat_map(|p| p.0.keys().copied().filter(|k| k.1 != 0))
        .collect();
    let mut keys: Vec<_> = keys.into_iter().collect();
    keys.sort_by_key(|&(i, j)| (i == 0 || i == j, i == 0));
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
        for (i, p) in rows.iter_mut().enumerate() {
            if i != j {
                p.cancel(key, &row, f, room)?;
            }
        }
        rows.swap(first, j);
        first += 1;
        if first == rows.len() {
            break;
        }
    }
    if let Some(c) = pick(rows) {
        return Some(c);
    }
    for (j, p) in rows.iter().enumerate() {
        for &k in p.0.keys().filter(|&&(i, j)| i == 0 && j != 0) {
            *room = room.checked_sub(j)?;
            for other in &rows[..j] {
                if other.0.contains_key(&k) {
                    let mut row = p.clone();
                    row.cancel(k, other, f, room)?;
                    if let Some(c) = row.roots(basis) {
                        return Some(c);
                    }
                }
            }
        }
    }
    None
}

impl Search<'_> {
    fn branch(
        &mut self,
        rows: &[Source],
        point: &mut [Option<Value>],
        basis: Option<Tower>,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if self.remaining == 0 {
            return Ok(Open);
        }
        self.remaining -= 1;
        work.charge(self.cost)?;
        if self.axes.iter().all(|&i| point[i].is_some()) {
            // The early pass is only for systems that actually used
            // both generators. Let the usual solver choose other models.
            if self.direct && !basis.is_some_and(Tower::is_extended) {
                self.remaining = 0;
                return Ok(Open);
            }
            let values = point.iter().map(|x| x.unwrap_or_default()).collect();
            let f = active(basis);
            return match self.replay(
                values,
                Value::row,
                |x, y| f.times(x, y),
                |a, v| Some(a.accepts(f.compare(v, Value::rational(a.bound)))),
                |values| {
                    use super::{ExactModel, RealModel};
                    if let Some(q) = values
                        .iter()
                        .map(|v| v.as_rational())
                        .collect::<Option<Vec<_>>>()
                    {
                        Some(RealModel::Rational(q))
                    } else {
                        basis.map(|t| RealModel::Exact(Box::new(ExactModel::tower(t, values))))
                    }
                },
                work,
            )? {
                Sat(m) => Ok(Sat(m)),
                _ => Ok(Open),
            };
        }
        let mut reduced = Vec::new();
        for p in rows {
            work.charge(1 + p.0.len() * 8)?;
            if let Some(r) = Row::specialize(p, point, active(basis)) {
                if r.0.len() == 1 && r.0.contains_key(&(0, 0)) {
                    return Ok(Open);
                }
                if !r.0.is_empty() {
                    reduced.push(r);
                }
            }
        }
        const ROOM: usize = 8192;
        let mut room = ROOM;
        let choice = choose(&mut reduced, basis, &mut room);
        work.charge(ROOM - room)?;
        let Some(c) = choice else {
            return Ok(Open);
        };
        drop(reduced);
        for value in c.values {
            if self.remaining == 0 {
                break;
            }
            if self.facts.bounds.iter().any(|a| {
                let &[(i, Number::ONE)] = &*a.row else {
                    return false;
                };
                i as usize == c.axis
                    && !a.accepts(active(c.basis).compare(value, Value::rational(a.bound)))
            }) {
                continue;
            }
            point[c.axis] = Some(value);
            let answer = self.branch(rows, point, c.basis, work)?;
            point[c.axis] = None;
            if let Sat(_) = answer {
                return Ok(answer);
            }
        }
        Ok(Open)
    }

    pub(super) fn tower(
        &mut self,
        n: usize,
        remaining: usize,
        work: &mut Work<'_>,
    ) -> Result<Outcome, Unknown> {
        if self.axes.len() < 2
            || self.facts.equations.len() < self.axes.len()
            || self.facts.equations.len() > 64
        {
            return Ok(Open);
        }
        const ROOM: usize = 16384;
        let mut room = ROOM;
        let rows = self.rows::<8>(n, &mut room);
        work.charge(ROOM - room)?;
        if rows.len() < self.axes.len() {
            return Ok(Open);
        }
        self.remaining = remaining.min(if self.direct {
            self.axes.len() + 12
        } else {
            128
        });
        self.branch(&rows, &mut vec![None; n], None, work)
    }
}
