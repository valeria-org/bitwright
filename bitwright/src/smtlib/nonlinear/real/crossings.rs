//! Try exact one-dimensional samples when Boolean combinations of
//! comparisons leave gaps between the unconditional coordinate bounds.
//! Guessed points never constrain another search or establish UNSAT.
use super::{Number, Polynomial, Search, Unknown, Work};

impl Search<'_, '_> {
    pub(super) fn crossings(
        &mut self,
        bounds: &[super::Range],
        work: &mut Work<'_>,
    ) -> Result<bool, Unknown> {
        let n = self.axes.len();
        if !(2..=5).contains(&n)
            || self.question.atoms.len()
                <= self.facts.initial_bounds.unwrap_or(self.facts.bounds.len())
            || !self.question.quotients.is_empty()
        {
            return Ok(false);
        }
        let probes = self.question.solver.config().probes.min(4) as usize;
        let budget = (work.limit.saturating_sub(work.propagations) / 16).min(240_000) as usize;
        let mut fuel = (budget / (2 * self.cost)).min(256 * probes);
        // Try small integers and their reciprocals first. These sets
        // are subsets of the ordinary seeds for each coordinate.
        let priority = [
            Number::ZERO,
            Number::ONE,
            Number::integer(2),
            Number::new(1, 2),
            Number::new(1, 4),
        ];
        let choices: Vec<Vec<_>> = self
            .axes
            .iter()
            .map(|a| {
                let mut list = a.seeds.clone();
                list.sort_by_key(|x| {
                    priority
                        .iter()
                        .position(|v| v == x)
                        .unwrap_or(priority.len())
                });
                list.truncate(4);
                list
            })
            .collect();
        let mut cuts = Vec::new();
        let mut tries = Vec::new();
        // Enumerate by largest seed index, rotating the free coordinate.
        // At most four other coordinates contribute to each tuple.
        for level in 1usize..=4 {
            for index in 0..level.pow((n - 1) as u32) {
                for free in 0..n {
                    if fuel == 0 {
                        return Ok(false);
                    }
                    let mut code = index;
                    let mut valid = true;
                    let mut edge = false;
                    for (j, a) in self.axes.iter().enumerate() {
                        if j == free {
                            continue;
                        }
                        let k = code % level;
                        code /= level;
                        edge |= k + 1 == level;
                        let Some(&v) = choices[j].get(k) else {
                            valid = false;
                            break;
                        };
                        self.values[a.id] = v;
                    }
                    if !valid || !edge {
                        continue;
                    }
                    fuel -= 1;
                    work.charge(2 * self.cost)?;
                    let v = self.axes[free].id;
                    self.specialize(Some(v));
                    if self.facts.bounds.iter().any(|a| {
                        Polynomial::affine(&a.row, Number::ZERO, &self.cells).is_some_and(|p| {
                            p.variable == 0
                                && (if p.coefficients[0] == a.bound {
                                    a.strict
                                } else {
                                    (p.coefficients[0] > a.bound) != a.lower
                                })
                        })
                    }) {
                        continue;
                    }
                    // Even an atom below a disjunction can suggest an
                    // interesting endpoint. Its polarity never constrains us.
                    cuts.clear();
                    tries.clear();
                    for (a, _) in self.question.atoms {
                        if let Ok(c) = a.bound.negate()
                            && let Some(p) = Polynomial::affine(&a.row, c, &self.cells)
                            && p.variable != 0
                            && let Some(points) = p.roots()
                        {
                            cuts.extend(points);
                        }
                    }
                    cuts.sort_unstable();
                    cuts.dedup();
                    for w in cuts.windows(2) {
                        if let Ok(x) = w[0].plus(w[1]).and_then(|v| v.times(Number::new(1, 2))) {
                            tries.push(x);
                        }
                    }
                    tries.extend_from_slice(&cuts);
                    // Higher powers may have no quadratic representation.
                    // Probe half-integers near the existing integer seeds.
                    if n == 2 {
                        for &x in &self.axes[free].seeds {
                            if x.den == 1 {
                                for d in [Number::new(-1, 2), Number::new(1, 2)] {
                                    if let Ok(z) = x.plus(d) {
                                        tries.push(z);
                                    }
                                }
                            }
                        }
                    }
                    for &x in &tries {
                        if fuel == 0 {
                            return Ok(false);
                        }
                        if bounds[v].lo.is_some_and(|lo| x < lo)
                            || bounds[v].hi.is_some_and(|hi| x > hi)
                        {
                            continue;
                        }
                        fuel -= 1;
                        work.charge(2 * self.cost)?;
                        self.values[v] = x;
                        if !work.expired() && self.trial() {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        Ok(false)
    }
}
