//! Try words formed from runs of one letter separated by a few other
//! letters. Guess marker counts, never individual character positions.
//! Splitting at markers gives ordinary linear equations over run lengths.
//! This is strictly a witness search, with full original-root replay.
use super::*;

struct Layout<'a> {
    vars: &'a [usize],
    markers: [usize; VARS],
    start: [usize; VARS],
    fill: u32,
    separator: u32,
}
impl Layout<'_> {
    fn expand(&self, side: &[Atom]) -> Side {
        let mut out = Side::new();
        for &x in side {
            match x {
                C(_) => out.push(x),
                V(i) => {
                    out.push(V(self.start[i]));
                    for k in 1..=self.markers[i] {
                        out.extend([C(self.separator), V(self.start[i] + k)]);
                    }
                }
            }
        }
        out
    }

    fn fit(
        &mut self,
        p: &mut Problem<'_, '_>,
        eqs: &[Pair],
        ranges: &[Length],
    ) -> Result<bool, Unknown> {
        let mut slots = 0;
        for &i in self.vars {
            self.start[i] = slots;
            slots += self.markers[i] + 1;
        }
        let expanded: Vec<Pair> = eqs
            .iter()
            .map(|(a, b)| (self.expand(a), self.expand(b)))
            .collect();
        let Some(mut rows) = rows(&expanded, Some(self.fill)) else {
            return Ok(false);
        };
        // An exact string length fixes the sum of its run lengths.
        for &i in self.vars {
            let r = ranges[i];
            if r.max == Some(r.min) {
                if r.min < self.markers[i] as u128 || r.min > (MAX_SLOTS * VARS + VARS) as u128 {
                    return Ok(false);
                }
                let mut row = [0; VARS + 1];
                row[self.start[i]..=self.start[i] + self.markers[i]].fill(1);
                row[VARS] = (r.min - self.markers[i] as u128) as i64;
                rows.push(row);
            }
        }
        p.work.spend(rows.len() * (VARS + 1) * VARS * 2)?;
        let Ok(pivots) = eliminate(&mut rows) else {
            return Ok(false);
        };
        rows.truncate(pivots.len());
        let mut free = [Some(0); VARS];
        for &j in &pivots {
            free[j] = None;
        }
        for seed in 0..=usize::from(slots > pivots.len()) {
            p.work.spend(slots + rows.len() * (VARS + 1))?;
            let mut lens = free.map(|n| n.map(|_| seed));
            if !propagate(&rows, &[Length::default(); VARS], &mut lens) {
                continue;
            }
            let mut valid = true;
            for &i in self.vars {
                let runs = &lens[self.start[i]..=self.start[i] + self.markers[i]];
                let n = self.markers[i] + runs.iter().flatten().sum::<usize>();
                if !ranges[i].contains(n) {
                    valid = false;
                    break;
                }
                p.work.spend(n)?;
                let mut word = Vec::with_capacity(n);
                for (j, m) in runs.iter().enumerate() {
                    if j > 0 {
                        word.push(self.separator);
                    }
                    word.extend(std::iter::repeat_n(self.fill, m.unwrap_or(0)));
                }
                p.model[i] = Value::Str(word.into());
            }
            if valid && p.check()? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

// Conservation of the separator rejects most guesses before expansion.
fn balances(eqs: &[Pair], separator: u32) -> Vec<Row> {
    let mut constraints = Vec::new();
    for (lhs, rhs) in eqs {
        let mut row = [0; VARS + 1];
        for (side, s) in [(lhs, 1), (rhs, -1)] {
            for &x in side {
                match x {
                    V(i) => row[i] += s,
                    C(c) if c == separator => row[VARS] -= s,
                    _ => {}
                }
            }
        }
        if row != [0; VARS + 1] {
            constraints.push(row);
        }
    }
    constraints
}

fn search(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    vars: &[usize],
    letters: [u32; 2],
) -> Result<bool, Unknown> {
    let [a, b] = letters;
    let size = eqs.iter().map(|(x, y)| x.len() + y.len()).sum::<usize>();
    p.work.spend(size * 2)?;
    let choices = [(a, b, balances(eqs, b)), (b, a, balances(eqs, a))];
    let max = 6.min(VARS - vars.len());
    // Try fewer mixed words first, with one run slot per variable
    // and one additional slot per assigned separator.
    for mixed in 1..=max.min(vars.len()) {
        for count in mixed..=max {
            let mut todo = vec![([0usize; VARS], 0, count, mixed)];
            while let Some((markers, first, left, need)) = todo.pop() {
                if need > 0 {
                    let low = if need == 1 { left } else { 1 };
                    let high = left - need + 1;
                    p.work
                        .spend((vars.len() - first - need + 1) * (high - low + 1) * VARS)?;
                    for j in (first..=vars.len() - need).rev() {
                        for k in low..=high {
                            let mut next = markers;
                            next[vars[j]] = k;
                            todo.push((next, j + 1, left - k, need - 1));
                        }
                    }
                    continue;
                }
                for &(fill, separator, ref constraints) in &choices {
                    p.work.spend(1 + constraints.len() * VARS)?;
                    if constraints.iter().any(|row| {
                        row.iter()
                            .zip(markers)
                            .map(|(&c, n)| c * n as i64)
                            .sum::<i64>()
                            != row[VARS]
                    }) {
                        continue;
                    }
                    p.work.spend(size * (1 + 2 * count) * 2)?;
                    let mut layout = Layout {
                        vars,
                        markers,
                        start: [0; VARS],
                        fill,
                        separator,
                    };
                    if layout.fit(p, eqs, ranges)? {
                        return Ok(true);
                    }
                }
            }
        }
    }
    Ok(false)
}

pub(super) fn witness(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    uses: &[usize; VARS],
    seeds: &Model,
    letters: [u32; 2],
) -> Result<bool, Unknown> {
    let vars: Vec<_> = (0..VARS).filter(|&i| uses[i] != 0).collect();
    if vars.len() >= VARS {
        return Ok(false);
    }
    let budget = (p.work.limit.saturating_sub(p.work.used) / 4).min(1_500_000);
    let mut work = Work::new(budget, p.work.deadline);
    let mut trial = Problem {
        terms: p.terms,
        roots: p.roots,
        facts: p.facts,
        model: seeds.clone(),
        work: &mut work,
    };
    let answer = search(&mut trial, eqs, ranges, &vars, letters);
    p.work.spend(trial.work.used as usize)?;
    match answer {
        Ok(true) => {
            p.model = trial.model;
            Ok(true)
        }
        Err(Unknown::Budget { .. }) => Ok(false),
        result => result,
    }
}
