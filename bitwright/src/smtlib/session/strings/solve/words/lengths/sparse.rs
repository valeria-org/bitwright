//! Try words formed from runs of one letter separated by a few other
//! letters. Guess marker counts, never individual character positions.
//! Splitting at markers gives ordinary linear equations over run lengths.
//! Disprove only when every possible layout has a linear contradiction.
//! All candidate witnesses still require full original-root replay.
use super::*;
mod bounded;
mod interiors;

type Choices = [(u32, runs::Forced); 2];

struct Layout<'a> {
    vars: &'a [usize],
    markers: [usize; VARS],
    start: [usize; VARS],
    fill: u32,
    separator: u32,
    multiple: bool,
}
impl Layout<'_> {
    // Markers at the same ordinal in equal words must carry the
    // same letter. A repeated variable reuses all its marker cells.
    fn marked<'a>(&'a self, side: &'a [Atom]) -> impl Iterator<Item = Atom> + 'a {
        side.iter().flat_map(move |&x| {
            let count = match x {
                C(c) => usize::from(c != self.fill),
                V(i) => self.markers[i],
            };
            (0..count).map(move |j| match x {
                C(_) => x,
                V(i) => V(self.start[i] + j),
            })
        })
    }

    fn labels(&self, eqs: &[Pair]) -> Option<[u32; VARS]> {
        if !self.multiple {
            return Some([self.separator; VARS]);
        }
        let mut cells: [Atom; VARS] = std::array::from_fn(V);
        for (lhs, rhs) in eqs {
            if !compatible(self.marked(lhs).zip(self.marked(rhs)), &mut cells) {
                return None;
            }
        }
        Some(std::array::from_fn(|i| match leader(&mut cells, V(i)) {
            C(c) => c,
            V(_) => self.separator,
        }))
    }

    fn expand(&self, side: &[Atom], labels: &[u32; VARS]) -> Side {
        let mut out = Side::new();
        for &x in side {
            match x {
                C(_) => out.push(x),
                V(i) => {
                    out.push(V(self.start[i]));
                    for k in 1..=self.markers[i] {
                        out.extend([C(labels[self.start[i] + k - 1]), V(self.start[i] + k)]);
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
    ) -> Result<Verdict, Unknown> {
        let mut slots = 0;
        for &i in self.vars {
            self.start[i] = slots;
            slots += self.markers[i] + 1;
        }
        let Some(labels) = self.labels(eqs) else {
            return Ok(Verdict::Conflict);
        };
        let expanded: Vec<Pair> = eqs
            .iter()
            .map(|(a, b)| (self.expand(a, &labels), self.expand(b, &labels)))
            .collect();
        let Some(mut rows) = rows(&expanded, Some(self.fill)) else {
            return Ok(Verdict::Open);
        };
        // An exact string length fixes the sum of its run lengths.
        for &i in self.vars {
            let r = ranges[i];
            if r.max == Some(r.min) {
                if r.min < self.markers[i] as u128 || r.min > (MAX_SLOTS * VARS + VARS) as u128 {
                    return Ok(Verdict::Open);
                }
                let mut row = [0; VARS + 1];
                row[self.start[i]..=self.start[i] + self.markers[i]].fill(1);
                row[VARS] = (r.min - self.markers[i] as u128) as i64;
                rows.push(row);
            }
        }
        p.work.spend(rows.len() * (VARS + 1) * VARS * 2)?;
        let pivots = match eliminate(&mut rows) {
            Ok(pivots) => pivots,
            Err(v) => return Ok(v),
        };
        rows.truncate(pivots.len());
        if rows.iter().any(runs::impossible) {
            return Ok(Verdict::Conflict);
        }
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
                        word.push(labels[self.start[i] + j - 1]);
                    }
                    word.extend(std::iter::repeat_n(self.fill, m.unwrap_or(0)));
                }
                p.model[i] = Value::Str(word.into());
            }
            if valid && p.check()? {
                return Ok(Verdict::Witness);
            }
        }
        Ok(Verdict::Open)
    }
}

// Count every character other than the fill, regardless of the alphabet.
fn balances(eqs: &[Pair], fill: u32) -> Vec<Row> {
    let mut constraints = Vec::new();
    for (lhs, rhs) in eqs {
        let mut row = [0; VARS + 1];
        for (side, s) in [(lhs, 1), (rhs, -1)] {
            for &x in side {
                match x {
                    V(i) => row[i] += s,
                    C(c) if c != fill => row[VARS] -= s,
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
    letters: Choices,
) -> Result<Verdict, Unknown> {
    let [(a, first), (b, second)] = letters;
    let size = eqs.iter().map(|(x, y)| x.len() + y.len()).sum::<usize>();
    p.work.spend(size * 3)?;
    let mut choices = vec![
        (a, b, balances(eqs, a), first),
        (b, a, balances(eqs, b), second),
    ];
    // A word with several distinct markers may contain its most
    // frequent letter only after the first two literal letters.
    let mut frequency = HashMap::<u32, usize>::new();
    let mut best = None;
    for &x in eqs.iter().flat_map(|(lhs, rhs)| lhs.iter().chain(rhs)) {
        if let C(c) = x
            && c != a
            && c != b
        {
            let count = frequency.entry(c).or_default();
            *count += 1;
            if best.is_none_or(|(n, _)| *count > n) {
                best = Some((*count, c));
            }
        }
    }
    let multiple = best.is_some();
    if let Some((_, c)) = best {
        let Some(mask) = runs::classify(eqs, size, c, [false; VARS], p.work)? else {
            return Ok(Verdict::Conflict);
        };
        choices.push((c, a, balances(eqs, c), mask));
    }
    for &(fill, separator, ref constraints, forced) in &choices {
        let answer = interiors::check(p, eqs, ranges, fill, &forced, size)?;
        if answer != Verdict::Open {
            return Ok(answer);
        }
        let mut layout = Layout {
            vars,
            markers: [0; VARS],
            start: [0; VARS],
            fill,
            separator,
            multiple,
        };
        let answer = bounded::check(p, eqs, ranges, &mut layout, constraints, forced, size)?;
        if answer != Verdict::Open {
            return Ok(answer);
        }
    }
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
                for &(fill, separator, ref constraints, _) in &choices {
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
                    p.work
                        .spend(size * (1 + 2 * count) * (2 + usize::from(multiple)))?;
                    let mut layout = Layout {
                        vars,
                        markers,
                        start: [0; VARS],
                        fill,
                        separator,
                        multiple,
                    };
                    if layout.fit(p, eqs, ranges)? == Verdict::Witness {
                        return Ok(Verdict::Witness);
                    }
                }
            }
        }
    }
    Ok(Verdict::Open)
}

pub(super) fn solve(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    uses: &[usize; VARS],
    seeds: &Model,
    letters: Choices,
) -> Result<Verdict, Unknown> {
    let vars: Vec<_> = (0..VARS).filter(|&i| uses[i] != 0).collect();
    if vars.len() >= VARS {
        return Ok(Verdict::Open);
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
        Ok(Verdict::Witness) => {
            p.model = trial.model;
            Ok(Verdict::Witness)
        }
        Err(Unknown::Budget { .. }) => Ok(Verdict::Open),
        result => result,
    }
}
