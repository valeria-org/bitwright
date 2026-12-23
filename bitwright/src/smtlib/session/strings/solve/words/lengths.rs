//! Try short solutions of the length equations before branching on
//! prefixes. For a fixed length vector every aligned pair of character
//! positions imposes an equality. Union those positions and replay the
//! resulting words. Refutation needs either a length contradiction or
//! complete enumeration of all allowed lengths with structural conflicts.
use super::*;
mod runs;
mod sparse;

const VARS: usize = 16;
const MAX_ROWS: usize = 256;
const MAX_SLOTS: usize = 8192;
type Row = [i64; VARS + 1];

// For an unrestricted word, simply count all characters in each equation.
// If every variable is made of copies of one letter, the other letters
// separate independent runs. In that case compare the length of each run.
fn run(
    it: &mut std::slice::Iter<'_, Atom>,
    row: &mut Row,
    sign: i64,
    letter: Option<u32>,
) -> Option<u32> {
    for &atom in it {
        match atom {
            V(i) => row[i] += sign,
            C(c) if letter.is_some_and(|x| x != c) => return Some(c),
            C(_) => row[VARS] -= sign,
        }
    }
    None
}

fn rows(equations: &[Pair], letter: Option<u32>) -> Option<Vec<Row>> {
    let mut rows = Vec::new();
    for (a, b) in equations {
        let (mut x, mut y) = (a.iter(), b.iter());
        loop {
            let mut row = [0; VARS + 1];
            let end = run(&mut x, &mut row, 1, letter);
            if run(&mut y, &mut row, -1, letter) != end {
                return None;
            }
            if row != [0; VARS + 1] {
                if rows.len() == MAX_ROWS {
                    return None;
                }
                rows.push(row);
            }
            if end.is_none() {
                break;
            }
        }
    }
    Some(rows)
}

// Fraction-free elimination. Prefer unit pivots to leave free lengths
// integral. Stop the optional search when a coefficient grows too large.
fn eliminate(rows: &mut [Row]) -> Result<Vec<usize>, Verdict> {
    let mut pivots = Vec::new();
    for i in 0..rows.len() {
        let mut best = None;
        for (r, row) in rows.iter().enumerate().skip(i) {
            for (j, &v) in row[..VARS].iter().enumerate() {
                if v != 0 && best.is_none_or(|(a, _, _)| v.unsigned_abs() < a) {
                    best = Some((v.unsigned_abs(), r, j));
                }
            }
        }
        let Some((_, r, j)) = best else {
            if rows[i..].iter().any(|row| row[VARS] != 0) {
                return Err(Verdict::Conflict);
            }
            break;
        };
        rows.swap(i, r);
        pivots.push(j);
        let pivot = rows[i];
        for row in &mut rows[i + 1..] {
            let k = row[j];
            if k == 0 {
                continue;
            }
            for (v, p) in row.iter_mut().zip(pivot) {
                *v = i64::try_from(
                    i128::from(*v) * i128::from(pivot[j]) - i128::from(k) * i128::from(p),
                )
                .map_err(|_| Verdict::Open)?;
            }
        }
    }
    Ok(pivots)
}

fn leader(cells: &mut [Atom], mut a: Atom) -> Atom {
    while let V(i) = a {
        let next = cells[i];
        if next == a {
            break;
        }
        if let V(j) = next {
            cells[i] = cells[j];
        }
        a = next;
    }
    a
}

fn positions<'a>(side: &'a [Atom], at: &'a [usize]) -> impl DoubleEndedIterator<Item = Atom> + 'a {
    side.iter().flat_map(move |&x| {
        let n = match x {
            C(_) => 1,
            V(i) => at[i + 1] - at[i],
        };
        (0..n).map(move |j| match x {
            C(_) => x,
            V(i) => V(at[i] + j),
        })
    })
}

fn compatible(mut pairs: impl Iterator<Item = (Atom, Atom)>, cells: &mut [Atom]) -> bool {
    pairs.all(|(x, y)| match (leader(cells, x), leader(cells, y)) {
        (C(c), C(d)) => c == d,
        (V(i), w) | (w, V(i)) => {
            cells[i] = w;
            true
        }
    })
}

fn replay(
    p: &mut Problem<'_, '_>,
    at: &[usize],
    uses: &[usize; VARS],
    letter: Option<u32>,
    cells: &mut [Atom],
) -> Result<bool, Unknown> {
    for i in 0..p.model.len() {
        if uses[i] == 0 {
            continue;
        }
        let word = (at[i]..at[i + 1])
            .map(|j| match leader(cells, V(j)) {
                C(c) => c,
                V(_) => letter.unwrap_or(97),
            })
            .collect();
        p.model[i] = Value::Str(word);
    }
    p.check()
}

type Lengths = [Option<usize>; VARS];

// Propagate every row with only one remaining unknown. An invalid or
// excessive size discards this attempted witness only.
fn propagate(rows: &[Row], ranges: &[Length], lengths: &mut Lengths) -> bool {
    for row in rows.iter().rev() {
        let mut rhs = i128::from(row[VARS]);
        let mut missing = None;
        let mut many = false;
        for (i, &c) in row[..VARS].iter().enumerate() {
            if c == 0 {
                continue;
            }
            if let Some(n) = lengths[i] {
                rhs -= i128::from(c) * n as i128;
            } else if missing.replace(i).is_some() {
                many = true;
                break;
            }
        }
        if many {
            continue;
        }
        if let Some(i) = missing {
            let d = i128::from(row[i]);
            if rhs % d != 0 || !(0..=MAX_SLOTS as i128).contains(&(rhs / d)) {
                return false;
            }
            let n = (rhs / d) as usize;
            if !ranges[i].contains(n) {
                return false;
            }
            lengths[i] = Some(n);
        } else if rhs != 0 {
            return false;
        }
    }
    true
}

// Check the prefixes and suffixes whose positions are already known.
// Prefer branching on a frequent variable at one of their boundaries.
fn align(
    eqs: &[Pair],
    uses: &[usize; VARS],
    lengths: &Lengths,
    at: &[usize],
    cells: &mut [Atom],
    next: &mut Option<usize>,
) -> bool {
    for (a, b) in eqs {
        let mut ends = |side: &[Atom]| {
            let missing = |x: &Atom| matches!(x,V(i) if lengths[*i].is_none());
            let Some(i) = side.iter().position(missing) else {
                return (side.len(), 0);
            };
            let j = side.iter().rposition(missing).unwrap();
            for k in [i, j] {
                if let V(v) = side[k]
                    && next.is_none_or(|u| uses[v] > uses[u])
                {
                    *next = Some(v);
                }
            }
            (i, j + 1)
        };
        let (x, u) = ends(a);
        let (y, v) = ends(b);
        if !compatible(positions(&a[..x], at).zip(positions(&b[..y], at)), cells) {
            return false;
        }
        if u + v > 0
            && !compatible(
                positions(&a[u..], at)
                    .rev()
                    .zip(positions(&b[v..], at).rev()),
                cells,
            )
        {
            return false;
        }
    }
    true
}

// This pass can exhaust a domain only if branching covers every allowed
// length and every allowed vector fits the position table. Variables not
// present in any collected equation cannot repair a conflict in this subset.
fn covered(ranges: &[Length], uses: &[usize; VARS], bound: u128) -> bool {
    ranges.iter().zip(uses).all(|(r, &used)| {
        used == 0
            || r.max.is_some_and(|m| {
                m <= (MAX_SLOTS / VARS) as u128 && m.saturating_sub(r.min) <= bound
            })
    })
}

fn attempt(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    uses: &[usize; VARS],
    letter: Option<u32>,
) -> Result<Verdict, Unknown> {
    let Some(mut rows) = rows(eqs, letter) else {
        return Ok(Verdict::Open);
    };
    p.work.spend(rows.len() * (VARS + 1) * VARS * 2)?;
    let pivots = match eliminate(&mut rows) {
        Ok(pivots) => pivots,
        Err(v) => return Ok(if letter.is_some() { Verdict::Open } else { v }),
    };
    rows.truncate(pivots.len());
    let mut budget = 1_800_000;
    let mut cells = Vec::new();
    let mut tries = 0;
    let size = eqs.iter().map(|(a, b)| a.len() + b.len()).sum::<usize>();
    let base = 2 * VARS + rows.len() * (VARS + 1) + size;
    for bound in [8, 24] {
        let mut todo = vec![uses.map(|n| (n == 0).then_some(0))];
        while let Some(mut lengths) = todo.pop() {
            if base > budget {
                return Ok(Verdict::Open);
            }
            budget -= base;
            p.work.spend(base)?;
            if !propagate(&rows, ranges, &mut lengths) {
                continue;
            }
            let mut at = [0; VARS + 1];
            let mut cost = 0;
            for i in 0..VARS {
                let n = lengths[i].unwrap_or(0);
                at[i + 1] = at[i] + n;
                cost += uses[i] * n;
            }
            if at[VARS] > MAX_SLOTS {
                continue;
            }
            if cost > budget {
                return Ok(Verdict::Open);
            }
            budget -= cost;
            p.work.spend(cost)?;
            cells.clear();
            cells.extend((0..at[VARS]).map(V));
            let mut next = None;
            if letter.is_none() && !align(eqs, uses, &lengths, &at, &mut cells, &mut next) {
                continue;
            }
            if letter.is_some() || eqs.len() > 1 {
                let free = |i: &usize| lengths[*i].is_none() && !pivots.contains(i);
                next = if bound == 8 {
                    (0..VARS).rev().find(free)
                } else {
                    (0..VARS).find(free)
                }
                .or(next);
            }
            if let Some(i) = next {
                let r = ranges[i];
                let end = r
                    .max
                    .unwrap_or(u128::MAX)
                    .min(r.min.saturating_add(bound))
                    .min(MAX_SLOTS as u128);
                for n in (r.min..=end).rev() {
                    lengths[i] = Some(n as usize);
                    todo.push(lengths);
                }
            } else {
                if replay(p, &at, uses, letter, &mut cells)? {
                    return Ok(Verdict::Witness);
                }
                tries += 1;
                if tries >= 4 {
                    return Ok(Verdict::Open);
                }
            }
        }
        // The loop ran to completion. A failed replay leaves open other
        // assignments to unconstrained positions. Only contradictions in
        // the equations themselves justify rejecting all those assignments.
        if letter.is_none() && tries == 0 && covered(ranges, uses, bound) {
            return Ok(Verdict::Conflict);
        }
    }
    Ok(Verdict::Open)
}

pub(super) fn search(
    p: &mut Problem<'_, '_>,
    eqs: &[Pair],
    ranges: &[Length],
    seeds: &Model,
) -> Result<Verdict, Unknown> {
    if ranges.len() > VARS || eqs.is_empty() || eqs.len() > MAX_ROWS {
        return Ok(Verdict::Open);
    }
    let size = eqs.iter().map(|(a, b)| a.len() + b.len()).sum::<usize>();
    if size > 65_536 {
        return Ok(Verdict::Open);
    }
    let mut uses = [0; VARS];
    let mut first = None;
    let mut second = None;
    for &x in eqs.iter().flat_map(|(a, b)| a.iter().chain(b)) {
        match x {
            V(i) => uses[i] += 1,
            C(c) => {
                if *first.get_or_insert(c) != c {
                    second.get_or_insert(c);
                }
            }
        }
    }
    if uses.iter().all(|&n| n == 0) {
        return Ok(Verdict::Open);
    }
    let short = size < 16 && !covered(ranges, &uses, 24);
    if size <= 2048 && (short || second.is_none()) {
        for c in first.into_iter().chain(second) {
            let blocked = runs::forbids(p, c, &uses)?;
            if blocked.contains(&true) && runs::classify(eqs, size, c, blocked, p.work)?.is_none() {
                return Ok(Verdict::Conflict);
            }
        }
    }
    if short {
        return Ok(Verdict::Open);
    }
    p.work.spend(size * 3)?;
    let saved = std::mem::replace(&mut p.model, seeds.clone());
    if second.is_some() && matches!(attempt(p, eqs, ranges, &uses, first)?, Verdict::Witness) {
        return Ok(Verdict::Witness);
    }
    let outcome = attempt(p, eqs, ranges, &uses, None)?;
    if !matches!(outcome, Verdict::Witness) {
        p.model = saved;
    }
    if matches!(outcome, Verdict::Open)
        && let (Some(a), Some(b)) = (first, second)
        && size <= 2048
    {
        let mut choices = [(a, [false; VARS]), (b, [false; VARS])];
        for (c, forced) in &mut choices {
            let Some(mask) = runs::classify(eqs, size, *c, runs::forbids(p, *c, &uses)?, p.work)?
            else {
                return Ok(Verdict::Conflict);
            };
            *forced = mask;
        }
        if size <= 512 {
            return sparse::solve(p, eqs, ranges, &uses, seeds, choices);
        }
    }
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(a: i64, b: i64, c: i64) -> Row {
        let mut r = [0; VARS + 1];
        r[0] = a;
        r[1] = b;
        r[VARS] = c;
        r
    }

    #[test]
    fn only_a_proved_inconsistency_is_a_conflict() {
        let mut dependent = [row(2, 1, 7), row(4, 2, 14)];
        assert!(eliminate(&mut dependent).is_ok());
        let mut inconsistent = [row(2, 1, 7), row(4, 2, 15)];
        assert!(matches!(
            eliminate(&mut inconsistent),
            Err(Verdict::Conflict)
        ));
        let mut large = [row(1, i64::MAX, 0), row(i64::MAX, 1, 0)];
        assert!(matches!(eliminate(&mut large), Err(Verdict::Open)));
    }
}
