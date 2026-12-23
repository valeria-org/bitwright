//! Contradictions among small weighted upper bounds on binary integers.
//! Adjacent implications split the variables into monotone chains. A chain
//! with a forced true literal has one first true position. Each inequality
//! z + b >= a guarantees z = 1 whenever a is true and b is false. Use these
//! lower bounds to prove a mandatory load over any interval of rows.
//! The proof does not require the resulting chain decomposition to be
//! unique or complete. Ignoring a constraint only weakens the test.
use super::{Atom, Number, Unknown, Work};
use std::collections::BTreeMap;
#[path = "schedule.rs"]
mod schedule;
pub(super) use schedule::Candidate;

// Stop the optional search at a block boundary. Reserve at least the
// same amount again for the ordinary solver on tight budgets.
const LIMIT: u64 = 8_000_000;
type Range = (Option<i128>, Option<i128>);

#[cfg(test)]
fn conflict(rows: &[Atom], ranges: &[Range], work: &mut Work<'_>) -> Result<bool, Unknown> {
    inspect(rows, ranges, work, &mut None)
}

pub(super) fn inspect(
    rows: &[Atom],
    ranges: &[Range],
    work: &mut Work<'_>,
    candidate: &mut Option<Candidate>,
) -> Result<bool, Unknown> {
    let n = ranges.len();
    let start = work.propagations;
    if !(2..=65_536).contains(&n)
        || rows.len() > 500_000
        || work.limit.saturating_sub(start) < 2 * LIMIT
    {
        return Ok(false);
    }
    work.charge(n)?;
    if ranges[1..]
        .iter()
        .any(|&(lo, hi)| !matches!((lo, hi), (Some(0), Some(0 | 1)) | (Some(1), Some(1))))
    {
        return Ok(false);
    }
    // The grouping and its order only select subsets of asserted bounds.
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for a in rows {
        work.step()?;
        if a.strict || a.bound.den != 1 {
            return Ok(false);
        }
        if a.lower || !(4..=256).contains(&a.row.len()) || !(1..=127).contains(&a.bound.num) {
            continue;
        }
        work.charge(a.row.len())?;
        if work.propagations - start > LIMIT {
            return Ok(false);
        }
        if a.row
            .iter()
            .all(|(_, c)| c.den == 1 && (1..=127).contains(&c.num))
        {
            let total: i128 = a.row.iter().map(|(_, c)| c.num).sum();
            if groups.len() >= 4096 {
                return Ok(false);
            }
            groups
                .entry((a.bound.num, a.row.len(), total))
                .or_default()
                .push(a);
        }
    }
    work.charge(groups.len())?;
    groups.retain(|_, g| (4..=512).contains(&g.len()));
    if groups.is_empty() {
        return Ok(false);
    }
    let mut follows = vec![Vec::<usize>::new(); 2 * n];
    let mut adjacent = vec![false; n];
    // A gate (a,b) at slot z proves z >= a - b. Index 0 denotes
    // the constant zero. Any one supporting inequality suffices.
    let mut gate = vec![None; n];
    for a in rows {
        work.step()?;
        if work.propagations - start > LIMIT {
            return Ok(false);
        }
        match &*a.row {
            &[(x, Number::ONE), (y, Number::MINUS_ONE)] if a.bound == Number::ZERO => {
                let (x, y) = if a.lower {
                    (y as usize, x as usize)
                } else {
                    (x as usize, y as usize)
                };
                follows[2 * x + 1].push(2 * y + 1);
                follows[2 * y].push(2 * x);
                if x + 1 == y {
                    adjacent[x] = true;
                }
                gate[y].get_or_insert((x, 0));
            }
            &[(x, Number::ONE), (y, Number::ONE)] if !a.lower && a.bound == Number::ONE => {
                follows[2 * x as usize + 1].push(2 * y as usize);
                follows[2 * y as usize + 1].push(2 * x as usize);
            }
            terms if terms.len() == 3 && a.bound == Number::ZERO => {
                let (p, m) = if a.lower {
                    (Number::ONE, Number::MINUS_ONE)
                } else {
                    (Number::MINUS_ONE, Number::ONE)
                };
                let mut pos = terms.iter().filter(|(_, c)| *c == p);
                if let (Some(&(x, _)), Some(&(y, _)), Some(&(a, _))) =
                    (pos.next(), pos.next(), terms.iter().find(|(_, c)| *c == m))
                {
                    gate[x as usize] = Some((a as usize, y as usize));
                    gate[y as usize] = Some((a as usize, x as usize));
                }
            }
            _ => {}
        }
    }
    // Literal 2*x + b means x = b. All implications come from the asserted rows.
    let mut forced = vec![false; 2 * n];
    let mut stack = Vec::new();
    work.charge(n)?;
    for (v, &(lo, hi)) in ranges.iter().enumerate().skip(1) {
        if lo == hi {
            stack.push(2 * v + usize::from(lo == Some(1)));
        }
    }
    if propagate(&mut stack, &follows, &mut forced, work, start)? {
        return Ok(true);
    }
    // Keep an interval of possible first true positions. A chain
    // without a forced true literal may be all zero and is omitted.
    let mut span = vec![None; n];
    let mut chains = Vec::new();
    let mut first = 1;
    while first < n {
        let mut last = first;
        while adjacent[last] {
            last += 1;
        }
        work.charge(last + 1 - first)?;
        if let Some(hi) = (first..=last).find(|&v| forced[2 * v + 1]) {
            let lo = (first..=last)
                .rfind(|&v| forced[2 * v])
                .map_or(first, |v| v + 1);
            if lo > hi {
                return Ok(true);
            }
            span[first..=last].fill(Some((lo, hi)));
            chains.push((lo, hi));
        }
        first = last + 1;
    }
    let mut layout = schedule::Layout::new(chains.len(), groups.len());
    for g in groups.values() {
        if work.propagations - start > LIMIT {
            return Ok(false);
        }
        work.charge(n)?;
        let mut blocks = vec![Block::default(); n];
        let mut caps = Vec::new();
        for row in g {
            if work.propagations - start > LIMIT {
                return Ok(false);
            }
            let cap = row.bound.num as usize;
            let mut possible = 1u128;
            work.charge(row.row.len())?;
            for &(z, w) in &*row.row {
                let z = z as usize;
                if !forced[2 * z] {
                    possible |= possible << w.num;
                }
                // Each choice d for this chain fixes a to (d <= a)
                // and b to (d <= b). Record only the implied true z's.
                let Some((a, b)) = gate[z] else {
                    continue;
                };
                let Some((lo, hi)) = span[a] else {
                    continue;
                };
                if b != 0 && span[b] != span[a] {
                    continue;
                }
                let left = lo.max(b + 1);
                let right = hi.min(a);
                if left <= right {
                    work.charge(right - left + 1)?;
                    if work.propagations - start > LIMIT {
                        return Ok(false);
                    }
                    for block in &mut blocks[left..=right] {
                        block.add(caps.len(), w.num as i64);
                    }
                }
            }
            // A sum of a subset of the remaining positive weights cannot
            // exceed the greatest reachable value at or below this cap.
            let mask = u128::MAX >> (127 - cap);
            caps.push((possible & mask).ilog2() as i64);
        }
        if let Some(mut draft) = layout.take() {
            work.charge(n)?;
            if draft
                .record(&chains, &blocks, g[0].bound.num as i32, g.len())
                .is_some()
            {
                layout = Some(draft);
            }
        }
        work.charge(4 * n)?;
        let mut loads = Vec::new();
        let mut sources = Vec::new();
        for &(lo, hi) in &chains {
            let choices = &blocks[lo..=hi];
            if choices.iter().all(|b| b.weight > 0) {
                let width = choices.iter().map(|b| b.width).min().unwrap();
                let weight = choices.iter().map(|b| b.weight).min().unwrap();
                let finish = choices.iter().map(|b| b.first + b.width).min().unwrap();
                let latest = choices.iter().map(|b| b.first).max().unwrap();
                loads.push((width, weight, finish, latest));
                sources.push((lo, hi));
            }
        }
        let Some((slack, left, right)) = margin(&loads, &caps, work, start)? else {
            return Ok(false);
        };
        if slack < 0 {
            return Ok(true);
        }
        // A position using more than the chain lower bound plus the
        // entire remaining slack cannot occur in any solution.
        if slack < 128 {
            work.charge(n)?;
            let overlap = |width: usize, finish: usize, latest: usize| {
                width
                    .min(finish.saturating_sub(left))
                    .min(right.saturating_sub(left.max(latest))) as i64
            };
            for (&(width, weight, finish, latest), &(lo, hi)) in loads.iter().zip(&sources) {
                let max = slack + weight * overlap(width, finish, latest);
                let mut possible = (lo..=hi).filter(|&p| {
                    let b = blocks[p];
                    b.weight * overlap(b.width, b.first + b.width, b.first) <= max
                });
                let Some(first) = possible.next() else {
                    return Ok(true);
                };
                let last = possible.next_back().unwrap_or(first);
                if first > lo {
                    stack.push(2 * (first - 1));
                }
                if last < hi {
                    stack.push(2 * last + 1);
                }
            }
            if propagate(&mut stack, &follows, &mut forced, work, start)? {
                return Ok(true);
            }
        }
    }
    // A tightened endpoint can force a gate even in another row group.
    for row in groups.values().flatten() {
        work.charge(row.row.len())?;
        if work.propagations - start > LIMIT {
            return Ok(false);
        }
        let mut required = 0;
        for &(z, w) in &*row.row {
            let z = z as usize;
            if forced[2 * z + 1]
                || gate[z].is_some_and(|(a, b)| forced[2 * a + 1] && (b == 0 || forced[2 * b]))
            {
                required += w.num;
            }
        }
        if required > row.bound.num {
            return Ok(true);
        }
    }
    if let Some(layout) = layout {
        work.charge(4 * n + chains.len() * chains.len() * 4 + rows.len())?;
        *candidate = layout.finish(&chains, &span, gate, forced, &follows);
    }
    Ok(false)
}

fn propagate(
    stack: &mut Vec<usize>,
    follows: &[Vec<usize>],
    forced: &mut [bool],
    work: &mut Work<'_>,
    start: u64,
) -> Result<bool, Unknown> {
    while let Some(l) = stack.pop() {
        work.step()?;
        if work.propagations - start > LIMIT {
            return Ok(false);
        }
        if forced[l ^ 1] {
            return Ok(true);
        }
        if !std::mem::replace(&mut forced[l], true) {
            work.charge(follows[l].len())?;
            stack.extend_from_slice(&follows[l]);
        }
    }
    Ok(false)
}

fn margin(
    loads: &[(usize, i64, usize, usize)],
    caps: &[i64],
    work: &mut Work<'_>,
    start: u64,
) -> Result<Option<(i64, usize, usize)>, Unknown> {
    let mut best = (i64::MAX, 0, 0);
    // Each chain can contribute at most one such load. With at
    // most 65536 chains, 512 rows and weight <= 127, all sums
    // including cumulative slack are safely inside i64.
    let mut delta = vec![0i64; caps.len() + 1];
    for left in 0..caps.len() {
        work.charge(2 * caps.len() + loads.len())?;
        if work.propagations - start > LIMIT {
            return Ok(None);
        }
        delta.fill(0);
        for &(width, weight, finish, latest) in loads {
            // For any block [s,e), overlap with [left,right) is
            // max(0, min(e-s, e-left, right-s, right-left)).
            // Bound it below using the shortest block, earliest finish
            // and latest start. As right increases, its lower bound
            // rises by one for the following interval of endpoints.
            let at = left.max(latest);
            let length = width.min(finish.saturating_sub(left));
            // length fits even at the latest start since the
            // shortest block cannot overrun the end of the group.
            delta[at] += weight;
            delta[at + length] -= weight;
        }
        let mut mandatory = 0;
        let mut slack = 0;
        for k in left..caps.len() {
            mandatory += delta[k];
            slack += caps[k] - mandatory;
            // Ties favor a shorter interval. Additional rows can
            // hide the distinction between alternative positions.
            if slack < best.0 || (slack == best.0 && k + 1 - left < best.2 - best.1) {
                best = (slack, left, k + 1);
                if slack < 0 {
                    return Ok(Some(best));
                }
            }
        }
    }
    Ok(Some(best))
}

// Keep just the first contiguous run. Every retained row has a proved
// contribution at least as large as the minimum recorded weight.
#[derive(Clone, Copy, Default)]
struct Block {
    first: usize,
    width: usize,
    weight: i64,
}
impl Block {
    fn add(&mut self, row: usize, w: i64) {
        if self.width == 0 {
            self.first = row;
            self.width = 1;
            self.weight = w;
        } else if row == self.first + self.width {
            self.width += 1;
            self.weight = self.weight.min(w);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn atom(lower: bool, terms: &[(u32, i128)], bound: i128) -> Atom {
        Atom {
            row: terms
                .iter()
                .map(|&(i, c)| (i, Number::integer(c)))
                .collect(),
            lower,
            strict: false,
            bound: Number::integer(bound),
        }
    }

    #[test]
    fn capacity_over_two_rows_uses_a_chain_and_reachable_sums() {
        let mut bounds = vec![(Some(0), Some(0)); 21];
        let mut rows = Vec::new();
        // Each item must select at least one of two bins. A bin has
        // nominal capacity 3, but only even loads are reachable.
        for i in 0..3 {
            let x = 2 * i + 1;
            let y = x + 1;
            bounds[x as usize] = (Some(0), Some(1));
            bounds[y as usize] = (Some(1), Some(1));
            bounds[7 + i as usize] = (Some(0), Some(1));
            bounds[10 + i as usize] = (Some(0), Some(1));
            rows.push(atom(false, &[(x, 1), (y, -1)], 0));
            rows.push(atom(false, &[(x, 1), (7 + i, -1)], 0));
            rows.push(atom(true, &[(x, 1), (y, -1), (10 + i, 1)], 0));
        }
        for vs in [
            [13, 14, 15, 16],
            [7, 8, 9, 17],
            [10, 11, 12, 18],
            [14, 15, 19, 20],
        ] {
            let [a, b, c, d] = vs;
            rows.push(atom(false, &[(a, 2), (b, 2), (c, 2), (d, 1)], 3));
        }
        let check = |rows: &[Atom], bounds: &[Range], budget| {
            conflict(rows, bounds, &mut Work::new(budget, None)).unwrap()
        };
        assert!(check(&rows, &bounds, u64::MAX));
        assert!(!check(&rows, &bounds, 1));
        for row in &mut rows[9..] {
            row.bound = Number::integer(4);
        }
        assert!(!check(&rows, &bounds, u64::MAX));
        for row in &mut rows[9..] {
            row.bound = Number::integer(3);
        }
        rows.remove(2);
        assert!(!check(&rows, &bounds, u64::MAX));
    }

    #[test]
    fn one_full_row_forces_an_alternate_choice() {
        let mut bounds = vec![(Some(0), Some(0)); 21];
        for i in [1, 4, 5] {
            bounds[i] = (Some(1), Some(1));
        }
        for i in [3, 7, 8, 11, 13, 20] {
            bounds[i] = (Some(0), Some(1));
        }
        // The first active bin is full, so x8 must be false. The
        // implication x3 <= x8 forces x3 = 0. Since x4 = 1, the
        // other gate x11 must then be true in the second bin.
        let rows = [
            atom(false, &[(1, 1), (7, -1)], 0),
            atom(false, &[(3, 1), (4, -1)], 0),
            atom(false, &[(3, 1), (8, -1)], 0),
            atom(true, &[(3, 1), (4, -1), (11, 1)], 0),
            atom(false, &[(13, 3), (14, 2), (15, 1), (16, 1)], 3),
            atom(false, &[(7, 3), (8, 2), (15, 1), (16, 1)], 3),
            atom(false, &[(5, 1), (11, 3), (17, 2), (18, 1)], 3),
            atom(false, &[(15, 3), (16, 2), (19, 1), (20, 1)], 3),
        ];
        let check =
            |bounds: &[Range]| conflict(&rows, bounds, &mut Work::new(u64::MAX, None)).unwrap();
        assert!(check(&bounds));
        bounds[5] = (Some(0), Some(0));
        assert!(!check(&bounds));
    }
    #[test]
    fn schedule_is_only_a_proposal_for_the_full_conjunction() {
        let mut rows = Vec::new();
        let mut bounds = vec![(Some(0), Some(1)); 33];
        for i in 0..4 {
            let base = i * 4 + 1;
            bounds[base as usize + 3] = (Some(1), Some(1));
            for k in 0..4 {
                let x = base + k;
                let z = x + 16;
                if k == 0 {
                    rows.push(atom(false, &[(x, 1), (z, -1)], 0));
                } else {
                    rows.push(atom(false, &[(x - 1, 1), (x, -1)], 0));
                    rows.push(atom(true, &[(x - 1, 1), (x, -1), (z, 1)], 0));
                }
            }
        }
        for k in (0..4).rev() {
            let z = 17 + k;
            rows.push(atom(
                false,
                &[(z, 1), (z + 4, 1), (z + 8, 1), (z + 12, 1)],
                1,
            ));
        }
        let mut candidate = None;
        assert!(
            !inspect(
                &rows,
                &bounds,
                &mut Work::new(u64::MAX, None),
                &mut candidate
            )
            .unwrap()
        );
        let search = candidate.unwrap();
        assert!(
            search
                .search(&rows, &mut Work::new(1, None), false)
                .unwrap()
                .is_none()
        );
        let model = search
            .search(&rows, &mut Work::new(u64::MAX, None), false)
            .unwrap()
            .unwrap();
        assert!(rows.iter().all(|a| a.holds(&model).unwrap()));
        // This extra row is outside the schedule approximation. No
        // proposal can meet it together with the four bin capacities.
        let terms: Vec<_> = (17..33).map(|i| (i, 1)).collect();
        rows.push(atom(true, &terms, 5));
        assert!(
            search
                .search(&rows, &mut Work::new(u64::MAX, None), false)
                .unwrap()
                .is_none()
        );
    }
}
