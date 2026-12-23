//! Try to construct a model when a connected set of exclusions consumes
//! several resources at once. A clique is an at-most-one constraint. We
//! tentatively ask to cover each clique exactly once and join the resulting
//! choices across components. Neither this extra requirement nor the greedy
//! decomposition is complete. Only a model checked against every clause
//! leaves the search.

use crate::engine::budget::{Counter, Meter};
use crate::prove::sat::{Limits, Solver};

const MAX_COMPONENTS: usize = 24;
const MAX_CHOICES: usize = 512;
const MAX_WORK: u64 = 1 << 23;

struct Work<'a, 'b> {
    meter: &'a mut Meter<'b>,
    left: usize,
    poll: usize,
}

impl Work<'_, '_> {
    fn spend(&mut self, n: usize) -> Option<()> {
        self.left = self.left.checked_sub(n)?;
        if n > self.poll {
            self.meter.deadline_now().ok()?;
            self.poll = 2048;
        }
        self.poll = self.poll.saturating_sub(n);
        self.meter.charge(Counter::PassWork, n as u64).ok()
    }
}

fn bits(mut mask: u128) -> impl Iterator<Item = usize> {
    core::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let bit = mask.trailing_zeros();
        mask &= mask - 1;
        Some(bit as usize)
    })
}

/// Each component contains at most one variable from any row. This lets
/// one mask represent both a local assignment and the rows it satisfies.
struct Component {
    cells: u128,
    vars: Vec<usize>,
    choices: Vec<u128>,
}

/// Look for three mutually compatible neighbors of one vertex. This
/// cannot happen when every choice uses at most two resource cliques.
/// The caller has already sorted the adjacency lists in this component.
fn branches(graph: &[Vec<usize>], start: usize, work: &mut Work<'_, '_>) -> Option<bool> {
    for v in core::iter::once(start).chain(graph[start].iter().take(2).copied()) {
        if !(3..=128).contains(&graph[v].len()) {
            continue;
        }
        let mut chosen = [0; 2];
        let mut count = 0;
        work.spend(16 * graph[v].len())?;
        for &u in &graph[v] {
            if graph[u].len() > 128 {
                return None;
            }
            if chosen[..count]
                .iter()
                .all(|w| graph[u].binary_search(w).is_err())
            {
                if count == 2 {
                    return Some(true);
                }
                chosen[count] = u;
                count += 1;
            }
        }
    }
    Some(false)
}

pub(super) fn witness(
    sat: &Solver,
    row: &[usize],
    rows: &[Vec<usize>],
    graph: &[Vec<usize>],
    start: usize,
    limits: Limits,
    meter: &mut Meter<'_>,
) -> Option<Vec<bool>> {
    if !(4..=128).contains(&rows.len()) || row.len() > 4096 {
        return None;
    }
    // Bound the optional work independently of the caller's pass budget.
    // Tiny search limits should fall through without building local covers.
    let cap = MAX_WORK
        .min(limits.propagations)
        .min(limits.conflicts.saturating_mul(64));
    let mut work = Work {
        meter,
        left: cap as usize,
        poll: 0,
    };
    work.spend(row.len() + rows.len())?;
    if rows.iter().any(|r| r.len() > MAX_COMPONENTS) || !branches(graph, start, &mut work)? {
        return None;
    }
    let mut seen = vec![false; row.len()];
    let mut components = Vec::new();
    let mut capacity = 0;
    for &start in rows.iter().flatten() {
        if seen[start] {
            continue;
        }
        if components.len() == MAX_COMPONENTS {
            return None;
        }
        work.spend(128)?;
        let mut edges = [0u128; 128];
        let mut cells = 0u128;
        let mut vars = vec![start];
        seen[start] = true;
        let mut i = 0;
        while let Some(&v) = vars.get(i) {
            i += 1;
            let r = row[v];
            if cells & (1 << r) != 0 || graph[v].len() > 512 {
                return None;
            }
            cells |= 1 << r;
            work.spend(1 + graph[v].len())?;
            for &u in &graph[v] {
                edges[r] |= 1 << row[u];
                if !seen[u] {
                    seen[u] = true;
                    vars.push(u);
                }
            }
        }
        let local = Local::split(&edges, cells, &mut work)?;
        let mut choices = Vec::new();
        local.extend(local.all(), cells, 0, &mut choices, &mut work)?;
        if choices.is_empty() {
            return None;
        }
        work.spend(choices.len())?;
        capacity += choices
            .iter()
            .map(|mask| mask.count_ones() as usize)
            .max()?;
        components.push(Component {
            cells,
            vars,
            choices,
        });
    }
    if capacity < rows.len() {
        return None;
    }
    let mut selected = vec![0; components.len()];
    let mut active = [0; MAX_COMPONENTS];
    for (count, part) in active.iter_mut().zip(&components) {
        *count = part.choices.len();
    }
    // Two components interact only through shared rows. Search each
    // connected set independently so a late failure cannot enumerate
    // alternative assignments to unrelated rows.
    let mut free = (1u128 << components.len()) - 1;
    while free != 0 {
        let mut needed = components[free.trailing_zeros() as usize].cells;
        let mut group = 0;
        loop {
            let before = free;
            work.spend(1 + free.count_ones() as usize)?;
            for i in bits(free) {
                if needed & components[i].cells != 0 {
                    needed |= components[i].cells;
                    group |= 1 << i;
                    free &= !(1 << i);
                }
            }
            if before == free {
                break;
            }
        }
        if !join(
            &mut components,
            active,
            group,
            needed,
            &mut selected,
            &mut work,
        )? {
            return None;
        }
    }
    work.spend(2 * row.len())?;
    let mut model = vec![false; row.len()];
    for (part, mask) in components.iter().zip(selected) {
        for &v in &part.vars {
            model[v] = mask & (1 << row[v]) != 0;
        }
    }
    for clause in sat.unassigned_clauses()? {
        work.spend(1 + clause.len())?;
        if !clause.iter().any(|l| model[l.var() as usize] != l.is_neg()) {
            return None;
        }
    }
    work.meter.deadline_now().ok()?;
    Some(model)
}

struct Local<'a> {
    edges: &'a [u128; 128],
    groups: Vec<u128>,
    membership: [u128; 128],
}

impl<'a> Local<'a> {
    fn all(&self) -> u128 {
        u128::MAX >> (128 - self.groups.len())
    }

    fn split(edges: &'a [u128; 128], cells: u128, work: &mut Work<'_, '_>) -> Option<Self> {
        work.spend(256)?;
        let mut local = Self {
            edges,
            groups: Vec::new(),
            membership: [0; 128],
        };
        let mut left = *edges;
        // Common neighbors of a triangle often recover a whole resource
        // clique. Take larger groups first, then triangles and pairs.
        for minimum in [4, 3, 2] {
            for a in bits(cells) {
                work.spend(1 + left[a].count_ones() as usize)?;
                for b in bits(left[a]) {
                    if a >= b || left[a] & (1 << b) == 0 {
                        continue;
                    }
                    let pair = (1 << a) | (1 << b);
                    let common = left[a] & left[b];
                    let group = match minimum {
                        4 => {
                            let mut found = None;
                            for c in bits(common) {
                                let g = pair | (1 << c) | (common & left[c]);
                                work.spend(1 + g.count_ones() as usize)?;
                                if g.count_ones() >= 4
                                    && bits(g).all(|v| g & !(left[v] | (1 << v)) == 0)
                                {
                                    found = Some(g);
                                    break;
                                }
                            }
                            let Some(g) = found else { continue };
                            g
                        }
                        3 if common == 0 => continue,
                        3 => pair | (1 << common.trailing_zeros()),
                        _ => pair,
                    };
                    if local.groups.len() == 128 {
                        return None;
                    }
                    work.spend(1 + group.count_ones() as usize)?;
                    for v in bits(group) {
                        left[v] &= !group;
                        local.membership[v] |= 1 << local.groups.len();
                    }
                    local.groups.push(group);
                }
            }
        }
        if bits(cells).any(|v| !(2..=4).contains(&local.membership[v].count_ones())) {
            return None;
        }
        Some(local)
    }

    fn extend(
        &self,
        needed: u128,
        available: u128,
        chosen: u128,
        out: &mut Vec<u128>,
        work: &mut Work<'_, '_>,
    ) -> Option<()> {
        work.spend(1 + needed.count_ones() as usize)?;
        if needed == 0 {
            if out.len() == MAX_CHOICES {
                return None;
            }
            out.push(chosen);
            return Some(());
        }
        if chosen.count_ones() >= 24 {
            return None;
        }
        let mut best = 129;
        let mut options = 0;
        for g in bits(needed) {
            let choices = self.groups[g] & available;
            let count = choices.count_ones();
            if count == 0 {
                return Some(());
            }
            if count < best {
                best = count;
                options = choices;
            }
        }
        for v in bits(options) {
            self.extend(
                needed & !self.membership[v],
                available & !(self.edges[v] | (1 << v)),
                chosen | (1 << v),
                out,
                work,
            )?;
        }
        Some(())
    }
}

/// Keep the compatible choices at the front of each list. Descendants
/// only permute this prefix, so restoring the parent counts restores the
/// complete set of choices without copying it. At most MAX_COMPONENTS
/// levels can be active at once.
fn join(
    parts: &mut [Component],
    active: [usize; MAX_COMPONENTS],
    remaining: u128,
    needed: u128,
    selected: &mut [u128],
    work: &mut Work<'_, '_>,
) -> Option<bool> {
    if remaining == 0 {
        return Some(needed == 0);
    }
    work.spend(1 + remaining.count_ones() as usize)?;
    let index = bits(remaining).min_by_key(|&i| active[i])?;
    let rest = remaining & !(1 << index);
    'branch: for option in 0..active[index] {
        work.spend(MAX_COMPONENTS)?;
        let choice = parts[index].choices[option];
        let mut uncovered = needed & !choice;
        let mut counts = active;
        for i in bits(rest) {
            work.spend(1 + active[i])?;
            let options = &mut parts[i].choices;
            let mut keep = 0;
            for k in 0..active[i] {
                if options[k] & choice == 0 {
                    uncovered &= !options[k];
                    options.swap(keep, k);
                    keep += 1;
                }
            }
            if keep == 0 {
                continue 'branch;
            }
            counts[i] = keep;
        }
        if uncovered == 0 {
            selected[index] = choice;
            if join(parts, counts, rest, needed & !choice, selected, work)? {
                return Some(true);
            }
        }
    }
    Some(false)
}
