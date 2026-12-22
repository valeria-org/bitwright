//! Price small integer windows one time slot at a time. For nonnegative
//! prices, the minimum price of the required work cannot exceed the price
//! of available capacity. A strict excess is a refutation. Only this
//! inequality matters for UNSAT, independently of the heuristic that sets
//! prices and tries to pack a schedule.

use super::{Answer, Packing, Rng, Unknown, Work};

#[derive(Clone, Copy)]
struct Link {
    vertex: usize,
    lag: i32,
    // If true, child >= parent + lag. Otherwise child <= parent - lag.
    after: bool,
}

struct Forest {
    groups: Vec<Vec<usize>>,
    parent: Vec<Option<Link>>,
    children: Vec<Vec<Link>>,
}

impl Forest {
    /// A spanning forest of the precedences makes the minimum inexpensive
    /// via dynamic programming. Dropping non-tree edges can only lower it.
    fn build(d: &Packing) -> Self {
        let n = d.tasks.len();
        let mut adj = vec![vec![]; n];
        for &(i, j, lag) in &d.links {
            adj[i].push(Link {
                vertex: j,
                lag,
                after: true,
            });
            adj[j].push(Link {
                vertex: i,
                lag,
                after: false,
            });
        }
        let mut forest = Self {
            groups: vec![],
            parent: vec![None; n],
            children: vec![vec![]; n],
        };
        let mut seen = vec![false; n];
        for root in 0..n {
            if seen[root] {
                continue;
            }
            let mut ids = vec![root];
            seen[root] = true;
            let mut i = 0;
            while i < ids.len() {
                let v = ids[i];
                i += 1;
                for &edge in &adj[v] {
                    let u = edge.vertex;
                    if seen[u] {
                        continue;
                    }
                    seen[u] = true;
                    ids.push(u);
                    forest.children[v].push(edge);
                    forest.parent[u] = Some(Link { vertex: v, ..edge });
                }
            }
            forest.groups.push(ids);
        }
        forest
    }
}

#[derive(Clone, Copy)]
struct Cost {
    // Unpenalized minimum and a separate candidate minimizing congestion.
    bound: i64,
    score: i64,
    tie: u64,
    start: i32,
}

impl Cost {
    fn best(self, other: Self) -> Self {
        let mut best = if (self.score, self.tie) < (other.score, other.tie) {
            self
        } else {
            other
        };
        best.bound = self.bound.min(other.bound);
        best
    }
}

struct Prices {
    price: Vec<i64>,
    load: Vec<i64>,
    capacity: Vec<i64>,
    rows: Vec<Vec<Option<Cost>>>,
}

fn slots(d: &Packing, v: usize, s: i32) -> impl Iterator<Item = usize> + '_ {
    let t = &d.tasks[v];
    t.resources.iter().flat_map(move |&r| {
        let start = r * d.horizon as usize + s as usize;
        start..start + t.duration as usize
    })
}

impl Prices {
    fn lookup(&self, edge: Link, s: i32) -> Option<Cost> {
        let row = &self.rows[edge.vertex];
        if edge.after {
            row.get((s + edge.lag).max(0) as usize).copied().flatten()
        } else {
            row.get((s - edge.lag).min(row.len() as i32 - 1) as usize)
                .copied()
                .flatten()
        }
    }

    /// The minimum over all legal starts in each subtree. Depending on
    /// the incoming edge, the legal starts are a suffix or a prefix.
    fn update(
        &mut self,
        d: &Packing,
        f: &Forest,
        v: usize,
        rng: &mut Rng,
        work: &mut Work<'_>,
    ) -> Result<(), Unknown> {
        let t = &d.tasks[v];
        let h = d.horizon;
        let reverse = f.parent[v].is_some_and(|e| e.after);
        let mut best = None;
        for i in 0..h {
            let s = if reverse { h - 1 - i } else { i };
            if (t.release..=t.latest).contains(&s) {
                work.charge(1 + t.resources.len() * t.duration as usize + f.children[v].len())?;
                let mut cost = Cost {
                    bound: 0,
                    score: 0,
                    tie: rng.next(),
                    start: s,
                };
                for k in slots(d, v, s) {
                    cost.bound += self.price[k];
                    cost.score += self.price[k] + 5 * i64::from(self.load[k] >= self.capacity[k]);
                }
                let allowed = f.children[v].iter().all(|&edge| {
                    let Some(c) = self.lookup(edge, s) else {
                        return false;
                    };
                    cost.bound += c.bound;
                    cost.score += c.score;
                    true
                });
                if allowed {
                    best = Some(best.map_or(cost, |old: Cost| old.best(cost)));
                }
            }
            self.rows[v][s as usize] = best;
        }
        Ok(())
    }
}

pub(super) fn solve(d: &Packing, work: &mut Work<'_>) -> Result<Answer, Unknown> {
    let h = d.horizon as usize;
    if h > 96 || d.resources.len() * h > 16384 {
        return Ok(Answer::Pass);
    }
    let effort: usize = d
        .tasks
        .iter()
        .map(|t| h * (2 + t.resources.len() * t.duration as usize))
        .sum();
    let capacity: Vec<_> = d
        .resources
        .iter()
        .flat_map(|r| std::iter::repeat_n(r.capacity as i64, h))
        .collect();
    let mut prices = Prices {
        price: vec![0; capacity.len()],
        load: vec![0; capacity.len()],
        capacity,
        rows: vec![vec![None; h]; d.tasks.len()],
    };
    let f = Forest::build(d);
    let mut starts = vec![0; d.tasks.len()];
    let mut rng = Rng(1);
    let mut order: Vec<_> = (0..f.groups.len()).collect();
    for round in 0..256.min(12_000_000 / (effort + prices.capacity.len())) {
        let mut minimum = 0;
        for i in 0..order.len() {
            order.swap(i, i + rng.pick(f.groups.len() - i));
            let ids = &f.groups[order[i]];
            if round > 0 {
                for &v in ids {
                    for k in slots(d, v, starts[v]) {
                        prices.load[k] -= 1;
                    }
                }
            }
            for &v in ids.iter().rev() {
                prices.update(d, &f, v, &mut rng, work)?;
            }
            let Some(root) = prices.rows[ids[0]][h - 1] else {
                return Ok(Answer::Conflict);
            };
            minimum += root.bound;
            for &v in ids {
                let c = match f.parent[v] {
                    None => root,
                    Some(edge) => prices
                        .lookup(Link { vertex: v, ..edge }, starts[edge.vertex])
                        .unwrap(),
                };
                starts[v] = c.start;
                for k in slots(d, v, c.start) {
                    prices.load[k] += 1;
                }
            }
        }
        work.charge(prices.capacity.len())?;
        let available: i64 = prices
            .price
            .iter()
            .zip(&prices.capacity)
            .map(|(p, c)| p * c)
            .sum();
        if minimum > available {
            return Ok(Answer::Conflict);
        }
        let mut fits = true;
        for s in 0..prices.load.len() {
            let excess = prices.load[s] - prices.capacity[s];
            fits &= excess <= 0;
            prices.price[s] = (prices.price[s] + excess.signum()).max(0);
        }
        if fits {
            return Ok(Answer::Starts(starts));
        }
    }
    Ok(Answer::Pass)
}
