//! Candidate models for real flows with Boolean activation costs.
//! Route each demand on a cheapest path, paying a fixed cost only once.
//! Then try routing the customers of each activated edge together.
//! This is an optional witness search, never an infeasibility test.

use super::{Atom, Number, Work};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap};

struct Edge {
    from: usize,
    to: usize,
    variable: usize,
    bit: Option<usize>,
    unit: i64,
    fixed: i64,
}

struct Flow {
    edges: Vec<Edge>,
    out: Vec<Vec<usize>>,
    source: usize,
    demand: Vec<i64>,
}

fn price(c: Number) -> Option<i64> {
    if c.num < 0 {
        return None;
    }
    let x = c.num.checked_mul(1024)? / c.den;
    (0..=1_000_000_000).contains(&x).then_some(x as i64)
}

impl Flow {
    // Match equalities with unit incidence coefficients, each flow
    // column occurring exactly twice. Rows may have either orientation.
    fn extract(n: usize, width: usize, rows: &[Atom], work: &mut Work<'_>) -> Option<Self> {
        work.charge(n + width + rows.len()).ok()?;
        let mut sides = BTreeMap::new();
        let mut links = vec![None; n];
        let mut cost = vec![0; n + width];
        let mut objective = false;
        for a in rows {
            work.charge(a.row.len() * 12 + 1).ok()?;
            if a.row.len() < 2 {
                continue;
            }
            if let &[(j, c), (k, d)] = &*a.row
                && (j as usize) < n
                && k as usize >= n
                && !a.lower
                && c.num > 0
                && d.num < 0
            {
                links[j as usize] = Some(k as usize);
            } else if a
                .row
                .iter()
                .all(|&(i, c)| (i as usize) < n && c.den == 1 && c.num.unsigned_abs() == 1)
            {
                let key = (&*a.row, a.bound);
                *sides.entry(key).or_insert(0_u8) |= if a.lower { 1 } else { 2 };
            } else if !a.lower && a.row.len() > 2 && a.row.iter().any(|&(i, _)| i as usize >= n) {
                if objective {
                    return None;
                }
                for &(i, c) in &*a.row {
                    cost[i as usize] = price(c)?;
                }
                objective = true;
            }
        }
        let mut incidence = vec![Vec::<(usize, i64)>::new(); n];
        let mut demand = Vec::new();
        if !objective {
            return None;
        }
        for ((row, bound), mask) in sides {
            if mask != 3 {
                continue;
            }
            if bound.den != 1 || bound.num.unsigned_abs() > 1_000_000 {
                return None;
            }
            for &(i, c) in row {
                incidence[i as usize].push((demand.len(), c.num as i64));
            }
            demand.push(bound.num as i64);
        }
        let nodes = demand.len();
        if !(2..=256).contains(&nodes) {
            return None;
        }
        let mut edges = Vec::new();
        let mut neighbours = vec![Vec::new(); nodes];
        for (variable, pair) in incidence.iter().enumerate() {
            if pair.is_empty() {
                continue;
            }
            let &[(a, u), (b, v)] = pair.as_slice() else {
                return None;
            };
            neighbours[a].push((b, -u * v));
            neighbours[b].push((a, -u * v));
            let bit = links[variable];
            let (from, to) = if u > 0 { (a, b) } else { (b, a) };
            edges.push(Edge {
                from,
                to,
                variable,
                bit,
                unit: cost[variable],
                fixed: bit.map_or(0, |j| cost[j]),
            });
        }
        let mut signs = vec![0_i64; nodes];
        let mut pending = vec![0];
        signs[0] = 1;
        while let Some(u) = pending.pop() {
            work.charge(neighbours[u].len()).ok()?;
            for &(v, c) in &neighbours[u] {
                let s = c * signs[u];
                if signs[v] == 0 {
                    signs[v] = s;
                    pending.push(v);
                } else if signs[v] != s {
                    return None;
                }
            }
        }
        if signs.contains(&0) {
            return None;
        }
        if demand
            .iter()
            .zip(&signs)
            .filter(|&(&b, &s)| b * s > 0)
            .count()
            != 1
        {
            for s in &mut signs {
                *s = -*s;
            }
        }
        for (b, &s) in demand.iter_mut().zip(&signs) {
            *b *= -s;
        }
        let source = demand.iter().position(|&b| b < 0)?;
        if demand.iter().filter(|&&b| b < 0).count() != 1 || demand.iter().sum::<i64>() != 0 {
            return None;
        }
        let mut out = vec![Vec::new(); nodes];
        for (i, e) in edges.iter_mut().enumerate() {
            if signs[incidence[e.variable][0].0] < 0 {
                std::mem::swap(&mut e.from, &mut e.to);
            }
            out[e.from].push(i);
        }
        Some(Self {
            edges,
            out,
            source,
            demand,
        })
    }

    fn path(
        &self,
        flow: &[i64],
        goal: usize,
        load: i64,
        work: &mut Work<'_>,
    ) -> Option<Vec<usize>> {
        let nodes = self.out.len();
        work.charge(nodes * 2).ok()?;
        let mut prev = vec![usize::MAX; nodes];
        let mut dist = vec![i64::MAX; nodes];
        let mut queue = BinaryHeap::new();
        queue.push(Reverse((0, self.source)));
        dist[self.source] = 0;
        while let Some(Reverse((d, v))) = queue.pop() {
            if d != dist[v] {
                continue;
            }
            if v == goal {
                break;
            }
            work.charge(self.out[v].len() + 1).ok()?;
            for &i in &self.out[v] {
                let e = &self.edges[i];
                let next = d + e.unit * load + if flow[i] == 0 { e.fixed } else { 0 };
                if next < dist[e.to] {
                    prev[e.to] = i;
                    dist[e.to] = next;
                    queue.push(Reverse((next, e.to)));
                }
            }
        }
        let mut path = Vec::new();
        let mut v = goal;
        while v != self.source {
            let i = prev[v];
            v = self.edges.get(i)?.from;
            path.push(i);
        }
        Some(path)
    }

    // At most 4096 edges, each carrying at most 1,000,000 units
    // with fixed and unit costs bounded by 10^9. The sum fits i64.
    fn score(&self, flow: &[i64]) -> i64 {
        self.edges
            .iter()
            .zip(flow)
            .map(|(e, &x)| x * e.unit + i64::from(x > 0) * e.fixed)
            .sum()
    }

    fn improve(
        &self,
        flow: &mut Vec<i64>,
        routes: &mut [Vec<usize>],
        work: &mut Work<'_>,
    ) -> Option<()> {
        for (i, e) in self.edges.iter().enumerate() {
            if e.fixed == 0 || flow[i] == 0 {
                continue;
            }
            work.charge(4 * flow.len() + routes.len()).ok()?;
            let mut next = flow.clone();
            let mut group = Vec::new();
            for (v, r) in routes.iter().enumerate() {
                work.charge(2 * r.len()).ok()?;
                if let Some(pos) = r.iter().position(|&j| j == i) {
                    group.push((v, pos));
                    for &j in &r[pos..] {
                        next[j] -= self.demand[v];
                    }
                }
            }
            let path = self.path(&next, e.to, flow[i], work)?;
            // Do not create a repeated arc. This also keeps every
            // flow bounded by the total demand, at most 1,000,000.
            let mut used = vec![false; flow.len()];
            for &j in &path {
                used[j] = true;
            }
            if group
                .iter()
                .any(|&(v, pos)| routes[v][..pos].iter().any(|&j| used[j]))
            {
                continue;
            }
            for &j in &path {
                next[j] += flow[i];
            }
            if self.score(&next) < self.score(flow) {
                work.charge(path.len() * group.len()).ok()?;
                for (v, pos) in group {
                    routes[v].truncate(pos);
                    routes[v].extend_from_slice(&path);
                }
                *flow = next;
            }
        }
        Some(())
    }
}

pub(super) fn point(
    n: usize,
    width: usize,
    rows: &[Atom],
    work: &mut Work<'_>,
) -> Option<Vec<Number>> {
    if n > 4096 || !(8..=2048).contains(&width) || rows.len() > 4096 {
        return None;
    }
    let g = Flow::extract(n, width, rows, work)?;
    let mut order: Vec<_> = (0..g.demand.len()).filter(|&v| g.demand[v] > 0).collect();
    order.sort_by_key(|&v| Reverse(g.demand[v]));
    let mut seed = 123_u64;
    let mut best = i64::MAX;
    for _ in 0..24 {
        work.charge(g.edges.len() + order.len()).ok()?;
        let mut flow = vec![0; g.edges.len()];
        let mut routes = vec![Vec::new(); g.demand.len()];
        for &v in &order {
            let route = g.path(&flow, v, g.demand[v], work)?;
            for &i in &route {
                flow[i] += g.demand[v];
            }
            routes[v] = route;
        }
        g.improve(&mut flow, &mut routes, work)?;
        let score = g.score(&flow);
        if score < best {
            best = score;
            work.charge(n + width + flow.len()).ok()?;
            let mut values = vec![Number::ZERO; n + width];
            for (e, x) in g.edges.iter().zip(flow) {
                values[e.variable] = Number::integer(i128::from(x));
                if x != 0
                    && let Some(j) = e.bit
                {
                    values[j] = Number::ONE;
                }
            }
            let mut valid = true;
            for a in rows {
                work.charge(a.row.len() + 1).ok()?;
                if !a.holds(&values).ok()? {
                    valid = false;
                    break;
                }
            }
            if valid {
                return Some(values);
            }
        }
        for i in 1..order.len() {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            order.swap(i, seed as usize % (i + 1));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(terms: &[(u32, i128)], lower: bool, rhs: i128) -> Atom {
        Atom {
            row: terms
                .iter()
                .map(|&(i, c)| (i, Number::integer(c)))
                .collect(),
            lower,
            strict: false,
            bound: Number::integer(rhs),
        }
    }
    fn triangle(mask: u32) -> Vec<Atom> {
        // Supply three units, consume one en route and two at
        // the destination. The direct link is expensive.
        let mut rows = Vec::new();
        for (i, (a, b, k)) in [(1, 2, 3), (1, 3, 1), (2, 3, 2)].into_iter().enumerate() {
            let s = if mask & (1 << i) == 0 { 1 } else { -1 };
            let t = if i == 1 { -s } else { s };
            for lower in [true, false] {
                rows.push(row(&[(a, s), (b, t)], lower, k * s));
            }
        }
        for i in 1..=3 {
            rows.push(row(&[(i, 1)], true, 0));
            rows.push(row(&[(i, 1), (i + 3, -3)], false, 0));
        }
        rows.push(row(
            &[(1, 1), (2, 10), (3, 1), (4, 1), (5, 1), (6, 1)],
            false,
            7,
        ));
        rows
    }

    #[test]
    fn conservation_rows_can_be_independently_reversed() {
        for mask in 0..8 {
            let mut rows = triangle(mask);
            let attempt = |rows: &[Atom]| point(4, 8, rows, &mut Work::new(1_000_000, None));
            let x = attempt(&rows).unwrap();
            assert!(rows.iter().all(|a| a.holds(&x).unwrap()));
            assert_eq!(x[1..7], [3, 0, 2, 1, 0, 1].map(Number::integer));
            // An unmodelled bound can invalidate even the cheapest path.
            rows.push(row(&[(1, 1)], false, 2));
            assert!(attempt(&rows).is_none());
        }
    }

    #[test]
    fn resource_limits_and_unusable_costs_leave_the_problem_open() {
        let mut rows = triangle(0);
        assert!(point(4, 8, &rows, &mut Work::new(1, None)).is_none());
        assert_eq!(price(Number::new(-1, 8192)), None);
        assert_eq!(price(Number::integer(i128::MAX)), None);
        assert_eq!(price(Number::new(3, 2)), Some(1536));
        rows.push(row(&[(1, 1), (2, -1)], true, 0));
        rows.push(row(&[(1, 1), (2, -1)], false, 0));
        assert!(Flow::extract(4, 8, &rows, &mut Work::new(100_000, None)).is_none());
    }
}
