//! Feasibility of a conjunction of integer differences. Distances from
//! a virtual zero-cost source initially give every vertex value 0.
//! Lowering a violated upper bound preserves an upper bound on shortest
//! distances. At a fixed point all differences hold. A negative cycle
//! gives a conflict because its inequalities sum to 0 <= a negative number.

use super::Edge;
use crate::prove::Unknown;
use std::collections::VecDeque;

pub(super) enum ResultOfCheck {
    Model(Vec<i128>),
    /// Indices of the edges around a verified negative cycle.
    Conflict(Vec<usize>),
}

pub(super) use super::Work;

pub(super) fn check(
    n: usize,
    edges: &[Edge],
    work: &mut Work<'_>,
) -> Result<ResultOfCheck, Unknown> {
    let mut out = vec![Vec::new(); n];
    for (i, e) in edges.iter().enumerate() {
        work.step()?;
        out[e.from as usize].push(i);
    }
    // Start in reverse postorder. On an acyclic graph even a long chain
    // then takes one pass regardless of the declaration order.
    let mut seen = vec![false; n];
    let mut stack = Vec::new();
    let mut queue = VecDeque::new();
    for start in 0..n {
        if seen[start] {
            continue;
        }
        seen[start] = true;
        stack.push((start, 0));
        while let Some((v, i)) = stack.pop() {
            work.step()?;
            if let Some(&j) = out[v].get(i) {
                stack.push((v, i + 1));
                let next = edges[j].to as usize;
                if !seen[next] {
                    seen[next] = true;
                    stack.push((next, 0));
                }
            } else {
                queue.push_front(v);
            }
        }
    }

    let mut queued = seen;
    let mut distance = vec![0i128; n];
    let mut parent = vec![None::<usize>; n];
    let mut depth = vec![0; n];
    while let Some(v) = queue.pop_front() {
        work.step()?;
        queued[v] = false;
        // A short negative cycle through a vertex with many outgoing
        // edges can otherwise scan those edges thousands of times.
        // Probe for a return to this vertex before scanning, spending
        // at most one step per 32 outgoing edges. Still require the
        // same exact negative-weight certificate as the depth check.
        if depth[v] > 1 && out[v].len() >= 128 {
            let mut u = v;
            for _ in 0..(out[v].len() / 32).min(64) {
                work.step()?;
                let Some(i) = parent[u] else { break };
                u = edges[i].from as usize;
                if u == v {
                    if let Some(cycle) = negative_cycle(v, &parent, edges, work)? {
                        return Ok(ResultOfCheck::Conflict(cycle));
                    }
                    break;
                }
            }
        }
        for &i in &out[v] {
            work.step()?;
            let e = edges[i];
            let u = e.to as usize;
            let bound = distance[v]
                .checked_add(e.bound)
                .ok_or_else(super::overflow)?;
            if distance[u] <= bound {
                continue;
            }
            distance[u] = bound;
            parent[u] = Some(i);
            depth[u] = depth[v] + 1;
            // Depth only triggers the check. Never learn a clause from
            // that count alone: predecessors might have changed.
            if depth[u] >= n {
                if let Some(cycle) = negative_cycle(u, &parent, edges, work)? {
                    return Ok(ResultOfCheck::Conflict(cycle));
                }
                depth[u] = 0;
            }
            if !queued[u] {
                queue.push_back(u);
                queued[u] = true;
            }
        }
    }
    // Vertex 0 is the integer zero. A common shift preserves every edge.
    let origin = distance[0];
    for d in &mut distance {
        *d = d.checked_sub(origin).ok_or_else(super::overflow)?;
    }
    Ok(ResultOfCheck::Model(distance))
}

fn negative_cycle(
    mut v: usize,
    parent: &[Option<usize>],
    edges: &[Edge],
    work: &mut Work<'_>,
) -> Result<Option<Vec<usize>>, Unknown> {
    let mut visited = vec![usize::MAX; parent.len()];
    let mut chain = Vec::new();
    while visited[v] == usize::MAX {
        work.step()?;
        let Some(i) = parent[v] else {
            return Ok(None);
        };
        visited[v] = chain.len();
        chain.push(i);
        v = edges[i].from as usize;
    }
    let cycle = &chain[visited[v]..];
    // At most one edge per vertex, with each weight at most 2^88.
    let weight: i128 = cycle.iter().map(|&i| edges[i].bound).sum();
    Ok((weight < 0).then(|| cycle.to_vec()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    fn work(limit: u64) -> Work<'static> {
        Work::new(limit, None)
    }

    #[test]
    fn distances_and_conflicts_agree_with_all_pairs_closure() {
        let mut rng = Rng(37015);
        let mut cases = [0; 2];
        for _ in 0..5000 {
            let n = 1 + rng.below(11) as usize;
            let mut edges = Vec::new();
            let mut paths = vec![vec![None; n]; n];
            for (i, p) in paths.iter_mut().enumerate() {
                p[i] = Some(0);
            }
            for _ in 0..rng.below(n as u64 * 4) {
                let from = rng.below(n as u64) as u32;
                let to = rng.below(n as u64) as u32;
                let bound = rng.below(35) as i128 - 13;
                let d = &mut paths[from as usize][to as usize];
                *d = Some(d.unwrap_or(bound).min(bound));
                edges.push(Edge { from, to, bound });
            }
            for k in 0..n {
                for i in 0..n {
                    for j in 0..n {
                        if let (Some(a), Some(b)) = (paths[i][k], paths[k][j]) {
                            paths[i][j] = Some(paths[i][j].unwrap_or(a + b).min(a + b));
                        }
                    }
                }
            }
            let conflict = (0..n).any(|i| paths[i][i].unwrap() < 0);
            cases[conflict as usize] += 1;
            match check(n, &edges, &mut work(100000)).unwrap() {
                ResultOfCheck::Model(m) => {
                    assert!(!conflict);
                    assert_eq!(m[0], 0);
                    assert!(
                        edges
                            .iter()
                            .all(|e| m[e.to as usize] <= m[e.from as usize] + e.bound)
                    );
                }
                ResultOfCheck::Conflict(cycle) => {
                    assert!(conflict);
                    let mut sum = 0;
                    let first = edges[cycle[0]].to;
                    let mut v = first;
                    for i in cycle {
                        assert_eq!(edges[i].to, v);
                        v = edges[i].from;
                        sum += edges[i].bound;
                    }
                    assert_eq!(v, first);
                    assert!(sum < 0);
                }
            }
        }
        assert!(cases.into_iter().all(|n| n > 1000));
    }

    #[test]
    fn short_cycle_through_a_busy_vertex() {
        let n = 4096;
        let mut edges: Vec<_> = (7..14)
            .map(|from| Edge {
                from,
                to: from + 1,
                bound: 0,
            })
            .collect();
        edges.push(Edge {
            from: 14,
            to: 7,
            bound: -1,
        });
        edges.extend((16..n).map(|to| Edge {
            from: 7,
            to,
            bound: 2,
        }));
        let solve = |es: &[Edge]| check(n as usize, es, &mut work(12 * n as u64)).unwrap();
        let ResultOfCheck::Conflict(cycle) = solve(&edges) else {
            panic!()
        };
        assert_eq!(cycle.len(), 8);
        let mut v = edges[cycle[0]].to;
        let mut sum = 0;
        for &i in &cycle {
            assert_eq!(v, edges[i].to);
            v = edges[i].from;
            sum += edges[i].bound;
        }
        assert_eq!(v, edges[cycle[0]].to);
        assert_eq!(sum, -1);

        edges[7].bound = 0;
        let ResultOfCheck::Model(m) = solve(&edges) else {
            panic!()
        };
        assert!(
            edges
                .iter()
                .all(|e| m[e.to as usize] <= m[e.from as usize] + e.bound)
        );
    }

    #[test]
    fn long_reverse_chain_is_linear_and_interruptible() {
        let n = 50000;
        let edges: Vec<_> = (1..n)
            .map(|from| Edge {
                from,
                to: from - 1,
                bound: -(1i128 << 87),
            })
            .collect();
        let ResultOfCheck::Model(m) = check(n as usize, &edges, &mut work(8 * n as u64)).unwrap()
        else {
            panic!()
        };
        assert_eq!(m[n as usize - 1], (n as i128 - 1) << 87);
        assert!(matches!(
            check(n as usize, &edges, &mut work(10)),
            Err(Unknown::Budget {
                propagations: 10,
                ..
            })
        ));
    }
}
