//! Short conflicts for sparse difference graphs. Every selected edge
//! u -> v with weight w requires value(v) - value(u) <= w. Summing
//! around a cycle cancels every variable. A negative total therefore
//! forbids selecting all its edges together.

use super::{Edge, Lit, Unknown, Work, sat};
use std::collections::HashMap;

/// Opposite bounds of weights d and -d fixed at SAT level zero imply
/// an exact difference. Name every member of such a component by its
/// representative and the offset from that representative. This does
/// not change the actual model or eliminate any graph variables.
fn representatives(
    edges: &[Option<Edge>],
    units: &[Lit],
    n: usize,
    work: &mut Work<'_>,
) -> Result<Vec<(usize, i128)>, Unknown> {
    let mut fixed = HashMap::<(u32, u32), i128>::new();
    for &l in units {
        if let Some(e) = edges[l.0 as usize] {
            let b = fixed.entry((e.from, e.to)).or_insert(e.bound);
            *b = (*b).min(e.bound);
        }
    }
    let mut paths = vec![Vec::<(usize, i128)>::new(); n];
    for &l in units {
        if let Some(e) = edges[l.0 as usize]
            && let Some(opposite) = e.bound.checked_neg()
            && fixed.get(&(e.to, e.from)) == Some(&opposite)
        {
            paths[e.from as usize].push((e.to as usize, e.bound));
        }
    }
    let mut repr = vec![(usize::MAX, 0i128); n];
    let mut stack = Vec::new();
    for i in 0..n {
        if repr[i].0 != usize::MAX {
            continue;
        }
        repr[i] = (i, 0);
        stack.push(i);
        while let Some(v) = stack.pop() {
            work.charge(paths[v].len() + 1)?;
            let d = repr[v].1;
            for &(u, w) in &paths[v] {
                if repr[u].0 == usize::MAX
                    && let Some(x) = d.checked_add(w)
                {
                    repr[u] = (i, x);
                    stack.push(u);
                }
            }
        }
    }
    Ok(repr)
}

pub(super) fn seed(
    sat: &mut sat::Solver,
    edges: &[Option<Edge>],
    n: usize,
    work: &mut Work<'_>,
) -> Result<(), Unknown> {
    let p0 = sat.propagations;
    let left = work.limit.saturating_sub(work.propagations);
    if (edges.len() + n) as u64 > left / 16 {
        return Ok(());
    }
    let Some(units) = sat.root_units(p0.saturating_add(left / 8)) else {
        return work.charge((sat.propagations - p0) as usize);
    };
    work.charge(edges.len() + units.len())?;
    let repr = representatives(edges, units, n, work)?;
    work.charge((sat.propagations - p0) as usize)?;
    let mut out = vec![Vec::<(usize, i128, Lit)>::new(); n];
    let mut index = HashMap::<(usize, usize), Vec<(i128, Lit)>>::new();
    for (i, &edge) in edges.iter().enumerate() {
        let Some(e) = edge else { continue };
        let l = Lit(i as u32);
        let (a, x) = repr[e.from as usize];
        let (b, y) = repr[e.to as usize];
        let Some(w) = e.bound.checked_add(x).and_then(|t| t.checked_sub(y)) else {
            continue;
        };
        if a == b {
            if w < 0 {
                sat.add_clause(&[!l]);
            }
        } else {
            index.entry((a, b)).or_default().push((w, l));
            out[a].push((b, w, l));
        }
    }
    // Visit each pair or triangle in just one orientation. Charge for
    // all neighbor visits, including pairs that cannot form a cycle.
    let mut visits = (left / 8).min(1_000_000);
    let mut left = visits.min(200_000).min(12 * edges.len() as u64);
    for (a, row) in out.iter().enumerate() {
        for &(b, d, l) in row {
            if a < b
                && let Some(back) = index.get(&(b, a))
            {
                if back.len() as u64 > left {
                    return Ok(());
                }
                work.charge(back.len())?;
                left -= back.len() as u64;
                for &(e, m) in back {
                    if l.var() != m.var() && d.checked_add(e).is_some_and(|x| x < 0) {
                        sat.add_clause(&[!l, !m]);
                    }
                }
            } else if a > b {
                if out[b].len() as u64 > visits {
                    return Ok(());
                }
                work.charge(out[b].len())?;
                visits -= out[b].len() as u64;
                for &(c, e, m) in &out[b] {
                    if c >= a {
                        continue;
                    }
                    if left == 0 {
                        return Ok(());
                    }
                    left -= 1;
                    if let Some(back) = index.get(&(c, a)) {
                        if back.len() as u64 > left {
                            return Ok(());
                        }
                        work.charge(back.len())?;
                        left -= back.len() as u64;
                        for &(f, r) in back {
                            if d.checked_add(e)
                                .and_then(|x| x.checked_add(f))
                                .is_some_and(|x| x < 0)
                            {
                                sat.add_clause(&[!l, !m, !r]);
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;

    #[test]
    fn short_cycle_clauses_preserve_known_potentials() {
        let mut rng = Rng(9087763);
        for _ in 0..400 {
            let mut sat = sat::Solver::new();
            let mut edges = Vec::new();
            let mut witness = Vec::new();
            let n = 4 + rng.below(12) as usize;
            let x: Vec<_> = (0..n).map(|_| rng.below(50) as i128 - 25).collect();
            for a in 0..n / 2 {
                let b = a + 1;
                let bound = x[b] - x[a];
                for (u, v, w) in [(a, b, bound), (b, a, -bound)] {
                    let lit = Lit::pos(sat.new_var());
                    let e = Edge {
                        from: u as u32,
                        to: v as u32,
                        bound: w,
                    };
                    edges.extend([Some(e), Some(e.opposite())]);
                    assert!(sat.add_clause(&[lit]));
                }
            }
            for _ in 0..5 * n {
                let a = rng.below(n as u64) as u32;
                let b = rng.below(n as u64) as u32;
                let e = Edge {
                    from: a,
                    to: b,
                    bound: rng.below(71) as i128 - 35,
                };
                let lit = Lit::new(sat.new_var(), e.holds(&x));
                edges.push(Some(e));
                edges.push(rng.chance(2, 3).then(|| e.opposite()));
                witness.push(lit);
            }
            seed(&mut sat, &edges, n, &mut Work::new(u64::MAX, None)).unwrap();
            for l in witness {
                assert!(sat.add_clause(&[l]));
            }
            assert!(matches!(sat.solve(500), sat::Answer::Sat(_)));
        }
    }

    #[test]
    fn offsets_can_make_a_three_edge_cycle_negative() {
        let mut sat = sat::Solver::new();
        let mut edges = Vec::new();
        let mut literals = Vec::new();
        // x1 = x0 + 5. The three optional edges sum to 4
        // along a path from x0 to x1, contradicting the offset.
        for (from, to, bound) in [(0, 1, 5), (1, 0, -5), (0, 2, 2), (2, 3, 3), (3, 1, -1)] {
            let e = Edge { from, to, bound };
            literals.push(Lit::pos(sat.new_var()));
            edges.extend([Some(e), None]);
        }
        for &l in &literals[..2] {
            assert!(sat.add_clause(&[l]));
        }
        seed(&mut sat, &edges, 4, &mut Work::new(u64::MAX, None)).unwrap();
        for &l in &literals[2..] {
            sat.add_clause(&[l]);
        }
        assert_eq!(sat.solve(500), sat::Answer::Unsat);
    }
}
