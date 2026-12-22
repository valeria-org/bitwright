//! Translate integer differences to finite domains with exclusions.
use super::{Edge, Problem, ResultOfCheck, Unknown, Work};
use crate::solve::domains::{Cost, Cuts, Decision, Table, mask};

struct Domains {
    ids: Vec<usize>,
    lo: Vec<i128>,
    table: Table,
}

impl Domains {
    fn read(p: &Problem, first: &[i128], work: &mut Work<'_>) -> Result<Option<Self>, Unknown> {
        if first.len() > 4096 || p.choices.is_empty() || p.fixed.is_empty() {
            return Ok(None);
        }
        let mut active = vec![false; first.len()];
        for clause in &p.choices {
            work.step()?;
            let &[a, b] = &**clause else { return Ok(None) };
            if a.to != b.from || b.to != a.from || a.bound + b.bound != -2 || a.from == a.to {
                return Ok(None);
            }
            active[a.from as usize] = true;
            active[a.to as usize] = true;
        }
        let ids: Vec<_> = (0..active.len()).filter(|&i| active[i]).collect();
        let n = ids.len();
        if n > 128 {
            return Ok(None);
        }
        let bounds = p.windows(first, work)?;
        let mut index = vec![None; first.len()];
        let mut lo = vec![];
        let mut values = vec![];
        for (i, &v) in ids.iter().enumerate() {
            let (Some(a), Some(b)) = bounds[v] else {
                return Ok(None);
            };
            if b - a >= 128 {
                return Ok(None);
            }
            index[v] = Some(i);
            lo.push(a);
            values.push(mask((b - a + 1) as usize));
        }
        let mut cuts = vec![vec![Cuts::default(); n]; n];
        let offset = |e: Edge| {
            let i = index[e.from as usize]?;
            let j = index[e.to as usize]?;
            Some((i, j, e.bound + 1 + lo[i] - lo[j]))
        };
        let mut forbid = |i: usize, j: usize, d: i128| {
            cuts[i][j].exclude(d);
            cuts[j][i].exclude(-d);
        };
        for clause in &p.choices {
            work.step()?;
            let (i, j, d) = offset(clause[0]).unwrap();
            forbid(i, j, d);
        }
        // Fixed edges to other vertices have already contributed bounds.
        // Dropping any remaining restrictions only relaxes the problem.
        for &e in &p.fixed {
            if let Some((i, j, d)) = offset(e) {
                work.charge(255)?;
                for off in d.max(-127)..=127 {
                    forbid(i, j, off);
                }
            }
        }
        Ok(Some(Self {
            ids,
            lo,
            table: Table { values, cuts },
        }))
    }

    fn candidate(&self, p: &Problem, first: &[i128], values: &[u128]) -> Option<ResultOfCheck> {
        let mut m = first.to_vec();
        for (i, &v) in self.ids.iter().enumerate() {
            m[v] = self.lo[i] + i128::from(values[i].trailing_zeros());
        }
        p.checked(m).map(ResultOfCheck::Model)
    }

    fn search(
        &self,
        p: &Problem,
        first: &[i128],
        work: &mut Work<'_>,
        max_conflicts: u64,
    ) -> Result<Option<ResultOfCheck>, Unknown> {
        let answer = self.table.search(
            |cost| match cost {
                Cost::Check(n) => work.charge(n),
                Cost::Conflict => {
                    if work.conflicts >= max_conflicts {
                        return Err(work.budget());
                    }
                    work.conflicts += 1;
                    Ok(())
                }
            },
            |values| self.candidate(p, first, values),
        )?;
        Ok(answer.map(|a| match a {
            Decision::Infeasible => p.all(),
            Decision::Witness(model) => model,
        }))
    }
}

pub(super) fn trial(
    p: &Problem,
    first: &[i128],
    work: &mut Work<'_>,
    max_conflicts: u64,
) -> Result<Option<ResultOfCheck>, Unknown> {
    let Some(d) = Domains::read(p, first, work)? else {
        return Ok(None);
    };
    d.search(p, first, work, max_conflicts)
}

#[cfg(test)]
mod tests {
    use super::super::graph;
    use super::*;
    use crate::testutil::Rng as TestRng;

    fn edge(from: usize, to: usize, bound: i128) -> Edge {
        Edge {
            from: from as u32,
            to: to as u32,
            bound,
        }
    }

    fn work() -> Work<'static> {
        Work {
            conflicts: 0,
            propagations: 0,
            limit: 10_000_000,
            deadline: None,
        }
    }

    #[test]
    fn exclusions_and_shifted_permutations_agree_with_enumeration() {
        let mut rng = TestRng(702867);
        let mut outcomes = [0; 2];
        let mut by_sum = 0;
        for _ in 0..1600 {
            let n = 2 + rng.below(5) as usize;
            let mut fixed = Vec::new();
            let mut choices = Vec::new();
            let lo: Vec<_> = (0..=n).map(|_| rng.below(51) as i128 - 25).collect();
            for (i, &l) in lo.iter().enumerate().skip(1) {
                fixed.extend([edge(0, i, l + n as i128 - 1), edge(i, 0, -l)]);
            }
            // Translate each domain independently. Exclude equal ranks
            // and some other rank differences, sometimes modulo n.
            let shifts: Vec<_> = (0..=n).map(|_| rng.below(n as u64) as i128).collect();
            let mut exclude = |i: usize, j: usize, d: i128| {
                let offset = d + lo[j] - lo[i];
                choices
                    .push(vec![edge(i, j, offset - 1), edge(j, i, -offset - 1)].into_boxed_slice());
            };
            let modular = rng.chance(1, 2);
            for i in 1..=n {
                for j in i + 1..=n {
                    exclude(i, j, 0);
                    if modular {
                        let d = (shifts[i] - shifts[j]).rem_euclid(n as i128);
                        for delta in [d, -d, n as i128 - d, d - n as i128] {
                            exclude(i, j, delta);
                        }
                    } else if rng.chance(1, 2) {
                        exclude(i, j, rng.below((2 * n + 1) as u64) as i128 - n as i128);
                    }
                }
            }
            let p = Problem {
                roots: choices.len() + fixed.len(),
                fixed,
                choices,
                source: vec![],
            };
            let ResultOfCheck::Model(first) = graph::check(n + 1, &p.fixed, &mut work()).unwrap()
            else {
                panic!()
            };
            let d = Domains::read(&p, &first, &mut work()).unwrap().unwrap();
            let mut m = vec![0; n + 1];
            let feasible = permutations(&p, &lo, &mut m, 1, mask(n));
            if d.table.permutations(&mut |_| Ok::<_, ()>(())).unwrap() {
                by_sum += 1;
                assert!(!feasible);
            }
            match d.search(&p, &first, &mut work(), 10_000).unwrap().unwrap() {
                ResultOfCheck::Model(m) => assert!(feasible && p.checked(m).is_some()),
                ResultOfCheck::Conflict(_) => assert!(!feasible),
            }
            outcomes[feasible as usize] += 1;
        }
        assert!(by_sum > 50 && outcomes.into_iter().all(|n| n > 200));
    }

    fn permutations(p: &Problem, lo: &[i128], m: &mut [i128], i: usize, mut rest: u128) -> bool {
        if i == m.len() {
            return p.choices.iter().all(|c| c.iter().any(|e| e.holds(m)));
        }
        while rest != 0 {
            let x = rest.trailing_zeros();
            rest &= rest - 1;
            m[i] = lo[i] + i128::from(x);
            let mut next = mask(m.len() - 1);
            for j in 1..=i {
                next &= !(1 << (m[j] - lo[j]));
            }
            if permutations(p, lo, m, i + 1, next) {
                return true;
            }
        }
        false
    }
}
