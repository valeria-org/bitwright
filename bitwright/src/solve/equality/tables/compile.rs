//! Merge required equalities, then deduce inverse equalities where a
//! function is forced to be a permutation. A row is onto only if all k
//! distinct outputs are required with the same other argument. On a
//! domain of size k, each output then has exactly one possible input.
//! Capping this iteration early only omits deductions.

use super::search::{Edge, Plan};
use super::{IdMap, IdSet, Input, MAX_SIZE, NONE, Open, Result, Test, Var, Work};

struct Classes(Vec<Var>);
impl Classes {
    fn root(&mut self, mut x: Var) -> Var {
        while self.0[x] != x {
            self.0[x] = self.0[self.0[x]];
            x = self.0[x];
        }
        x
    }

    fn merge(&mut self, x: Var, y: Var) -> bool {
        let (x, y) = (self.root(x), self.root(y));
        self.0[x.max(y)] = x.min(y);
        x != y
    }

    fn simplify(
        &mut self,
        edges: &[Edge],
        k: usize,
        work: &mut Work<'_, '_>,
    ) -> Result<Vec<Vec<Var>>> {
        let mut distinct = Vec::new();
        for _ in 0..16 {
            work.charge(self.0.len() + 5 * edges.len())?;
            for i in 0..self.0.len() {
                self.root(i);
            }
            let mut signatures = IdMap::default();
            let mut groups = IdMap::<_, [usize; MAX_SIZE]>::default();
            let mut duplicates = Vec::new();
            for e in edges {
                let [x, y, z] = [e.x, e.y, e.z].map(|v| self.0[v]);
                if let Some(old) = signatures.insert((e.table, x, y), z) {
                    duplicates.push((old, z));
                }
                if z < k {
                    for (left, p, q) in [(true, x, y), (false, y, x)] {
                        groups.entry((e.table, left, p)).or_insert([NONE; MAX_SIZE])[z] = q;
                    }
                }
            }
            groups.retain(|_, row| !row[..k].contains(&NONE));
            for e in edges {
                let [x, y, z] = [e.x, e.y, e.z].map(|v| self.0[v]);
                if z >= k {
                    continue;
                }
                for (left, p, q) in [(true, x, y), (false, y, x)] {
                    if let Some(row) = groups.get(&(e.table, left, p)) {
                        duplicates.push((q, row[z]));
                    }
                }
            }
            let mut changed = false;
            for (x, y) in duplicates {
                changed |= self.merge(x, y);
            }
            if self.0[..k].iter().enumerate().any(|(i, &r)| r != i) {
                break;
            }
            if !changed {
                work.reserve(2 * k * groups.len())?;
                for (&(op, left, p), row) in &groups {
                    distinct.push(row[..k].to_vec());
                    // When the fixed input is itself a label we also
                    // know which ground row has these different outputs.
                    if p < k {
                        let entries = (0..k)
                            .map(|v| {
                                let key = if left { (op, p, v) } else { (op, v, p) };
                                signatures.get(&key).copied()
                            })
                            .collect::<Option<Vec<_>>>();
                        if let Some(entries) = entries {
                            distinct.push(entries);
                        }
                    }
                }
                break;
            }
        }
        for i in 0..self.0.len() {
            self.root(i);
        }
        Ok(distinct)
    }
}

fn pair(x: Var, y: Var) -> [Var; 2] {
    [x.min(y), x.max(y)]
}

pub(super) fn build(input: Input, work: &mut Work<'_, '_>) -> Result<Plan> {
    let Input {
        size: k,
        terms,
        tables,
        clauses,
    } = input;
    let n = terms.len();
    let mut classes = Classes((0..n).collect());
    let mut residual = Vec::new();
    for clause in clauses {
        if let [Test { x, y, equal: true }] = clause[..] {
            classes.merge(x, y);
        } else {
            residual.push(clause);
        }
    }
    let edges: Vec<_> = terms
        .iter()
        .enumerate()
        .filter_map(|(z, t)| {
            let call = (*t)?;
            let [x, y, w] = call.args;
            (w == NONE).then_some(Edge {
                table: call.table,
                x,
                y: if y == NONE { x } else { y },
                z,
            })
        })
        .collect();
    work.reserve(n + edges.len())?;
    let mut distinct = classes.simplify(&edges, k, work)?;
    let alias = classes.0;
    let contradiction = alias[..k].iter().enumerate().any(|(v, &a)| v != a);
    let mut degree = vec![0usize; n];
    let mut calls = Vec::new();
    for e in edges {
        let [x, y, z] = [e.x, e.y, e.z].map(|v| alias[v]);
        for v in [x, y, z] {
            degree[v] += 1;
        }
        if x >= k || y >= k {
            calls.push(Edge {
                table: e.table,
                x,
                y,
                z,
            });
        }
    }
    calls.sort_unstable();
    calls.dedup();

    // Branch only on cells and heavily used free symbols. Any other
    // unknowns are left free in the final, relaxed witness check.
    let mut order = Vec::new();
    for (i, &term) in terms.iter().enumerate().skip(k) {
        let v = alias[i];
        if v < k {
            continue;
        }
        let rank = if let Some(call) = term {
            if tables[call.table].arity > 2 {
                continue;
            }
            let rank = call
                .args
                .into_iter()
                .filter(|&x| x != NONE)
                .max()
                .ok_or(Open)?;
            if rank >= k {
                continue;
            }
            rank + 1
        } else if degree[v] >= k {
            0
        } else {
            continue;
        };
        let score = if rank == 0 {
            usize::MAX
        } else {
            (k - rank) * 1_000_000
        };
        order.push((v, rank, score, degree[v]));
    }

    let mut different = IdSet::default();
    let mut tests = residual.clone();
    for c in &mut tests {
        for t in &mut *c {
            t.x = alias[t.x];
            t.y = alias[t.y];
        }
        if let [Test { x, y, equal: false }] = c[..] {
            different.insert(pair(x, y));
        }
    }
    if contradiction {
        tests.push(Vec::new());
    }
    let mut cells = Vec::new();
    for t in tables {
        let ground: Vec<_> = t.entries.iter().map(|&v| alias[v]).collect();
        if t.arity == 2 && !different.is_empty() {
            work.charge(2 * k * k * k)?;
            for i in 0..k {
                for row in [true, false] {
                    let entries: Vec<_> = (0..k)
                        .map(|j| ground[if row { i * k + j } else { j * k + i }])
                        .collect();
                    if entries.iter().enumerate().all(|(j, &x)| {
                        entries[..j]
                            .iter()
                            .all(|&y| different.contains(&pair(x, y)))
                    }) {
                        distinct.push(entries);
                    }
                }
            }
        }
        cells.push(ground);
    }
    for row in &mut distinct {
        row.sort_unstable();
    }
    distinct.sort_unstable();
    distinct.dedup();
    let witnesses = super::witness::compile(&terms, &residual, k, work)?;
    Ok(Plan {
        size: k,
        alias,
        calls,
        distinct,
        cells,
        order,
        tests,
        witnesses,
    })
}
