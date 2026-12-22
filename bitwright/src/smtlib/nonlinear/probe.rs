//! Try small integer witnesses on acyclic sums and products. A coordinate
//! change only needs a forward evaluation of the definitions. Raise the
//! weight of unsatisfied comparisons after each sweep. This search cannot
//! prove infeasibility and its result is replayed on the original formula.

use super::{Atom, Definition, Expr, IdSet, Literal, Number, Plan, Problem, Work, bounds::Bounds};
use crate::solve::domains::Rng;

enum Op {
    Add(u32, u32),
    Mul(u32, u32),
}
struct Test {
    x: u32,
    y: u32,
    min: i64,
}

impl Test {
    fn new(a: &Atom) -> Option<Self> {
        let (x, y) = match *a.row {
            [(x, Number::ONE)] => (x, 0),
            [(x, Number::ONE), (y, Number::MINUS_ONE)] => (x, y),
            _ => return None,
        };
        let n = i64::try_from(a.bound.num).ok()?;
        if a.lower {
            Some(Self { x, y, min: n })
        } else {
            Some(Self {
                x: y,
                y: x,
                min: n.checked_neg()?,
            })
        }
    }

    fn cost(&self, inputs: &[i64]) -> u64 {
        let d = inputs[self.x as usize].saturating_sub(inputs[self.y as usize]);
        self.min.saturating_sub(d).clamp(0, 1024) as u64
    }
}

struct Program {
    ops: Vec<(usize, Op)>,
    inputs: Vec<usize>,
    clauses: Vec<Vec<Test>>,
    effort: usize,
}

impl Program {
    fn new(p: &Problem<'_>, roots: &[Expr], plan: &Plan, work: &mut Work<'_>) -> Option<Self> {
        let mut ops = Vec::new();
        let mut inputs = Vec::new();
        for (i, d) in plan {
            let op = match d {
                Definition::Input => {
                    inputs.push(*i);
                    continue;
                }
                Definition::Sum(f) if f.offset == Number::ZERO => match *f.row {
                    [(a, Number::ONE)] => Op::Add(a, 0),
                    [(a, Number::ONE), (b, Number::ONE)] => Op::Add(a, b),
                    _ => return None,
                },
                Definition::Product(k) => Op::Mul(k.0.variable()? as u32, k.1.variable()? as u32),
                _ => return None,
            };
            ops.push((*i, op));
        }
        if inputs.len() < 3 || ops.len() < inputs.len() {
            return None;
        }
        let mut todo: Vec<_> = roots.iter().map(|e| Literal(e.index(), true)).collect();
        let mut seen = IdSet::default();
        let mut clauses = Vec::new();
        let mut effort = plan.len();
        while let Some(l) = todo.pop() {
            work.step().ok()?;
            if !seen.insert(u64::from(l.0) * 2 + u64::from(l.1)) {
                continue;
            }
            if p.equation(l).is_some() {
                continue;
            }
            if let Some(kids) = p.split(l, true) {
                todo.extend(kids);
                continue;
            }
            let mut arm = vec![l];
            let mut tests = Vec::new();
            while let Some(lit) = arm.pop() {
                work.step().ok()?;
                if let Some(pair) = p.split(lit, false) {
                    if arm.len() + tests.len() >= 64 {
                        return None;
                    }
                    arm.extend(pair);
                } else if let Some(a) = p.bound(lit) {
                    tests.push(Test::new(&a)?);
                }
            }
            if !tests.is_empty() {
                effort += tests.len();
                clauses.push(tests);
            }
        }
        Some(Self {
            ops,
            inputs,
            clauses,
            effort,
        })
    }

    fn score(&self, v: &mut [i64], weights: &[u64], work: &mut Work<'_>) -> Option<u64> {
        work.charge(self.effort).ok()?;
        for &(i, ref op) in &self.ops {
            v[i] = match *op {
                Op::Add(a, b) => v[a as usize].checked_add(v[b as usize])?,
                Op::Mul(a, b) => v[a as usize].checked_mul(v[b as usize])?,
            }
        }
        let mut score = 0;
        for (c, &w) in self.clauses.iter().zip(weights) {
            score += w * c.iter().map(|t| t.cost(v)).min()?;
        }
        Some(score)
    }

    fn search(mut self, bounds: &[Bounds], work: &mut Work<'_>) -> Option<Vec<Number>> {
        let mut rng = Rng(0);
        let mut v = vec![0; bounds.len()];
        let mut weights = vec![1u64; self.clauses.len()];
        let mut room = (72_000_000 / self.effort).min(65536);
        for restart in 0..24 {
            weights.fill(1);
            let density = [20, 50, 80, 10, 35, 65, 90, 5][restart % 8];
            let choice = |i: usize, k: i64| {
                let s = bounds[i].trial(2);
                // Bias each restart toward small magnitudes and the endpoints.
                let base = 0i128.clamp(s.lo, s.hi);
                let x = if s.hi <= 0 {
                    base.saturating_sub(i128::from(k))
                } else {
                    base.saturating_add(i128::from(k))
                };
                i64::try_from(x.clamp(s.lo, s.hi)).ok()
            };
            for &i in &self.inputs {
                v[i] = choice(i, i64::from(rng.pick(100) < density))?;
            }
            let mut best = self.score(&mut v, &weights, work)?;
            for _ in 0..48 {
                for j in (1..self.inputs.len()).rev() {
                    self.inputs.swap(j, rng.pick(j + 1));
                }
                for &i in &self.inputs {
                    if best == 0 {
                        // A rejected change may have left temporary values
                        // in computed columns. Rebuild before returning.
                        self.score(&mut v, &weights, work)?;
                        return Some(
                            v.into_iter()
                                .map(|n| Number::integer(i128::from(n)))
                                .collect(),
                        );
                    }
                    if room == 0 {
                        return None;
                    }
                    room -= 1;
                    let old = v[i];
                    let low = choice(i, 0)?;
                    let step = if restart >= 8 && rng.pick(3) == 0 {
                        2
                    } else {
                        1
                    };
                    v[i] = choice(
                        i,
                        if old == low {
                            step
                        } else if restart >= 8 && rng.pick(4) == 0 {
                            if old == choice(i, 1)? { 2 } else { 1 }
                        } else {
                            0
                        },
                    )?;
                    if old == v[i] {
                        continue;
                    }
                    let score = self.score(&mut v, &weights, work)?;
                    if score < best || score == best && rng.pick(5) == 0 {
                        best = score;
                    } else {
                        v[i] = old;
                    }
                }
                best = self.score(&mut v, &weights, work)?;
                for (clause, w) in self.clauses.iter().zip(&mut weights) {
                    let cost = clause.iter().map(|t| t.cost(&v)).min()?;
                    if cost > 0 {
                        *w += 2;
                        best += 2 * cost;
                    }
                }
            }
        }
        None
    }
}
pub(super) fn attempt(
    p: &Problem<'_>,
    roots: &[Expr],
    plan: &Plan,
    bounds: &[Bounds],
    work: &mut Work<'_>,
) -> Option<Vec<Number>> {
    Program::new(p, roots, plan, work)?.search(bounds, work)
}
