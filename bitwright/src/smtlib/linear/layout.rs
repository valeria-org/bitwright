//! Assign a variable only when every alternative of a local clause
//! forces a value for it. Other tests, including any guards on these
//! alternatives, remain in the formula and are checked at their last
//! assignment. Enumerating this superset loses no models.

use super::{Atom, Clause, Test, Work, terms, variables};

struct Definition {
    column: usize,
    equations: Vec<Atom>,
}

impl Definition {
    fn ready(&self, assigned: &[usize]) -> bool {
        self.equations
            .iter()
            .all(|a| terms(a).all(|(v, _)| v == self.column || assigned[v] != usize::MAX))
    }

    /// The caller enumerates each equation, so a nonintegral value
    /// rejects just that alternative. Arithmetic overflow abandons the
    /// entire plan, including all partial proofs of infeasibility.
    fn apply(&self, i: usize, values: &mut [i128]) -> Option<bool> {
        let a = &self.equations[i];
        let mut rhs = a.bound.num;
        let mut divisor = 0;
        for (v, c) in terms(a) {
            if v == self.column {
                divisor = c;
            } else {
                rhs = rhs.checked_sub(c.checked_mul(values[v])?)?;
            }
        }
        if rhs.checked_rem(divisor)? != 0 {
            return Some(false);
        }
        values[self.column] = rhs.checked_div(divisor)?;
        Some(true)
    }
}

fn definitions(group: &[Clause], work: &mut Work<'_>) -> Option<Vec<Definition>> {
    let mut defs = Vec::new();
    for clause in group {
        for t in &clause[0] {
            if !t.equality {
                continue;
            }
            for (v, _) in terms(&t.atom) {
                let mut equations = Vec::new();
                'branch: for branch in clause {
                    for eq in branch {
                        work.charge(eq.atom.row.len()).ok()?;
                        if eq.equality && terms(&eq.atom).any(|p| p.0 == v) {
                            equations.push(eq.atom.clone());
                            continue 'branch;
                        }
                    }
                    break;
                }
                if equations.len() == clause.len() {
                    defs.push(Definition {
                        column: v,
                        equations,
                    });
                }
            }
        }
    }
    Some(defs)
}

fn total(row: &[(usize, i128)], values: &[i128]) -> Option<i128> {
    row.iter()
        .try_fold(0i128, |s, &(v, c)| s.checked_add(c.checked_mul(values[v])?))
}

fn accepts(clause: &Clause, values: &[i128], work: &mut Work<'_>) -> Option<bool> {
    'alternative: for branch in clause {
        for t in branch {
            let a = &t.atom;
            work.charge(a.row.len()).ok()?;
            let sum =
                terms(a).try_fold(0i128, |s, (v, c)| s.checked_add(c.checked_mul(values[v])?))?;
            if sum != a.bound.num && (t.equality || (sum > a.bound.num) != a.lower) {
                continue 'alternative;
            }
        }
        return Some(true);
    }
    Some(false)
}

#[derive(Default)]
pub(super) struct Layer {
    defs: Vec<Definition>,
    tests: Vec<Clause>,
    costs: Vec<(usize, i128)>,
    pub(super) choices: usize,
    pub(super) scale: f64,
    /// Only these assigned variables are read by later layers.
    pub(super) live: Vec<usize>,
}

impl Layer {
    /// An inner None rejects this choice. An outer None aborts the plan.
    pub(super) fn apply(
        &self,
        mut choice: usize,
        values: &mut [i128],
        work: &mut Work<'_>,
    ) -> Option<Option<i128>> {
        for d in &self.defs {
            let base = d.equations.len();
            let digit = choice % base;
            choice /= base;
            work.charge(d.equations[digit].row.len()).ok()?;
            if !d.apply(digit, values)? {
                return Some(None);
            }
        }
        for clause in &self.tests {
            if !accepts(clause, values, work)? {
                return Some(None);
            }
        }
        work.charge(self.costs.len() + 1).ok()?;
        Some(Some(total(&self.costs, values)?))
    }
}

pub(super) fn compile(
    group: Vec<Clause>,
    rows: &[Atom],
    used: &mut [bool],
    work: &mut Work<'_>,
) -> Option<Vec<Layer>> {
    let n = used.len();
    let mut member = vec![false; n];
    for v in group.iter().flat_map(variables) {
        member[v] = true;
        used[v] = true;
    }
    // Estimate a contribution's scale from explicit bounds. Only
    // the order of the greedy model search uses this estimate.
    let mut widths = vec![0.0f64; n];
    for c in &group {
        if c.len() == 1 && c[0].len() == 1 {
            let a = &c[0][0].atom;
            if a.row.len() == 1 {
                let v = a.row[0].0 as usize;
                widths[v] = widths[v].max((a.bound.num as f64).abs());
            }
        }
    }
    let mut need = vec![rows.len() - 1; n];
    let mut last = vec![0; n];
    let mut assigned = vec![usize::MAX; n];
    let mut plan = Vec::new();
    for (i, row) in rows.iter().enumerate() {
        let mut layer = Layer {
            choices: 1,
            scale: 1.0,
            ..Default::default()
        };
        for (v, c) in terms(row).filter(|&(v, _)| member[v]) {
            layer
                .costs
                .push((v, if row.lower { c.checked_neg()? } else { c }));
            layer.scale = layer.scale.max(widths[v] * (c as f64).abs());
            need[v] = need[v].min(i);
            last[v] = i;
        }
        plan.push(layer);
    }
    // A forced assignment can in turn enable a guarded choice in
    // this layer. Postpone branching until a column is required.
    let mut defs = definitions(&group, work)?;
    defs.sort_by_key(|d| (d.equations.len(), need[d.column], d.column));
    for (i, layer) in plan.iter_mut().enumerate() {
        loop {
            let mut selected = None;
            for (j, d) in defs.iter().enumerate() {
                work.step().ok()?;
                if assigned[d.column] != usize::MAX || (d.equations.len() > 1 && need[d.column] > i)
                {
                    continue;
                }
                if d.ready(&assigned) {
                    selected = Some(j);
                    break;
                }
            }
            let Some(j) = selected else {
                break;
            };
            let d = defs.remove(j);
            assigned[d.column] = i;
            layer.choices = layer.choices.checked_mul(d.equations.len())?;
            if layer.choices > 4096 {
                return None;
            }
            layer.defs.push(d);
        }
        if (1..n).any(|v| member[v] && need[v] <= i && assigned[v] > i) {
            return None;
        }
    }
    // A defining equation is also part of a clause. Retaining each
    // column through that clause's check covers both its use as a
    // definition input and every guard mentioning it.
    for clause in group {
        let i = variables(&clause).map(|v| assigned[v]).max()?;
        for v in variables(&clause) {
            last[v] = last[v].max(i);
        }
        // A choice can set several columns used in different layers.
        // Project a short clause onto its already assigned tests. A
        // surviving branch is necessary but may still fail later, so
        // always keep the full clause at its final layer.
        if clause.len() > 1 && clause.iter().map(Vec::len).sum::<usize>() <= 32 {
            let at = |t: &Test| terms(&t.atom).map(|(v, _)| assigned[v]).max().unwrap_or(i);
            let mut steps = clause.iter().flatten().map(at).collect::<Vec<_>>();
            steps.sort_unstable();
            steps.dedup();
            for &j in steps.iter().take(6) {
                if j == i {
                    break;
                }
                work.charge(variables(&clause).count()).ok()?;
                let early: Clause = clause
                    .iter()
                    .map(|b| b.iter().filter(|t| at(t) <= j).cloned().collect())
                    .collect();
                if early.iter().all(|b| !b.is_empty()) {
                    plan[j].tests.push(early);
                }
            }
        }
        plan[i].tests.push(clause);
    }
    for (v, &start) in assigned.iter().enumerate() {
        if start < last[v] {
            for layer in &mut plan[start..last[v]] {
                layer.live.push(v);
            }
        }
    }
    Some(plan)
}
