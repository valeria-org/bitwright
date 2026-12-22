//! Avoid equivalent choices of names for values. A matching degree only
//! proposes a swap. Check the actual permutation on terms, Boolean inputs
//! and clauses of the entire question, including assumptions. No hashes
//! or sampling are used as evidence of symmetry.

use super::{Counter, Formula, IdMap, IdSet, L, Meter};
use std::collections::BTreeMap;

fn pair(a: usize, b: usize) -> [usize; 2] {
    [a.min(b), a.max(b)]
}

struct Problem<'a> {
    formula: &'a Formula,
    clauses: IdSet<Vec<L>>,
    applications: IdMap<(u32, [usize; 2]), usize>,
    guards: IdMap<usize, L>,
}

impl Formula {
    // A positive AND is a conjunction. Within a clause only a complemented
    // AND can be decomposed. Decline other shapes without distributing.
    pub(super) fn clauses(&self, meter: &mut Meter<'_>) -> Option<IdSet<Vec<L>>> {
        let mut clauses = IdSet::default();
        let mut pending = self.assertions.clone();
        let mut seen = IdSet::default();
        let mut visited = IdSet::default();
        let mut stack = Vec::new();
        let mut remain = 1_000_000usize;
        while let Some(l) = pending.pop() {
            // Defining a Boolean alias can leave a true assertion behind.
            if l == super::TRUE || !seen.insert(l) {
                continue;
            }
            if l & 1 == 0
                && let Some((a, b)) = self.g.gate((l >> 1) as usize)
            {
                pending.extend([a, b]);
                continue;
            }
            let mut clause = Vec::new();
            stack.push(l);
            visited.clear();
            while let Some(t) = stack.pop() {
                remain = remain.checked_sub(1)?;
                if !visited.insert(t) {
                    continue;
                }
                if let Some((a, b)) = self.g.gate((t >> 1) as usize) {
                    if t & 1 == 0 {
                        return None;
                    }
                    stack.extend([a ^ 1, b ^ 1]);
                } else {
                    clause.push(t);
                }
            }
            meter.charge(Counter::PassWork, visited.len() as u64).ok()?;
            clause.sort_unstable();
            clauses.insert(clause);
        }
        Some(clauses)
    }

    /// Adjacent transpositions generate all permutations of this list.
    /// This caller admits only free anchors, no Boolean-valued arguments
    /// and a formula consisting solely of signed word equalities.
    pub(super) fn interchangeable(
        &self,
        anchors: &[usize],
        clauses: IdSet<Vec<L>>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        if !self.guards.is_empty() || anchors.iter().any(|&v| self.constants[v]) {
            return None;
        }
        let mut applications = IdMap::default();
        for app in &self.applications {
            if anchors.contains(&app.result) {
                return None;
            }
            applications.insert((app.op, app.args), app.result);
        }
        let cost =
            self.constants.len() + self.g.len() + clauses.iter().map(|c| c.len()).sum::<usize>();
        let problem = Problem {
            formula: self,
            clauses,
            applications,
            guards: IdMap::default(),
        };
        for w in anchors.windows(2) {
            meter.charge(Counter::PassWork, cost as u64).ok()?;
            problem.swap(w[0], w[1])?;
        }
        Some(())
    }

    pub(super) fn symmetry(&self, meter: &mut Meter<'_>) -> Option<Vec<Vec<L>>> {
        if self.equalities.len() < 8 {
            return None;
        }
        let n = self.constants.len();
        let mut free: Vec<_> = self.constants.iter().map(|&fixed| !fixed).collect();
        let mut uses = vec![0usize; n];
        let mut applications = IdMap::default();
        for app in &self.applications {
            applications.insert((app.op, app.args), app.result);
            free[app.result] = false;
            for x in app.args {
                uses[x] += 1;
            }
        }
        // Only independent, positive inputs can be renamed directly.
        let mut guards = IdMap::default();
        let mut owned = IdSet::default();
        for &(x, l) in &self.guards {
            if l & 1 != 0 || !self.g.is_input((l >> 1) as usize) || !owned.insert(l) {
                return None;
            }
            guards.insert(x, l);
            free[x] = false;
        }
        let mut degree = vec![0; n];
        for (&[a, b], &l) in &self.equalities {
            if !owned.insert(l) {
                return None;
            }
            degree[a] += 1;
            degree[b] += 1;
        }
        let mut groups = BTreeMap::<_, Vec<_>>::new();
        for i in 0..n {
            if free[i] && degree[i] >= 2 {
                groups.entry((degree[i], uses[i])).or_default().push(i);
            }
        }
        let mut candidates = groups
            .values()
            .rev()
            .filter(|v| (2..=24).contains(&v.len()))
            .take(4)
            .peekable();
        candidates.peek()?;
        let clauses = self.clauses(meter)?;
        let cost = n + self.g.len() + clauses.iter().map(|c| c.len()).sum::<usize>();
        let problem = Problem {
            formula: self,
            clauses,
            applications,
            guards,
        };
        let mut remaining = 4_000_000usize;
        for anchors in candidates {
            // The common order favours terms built without the later
            // values, since more swaps leave that prefix unchanged.
            meter
                .charge(Counter::PassWork, (n * anchors.len()) as u64)
                .ok()?;
            let mut rank = vec![0usize; n];
            for (j, &v) in anchors.iter().enumerate() {
                rank[v] = j + 1;
            }
            for app in &self.applications {
                rank[app.result] = rank[app.args[0]].max(rank[app.args[1]]);
            }
            let mut rows: Vec<_> = (0..n)
                .filter(|&v| {
                    degree[v] >= anchors.len()
                        && anchors
                            .iter()
                            .all(|&a| self.equalities.contains_key(&pair(a, v)))
                })
                .collect();
            if rows.is_empty() {
                continue;
            }
            rows.sort_unstable_by_key(|&v| (rank[v], std::cmp::Reverse(uses[v]), v));
            // In a lexicographically greatest satisfying assignment of
            // the matrix (term == value), read by rows, the first unequal
            // pair of adjacent columns has the left bit set. In particular
            // a true right bit implies a true left bit in this row or an
            // earlier one. Stop when a swap could also permute rows.
            // One common lexicographic maximum satisfies all these clauses.
            let mut out = Vec::new();
            for w in anchors.windows(2) {
                let (a, b) = (w[0], w[1]);
                if cost > remaining {
                    break;
                }
                remaining -= cost;
                meter.charge(Counter::PassWork, cost as u64).ok()?;
                let Some(terms) = problem.swap(a, b) else {
                    continue;
                };
                let mut prev = Vec::new();
                for &v in rows.iter().take(24) {
                    if terms[v] != v {
                        break;
                    }
                    let l = self.equalities[&pair(a, v)];
                    let r = self.equalities[&pair(b, v)];
                    prev.push(l);
                    let mut clause = prev.clone();
                    clause.push(r ^ 1);
                    out.push(clause);
                }
            }
            if !out.is_empty() {
                return Some(out);
            }
        }
        None
    }
}

impl Problem<'_> {
    /// Extend a transposition on two free terms to every application in
    /// postorder, then to every observed equality and Boolean predicate.
    /// Both maps must be involutions and preserve the entire clause set.
    fn swap(&self, a: usize, b: usize) -> Option<Vec<usize>> {
        let f = self.formula;
        let mut terms: Vec<_> = (0..f.constants.len()).collect();
        terms.swap(a, b);
        for app in &f.applications {
            let args = app.args.map(|x| terms[x]);
            terms[app.result] = *self.applications.get(&(app.op, args))?;
        }
        if terms.iter().enumerate().any(|(i, &t)| terms[t] != i) {
            return None;
        }
        let mut bits: Vec<_> = (0..f.g.len()).map(|i| (i as u32) * 2).collect();
        for (&[x, y], &l) in &f.equalities {
            bits[(l >> 1) as usize] = *f.equalities.get(&pair(terms[x], terms[y]))?;
        }
        for &(x, l) in &f.guards {
            bits[(l >> 1) as usize] = *self.guards.get(&terms[x])?;
        }
        if bits
            .iter()
            .enumerate()
            .any(|(i, &l)| bits[(l >> 1) as usize] != 2 * i as u32)
        {
            return None;
        }
        let mut mapped = Vec::new();
        for c in &self.clauses {
            mapped.clear();
            mapped.extend(c.iter().map(|&l| bits[(l >> 1) as usize] ^ (l & 1)));
            mapped.sort_unstable();
            if !self.clauses.contains(&mapped) {
                return None;
            }
        }
        Some(terms)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{engine::Budget, solve::equality::Application};

    #[test]
    fn only_a_permutation_of_the_whole_question_can_break_a_tie() {
        let mut f = Formula::new();
        // a and b are two possible values of x. The predicates P(a)
        // and P(b) must be renamed along with a and b.
        f.constants.resize(7, false);
        for (i, term) in [2, 3].into_iter().enumerate() {
            let l = f.g.input();
            f.guards.push((5 + i, l));
            f.applications.push(Application {
                op: 99,
                args: [term, term],
                result: 5 + i,
            });
        }
        let a = f.eq(2, 4);
        let b = f.eq(3, 4);
        let same = f.eq(2, 3);
        let choice = f.g.or(a, b);
        let (p, q) = (f.guards[0].1, f.guards[1].1);
        let first = f.g.or(a ^ 1, p);
        let second = f.g.or(b ^ 1, q);
        f.assertions.extend([choice, same ^ 1, first, second]);
        let mut meter = Meter::new(Budget::default(), None);
        assert_eq!(f.symmetry(&mut meter), None); // small instances skip the search
        // Disconnected choices don't affect whether a and b can be exchanged.
        f.constants.resize(17, false);
        for i in 7..12 {
            let lit = f.eq(i, i + 5);
            f.assertions.push(lit);
        }
        let clauses = f.symmetry(&mut meter).unwrap();
        assert_eq!(clauses, vec![vec![a, b ^ 1]]);
        for deny in [p ^ 1, a ^ 1] {
            f.assertions.push(deny);
            assert!(f.symmetry(&mut meter).is_none());
            f.assertions.pop();
        }
        // Replacing P(b) by Q(b) destroys the congruence, even though
        // neither the literal counts nor the clauses have changed.
        f.applications[1].op = 100;
        assert!(f.symmetry(&mut meter).is_none());
    }
}
