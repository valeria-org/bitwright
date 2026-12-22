//! Refute large tables using a finite set of observed values. A fresh bit
//! for (x, a) means x = a. Its row is at most one-hot, never required to
//! contain a true bit. In particular a model using values outside the
//! observed set still extends to a model of this encoding.
//!
//! The extra bits are private to the refutation attempt. A SAT result
//! cannot certify a model, since some table entries may be missing.

use super::{Closure, Cnf, Counter, Facts, Formula, IdMap, IdSet, L, Lit, Meter, sat};

fn pair(x: usize, y: usize) -> [usize; 2] {
    [x.min(y), x.max(y)]
}

struct Values {
    roots: Vec<usize>,
    distinct: Vec<usize>,
    equalities: IdMap<[usize; 2], Lit>,
    truth: Lit,
}

impl Values {
    fn find(
        f: &Formula,
        cnf: &Cnf,
        units: &[Lit],
        facts: &[Facts],
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        let &truth = units.first()?;
        let n = f.constants.len();
        meter
            .charge(Counter::PassWork, (n + f.equalities.len()) as u64)
            .ok()?;
        let mut closure = Closure::new(&f.constants, &f.applications);
        if closure.check(units, 0, facts, meter).ok()?.is_some() {
            return None;
        }
        let roots: Vec<_> = (0..n).map(|v| closure.root(v)).collect();
        let mut different = IdSet::default();
        for l in units {
            for fact in facts[l.0 as usize].as_slice() {
                if !fact.equal {
                    let [a, b] = fact.terms.map(|x| roots[x]);
                    different.insert(pair(a, b));
                }
            }
        }
        if different.is_empty() {
            return None;
        }
        let mut degree = vec![0; n];
        let mut equalities = IdMap::default();
        for (&terms, &l) in &f.equalities {
            let [x, y] = terms.map(|i| roots[i]);
            if x != y {
                degree[x] += 1;
                degree[y] += 1;
                equalities.insert(pair(x, y), cnf.lit(l));
            }
        }
        // Use frequently observed classes, but require an actual
        // disequality at decision level zero for every chosen pair.
        let mut order: Vec<_> = (2..n).filter(|&v| degree[v] >= 3).collect();
        order.sort_unstable_by_key(|&v| (std::cmp::Reverse(degree[v]), v));
        let mut distinct = Vec::new();
        for v in order {
            meter
                .charge(Counter::PassWork, distinct.len() as u64)
                .ok()?;
            if distinct.iter().all(|&a| different.contains(&pair(a, v))) {
                distinct.push(v);
                if distinct.len() > 16 {
                    return None;
                }
            }
        }
        (distinct.len() >= 2).then_some(Self {
            roots,
            distinct,
            equalities,
            truth,
        })
    }

    fn emit(
        &self,
        f: &Formula,
        cnf: &Cnf,
        out: &mut Output<'_>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        let root = &self.roots;
        let n = root.len();
        let k = self.distinct.len();
        meter
            .charge(Counter::PassWork, (n + f.applications.len() * 2) as u64)
            .ok()?;
        let mut label = vec![None; n];
        let mut boolean = vec![None; n];
        let mut concat = vec![None; n];
        let mut live = vec![false; n];
        let mut entries = IdMap::default();
        let mut calls = Vec::new();
        boolean[root[0]] = Some(!self.truth);
        boolean[root[1]] = Some(self.truth);
        for &(v, l) in &f.guards {
            boolean[root[v]] = Some(cnf.lit(l));
        }
        for (i, &v) in self.distinct.iter().enumerate() {
            label[v] = Some(i);
        }
        for a in &f.applications {
            if a.op == u32::MAX {
                concat[root[a.result]] = Some(a.args.map(|v| root[v]));
            }
        }
        // A packed key needs equality of both components. A plain key
        // can only match another plain key in the same table.
        for a in &f.applications {
            if a.op == u32::MAX {
                continue;
            }
            let x = root[a.args[0]];
            let result = root[a.result];
            let args = concat[x].unwrap_or([x, x]);
            let key = (a.op, concat[x].is_some());
            for v in [args[0], args[1], result] {
                live[v] = true;
            }
            if let [Some(i), Some(j)] = args.map(|v| label[v]) {
                entries.insert((key, i, j), result);
            } else {
                calls.push((key, args, result));
            }
        }
        if calls.is_empty() || entries.len() < k {
            return None;
        }
        let mut rows = vec![Vec::<Lit>::new(); n];
        for x in 2..n {
            if !live[x] || boolean[x].is_some() {
                continue;
            }
            meter.charge(Counter::PassWork, (k * k) as u64).ok()?;
            for (i, &v) in self.distinct.iter().enumerate() {
                let lit = if let Some(j) = label[x] {
                    if i == j { self.truth } else { !self.truth }
                } else if let Some(&known) = self.equalities.get(&pair(x, v)) {
                    known
                } else {
                    out.fresh()?
                };
                for &q in &rows[x] {
                    out.clause(&[!q, !lit])?;
                }
                rows[x].push(lit);
            }
        }
        // Equality implies identical membership bits. A common true
        // bit also implies equality, but two empty rows need not agree.
        for (&[x, y], &l) in &self.equalities {
            if label[x].is_some() || label[y].is_some() {
                continue;
            }
            meter.charge(Counter::PassWork, (3 * k) as u64).ok()?;
            for (&u, &v) in rows[x].iter().zip(&rows[y]) {
                out.clause(&[!l, !u, v])?;
                out.clause(&[!l, u, !v])?;
                out.clause(&[l, !u, !v])?;
            }
        }
        for (key, [x, y], result) in calls {
            meter.charge(Counter::PassWork, (k * k) as u64).ok()?;
            for (i, &u) in rows[x].iter().enumerate() {
                if u == !self.truth {
                    continue;
                }
                for (j, &v) in rows[y].iter().enumerate() {
                    if v == !self.truth || x == y && i != j {
                        continue;
                    }
                    let Some(&z) = entries.get(&(key, i, j)) else {
                        continue;
                    };
                    if z == result {
                        continue;
                    }
                    meter.charge(Counter::PassWork, (3 + 2 * k) as u64).ok()?;
                    if let (Some(p), Some(q)) = (boolean[z], boolean[result]) {
                        out.agree(u, v, p, q)?;
                    }
                    if let Some(&l) = self.equalities.get(&pair(z, result)) {
                        out.clause(&[!u, !v, l])?;
                    }
                    for (&p, &q) in rows[z].iter().zip(&rows[result]) {
                        out.agree(u, v, p, q)?;
                    }
                }
            }
        }
        Some(())
    }
}

struct Output<'a> {
    sat: &'a mut sat::Solver,
    room: usize,
}

impl Output<'_> {
    fn fresh(&mut self) -> Option<Lit> {
        self.room = self.room.checked_sub(1)?;
        Some(Lit::pos(self.sat.new_var()))
    }
    fn clause(&mut self, c: &[Lit]) -> Option<()> {
        self.room = self.room.checked_sub(1)?;
        self.sat.add_clause(c);
        Some(())
    }
    fn agree(&mut self, u: Lit, v: Lit, p: Lit, q: Lit) -> Option<()> {
        self.clause(&[!u, !v, !p, q])?;
        self.clause(&[!u, !v, p, !q])
    }
}

impl Formula {
    /// Spend a bounded part of the remaining SAT allowance on a
    /// propositional refutation. Debit even abandoned attempts.
    pub(super) fn refute_images(
        &self,
        symmetry: &[Vec<L>],
        cap: usize,
        remaining: &mut sat::Limits,
        meter: &mut Meter<'_>,
    ) -> bool {
        let conflicts = (remaining.conflicts / 4).min(70_000);
        let propagations = (remaining.propagations / 4).min(4_000_000);
        if conflicts == 0 || propagations == 0 {
            return false;
        }
        if meter
            .charge(Counter::PassWork, self.g.len() as u64)
            .is_err()
        {
            return false;
        }
        let (mut sat, cnf, facts) = self.instance(symmetry);
        let mut attempt = || {
            let units = sat.root_units(propagations)?;
            let info = Values::find(self, &cnf, units, &facts, meter)?;
            let mut out = Output {
                sat: &mut sat,
                room: cap.min(1 << 22),
            };
            info.emit(self, &cnf, &mut out, meter)?;
            let limits = sat::Limits {
                conflicts,
                propagations: propagations.saturating_sub(sat.propagations),
            };
            sat.solve_with_theory(limits, |_, _, _, _| {
                meter.charge(Counter::PassWork, 1).map(|()| None)
            })
            .ok()
        };
        let success = matches!(attempt(), Some(sat::Answer::Unsat));
        remaining.conflicts = remaining.conflicts.saturating_sub(sat.conflicts);
        remaining.propagations = remaining.propagations.saturating_sub(sat.propagations);
        success
    }
}

#[cfg(test)]
mod tests {
    use super::super::Application;
    use super::*;
    use crate::engine::Budget;

    fn point(f: &mut Formula) -> usize {
        f.term(f.constants.len() as u32, false)
    }

    fn apply(f: &mut Formula, op: u32, args: [usize; 2]) -> usize {
        let result = point(f);
        f.applications.push(Application { op, args, result });
        result
    }

    fn guard(f: &mut Formula, v: usize, truth: bool) {
        let l = f.g.input();
        f.guards.push((v, l));
        f.assertions.push(l ^ u32::from(!truth));
    }

    fn different(f: &mut Formula, a: usize, b: usize) {
        let e = f.eq(a, b);
        f.assertions.push(e ^ 1);
    }

    fn reads(table: u32, constrain: bool) -> Formula {
        let mut f = Formula::new();
        let a = point(&mut f);
        let b = point(&mut f);
        let x = point(&mut f);
        let y = point(&mut f);
        different(&mut f, a, b);
        for v in [x, y] {
            let at_a = f.eq(a, v);
            let at_b = f.eq(b, v);
            if constrain {
                let one = f.g.or(at_a, at_b);
                f.assertions.push(one);
            }
        }
        // The extra read on the packed input is required to be true.
        for (i, u) in [a, b].into_iter().enumerate() {
            for (j, v) in [a, b].into_iter().enumerate() {
                let key = apply(&mut f, u32::MAX, [u, v]);
                let value = apply(&mut f, 127, [key, key]);
                guard(&mut f, value, table & (1 << (2 * i + j)) != 0);
            }
        }
        let key = apply(&mut f, u32::MAX, [x, y]);
        let result = apply(&mut f, 127, [key, key]);
        guard(&mut f, result, true);
        f
    }

    fn check(f: &Formula) -> bool {
        let mut meter = Meter::new(Budget::default(), None);
        f.refute_images(
            &[],
            100_000,
            &mut sat::Limits::conflicts(100_000),
            &mut meter,
        )
    }

    #[test]
    fn agreement_of_packed_arguments_requires_both_components() {
        for table in 0..16 {
            // With a closed pair of choices, exhaustive enumeration is
            // exact. Otherwise x and y may both be outside the table.
            assert_eq!(check(&reads(table, true)), table == 0);
            assert!(!check(&reads(table, false)));
        }
    }

    #[test]
    fn fresh_membership_bits_transfer_results_without_closing_the_domain() {
        for closed in [false, true] {
            let mut f = Formula::new();
            let a = point(&mut f);
            let b = point(&mut f);
            let x = point(&mut f);
            different(&mut f, a, b);
            for _ in 0..2 {
                let free = point(&mut f);
                f.eq(free, a);
                f.eq(free, b);
            }
            if closed {
                let xa = f.eq(a, x);
                let xb = f.eq(b, x);
                let covered = f.g.or(xa, xb);
                f.assertions.push(covered);
            }
            for v in [a, b, x] {
                let value = apply(&mut f, 27, [v, v]);
                if v != x {
                    let fixed = f.eq(value, v);
                    f.assertions.push(fixed);
                }
                let arg = if v == x { value } else { v };
                let read = apply(&mut f, 28, [arg, arg]);
                guard(&mut f, read, v != x);
            }
            assert_eq!(check(&f), closed);
        }
    }

    #[test]
    fn refutation_budget_limits_are_respected() {
        let f = reads(0, true);
        for k in 0..=4 {
            let mut meter = Meter::new(Budget::default(), None);
            let mut limits = sat::Limits {
                conflicts: k,
                propagations: k,
            };
            assert!(!f.refute_images(&[], 1, &mut limits, &mut meter));
            assert!(limits.conflicts <= k && limits.propagations <= k);
        }
    }
}
