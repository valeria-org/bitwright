//! Give SAT short consequences of the congruence already known before
//! branching. E.g. if A[x] and A[y] are both compared with z, x = y
//! implies the two comparisons agree. No extra equalities are required:
//! only connect observations already present in the Boolean circuit.
//! A cap can interrupt this preprocessing at any clause.

use super::{Closure, Cnf, Counter, Fact, Formula, IdMap, Lit, Meter, sat};

struct Emitter<'a> {
    sat: &'a mut sat::Solver,
    room: usize,
}

impl Emitter<'_> {
    fn clause(&mut self, c: &[Lit]) -> Option<()> {
        self.room = self.room.checked_sub(1)?;
        self.sat.add_clause(c).then_some(())
    }

    fn alias(&mut self, a: Lit, b: Lit) -> Option<()> {
        if a != b {
            self.clause(&[!a, b])?;
            self.clause(&[a, !b])?;
        }
        Some(())
    }

    fn agree(&mut self, [p, q]: [Lit; 2], a: Lit, b: Lit) -> Option<()> {
        if a != b {
            self.clause(&[!p, !q, !a, b])?;
            self.clause(&[!p, !q, a, !b])?;
        }
        Some(())
    }
}

fn pair(a: usize, b: usize) -> [usize; 2] {
    [a.min(b), a.max(b)]
}

struct Observations {
    truth: Lit,
    booleans: Vec<Option<Lit>>,
    equality: IdMap<[usize; 2], Lit>,
    neighbours: Vec<Vec<(usize, Lit)>>,
}

impl Observations {
    fn collect(
        f: &Formula,
        cnf: &Cnf,
        root: &[usize],
        truth: Lit,
        out: &mut Emitter<'_>,
    ) -> Option<Self> {
        let mut booleans = vec![None; root.len()];
        let mut equality = IdMap::default();
        let mut neighbours = vec![Vec::new(); root.len()];
        booleans[root[0]] = Some(!truth);
        booleans[root[1]] = Some(truth);
        for &(x, l) in &f.guards {
            let lit = cnf.lit(l);
            out.alias(lit, *booleans[root[x]].get_or_insert(lit))?;
        }
        for (&terms, &l) in &f.equalities {
            let lit = cnf.lit(l);
            let [a, b] = terms.map(|x| root[x]);
            if a == b {
                out.clause(&[lit])?;
            } else if let Some(&v) = equality.get(&pair(a, b)) {
                out.alias(v, lit)?;
            } else {
                equality.insert(pair(a, b), lit);
                neighbours[a].push((b, lit));
                neighbours[b].push((a, lit));
            }
        }
        Some(Self {
            truth,
            booleans,
            equality,
            neighbours,
        })
    }

    fn shorter(&self, a: usize, b: usize) -> (usize, usize) {
        if self.neighbours[a].len() <= self.neighbours[b].len() {
            (a, b)
        } else {
            (b, a)
        }
    }

    fn eq(&self, a: usize, b: usize) -> Option<Lit> {
        if a == b {
            Some(self.truth)
        } else {
            self.equality.get(&pair(a, b)).copied()
        }
    }

    fn triangles(&self, out: &mut Emitter<'_>, meter: &mut Meter<'_>) -> Option<()> {
        // Enumerate each triangle once, along its edge with lowest endpoints.
        for (&[a, b], &l) in &self.equality {
            let (u, v) = self.shorter(a, b);
            if self.neighbours[u].len() > 160 {
                continue;
            }
            meter
                .charge(Counter::PassWork, self.neighbours[u].len() as u64)
                .ok()?;
            for &(c, k) in &self.neighbours[u] {
                if c > b
                    && let Some(h) = self.eq(v, c)
                {
                    out.clause(&[!l, !k, h])?;
                    out.clause(&[!l, k, !h])?;
                    out.clause(&[l, !k, !h])?;
                }
            }
        }
        Some(())
    }

    fn results(
        &self,
        when: [Lit; 2],
        x: usize,
        y: usize,
        out: &mut Emitter<'_>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        if x == y {
            return Some(());
        }
        if let (Some(a), Some(b)) = (self.booleans[x], self.booleans[y]) {
            out.agree(when, a, b)?;
        }
        if let Some(l) = self.eq(x, y) {
            out.clause(&[!when[0], !when[1], l])?;
        }
        let (u, v) = self.shorter(x, y);
        if self.neighbours[u].len() <= 64 {
            meter
                .charge(Counter::PassWork, self.neighbours[u].len() as u64)
                .ok()?;
            for &(z, k) in &self.neighbours[u] {
                if let Some(&l) = self.equality.get(&pair(v, z)) {
                    out.agree(when, k, l)?;
                }
            }
        }
        Some(())
    }

    fn applications(
        &self,
        f: &Formula,
        root: &[usize],
        out: &mut Emitter<'_>,
        meter: &mut Meter<'_>,
    ) -> Option<()> {
        // A table argument can itself be a packed pair. Compare two
        // packed keys component by component, keeping plain keys separate.
        type Reads = Vec<([usize; 2], usize)>;
        let mut concat = IdMap::default();
        let mut tables = IdMap::<(u32, bool), Reads>::default();
        let mut left = 1_500_000usize;
        for app in &f.applications {
            let x = root[app.result];
            if app.op == u32::MAX {
                concat.insert(x, app.args.map(|i| root[i]));
                continue;
            }
            let arg = root[app.args[0]];
            let packed = concat.get(&arg);
            let args = packed.copied().unwrap_or([arg, arg]);
            let entries = tables.entry((app.op, packed.is_some())).or_default();
            left = left.checked_sub(entries.len())?;
            meter.charge(Counter::PassWork, entries.len() as u64).ok()?;
            for &(ys, y) in entries.iter() {
                if let (Some(p), Some(q)) = (self.eq(args[0], ys[0]), self.eq(args[1], ys[1])) {
                    self.results([p, q], x, y, out, meter)?;
                }
            }
            entries.push((args, x));
        }
        Some(())
    }
}

impl Formula {
    pub(super) fn project(
        &self,
        sat: &mut sat::Solver,
        cnf: &Cnf,
        facts: &[Vec<Fact>],
        meter: &mut Meter<'_>,
        limit: u64,
        cap: usize,
    ) -> Option<()> {
        if self.applications.len() < 2 || self.equalities.is_empty() {
            return None;
        }
        let units = sat.root_units(limit)?;
        let &truth = units.first()?;
        let root: Vec<_> = {
            let mut classes = Closure::new(&self.constants, &self.applications);
            if classes.check(units, 0, facts, meter).ok()?.is_some() {
                return None;
            }
            (0..self.constants.len()).map(|x| classes.root(x)).collect()
        };
        let mut out = Emitter {
            sat,
            room: cap.min(1 << 18),
        };
        let observed = Observations::collect(self, cnf, &root, truth, &mut out)?;
        observed.triangles(&mut out, meter)?;
        observed.applications(self, &root, &mut out, meter)
    }
}
