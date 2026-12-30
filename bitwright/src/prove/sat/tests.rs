//! The solver against truth tables, with inprocessing forced at every restart.

use super::*;
use crate::prove::drup;
use crate::testutil::Rng;

impl Solver {
    /// After an opening of so many propagations, restarts, reductions, mode changes and
    /// inprocessing every conflict or two.
    fn stress(&mut self, opening: u64) {
        self.stressed = true;
        self.pace.opening = Some(opening);
        self.pace.reduce_at = 1;
    }

    /// The structure that every step must leave: watches, counts, and no removed variable.
    fn verify(&self) {
        let mut watched = 0;
        for (i, (bins, longs)) in self.bins.iter().zip(self.longs.iter()).enumerate() {
            let l = !Lit(i as u32);
            for b in bins {
                assert_ne!(b.lit().var(), l.var());
                assert!(!self.removed.contains(l.var()) && !self.removed.contains(b.lit().var()));
                let back = self.bins.of((!b.lit()).0 as usize);
                assert!(back.contains(&b.seen_from(l)));
            }
            for w in longs {
                if !self.arena.is_garbage(w.clause) {
                    watched += 1;
                    assert!(self.arena.lits(w.clause)[..2].contains(&l));
                }
            }
        }
        for (k, clauses) in [&self.irredundant, &self.learnt].into_iter().enumerate() {
            for &c in clauses {
                assert!(!self.arena.is_garbage(c));
                assert_eq!(self.arena.is_learnt(c), k == 1);
                assert!(self.arena.len(c) > 2);
                assert!((self.arena.lits(c).iter()).all(|l| !self.removed.contains(l.var())));
            }
            let half: usize = (self.bins.iter())
                .map(|l| l.iter().filter(|b| b.learnt() == (k == 1)).count())
                .sum();
            assert_eq!(half, self.binaries[k]);
        }
        assert_eq!(watched, 2 * (self.irredundant.len() + self.learnt.len()));
        // Once the clauses are simplified by what is fixed, none mentions it.
        let fixed = |l: &Lit| {
            self.values[l.var() as usize][0] != Value::Unset
                && self.vars[l.var() as usize].level == 0
        };
        if self.trail.iter().filter(|l| fixed(l)).count() == self.simplified {
            for &c in self.irredundant.iter().chain(&self.learnt) {
                assert!(!self.arena.lits(c).iter().any(fixed));
            }
        }
        for (i, l) in self.trail.iter().enumerate() {
            assert!(!self.removed.contains(l.var()));
            let set = self.vars[l.var() as usize];
            let part = self.trail_lim.partition_point(|&at| at <= i) as u32;
            assert!(set.level == part || (1..part).contains(&set.level) && part >= self.mixed);
        }
        assert!(self.seen.iter().all(|&s| s == 0));
    }
}

/// The models of some clauses: a bit for every assignment of a few variables.
#[derive(Clone, PartialEq)]
struct Table(Vec<u64>);

impl Table {
    fn all(vars: u32) -> Table {
        assert!((6..=16).contains(&vars));
        Table(vec![u64::MAX; 1 << (vars - 6)])
    }
    fn restrict(&mut self, clause: &[Lit]) {
        const LOW: [u64; 6] = [
            0xaaaa_aaaa_aaaa_aaaa,
            0xcccc_cccc_cccc_cccc,
            0xf0f0_f0f0_f0f0_f0f0,
            0xff00_ff00_ff00_ff00,
            0xffff_0000_ffff_0000,
            0xffff_ffff_0000_0000,
        ];
        for (i, w) in self.0.iter_mut().enumerate() {
            *w &= clause.iter().fold(0, |acc, l| {
                let v = l.var() as usize;
                let x = match LOW.get(v) {
                    Some(&x) => x,
                    None => 0u64.wrapping_sub((i >> (v - 6) & 1) as u64),
                };
                acc | if l.is_neg() { !x } else { x }
            });
        }
    }
    fn with(&self, units: &[Lit]) -> Table {
        let mut t = self.clone();
        for &l in units {
            t.restrict(&[l]);
        }
        t
    }
    fn allows(&self, model: &[bool]) -> bool {
        let at = (model.iter().enumerate()).fold(0, |at, (v, &b)| at | usize::from(b) << v);
        self.0[at >> 6] >> (at & 63) & 1 == 1
    }
    fn feasible(&self) -> bool {
        self.0.iter().any(|&w| w != 0)
    }
}

fn holds(clauses: &[Vec<Lit>], model: &[bool]) -> bool {
    clauses
        .iter()
        .all(|c| c.iter().any(|l| model[l.var() as usize] != l.is_neg()))
}

/// Clauses of up to four literals have a way into the solver of their own, and variables are made
/// many at a time: the solver is the same as with every clause and variable the long way, down to
/// the order in which it decides. The clauses have repeated and complementary literals, fixed
/// ones, and variables not made yet.
#[test]
fn a_short_clause_goes_in_as_a_long_one_does() {
    let mut rng = Rng(0x5407);
    for round in 0..400 {
        let vars = 12 + rng.below(60) as u32;
        let (mut quick, mut slow) = (Solver::new(), Solver::new());
        quick.log_proof();
        slow.log_proof();
        quick.new_vars(vars / 2);
        (0..vars / 2).for_each(|_| assert!(slow.new_var() < vars));
        for k in 0..vars * 4 {
            let len = if rng.chance(1, 40) {
                1
            } else {
                2 + rng.below(3)
            };
            let lits = random_lits(&mut rng, vars, len);
            let watches = rng.chance(1, 4).then(|| [lits[0], lits[lits.len() - 1]]);
            let long = |s: &mut Solver| {
                s.unsat || !s.add_buffered_clause(&mut lits.clone(), false, watches)
            };
            let unsat = !match watches {
                Some(w) => quick.add_clause_watching(&lits, w),
                None => quick.add_clause(&lits),
            };
            assert_eq!(unsat, long(&mut slow));
            // Between searches too: at a level above, and with what they learned.
            if k % 50 == 49 {
                let limits = Limits::conflicts(3);
                assert_eq!(quick.solve_within(limits), slow.solve_within(limits));
            }
        }
        let limits = Limits::conflicts(if round % 2 == 0 { 20 } else { 100_000 });
        assert_eq!(quick.solve_within(limits), slow.solve_within(limits));
        quick.verify();
        let work = |s: &Solver| (s.conflicts, s.decisions, s.propagations, s.num_clauses());
        assert_eq!(work(&quick), work(&slow));
        assert_eq!(quick.take_proof(), slow.take_proof());
    }
}

fn random_lits(rng: &mut Rng, vars: u32, len: u64) -> Vec<Lit> {
    (0..len)
        .map(|_| Lit::new(rng.below(u64::from(vars)) as u32, rng.chance(1, 2)))
        .collect()
}

/// Clauses of a few kinds: short random ones, gates, equalities and long ones.
fn random_clauses(rng: &mut Rng, vars: u32, out: &mut Vec<Vec<Lit>>) {
    let lits = random_lits(rng, vars, 4);
    let [g, a, b, c] = lits[..] else {
        unreachable!()
    };
    match rng.below(24) {
        0 => out.extend([vec![!g, a], vec![!g, b], vec![g, !a, !b]]),
        1 => out.extend([
            vec![!g, a, b],
            vec![!g, !a, !b],
            vec![g, !a, b],
            vec![g, a, !b],
        ]),
        2 => out.extend([
            vec![!g, !a, b],
            vec![!g, a, c],
            vec![g, !a, !b],
            vec![g, a, !c],
        ]),
        3 => out.extend([vec![!g, a], vec![g, !a]]),
        4 => out.extend([vec![!g, a], vec![!a, b], vec![!b, !c]]),
        5 | 6 => out.push(vec![g, a]),
        7 => {
            let len = 4 + rng.below(4);
            out.push(random_lits(rng, vars, len));
        }
        _ => out.push(vec![g, a, b]),
    }
}

/// What the random cases met, so that a test can tell that it tested something.
#[derive(Default, Debug)]
pub(in crate::prove) struct Tally {
    models: usize,
    refuted: usize,
    cores: usize,
    removed: usize,
    restored: usize,
    lemmas: usize,
    imported: usize,
    theories: usize,
    proofs: usize,
}

/// A search with a theory, which is a set of clauses that the solver is told of only when an
/// assignment violates one or leaves it one literal.
fn random_theory(mut s: Solver, table: &Table, rng: &mut Rng, vars: u32) {
    let mut hidden = Vec::new();
    for _ in 0..rng.below(u64::from(vars)) {
        random_clauses(rng, vars, &mut hidden);
    }
    let mut table = table.clone();
    for c in &mut hidden {
        c.sort_unstable();
        c.dedup();
        table.restrict(c);
    }
    hidden.retain(|c| !c.iter().any(|&l| c.contains(&!l)));
    s.proof = None;
    let step = match rng.below(2) {
        0 => Limits::conflicts(u64::MAX),
        _ => Limits {
            conflicts: 1 + rng.below(4),
            propagations: 1 + rng.below(60),
        },
    };
    let answer = loop {
        let mut last: Vec<Lit> = Vec::new();
        let p = s.propagations;
        let answer = s.solve_with_theory(step, |trail, kept, _, _| {
            assert_eq!(trail[..kept], last[..kept]);
            last = trail.to_vec();
            let lemma = hidden.iter().find_map(|c| {
                if c.iter().any(|l| trail.contains(l)) {
                    return None;
                }
                let mut c = c.clone();
                c.sort_by_key(|&l| trail.contains(&!l));
                c.get(1).is_none_or(|&l| trail.contains(&!l)).then_some(c)
            });
            Ok::<_, core::convert::Infallible>(lemma)
        });
        assert!(s.propagations - p <= step.propagations);
        s.verify();
        match answer {
            Ok(Answer::Unknown) => {}
            Ok(answer) => break answer,
        }
    };
    match answer {
        Answer::Sat(m) => assert!(holds(&hidden, &m) && table.allows(&m)),
        _ => assert!(!table.feasible()),
    }
}

/// One random history of a solver: clauses added between searches of every kind, each answer
/// against the truth table of all the clauses so far.
pub(in crate::prove) fn random_history(seed: u64, opening: u64, tally: &mut Tally) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
    let vars = 6 + rng.below(6) as u32;
    let mut s = Solver::new();
    s.stress(opening);
    let logged = rng.chance(1, 2);
    if logged {
        s.log_proof();
    }
    for _ in 0..vars {
        s.new_var();
    }
    let mut clauses: Vec<Vec<Lit>> = Vec::new();
    let mut table = Table::all(vars);
    let mut lemmas = Vec::new();
    'history: for round in 0..1 + rng.below(4) {
        let dense = if round == 0 { 2 + rng.below(3) } else { 1 };
        let mut new = Vec::new();
        for _ in 0..dense * u64::from(vars) / (1 + rng.below(2)) {
            random_clauses(&mut rng, vars, &mut new);
        }
        let was = s.removed.is_empty();
        for c in &new {
            s.add_clause(c);
            table.restrict(c);
        }
        clauses.extend(new);
        tally.restored += usize::from(!was);
        for _ in 0..1 + rng.below(3) {
            s.verify();
            match rng.below(10) {
                0..=3 => {
                    // In one call or in small ones, perhaps not to the end.
                    let step = match rng.below(3) {
                        0 => Limits::conflicts(u64::MAX),
                        1 => Limits::conflicts(1 + rng.below(4)),
                        _ => Limits {
                            conflicts: u64::MAX,
                            propagations: 1 + rng.below(60),
                        },
                    };
                    let mut left = if rng.chance(1, 4) { 3 } else { usize::MAX };
                    let answer = loop {
                        let (c, p) = (s.conflicts, s.propagations);
                        let a = s.solve_within(step);
                        assert!(s.conflicts - c <= step.conflicts);
                        assert!(s.propagations - p <= step.propagations);
                        left -= 1;
                        if a != Answer::Unknown || left == 0 {
                            break a;
                        }
                    };
                    tally.removed += usize::from(!s.removed.is_empty());
                    match answer {
                        Answer::Sat(m) => {
                            assert!(holds(&clauses, &m), "seed {seed}: not a model");
                            tally.models += 1;
                        }
                        Answer::Unsat => {
                            assert!(
                                !table.feasible(),
                                "seed {seed}: refuted a formula with models"
                            );
                            assert!(s.is_unsat());
                            tally.refuted += 1;
                            break 'history;
                        }
                        Answer::Unknown => {}
                    }
                }
                4 | 5 => {
                    let len = rng.below(5);
                    let assumed = random_lits(&mut rng, vars, len);
                    let limits = Limits {
                        conflicts: u64::MAX,
                        propagations: match rng.below(4) {
                            0 => 1 + rng.below(60),
                            _ => u64::MAX,
                        },
                    };
                    let p = s.propagations;
                    let answer = s.solve_assuming(&assumed, limits);
                    assert!(s.propagations - p <= limits.propagations);
                    match answer {
                        Answer::Sat(m) => {
                            assert!(holds(&clauses, &m), "seed {seed}: not a model");
                            assert!(assumed.iter().all(|l| m[l.var() as usize] != l.is_neg()));
                            tally.models += 1;
                        }
                        Answer::Unsat => {
                            assert!(s.failed.iter().all(|l| assumed.contains(l)));
                            assert!(!table.with(&s.failed).feasible(), "seed {seed}: core");
                            if s.is_unsat() {
                                assert!(!table.feasible());
                                break 'history;
                            }
                            tally.cores += 1;
                        }
                        Answer::Unknown => assert!(limits.propagations < u64::MAX),
                    }
                }
                6 => {
                    let len = 1 + rng.below(3);
                    let lemma = random_lits(&mut rng, vars, len);
                    let before = s.rejected_lemmas;
                    s.add_rup_clause(&lemma);
                    if s.rejected_lemmas == before {
                        let negated: Vec<Lit> = lemma.iter().map(|&l| !l).collect();
                        assert!(!table.with(&negated).feasible(), "seed {seed}: lemma");
                        tally.lemmas += 1;
                        lemmas.push(lemma);
                    }
                }
                7 => {
                    // Proved by another solver of the same clauses, as a sweep does.
                    let mut other = s.clone();
                    other.proof = logged.then(Vec::new);
                    // (What it fixes on the way, it does not log again in a lemma.)
                    let assumed = random_lits(&mut rng, vars, 2);
                    other.solve_assuming(&assumed, Limits::conflicts(4));
                    let mut proved = Vec::new();
                    for _ in 0..1 + rng.below(3) {
                        let mut lemma = random_lits(&mut rng, vars, 2);
                        if let Some(c) = clauses.get(rng.below(8) as usize) {
                            // (One that is there already, perhaps.)
                            lemma.clone_from(c);
                        }
                        if lemma.iter().any(|&l| lemma.contains(&!l)) {
                            continue;
                        }
                        let before = other.rejected_lemmas;
                        other.add_rup_clause(&lemma);
                        if other.rejected_lemmas == before {
                            proved.push(lemma);
                        }
                    }
                    tally.imported += proved.len();
                    s.import(other.take_proof().unwrap_or_default(), &proved);
                }
                8 => {
                    random_theory(s.clone(), &table, &mut rng, vars);
                    tally.theories += 1;
                }
                _ => s = s.clone(),
            }
            if s.is_unsat() {
                break 'history;
            }
            let mut exported = Table::all(vars);
            s.export(&mut |c| exported.restrict(c));
            assert!(exported == table, "seed {seed}: export");
        }
    }
    if s.is_unsat() {
        assert!(!table.feasible(), "seed {seed}");
        let mut exported = Table::all(vars);
        s.export(&mut |c| exported.restrict(c));
        assert!(!exported.feasible());
    } else {
        s.verify();
    }
    if logged {
        tally.proofs += 1;
        let proof = s.take_proof().unwrap();
        let checked = if s.is_unsat() {
            drup::check(&clauses, &proof)
        } else {
            drup::check_prefix(&clauses, &proof)
        };
        checked.unwrap_or_else(|e| panic!("seed {seed}: {e}"));
    }
}

#[test]
fn every_search_agrees_with_truth_tables_under_constant_inprocessing() {
    // (These formulas are decided within the real opening, and mostly after a short one.)
    for opening in [0, 10, OPENING] {
        let mut tally = Tally::default();
        for seed in 0..2000 {
            random_history(seed, opening, &mut tally);
        }
        let t = &tally;
        for met in [
            t.models, t.refuted, t.cores, t.lemmas, t.imported, t.theories, t.proofs,
        ] {
            assert!(met > 100, "{tally:?}");
        }
        if opening == OPENING {
            assert_eq!(t.removed, 0);
        } else {
            assert!(t.removed > 100 && t.restored > 100, "{tally:?}");
        }
    }
}

/// One pigeon more than there are holes.
fn pigeons(n: u32) -> Solver {
    let mut s = Solver::new();
    let at = |p: u32, h: u32| Lit::new(p * (n - 1) + h, false);
    for _ in 0..n * (n - 1) {
        s.new_var();
    }
    for p in 0..n {
        s.add_clause(&(0..n - 1).map(|h| at(p, h)).collect::<Vec<_>>());
        for q in 0..p {
            for h in 0..n - 1 {
                s.add_clause(&[!at(p, h), !at(q, h)]);
            }
        }
    }
    s
}

/// A round goes over every clause, so with many that the search never looks at it comes later.
#[test]
fn a_round_of_inprocessing_waits_for_as_much_search() {
    let spent = |idle: u32| {
        let mut s = pigeons(9);
        s.pace.opening = Some(0);
        let first = s.num_vars();
        for v in 0..200 {
            s.add_clause(&[Lit::new(first + v, false), Lit::new(first + v + 1, false)]);
        }
        let long: Vec<Lit> = (0..200).map(|v| Lit::new(first + v, false)).collect();
        for _ in 0..idle {
            s.add_clause(&long);
        }
        assert_eq!(s.solve_within(Limits::conflicts(4000)), Answer::Unknown);
        s.upkeep.spent
    };
    assert!(spent(0) > 0);
    assert_eq!(spent(20_000), 0);
}

/// Inprocessing is charged at the search's own rate: a propagation is a tick or more, so no
/// more propagations are charged than ticks were spent, however many rounds there were.
#[test]
fn charges_for_inprocessing_do_not_grow_by_themselves() {
    let mut s = pigeons(7);
    s.stress(0);
    assert_eq!(s.solve_within(Limits::conflicts(u64::MAX)), Answer::Unsat);
    assert!(s.upkeep.spent > 0);
    let charged = s.upkeep.charged();
    assert!(
        charged <= s.upkeep.spent,
        "{charged} for {}",
        s.upkeep.spent
    );
}

/// The other solver has fixed a literal of the clause, which it does not log again. Here the
/// clause is there already, and one of the two copies goes.
#[test]
fn a_checker_keeps_a_clause_that_was_imported_twice() {
    let [a, b] = [Lit::new(0, false), Lit::new(1, false)];
    let clauses = [vec![!a, b], vec![a, !b], vec![!a, !b]];
    let solver = || {
        let mut s = Solver::new();
        s.log_proof();
        for c in &clauses {
            s.add_clause(c);
        }
        s
    };
    let mut other = solver();
    let limits = Limits::conflicts(u64::MAX);
    assert_eq!(other.solve_assuming(&[a], limits), Answer::Unsat);
    assert!(other.add_rup_clause(&clauses[1]));
    assert_eq!(other.rejected_lemmas, 0);

    let mut s = solver();
    s.import(other.take_proof().unwrap(), &clauses[1..2]);
    s.stress(0);
    assert!(matches!(s.solve_within(limits), Answer::Sat(_)));
    let proof = s.take_proof().unwrap();
    assert!(proof.iter().any(|step| matches!(step, Step::Delete(_))));
    assert_eq!(drup::check_prefix(&clauses, &proof), Ok(()));
}

#[test]
fn either_falsified_watch_preserves_the_other_across_backtracking() {
    let clause = [Lit::pos(0), Lit::neg(1), Lit::pos(2), Lit::neg(3)];
    for watches in [[clause[0], clause[1]], [clause[1], clause[0]]] {
        let mut s = Solver::new();
        assert!(s.add_clause_watching(&clause, watches));
        let mut assumptions = clause.map(|l| !l);
        for _ in 0..clause.len() {
            let Answer::Sat(model) = s.solve_assuming(&assumptions[..3], Limits::conflicts(10))
            else {
                panic!("the remaining literal can satisfy the clause");
            };
            let forced = !assumptions[3];
            assert_ne!(model[forced.var() as usize], forced.is_neg());
            assert_eq!(
                s.solve_assuming(&assumptions, Limits::conflicts(10)),
                Answer::Unsat
            );
            assumptions.rotate_left(1);
        }
    }
}

#[test]
fn a_lemma_is_added_only_when_propagation_confirms_it() {
    let mut s = Solver::new();
    s.log_proof();
    let (a, b, c) = (s.new_var(), s.new_var(), s.new_var());
    // a = b and b = c.
    for (x, y) in [(a, b), (b, c)] {
        assert!(s.add_clause(&[Lit::neg(x), Lit::pos(y)]));
        assert!(s.add_clause(&[Lit::pos(x), Lit::neg(y)]));
    }
    // a = c follows by unit propagation: kept, and logged as a proof step.
    assert!(s.add_rup_clause(&[Lit::neg(a), Lit::pos(c)]));
    assert_eq!(s.rejected_lemmas, 0);
    let logged = s.proof_steps().unwrap().len();
    // a != c does not follow (and is false): dropped, not logged, the formula intact.
    assert!(s.add_rup_clause(&[Lit::neg(a), Lit::neg(c)]));
    assert_eq!(s.rejected_lemmas, 1);
    assert_eq!(s.proof_steps().unwrap().len(), logged);
    assert!(s.add_clause(&[Lit::pos(a)]));
    assert!(matches!(s.solve(1000), Answer::Sat(_)));
}

#[test]
fn a_tautology_or_a_satisfied_lemma_follows() {
    let mut s = Solver::new();
    let (a, b) = (s.new_var(), s.new_var());
    assert!(s.add_clause(&[Lit::pos(a)]));
    assert!(s.add_rup_clause(&[Lit::pos(b), Lit::neg(b)]));
    assert!(s.add_rup_clause(&[Lit::pos(a), Lit::pos(b)]));
    assert_eq!(s.rejected_lemmas, 0);
}

#[test]
fn conflicts_on_partial_trails_agree_with_truth_tables() {
    let mut rng = Rng(7076831);
    let mut backtracks = 0;
    let mut implications = 0;
    let mut totals = [0; 2];
    for _ in 0..800 {
        let n = 5 + rng.below(5) as usize;
        let mut s = Solver::new();
        for _ in 0..n {
            s.new_var();
        }
        let mut clauses = Vec::new();
        for _ in 0..10 + rng.below(38) {
            let mut clause = Vec::new();
            let mut used = 0;
            let width = 2 + rng.below(3) as usize;
            while clause.len() < width {
                let i = rng.below(n as u64) as u32;
                if used & (1 << i) == 0 {
                    used |= 1 << i;
                    clause.push(Lit::new(i, rng.chance(1, 2)));
                }
            }
            clauses.push(clause);
        }
        let split = clauses.len() / 2;
        for c in &clauses[..split] {
            s.add_clause(c);
        }
        let mut previous = Vec::new();
        let answer = s
            .solve_with_theory(Limits::conflicts(10000), |trail, keep, _, _| {
                assert_eq!(&previous[..keep], &trail[..keep]);
                backtracks += usize::from(keep < previous.len());
                previous.clear();
                previous.extend_from_slice(trail);
                let lemma = clauses[split..].iter().find_map(|c| {
                    if c.iter().any(|l| trail.contains(l)) {
                        return None;
                    }
                    let mut unset = c.iter().enumerate().filter(|(_, l)| !trail.contains(&!**l));
                    let mut reason = c.clone();
                    if let Some((i, _)) = unset.next() {
                        if unset.next().is_some() {
                            return None;
                        }
                        implications += 1;
                        reason.swap(i, 0);
                    }
                    Some(reason)
                });
                Ok::<_, ()>(lemma)
            })
            .unwrap();
        let valid = |bits: usize| {
            clauses
                .iter()
                .all(|c| c.iter().any(|l| (bits >> l.var() & 1 != 0) != l.is_neg()))
        };
        let feasible = (0..1 << n).any(valid);
        match answer {
            Answer::Sat(m) => {
                let bits = m
                    .iter()
                    .enumerate()
                    .fold(0, |v, (i, &b)| v | (usize::from(b) << i));
                assert!(feasible && valid(bits));
            }
            Answer::Unsat => assert!(!feasible),
            Answer::Unknown => panic!("small problem should be decided"),
        }
        totals[feasible as usize] += 1;
    }
    assert!(backtracks > 200 && implications > 500 && totals.into_iter().all(|k| k > 100));
}
