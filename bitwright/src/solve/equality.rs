//! Ground equality with uninterpreted functions (including read-only
//! arrays). SAT controls the Boolean structure and a reversible union-find
//! checks the congruence of applications along its trail. Ignoring finite
//! cardinalities and treating concatenation as an uninterpreted constructor
//! is a relaxation: refutations carry over. A satisfying assignment must
//! pass evaluation on the original words and arrays before we return it.

mod arrays;
mod closure;
mod guarded;
mod images;
mod projection;
mod symmetry;
mod tables;
mod writes;

use super::{BitVec, Context, Deadline, Error, Expr, Model, holds_with_arrays_until, prove};
use crate::engine::budget::{Counter, Meter};
use crate::expr::{ArraySymbolId, OpCode};
use crate::hash::{IdMap, IdSet};
use crate::prove::{
    aig::{Aig, Cnf, FALSE, L, TRUE},
    sat::{self, Lit},
};
use closure::{Closure, Fact, Facts};
use std::collections::HashSet;

struct Application {
    // Array symbol expression or the reserved tag for concatenation.
    op: u32,
    args: [usize; 2],
    result: usize,
}

struct Formula {
    g: Aig,
    assertions: Vec<L>,
    /// Model outputs that may be unreachable after eliminating a name.
    definitions: Vec<L>,
    equalities: IdMap<[usize; 2], L>,
    triangles: Vec<[L; 3]>,
    bools: IdMap<u32, L>,
    terms: IdMap<u32, usize>,
    /// Indices zero and one are the Boolean constants.
    constants: Vec<bool>,
    applications: Vec<Application>,
    single_reads: IdSet<u32>,
    /// Boolean expressions used by functions also participate in equality.
    guards: Vec<(usize, L)>,
}

impl Formula {
    fn new() -> Self {
        Self {
            g: Aig::new(),
            assertions: Vec::new(),
            definitions: Vec::new(),
            equalities: IdMap::default(),
            triangles: Vec::new(),
            bools: IdMap::default(),
            terms: IdMap::default(),
            constants: vec![true, true],
            applications: Vec::new(),
            single_reads: IdSet::default(),
            guards: Vec::new(),
        }
    }

    fn eq(&mut self, a: usize, b: usize) -> L {
        if a == b {
            return TRUE;
        }
        let key = [a.min(b), a.max(b)];
        *self.equalities.entry(key).or_insert_with(|| self.g.input())
    }

    fn term(&mut self, id: u32, fixed: bool) -> usize {
        if let Some(&v) = self.terms.get(&id) {
            return v;
        }
        let v = self.constants.len();
        self.terms.insert(id, v);
        self.constants.push(fixed);
        if let Some(&l) = self.bools.get(&id) {
            self.guards.push((v, l));
        }
        v
    }

    /// A table observed at only one key can always be constant. Even a
    /// large index expression can then be omitted unless it has another
    /// use. Keep the original symbols to construct a complete model.
    /// This path runs only on read-only arrays without array equality.
    fn single_reads(
        cx: &Context,
        roots: &[u32],
        order: &mut Vec<u32>,
        meter: &mut Meter<'_>,
    ) -> Option<Self> {
        meter
            .charge(Counter::NodeVisits, 3 * order.len() as u64)
            .ok()?;
        let mut single = IdMap::default();
        for &id in order.iter() {
            let n = cx.node(id);
            if n.op == OpCode::ArrSelect {
                single
                    .entry(n.a)
                    .and_modify(|r| *r = None)
                    .or_insert(Some(id));
            }
        }
        let reads: IdSet<_> = single.into_values().flatten().collect();
        if reads.is_empty() {
            return None;
        }
        let mut live: IdSet<_> = roots.iter().copied().collect();
        for &id in order.iter().rev() {
            if live.contains(&id) && !reads.contains(&id) {
                live.extend(cx.node(id).children());
            }
        }
        order.retain(|&id| {
            live.contains(&id) || matches!(cx.node(id).op, OpCode::Sym | OpCode::ArrSym)
        });
        Self::load(cx, roots, order, reads)
    }

    /// Reuse a gate for a Boolean name when its first use defines it.
    /// The equality must itself be asserted. Postorder guarantees that
    /// the right side is already available and cannot depend on the name
    /// if we have not seen it as a child. Other equations, including
    /// repeated or cyclic definitions, are checked normally.
    fn load(cx: &Context, roots: &[u32], order: &[u32], reads: IdSet<u32>) -> Option<Self> {
        let mut f = Formula::new();
        f.single_reads = reads;
        let bindings = if roots.len() >= 64 {
            roots.iter().copied().collect::<IdSet<_>>()
        } else {
            IdSet::default()
        };
        let mut used = IdSet::default();
        for &id in order {
            if !bindings.is_empty() {
                let n = cx.node(id);
                if n.op == OpCode::Eq && cx.node(n.a).width == 1 && bindings.contains(&id) {
                    for (left, right) in [(n.a, n.b), (n.b, n.a)] {
                        if cx.node(left).op == OpCode::Sym && !used.contains(&left) {
                            let l = f.bools[&right];
                            f.bools.insert(left, l);
                            f.definitions.push(l);
                            break;
                        }
                    }
                }
                for v in n.children() {
                    if cx.node(v).op == OpCode::Sym && cx.node(v).width == 1 {
                        used.insert(v);
                    }
                }
            }
            f.read(cx, id)?;
        }
        f.assertions.extend(roots.iter().map(|id| f.bools[id]));
        Some(f)
    }

    /// Translate the Boolean skeleton. Concat is used to pack arguments
    /// into a table index. A word-valued ite equals its selected branch.
    fn read(&mut self, cx: &Context, id: u32) -> Option<()> {
        let n = cx.node(id);
        if n.op == OpCode::ArrSym {
            return Some(());
        }
        if n.width == 1 {
            let l = match n.op {
                OpCode::Const => {
                    if cx.const_val(id)?.is_zero() {
                        FALSE
                    } else {
                        TRUE
                    }
                }
                OpCode::Sym | OpCode::ArrSelect => self.g.input(),
                OpCode::Not => self.bools[&n.a] ^ 1,
                OpCode::And => self.g.and(self.bools[&n.a], self.bools[&n.b]),
                OpCode::Or => self.g.or(self.bools[&n.a], self.bools[&n.b]),
                OpCode::Xor => self.g.xor(self.bools[&n.a], self.bools[&n.b]),
                OpCode::Select => self
                    .g
                    .mux(self.bools[&n.a], self.bools[&n.b], self.bools[&n.c]),
                OpCode::Eq | OpCode::Ne => {
                    let eq = if cx.node(n.a).width == 1 {
                        self.g.xor(self.bools[&n.a], self.bools[&n.b]) ^ 1
                    } else {
                        self.eq(self.terms[&n.a], self.terms[&n.b])
                    };
                    eq ^ u32::from(n.op == OpCode::Ne)
                }
                _ => return None,
            };
            self.bools.insert(id, l);
            if n.op != OpCode::ArrSelect {
                return Some(());
            }
        }
        let result = self.term(id, n.op == OpCode::Const);
        match n.op {
            OpCode::Sym | OpCode::Const => {}
            OpCode::ArrSelect if self.single_reads.contains(&id) => {}
            OpCode::ArrSelect if cx.node(n.a).op == OpCode::ArrSym => {
                let arg = self.term(n.b, false);
                self.applications.push(Application {
                    op: n.a,
                    args: [arg, arg],
                    result,
                });
            }
            // Concat(false, x) folds to zext(x). Restore the
            // Boolean argument so f(false, x) also equals f(b, y)
            // when the trail forces b = false and x = y.
            OpCode::Zext if n.width == cx.node(n.a).width + 1 => {
                let arg = self.term(n.a, false);
                self.applications.push(Application {
                    op: u32::MAX,
                    args: [0, arg],
                    result,
                });
            }
            OpCode::Concat => {
                let args = [self.term(n.a, false), self.term(n.b, false)];
                self.applications.push(Application {
                    op: u32::MAX,
                    args,
                    result,
                });
            }
            OpCode::Select => {
                let cond = self.bools[&n.a];
                let a = self.eq(result, self.terms[&n.b]);
                let b = self.eq(result, self.terms[&n.c]);
                self.assertions.push(self.g.mux(cond, a, b));
            }
            _ => return None,
        }
        Some(())
    }

    /// Eliminate degree-one and degree-two vertices from a sparse equality
    /// graph. The three triangle clauses let SAT propagate through a long
    /// chain even if every link is presented as a choice of two paths.
    /// We keep the original edges too and leave dense regions to closure.
    fn triangulate(&mut self) {
        let mut adj = vec![IdSet::default(); self.constants.len()];
        for &[a, b] in self.equalities.keys() {
            adj[a].insert(b);
            adj[b].insert(a);
        }
        let mut small: Vec<_> = (0..adj.len()).filter(|&v| adj[v].len() <= 2).collect();
        while let Some(v) = small.pop() {
            let mut it = adj[v].iter().copied();
            let Some(a) = it.next() else {
                continue;
            };
            if let Some(b) = it.next() {
                let (a, b) = (a.min(b), a.max(b));
                let triangle = [self.eq(a, v), self.eq(b, v), self.eq(a, b)];
                self.triangles.push(triangle);
                adj[a].insert(b);
                adj[b].insert(a);
                adj[b].remove(&v);
                if adj[b].len() <= 2 {
                    small.push(b);
                }
                adj[a].remove(&v);
                if adj[a].len() <= 2 {
                    small.push(a);
                }
            } else {
                adj[a].remove(&v);
                if adj[a].len() <= 2 {
                    small.push(a);
                }
            }
            adj[v].clear();
        }
    }

    fn encode(&self, sat: &mut sat::Solver) -> (Cnf, Vec<Facts>) {
        let mut roots = self.assertions.clone();
        roots.extend(self.definitions.iter().copied());
        roots.extend(self.equalities.values().copied());
        roots.extend(self.guards.iter().map(|&(_, l)| l));
        let mut cnf = Cnf::encode(&self.g, &roots, sat, false);
        for &l in &self.assertions {
            cnf.assert(l, sat);
        }
        for &triangle in &self.triangles {
            let [a, b, c] = triangle.map(|l| cnf.lit(l));
            sat.add_clause(&[!a, !b, c]);
            sat.add_clause(&[!a, b, !c]);
            sat.add_clause(&[a, !b, !c]);
        }
        let mut facts = vec![Facts::default(); sat.num_vars() as usize * 2];
        for (&terms, &l) in &self.equalities {
            let x = cnf.lit(l);
            facts[x.0 as usize].push(Fact { terms, equal: true });
            facts[(!x).0 as usize].push(Fact {
                terms,
                equal: false,
            });
        }
        for &(v, l) in &self.guards {
            let x = cnf.lit(l);
            facts[x.0 as usize].push(Fact {
                terms: [v, 1],
                equal: true,
            });
            facts[(!x).0 as usize].push(Fact {
                terms: [v, 0],
                equal: true,
            });
        }
        (cnf, facts)
    }

    fn instance(&self, symmetry: &[Vec<L>]) -> (sat::Solver, Cnf, Vec<Facts>) {
        let mut solver = sat::Solver::new();
        let (cnf, facts) = self.encode(&mut solver);
        for c in symmetry {
            let clause: Vec<_> = c.iter().map(|&l| cnf.lit(l)).collect();
            solver.add_clause(&clause);
        }
        (solver, cnf, facts)
    }

    /// Assign distinct fresh words to unfixed classes, respecting all
    /// literals of that width. If a finite domain runs out, leave it to
    /// the bit-vector solver. Compute actual packed keys for table entries.
    fn model(
        &self,
        cx: &Context,
        order: &[u32],
        classes: &Closure<'_>,
        cnf: &Cnf,
        bits: &[bool],
    ) -> Option<(Model, crate::ArrayModel)> {
        let mut assigned = IdMap::default();
        let mut reserved = HashSet::new();
        for &id in order {
            if cx.node(id).width != 1
                && let Some(v) = cx.const_val(id)
            {
                assigned.insert(classes.root(self.terms[&id]), v);
                reserved.insert(v);
            }
        }
        let mut next = [0u64; 513];
        let mut values = IdMap::default();
        let mut model = Vec::new();
        let mut arrays = Vec::new();
        let mut tables = IdMap::default();
        for &id in order {
            let n = cx.node(id);
            if n.op == OpCode::ArrSym {
                let sym = ArraySymbolId(n.a);
                let key = cx.array_symbol_key(sym)?.clone();
                let (idx, elem) = cx.array_symbol_sort(sym)?;
                tables.insert(id, arrays.len());
                arrays.push((key, crate::ConcreteArray::constant(idx, BitVec::zero(elem))));
                continue;
            }
            let v = if n.width == 1 {
                BitVec::from_bool(cnf.value(self.bools[&id], bits))
            } else if n.op == OpCode::Zext {
                BitVec::zext(&values[&n.a], cx.width_of(id)).ok()?
            } else if n.op == OpCode::Concat {
                BitVec::concat(&values[&n.a], &values[&n.b]).ok()?
            } else {
                let class = classes.root(self.terms[&id]);
                if let Some(&v) = assigned.get(&class) {
                    v
                } else {
                    let i = &mut next[n.width as usize];
                    loop {
                        if n.width < 64 && *i >= 1u64 << n.width {
                            return None;
                        }
                        let v = BitVec::wrapping_from_u64(cx.width_of(id), *i);
                        *i += 1;
                        if !reserved.contains(&v) {
                            assigned.insert(class, v);
                            break v;
                        }
                    }
                }
            };
            values.insert(id, v);
            match n.op {
                OpCode::Sym => model.push((cx.symbol_key(crate::SymbolId(n.a))?.clone(), v)),
                OpCode::ArrSelect => {
                    let table = &mut arrays[tables[&n.a]].1;
                    if self.single_reads.contains(&id) {
                        table.default = v;
                        continue;
                    }
                    if table
                        .entries
                        .insert(values[&n.b], v)
                        .is_some_and(|old| old != v)
                    {
                        return None;
                    }
                }
                _ => {}
            }
        }
        Some((model, arrays))
    }
}

/// Use only the exact index partition algorithm on a separate array problem.
/// Inapplicable shapes and exhausted budgets return no decision.
#[cfg(feature = "smtlib")]
pub(crate) fn array_partition(
    cx: &mut Context,
    es: &[Expr],
    cfg: &prove::Config,
    deadline: Option<Deadline<'_>>,
) -> Option<Result<(Model, crate::ArrayModel), ()>> {
    let order = cx.post_order_ids(&es.iter().map(|e| e.index()).collect::<Vec<_>>());
    if order.len() > cfg.max_nodes.min(1 << 18) {
        return None;
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
    match arrays::attempt(cx, es, &order, &mut meter)? {
        (prove::IncrementalAnswer::Sat(m), Some(a)) => {
            holds_with_arrays_until(cx, es, &m, &a, deadline)
                .ok()??
                .then_some(Ok((m, a)))
        }
        (prove::IncrementalAnswer::Unsat(_), _) => Some(Err(())),
        _ => None,
    }
}

type Decision = (prove::IncrementalAnswer, Option<crate::ArrayModel>);

pub(super) fn attempt(
    cx: &mut Context,
    es: &[Expr],
    cfg: &mut prove::Config,
    deadline: Option<Deadline<'_>>,
    arrays: bool,
) -> Result<Option<Decision>, Error> {
    if !cfg.simplify || cfg.certificate || cfg.max_conflicts == 0 || cfg.max_propagations == 0 {
        return Ok(None);
    }
    if !arrays
        && let [e] = es
        && prove::miter::ranked::candidate(cx, *e, cfg)
    {
        let mut meter = Meter::new(cfg.simplify_budget, deadline);
        let result = prove::miter::ranked::refute(cx, *e, cfg, &mut meter);
        cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
        if result == Some(true) {
            return Ok(Some((prove::IncrementalAnswer::Unsat(vec![0]), None)));
        }
    }
    // A single word identity or a small chain of assignments belongs to
    // the existing simplifier. Avoid a second DAG walk on that common path.
    if !arrays
        && es.len() < 4
        && !es
            .iter()
            .any(|e| matches!(cx.node(e.index()).op, OpCode::And | OpCode::Or))
    {
        return Ok(None);
    }
    let mut meter = Meter::new(cfg.simplify_budget, deadline);
    let mut retry_trial = false;
    let mut run = || -> Option<Decision> {
        let roots: Vec<_> = es.iter().map(|e| e.index()).collect();
        let mut order = cx.post_order_ids(&roots);
        if order.len() > cfg.max_nodes.min(1 << 18) || !arrays && order.len() < 24 {
            return None;
        }
        if !arrays && order.iter().all(|&id| cx.node(id).width == 1) {
            return None;
        }
        meter.charge(Counter::NodeVisits, order.len() as u64).ok()?;
        if arrays && prove::order::refute(cx, es, &order, cfg, &mut meter) {
            return Some((
                prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                None,
            ));
        }
        if arrays
            && order.iter().any(|&v| {
                matches!(
                    cx.node(v).op,
                    OpCode::ArrStore | OpCode::ArrConst | OpCode::ArrEq | OpCode::ArrIte
                )
            })
        {
            if writes::refute(cx, es, &mut meter)?
                || prove::cells::refute(cx, es, &order, cfg, &mut meter)
            {
                return Some((
                    prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                    None,
                ));
            }
            if let Some(answer) = prove::payload::attempt(cx, es, &order, cfg, &mut meter) {
                return Some(answer);
            }
            if prove::read_eq::refute(cx, es, &order, cfg, &mut meter) {
                return Some((
                    prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                    None,
                ));
            }
            return arrays::attempt(cx, es, &order, &mut meter).or_else(|| {
                retry_trial = true;
                writes::trial(cx, &order, &mut meter)
            });
        }
        if let Some(answer) = guarded::trial(cx, es, &order, cfg, &mut meter, deadline) {
            return Some(answer);
        }
        if arrays && prove::miter::refute(cx, es, &order, cfg, &mut meter) {
            return Some((prove::IncrementalAnswer::Unsat(vec![0]), None));
        }
        let mut f = match Formula::load(cx, &roots, &order, IdSet::default()) {
            Some(f) => f,
            None if arrays => Formula::single_reads(cx, &roots, &mut order, &mut meter)?,
            None => return None,
        };
        if f.applications.is_empty() && f.equalities.is_empty() && f.single_reads.is_empty() {
            return None;
        }
        let mut allowance = cfg.limits();
        if tables::refute(&f, cfg.max_nodes, &mut allowance, &mut meter) {
            return Some((
                prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                None,
            ));
        }
        let symmetry = f.symmetry(&mut meter).unwrap_or_default();
        f.triangulate();
        if f.g.len() > cfg.max_nodes {
            return None;
        }
        let large = f.applications.len() >= 32 && f.equalities.len() >= 8;
        let eager = large && !f.guards.is_empty();
        if eager && f.refute_images(&symmetry, cfg.max_nodes, &mut allowance, &mut meter) {
            return Some((
                prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                None,
            ));
        }
        let (mut sat, cnf, facts) = f.instance(&symmetry);
        let _ = f.project(
            &mut sat,
            &cnf,
            &facts,
            &mut meter,
            allowance.propagations,
            cfg.max_nodes,
        );
        let mut classes = Closure::new(&f.constants, &f.applications);
        if !f.applications.is_empty() {
            classes.observe(&facts);
        }
        // Give the ordinary congruence solver the first decisions for
        // word-valued applications. Boolean tables already expose result
        // bits, making the propositional attempt cheaper to try first.
        let mut staged = large && !eager;
        let result = loop {
            let mut limits = allowance;
            limits.propagations = limits.propagations.saturating_sub(sat.propagations);
            limits.conflicts = limits.conflicts.min(50_000).saturating_sub(sat.conflicts);
            if staged {
                limits.conflicts = limits.conflicts.min(4096);
                limits.propagations = limits.propagations.min(400_000);
            }
            let answer = sat
                .solve_with_theory(limits, |trail, keep, _, _| {
                    classes.check(trail, keep, &facts, &mut meter)
                })
                .ok()?;
            if !staged || !matches!(answer, sat::Answer::Unknown) {
                break answer;
            }
            staged = false;
            let mut spare = sat::Limits {
                conflicts: allowance.conflicts.saturating_sub(sat.conflicts),
                propagations: allowance.propagations.saturating_sub(sat.propagations),
            };
            if f.refute_images(&symmetry, cfg.max_nodes, &mut spare, &mut meter) {
                break sat::Answer::Unsat;
            }
            allowance.conflicts = spare.conflicts.saturating_add(sat.conflicts);
            allowance.propagations = spare.propagations.saturating_add(sat.propagations);
        };
        match result {
            sat::Answer::Sat(bits) => {
                let (model, arrays) = f.model(cx, &order, &classes, &cnf, &bits)?;
                Some((
                    prove::IncrementalAnswer::Sat(model),
                    (!arrays.is_empty()).then_some(arrays),
                ))
            }
            sat::Answer::Unsat => Some((
                prove::IncrementalAnswer::Unsat((0..es.len()).collect()),
                None,
            )),
            sat::Answer::Unknown => None,
        }
    };
    let mut answer = run();
    cfg.simplify_budget = cfg.simplify_budget.saturating_sub(&meter.spent);
    if let Some((prove::IncrementalAnswer::Sat(model), tables)) = &mut answer {
        let hold =
            holds_with_arrays_until(cx, es, model, tables.as_deref().unwrap_or(&[]), deadline)?;
        if hold == Some(false) && retry_trial {
            // A disabled guard may admit a simple model. Try the other
            // control polarity with uniform array defaults. As above, the
            // original assertions must all hold before returning it.
            for (_, v) in model.iter_mut() {
                if v.width().bits() == 1 {
                    *v = crate::BitVec::from_bool(v.is_zero());
                }
            }
            for (_, array) in tables.iter_mut().flatten() {
                array.entries.clear();
            }
            if holds_with_arrays_until(cx, es, model, tables.as_deref().unwrap_or(&[]), deadline)?
                != Some(true)
            {
                return Ok(None);
            }
        } else if hold != Some(true) {
            return Ok(None);
        }
    }
    Ok(answer)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BinOp, CmpOp, UnOp, Width,
        solve::{Config, DecidedBy, Solver, Status, Tier},
    };

    #[test]
    fn tables_boolean_keys_and_conditions_track_assumptions() -> Result<(), Error> {
        let mut cx = Context::new();
        let w = Width::W64;
        let x = cx.symbol("x", w)?;
        let y = cx.symbol("y", w)?;
        let b = cx.symbol("b", Width::W1)?;
        let t = cx.bool(true)?;
        let f = cx.array_symbol("f", Width::new(65).unwrap(), w)?;
        let p = cx.array_symbol("p", w, Width::W1)?;
        let i = cx.concat(x, b)?;
        let j = cx.concat(y, t)?;
        let u = cx.array_select(f, i)?;
        let v = cx.array_select(f, j)?;
        let pu = cx.array_select(p, u)?;
        let pv = cx.array_select(p, v)?;
        let neq = cx.bin(BinOp::Xor, pu, pv)?;
        let a = cx.symbol("a", w)?;
        let ite = cx.select(b, x, a)?;
        let eq = cx.cmp(CmpOp::Eq, ite, y)?;
        let mut s = Solver::new(Config::default());
        s.assert(&cx, neq)?;
        s.assert(&cx, eq)?;
        assert_eq!(s.check_assuming(&mut cx, &[b])?, Status::Unsat);
        assert_eq!(s.decided_by(), Some(DecidedBy::Congruence));
        assert_eq!(s.tier(), Some(Tier::Simplifier));
        assert_eq!(s.unsat_core(&mut cx)?.unwrap().len(), 3);
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        assert_eq!(s.value(&mut cx, b)?, Some(BitVec::from_bool(false)));
        assert_ne!(s.value(&mut cx, pu)?, s.value(&mut cx, pv)?);
        assert_eq!(s.array_model().unwrap().len(), 2);
        s.push();
        s.assert(&cx, b)?;
        assert_eq!(s.check(&mut cx)?, Status::Unsat);
        s.pop(1)?;
        let nb = cx.un(UnOp::Not, b)?;
        assert_eq!(s.check_assuming(&mut cx, &[nb])?, Status::Sat);
        Ok(())
    }

    #[test]
    fn zero_extended_index_is_the_same_packed_boolean_key() -> Result<(), Error> {
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64)?;
        let y = cx.symbol("y", Width::W64)?;
        let b = cx.symbol("b", Width::W1)?;
        let zero = cx.bool(false)?;
        let table = cx.array_symbol("t", Width::new(65).unwrap(), Width::W8)?;
        let i = cx.concat(zero, x)?;
        let j = cx.concat(b, y)?;
        assert_eq!(cx.node(i.index()).op, OpCode::Zext);
        let u = cx.array_select(table, i)?;
        let v = cx.array_select(table, j)?;
        let ne = cx.cmp(CmpOp::Ne, u, v)?;
        let eq = cx.eq(x, y)?;
        let nb = cx.un(UnOp::Not, b)?;
        let mut s = Solver::new(Config::default());
        s.assert(&cx, ne)?;
        s.assert(&cx, eq)?;
        assert_eq!(s.check_assuming(&mut cx, &[nb])?, Status::Unsat);
        assert_eq!(s.decided_by(), Some(DecidedBy::Congruence));
        assert_eq!(s.check_assuming(&mut cx, &[b])?, Status::Sat);
        assert_eq!(s.decided_by(), Some(DecidedBy::Congruence));
        assert_ne!(s.value(&mut cx, u)?, s.value(&mut cx, v)?);
        Ok(())
    }

    #[test]
    fn named_boolean_gates_have_values_even_when_unused_or_defined_twice() -> Result<(), Error> {
        let mut cx = Context::new();
        let a = cx.symbol("a", Width::W32)?;
        let b = cx.symbol("b", Width::W32)?;
        let equal = cx.eq(a, b)?;
        let guard = cx.symbol("guard", Width::W1)?;
        let mut definitions = vec![];
        let mut previous = equal;
        for i in 0..96u64 {
            let name = cx.symbol(i, Width::W1)?;
            let body = cx.bin(BinOp::Xor, previous, guard)?;
            definitions.push(cx.eq(name, body)?);
            previous = name;
        }
        let spare = cx.symbol("spare", Width::W1)?;
        let value = cx.bin(BinOp::And, previous, guard)?;
        definitions.push(cx.eq(spare, value)?);
        definitions.extend([guard, equal]);
        // Only positive, asserted definitions can replace a symbol.
        let other = cx.symbol("other", Width::W1)?;
        let sub = cx.eq(other, guard)?;
        let choice = cx.bin(BinOp::Or, sub, guard)?;
        definitions.push(choice);
        let neg = cx.un(UnOp::Not, other)?;
        definitions.push(neg);
        let answer = attempt(
            &mut cx,
            &definitions,
            &mut prove::Config::default(),
            None,
            false,
        )?;
        let Some((prove::IncrementalAnswer::Sat(model), _)) = answer else {
            panic!("definitions should have a checked model")
        };
        assert!(crate::solve::holds_with_arrays(
            &mut cx,
            &definitions,
            &model,
            &[]
        )?);
        let mismatch = cx.eq(other, previous)?;
        definitions.push(mismatch);
        assert!(matches!(
            attempt(
                &mut cx,
                &definitions,
                &mut prove::Config::default(),
                None,
                false
            )?,
            Some((prove::IncrementalAnswer::Unsat(_), _))
        ));
        Ok(())
    }

    #[test]
    fn sparse_choices_do_not_require_enumerating_paths() -> Result<(), Error> {
        let mut cx = Context::new();
        let mut s = Solver::new(Config::default());
        let x = cx.symbol("start", Width::W32)?;
        let mut prev = x;
        for i in 0..256u64 {
            let next = cx.symbol(3 * i, Width::W32)?;
            let mut via = |v| {
                let z = cx.symbol(v, Width::W32)?;
                let a = cx.cmp(CmpOp::Eq, prev, z)?;
                let b = cx.cmp(CmpOp::Eq, z, next)?;
                cx.bin(BinOp::And, a, b)
            };
            let (a, b) = (via(3 * i + 1)?, via(3 * i + 2)?);
            let path = cx.bin(BinOp::Or, a, b)?;
            s.assert(&cx, path)?;
            prev = next;
        }
        let ne = cx.cmp(CmpOp::Ne, x, prev)?;
        assert_eq!(s.check_assuming(&mut cx, &[ne])?, Status::Unsat);
        assert_eq!(s.decided_by(), Some(DecidedBy::Congruence));
        assert_eq!(s.check(&mut cx)?, Status::Sat);
        assert_eq!(s.value(&mut cx, x)?, s.value(&mut cx, prev)?);
        Ok(())
    }
}
