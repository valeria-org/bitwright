//! One circuit and one search for many questions.

mod extensions;

use super::aig::{self, Aig, Cnf, L};
use super::arrays::{self, ArrayState};
use super::blast::Bits;
use super::fp::Forms;
use super::lazy::{self, Floor, Records};
use super::sat::{self, Backend, Limits, Lit, Solver};
use super::{
    Blaster, Config, ExtCall, LoweredCall, Model, Question, SampleMode, Simplifiers, Unknown,
    constant_when_complete, refine_ext_calls,
};
use crate::error::Error;
use crate::expr::{Context, Expr, ExtCallKey, OpCode};
use crate::hash::{IdMap, IdSet};
use crate::{BitVec, Checkpoint, SymbolKey, Width};

/// What an [`Incremental`] answers.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    /// The predicates hold together at these values of their symbols. Symbols
    /// exclusive to other questions on the same circuit are omitted.
    Sat(Model),
    /// They do not: the positions (in the slice asked about) of predicates that conflict,
    /// in order. Not a smallest such set: the ones the last conflict went through.
    Unsat(Vec<usize>),
    /// Not decided: why.
    Unknown(Unknown),
}

/// A circuit and a SAT search that outlive a question: each predicate asked about is added to
/// the circuit once, its clauses to the search once, and what the search learns stays, so a
/// sequence of related questions (a path condition that grows, a query against one) costs
/// what is new in each.
///
/// Predicates are assumed for the question that names them, never asserted for good: the
/// same `Incremental` answers any subset of what it has seen, in any order.
///
/// ```
/// use bitwright::prove::{Incremental, IncrementalAnswer as Answer, Limits};
/// use bitwright::{Context, ParseOptions, Width};
///
/// let mut cx = Context::new();
/// let o = ParseOptions::width(Width::W16);
/// let mut p = |s: &str| cx.parse(s, &o);
/// let (a, b, c) = (p("x * 3 == y")?, p("y <u 10")?, p("x >u 0x8000")?);
/// let mut inc = Incremental::new(1 << 20);
/// let limits = Limits::conflicts(10_000);
/// assert!(matches!(inc.solve(&mut cx, &[a, b], limits)?, Answer::Sat(_)));
/// // 3x < 10 leaves x = 0..3 and the x whose triple wraps: 0xaaab is one (y = 1).
/// assert!(matches!(inc.solve(&mut cx, &[a, b, c], limits)?, Answer::Sat(_)));
/// // y = 0 only for x = 0 (3 is odd), which is not above 0x8000.
/// let d = cx.parse("y == 0", &o)?;
/// let Answer::Unsat(core) = inc.solve(&mut cx, &[a, c, b, d], limits)? else {
///     panic!("x * 3 == 0 has one solution");
/// };
/// assert!([0, 1, 3].iter().all(|k| core.contains(k)));
/// // What it has seen it answers again in any combination, without building anything.
/// let gates = inc.nodes();
/// assert!(matches!(inc.solve(&mut cx, &[d, a], limits)?, Answer::Sat(_)));
/// assert_eq!(inc.nodes(), gates);
/// # Ok::<(), bitwright::Error>(())
/// ```
///
/// The search is bitwright's own ([`Incremental::new`]) or any other [`Backend`]
/// ([`Incremental::on`]).
#[derive(Debug)]
pub struct Incremental<B = Solver> {
    arena: Option<core::num::NonZeroU32>,
    g: Aig,
    bits: IdMap<u32, Bits>,
    pending_inputs: IdMap<u32, Bits>,
    floats: Forms,
    symbols: Vec<(u32, Bits)>,
    ext_calls: Vec<ExtCall>,
    /// Node to position in `symbols` or `ext_calls`, distinguished by opcode.
    input_slots: IdMap<u32, usize>,
    expansions: IdMap<u32, u32>,
    lowered: IdMap<ExtCallKey, LoweredCall>,
    arrays: ArrayState,
    /// The operations that are not in the circuit, with what they were told: it holds for
    /// every question.
    records: Option<Records>,
    /// Predicates whose complete circuits are constant zeros ([`constant_when_complete`]),
    /// which are not in this one.
    refuted: IdSet<u32>,
    last_array_model: Option<crate::ArrayModel>,
    /// Whether the last answer was found with operations like the question's not complete in
    /// the circuit.
    last_abstracted: bool,
    /// The gates each predicate added, including progress on refused attempts.
    added: IdMap<u32, u32>,
    cnf: Cnf,
    solver: B,
    max_nodes: usize,
    question_nodes: usize,
}

/// Positions in circuit order, reused across all attempts on one question.
#[derive(Default)]
struct Active {
    symbols: Vec<usize>,
    calls: Vec<usize>,
    arrays: bool,
    array_filter: IdMap<u32, ()>,
}

impl Incremental {
    /// An empty one, whose circuit may grow to `max_nodes` gates (then it answers
    /// [`Unknown::TooLarge`] for a question that needs more).
    pub fn new(max_nodes: usize) -> Self {
        Incremental::on(Solver::new(), max_nodes)
    }
}

impl<B: Backend> Incremental<B> {
    /// An empty one searched by `backend` (which must be empty too).
    pub fn on(backend: B, max_nodes: usize) -> Self {
        Incremental {
            arena: None,
            g: Aig::new(),
            bits: IdMap::default(),
            pending_inputs: IdMap::default(),
            floats: Forms::default(),
            symbols: Vec::new(),
            ext_calls: Vec::new(),
            input_slots: IdMap::default(),
            expansions: IdMap::default(),
            lowered: IdMap::default(),
            arrays: ArrayState::default(),
            records: None,
            refuted: IdSet::default(),
            last_array_model: None,
            last_abstracted: false,
            added: IdMap::default(),
            cnf: Cnf::empty(false),
            solver: backend,
            max_nodes,
            question_nodes: usize::MAX,
        }
    }

    fn clear_circuit(&mut self) {
        // Fresh backend variables keep the old clauses on a disjoint circuit.
        self.g = Aig::new();
        self.cnf = Cnf::empty(false);
        self.bits.clear();
        self.pending_inputs.clear();
        self.floats.clear();
        self.symbols.clear();
        self.ext_calls.clear();
        self.input_slots.clear();
        self.expansions.clear();
        self.lowered.clear();
        self.arrays = ArrayState::default();
        self.records = self.records.take().map(|r| r.emptied());
        self.refuted.clear();
        self.added.clear();
        self.last_array_model = None;
    }

    fn index_inputs(&mut self, symbols_from: usize, calls_from: usize) {
        for (i, (node, _)) in self.symbols.iter().enumerate().skip(symbols_from) {
            self.input_slots.insert(*node, i);
        }
        for (i, call) in self.ext_calls.iter().enumerate().skip(calls_from) {
            self.input_slots.insert(call.node, i);
        }
    }

    // Collect the current symbols and theory terms together. The original operands
    // provide values for replay, even when the lowering discarded some argument.
    fn active_inputs(&self, cx: &mut Context, roots: &[u32], first: bool) -> Active {
        const SYMBOL: u128 = 1u128 << OpCode::Sym as u8;
        let ops = roots
            .iter()
            .fold(0, |ops, &i| ops | cx.meta[i as usize].ops);
        let mut active = Active {
            arrays: roots.iter().any(|&i| cx.has_arrays(i)),
            ..Active::default()
        };
        let native = !active.arrays && ops & OpCode::EXT_OPS_MASK == 0;
        if native {
            if ops & SYMBOL == 0 {
                return active;
            }
            if first || self.symbols.len() == 1 {
                active.symbols.extend(0..self.symbols.len());
                return active;
            }
        }
        let filter_arrays = !native && !self.arrays.is_empty();
        let mut stack = roots.to_vec();
        cx.marks.begin(cx.nodes.len());
        while let Some(node) = stack.pop() {
            if cx.marks.test_and_set(node) {
                continue;
            }
            if filter_arrays {
                active.array_filter.insert(node, ());
            }
            let n = cx.node(node);
            if n.op == OpCode::Sym {
                active.symbols.push(self.input_slots[&node]);
                if native && active.symbols.len() == self.symbols.len() {
                    break;
                }
            } else if n.op.as_ext().is_some() {
                // Expansion edges are absent from the source DAG. Follow them so
                // nested calls and array operations participate in the same check.
                if let Some(&body) = self.expansions.get(&node) {
                    active.arrays |= cx.has_arrays(body);
                    stack.push(body);
                } else if let Some(&slot) = self.input_slots.get(&node) {
                    active.calls.push(slot);
                }
            }
            stack.extend(n.children());
        }
        active.symbols.sort_unstable();
        active.calls.sort_unstable();
        active
    }

    fn read_model(&self, cx: &Context, active: &Active, model: &[bool]) -> Model {
        active
            .symbols
            .iter()
            .map(|&slot| {
                let (node, bits) = &self.symbols[slot];
                let symbol = &cx.symbols.entries[cx.node(*node).a as usize];
                let mut value = super::model_word(&self.cnf, model, symbol.width, bits);
                if let Some(kb) = symbol.known {
                    let keep = crate::facts::known::bv_not(&kb.known_zero());
                    value = crate::facts::known::bv_or(
                        &crate::facts::known::bv_and(&value, &keep),
                        &kb.known_one(),
                    );
                }
                (symbol.key.clone(), value)
            })
            .collect()
    }

    /// The gates a question may add to the circuit for each predicate it has not seen (any
    /// number by default): one that needs more is answered [`Unknown::TooLarge`], and what
    /// it added stays for the next. A bound on what one new predicate may cost, which a
    /// question of many new ones (the first after the circuit was started again) is not
    /// held to as one.
    #[must_use]
    pub fn with_question_nodes(mut self, nodes: usize) -> Self {
        self.question_nodes = nodes;
        self
    }

    /// Has wide products and divisions start as unknowns, told what they are as candidates
    /// get them wrong ([`super::lazy`]), from the size `floor` on.
    #[must_use]
    pub(crate) fn with_records(mut self, floor: Option<Floor>) -> Self {
        self.records = floor.map(Records::new);
        self
    }

    /// The gates of the circuit so far.
    pub fn nodes(&self) -> usize {
        self.g.len()
    }

    /// The gates that `predicates` added to the circuit across all attempts (what
    /// a predicate shares with an earlier one is the earlier one's). Deferred extension
    /// comparisons are charged to the first predicate of the question that needed them.
    /// If this number is small compared with [`nodes`](Self::nodes), consider starting
    /// a fresh circuit to discard the cost of unrelated questions.
    pub fn nodes_of(&self, cx: &Context, predicates: &[Expr]) -> Result<usize, Error> {
        let mut n = 0usize;
        let mut ids = cx.ids(predicates)?;
        if self.arena != Some(cx.arena_revision().0) {
            return Ok(0);
        }
        ids.sort_unstable();
        ids.dedup();
        for i in ids {
            n += self.added.get(&i).map_or(0, |&a| a as usize);
        }
        Ok(n)
    }

    /// The conflicts of every search so far.
    pub fn conflicts(&self) -> u64 {
        self.solver.conflicts()
    }

    /// The propagations of every search so far.
    pub(crate) fn propagations(&self) -> u64 {
        self.solver.propagations()
    }

    /// Whether the 1-bit `predicates` hold together, within `limits` of search (counted from
    /// this call). A symbol's declared bits ([`Context::declare_known`]) are assumed as they
    /// stand in `cx` at this call, so changing or withdrawing a declaration stays sound.
    pub fn solve(
        &mut self,
        cx: &mut Context,
        predicates: &[Expr],
        limits: Limits,
    ) -> Result<Answer, Error> {
        self.solve_until(cx, predicates, limits, None)
    }

    pub(crate) fn solve_until(
        &mut self,
        cx: &mut Context,
        predicates: &[Expr],
        limits: Limits,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Answer, Error> {
        self.last_array_model = None;
        self.last_abstracted = false;
        let ids = cx.ids(predicates)?;
        let arena = cx.arena_revision().0;
        if self.arena.replace(arena).is_some_and(|old| old != arena) {
            self.clear_circuit();
        }
        let mut roots = Vec::with_capacity(ids.len());
        let mut unseen = ids.clone();
        unseen.retain(|i| !self.bits.contains_key(i));
        let growth = self.question_nodes.saturating_mul(unseen.len().max(1));
        if self.records.is_some() {
            unseen.retain(|&i| {
                cx.meta[i as usize].ops & lazy::OPS_MASK != 0 && cx.width_of(i) == Width::W1
            });
            if !unseen.is_empty() {
                let constant = constant_when_complete(cx, &unseen, true);
                self.refuted.extend(
                    (unseen.iter().zip(constant))
                        .filter(|&(_, l)| l == Some(aig::FALSE))
                        .map(|(&i, _)| i),
                );
            }
            if let Some(k) = ids.iter().position(|i| self.refuted.contains(i)) {
                return Ok(Answer::Unsat(vec![k]));
            }
        }
        // (Read before the circuit is handed over: its size is part of the allowance.)
        let allowed = (self.max_nodes).min(self.g.len().saturating_add(growth));
        let prev_symbols = self.symbols.len();
        let prev_ext_len = self.ext_calls.len();
        let prev_arr_mark = self.arrays.mark();
        let prev_records = self.records.as_ref().map_or(0, Records::len);
        let new_axioms: Vec<L>;
        let mut failure = None;
        {
            let mut b = Blaster::resume(
                cx,
                core::mem::take(&mut self.g),
                core::mem::take(&mut self.bits),
                core::mem::take(&mut self.symbols),
                core::mem::take(&mut self.ext_calls),
                core::mem::take(&mut self.arrays),
                allowed,
            );
            b.pending_inputs = core::mem::take(&mut self.pending_inputs);
            b.floats = core::mem::take(&mut self.floats);
            b.lowered = core::mem::take(&mut self.lowered);
            b.records = self.records.take();
            b.alarm = super::Alarm::new(deadline);
            for &i in &ids {
                if b.cx.width_of(i) != crate::Width::W1 {
                    failure = Some(Err(Error::Unsupported("a predicate must be 1 bit".into())));
                    break;
                }
                let before = b.g.len();
                let result = b.blast(i);
                let grew = (b.g.len() - before).min(u32::MAX as usize) as u32;
                if grew > 0 {
                    let total = self.added.entry(i).or_default();
                    *total = total.saturating_add(grew);
                }
                match result {
                    Ok(bits) => roots.push(bits[0]),
                    Err(e) => {
                        failure = Some(b.unknown(e).map(Answer::Unknown));
                        break;
                    }
                }
            }
            self.expansions.extend(b.expansions.drain());
            self.lowered = core::mem::take(&mut b.lowered);
            self.pending_inputs = core::mem::take(&mut b.pending_inputs);
            self.floats = core::mem::take(&mut b.floats);
            self.records = b.records.take();
            (
                self.g,
                self.bits,
                self.symbols,
                self.ext_calls,
                new_axioms,
                self.arrays,
            ) = b.into_parts();
        }
        self.index_inputs(prev_symbols, prev_ext_len);
        let pred_count = roots.len();
        // Even a refused question may have cached complete theory terms from an
        // earlier predicate. Encode their axioms and observation bits before
        // advancing the cursors, so a smaller retry can refine their values.
        let mut encode_roots = if failure.is_some() {
            Vec::new()
        } else {
            roots.clone()
        };
        encode_roots.extend_from_slice(&new_axioms);
        for call in &self.ext_calls[prev_ext_len..] {
            for ab in &call.arg_bits {
                for &l in ab {
                    if l > aig::TRUE {
                        encode_roots.push(l);
                    }
                }
            }
            for &l in &call.out_bits {
                if l > aig::TRUE {
                    encode_roots.push(l);
                }
            }
        }
        self.arrays
            .encode_roots_since(prev_arr_mark, &mut encode_roots);
        if let Some(records) = &self.records {
            records.operands(prev_records as u32..records.len() as u32, &mut encode_roots);
        }
        if !encode_roots.is_empty() {
            // Stopped on the way an encoding cannot be gone on with. The first one takes nothing
            // else with it; the later ones are of what one question adds.
            let mut alarm = super::Alarm::new(deadline.filter(|_| self.cnf.emitted() == 0));
            let done =
                self.cnf
                    .extend_until(&self.g, &encode_roots, &mut self.solver, false, &mut alarm);
            if !done {
                self.clear_circuit();
                return Ok(Answer::Unknown(Unknown::Deadline));
            }
        }
        for &ax in &new_axioms {
            let lit = self.cnf.lit(ax);
            self.solver.add_clause(&[lit]);
        }
        if let Some(failure) = failure {
            return failure;
        }
        let mut lits: Vec<Lit> = roots.iter().map(|&r| self.cnf.lit(r)).collect();
        // A query without declarations needs its inputs only when SAT finds
        // a candidate. In particular a native UNSAT answer requires no extra walk.
        let mut active =
            (cx.declaration_revision != 0).then(|| self.active_inputs(cx, &ids, prev_symbols == 0));
        if let Some(inputs) = &active {
            for &slot in &inputs.symbols {
                let (node, bits) = &self.symbols[slot];
                let Some(kb) = cx.declared_at(*node) else {
                    continue;
                };
                for (j, &b) in bits.iter().enumerate() {
                    let Some(lit) = self.cnf.mapped_lit(b) else {
                        continue;
                    };
                    if kb.known_one().bit(j as u16) == Some(true) {
                        lits.push(lit);
                    } else if kb.known_zero().bit(j as u16) == Some(true) {
                        lits.push(!lit);
                    }
                }
            }
        }
        let mut rem_limits = limits;
        let mut uf_refinements = 0u32;
        let mut arr_refinements = 0u32;
        let mut active_calls = None;
        let mut read_records: Option<Vec<u32>> = None;
        loop {
            let step_before = (self.solver.conflicts(), self.solver.propagations());
            let ans = self.solver.solve_assuming(&lits, rem_limits);
            let dc = self.solver.conflicts().saturating_sub(step_before.0);
            let dp = self.solver.propagations().saturating_sub(step_before.1);
            rem_limits.conflicts = rem_limits.conflicts.saturating_sub(dc);
            rem_limits.propagations = rem_limits.propagations.saturating_sub(dp);
            match ans {
                sat::Answer::Sat(model) => {
                    let inputs = active
                        .get_or_insert_with(|| self.active_inputs(cx, &ids, prev_symbols == 0));
                    let mut arr_model: crate::ArrayModel = Vec::new();
                    if inputs.arrays {
                        match self.arrays.check_and_refine(
                            cx,
                            &mut self.g,
                            &mut self.cnf,
                            &mut self.solver,
                            &model,
                            Some(&inputs.array_filter),
                            allowed,
                            deadline,
                        ) {
                            Err(why) => return Ok(Answer::Unknown(why)),
                            Ok(arrays::RefineResult::Refined) => {
                                arr_refinements += 1;
                                if arr_refinements >= arrays::MAX_ARRAY_REFINEMENTS
                                    || rem_limits.conflicts == 0
                                    || rem_limits.propagations == 0
                                {
                                    return Ok(Answer::Unknown(Unknown::Budget {
                                        conflicts: self.solver.conflicts(),
                                        propagations: self.solver.propagations(),
                                    }));
                                }
                                continue;
                            }
                            Ok(arrays::RefineResult::Consistent(am)) => {
                                arr_model = am;
                            }
                        }
                    }
                    let out = self.read_model(cx, inputs, &model);
                    let has_records = self.records.as_ref().is_some_and(|r| !r.is_empty());
                    if !inputs.arrays && inputs.calls.is_empty() && !has_records {
                        return Ok(Answer::Sat(out));
                    }
                    // Slices are cheap for small models. With many inputs a linear
                    // key search per symbol would make replay quadratic.
                    let vals = if out.len() <= 32 {
                        cx.eval_with_arrays_until(predicates, &out[..], &arr_model, deadline)?
                    } else {
                        let map: std::collections::HashMap<_, _> =
                            out.iter().map(|(key, value)| (key, value)).collect();
                        let env = crate::FnEnv(|key: &SymbolKey, _| map.get(key).map(|&&v| v));
                        cx.eval_with_arrays_until(predicates, &env, &arr_model, deadline)?
                    };
                    let Some(vals) = vals else {
                        return Ok(Answer::Unknown(Unknown::Deadline));
                    };
                    if vals.iter().all(|v| !v.is_zero()) {
                        self.last_abstracted = self.has_open(cx, &ids);
                        if inputs.arrays {
                            self.last_array_model = Some(arr_model);
                        }
                        return Ok(Answer::Sat(out));
                    }
                    if has_records {
                        let records = self.records.as_mut().expect("checked");
                        let read = read_records.get_or_insert_with(|| {
                            // What theory terms are made of is not in the predicates' cones.
                            let mut theory = Vec::new();
                            self.arrays.operands_of(&inputs.array_filter, &mut theory);
                            for &slot in &inputs.calls {
                                theory.extend(self.ext_calls[slot].arg_bits.iter().flatten());
                            }
                            records
                                .read_by(&self.g, theory.into_iter().chain(roots.iter().copied()))
                        });
                        let before = self.g.len();
                        let told = records.refine(
                            &mut self.g,
                            &mut self.cnf,
                            &mut self.solver,
                            &model,
                            read,
                            allowed,
                        );
                        let grew = self.g.len() - before;
                        if grew > 0 {
                            let total = self.added.entry(ids[0]).or_default();
                            *total = total.saturating_add(u32::try_from(grew).unwrap_or(u32::MAX));
                        }
                        match told {
                            Err(why) => return Ok(Answer::Unknown(why)),
                            Ok(0) => {}
                            Ok(_) if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) => {
                                return Ok(Answer::Unknown(Unknown::Deadline));
                            }
                            Ok(_) => continue,
                        }
                    }
                    if inputs.calls.is_empty() {
                        return Ok(Answer::Unknown(Unknown::Unsupported(
                            "model verification disagreed with SAT assignment".into(),
                        )));
                    }
                    let active_ext = active_calls.get_or_insert_with(|| {
                        inputs
                            .calls
                            .iter()
                            .map(|&i| &self.ext_calls[i])
                            .collect::<Vec<_>>()
                    });
                    let refined = if uf_refinements < 64 {
                        let pairs = if active_ext.len() > 1 {
                            let before = self.g.len();
                            let result = extensions::refine_pairs(
                                cx,
                                active_ext,
                                &model,
                                allowed,
                                &mut self.g,
                                &mut self.cnf,
                                &mut self.solver,
                            );
                            let grew = self.g.len() - before;
                            if grew > 0 {
                                let total = self.added.entry(ids[0]).or_default();
                                *total =
                                    total.saturating_add(u32::try_from(grew).unwrap_or(u32::MAX));
                            }
                            match result {
                                Ok(changed) => changed,
                                Err(why) => return Ok(Answer::Unknown(why)),
                            }
                        } else {
                            false
                        };
                        pairs
                            || refine_ext_calls(
                                active_ext.iter().copied(),
                                &self.cnf,
                                &mut self.solver,
                                cx,
                                &model,
                            )?
                    } else {
                        false
                    };
                    if !refined {
                        return Ok(Answer::Unknown(Unknown::Unsupported(
                            "an extension operation has no expansion to reason about".into(),
                        )));
                    }
                    uf_refinements += 1;
                    if rem_limits.conflicts == 0 || rem_limits.propagations == 0 {
                        return Ok(Answer::Unknown(Unknown::Budget {
                            conflicts: self.solver.conflicts(),
                            propagations: self.solver.propagations(),
                        }));
                    }
                }
                sat::Answer::Unsat => {
                    let failed = self.solver.failed_assumptions();
                    let mut core: Vec<usize> = (0..pred_count)
                        .filter(|&k| failed.contains(&lits[k]))
                        .collect();
                    if core.is_empty() && pred_count > 0 {
                        core = (0..pred_count).collect();
                    }
                    self.last_abstracted = self.has_open(cx, &ids);
                    return Ok(Answer::Unsat(core));
                }
                sat::Answer::Unknown => {
                    return Ok(Answer::Unknown(Unknown::Budget {
                        conflicts: self.solver.conflicts(),
                        propagations: self.solver.propagations(),
                    }));
                }
            }
        }
    }

    /// Whether predicates `ids` have an operation of a kind that is not everywhere complete in
    /// the circuit. (Which of them they read would take a walk of their whole circuit.)
    fn has_open(&self, cx: &Context, ids: &[u32]) -> bool {
        self.records.as_ref().is_some_and(|r| r.open() != 0)
            && ids
                .iter()
                .any(|&i| cx.meta[i as usize].ops & lazy::OPS_MASK != 0)
    }

    /// Whether the last answer, to a question with products or divisions, was found with some
    /// not complete in the circuit ([`with_records`](Self::with_records)).
    pub(crate) fn abstracted(&self) -> bool {
        self.last_abstracted
    }

    /// Concrete array values from the last [`Answer::Sat`] over an array formula, if any.
    pub fn array_model(&self) -> Option<&crate::ArrayModel> {
        self.last_array_model.as_ref()
    }

    /// Makes it safe across a [`Context::rollback`] to `at`, to be called before it: forgets
    /// which gates stand for the expressions created since the checkpoint. Their clauses stay
    /// in the backend. If a surviving expression depends on a discarded extension expansion,
    /// the next question builds a fresh circuit.
    pub fn forget_since(&mut self, at: Checkpoint) {
        // Even an unused sibling of a surviving projection can name a dropped node.
        self.lowered.clear();
        // A kept predicate may reference an expansion generated during its first check.
        // Its cached bits cannot outlive theory records for the discarded expansion.
        if self
            .expansions
            .iter()
            .any(|(&node, &body)| node < at.nodes() && body >= at.nodes())
        {
            self.clear_circuit();
            return;
        }
        self.expansions.retain(|&node, _| node < at.nodes());
        self.bits.retain(|&i, _| i < at.nodes());
        self.pending_inputs.retain(|&i, _| i < at.nodes());
        self.refuted.retain(|&i| i < at.nodes());
        self.floats.forget_since(at.nodes());
        self.symbols.retain(|&(i, _)| i < at.nodes());
        self.ext_calls
            .retain(|c| c.node < at.nodes() && c.args.iter().all(|&a| a < at.nodes()));
        self.input_slots.clear();
        self.index_inputs(0, 0);
        self.arrays.forget_since(at.nodes());
        self.last_array_model = None;
        self.added.retain(|&i, _| i < at.nodes());
    }
}

/// A fixed family of feasibility questions. Every check requires the same Boolean `facts`
/// and binds any subset of the `observations` (words or predicates) to concrete values.
/// The family is simplified without target assumptions, blasted and encoded **once**.
/// The mutable context borrow freezes declarations and prevents rollback until the family
/// is dropped. A returned model is checked on the original facts and requested observations.
///
/// Unlike [`Incremental`], each search starts with a private copy of the unsearched SAT
/// state: no learned clause, phase or spent budget leaks from another target. This trades
/// copying the clause database for target-order independent answers, even at small limits.
/// Preparation uses one simplify budget and one circuit cap for the **whole catalog**;
/// each target gets the configured search limits. This is not the same circuit or search
/// as a standalone question. If preparation returns [`Unknown::TooLarge`], prepare a smaller
/// family or ask each original question separately: it says nothing about feasibility.
///
/// ```
/// use bitwright::{BitVec, Context, ParseOptions, Width};
/// use bitwright::prove::{Config, Prepared, Simplifiers};
///
/// let mut cx = Context::new();
/// let o = ParseOptions::width(Width::W8);
/// let fact = cx.parse("x + y == 7", &o)?;
/// let x = cx.parse("x", &o)?;
/// let goal = cx.parse("y == 4", &o)?;
/// let cfg = Config::default().with_sweeping(false);
/// let mut family = Prepared::new(&mut cx, &[fact], &[x, goal], &cfg, &Simplifiers::new())?
///     .expect("supported family within its circuit cap");
/// let three = BitVec::from_u64(Width::W8, 3).unwrap();
/// // Is there a counterexample to `goal` under `fact` and `x == 3`?
/// assert_eq!(family.check(&[(0, three), (1, BitVec::from_bool(false))])?, Ok(None));
/// assert!(family.check(&[(0, three)])?.unwrap().is_some());
/// # Ok::<(), bitwright::Error>(())
/// ```
#[derive(Debug)]
pub struct Prepared<'c> {
    cx: &'c mut Context,
    original: Vec<Expr>,
    facts: usize,
    outputs: Vec<Bits>,
    symbols: Vec<(SymbolKey, Width, Bits)>,
    sampling: Option<(Aig, SampleMode, u32)>,
    cnf: Cnf,
    template: Solver,
    limits: Limits,
}

impl<'c> Prepared<'c> {
    /// Prepare exact shared predicates (use `Assumptions::predicates` for scoped facts)
    /// and observed outputs, in the order used by [`check`](Self::check). Sampling, if
    /// enabled, only finds witnesses. Certificate requests, sweeping, word sampling,
    /// exhaustive enumeration, shared-sum rewriting and root-conditioned relational lemmas
    /// require the ordinary [`Question`] pipeline and return [`Unknown::Unsupported`] here.
    pub fn new(
        cx: &'c mut Context,
        facts: &[Expr],
        observations: &[Expr],
        cfg: &Config,
        simplifiers: &Simplifiers,
    ) -> Result<Result<Self, Unknown>, Error> {
        if cfg.certificate
            || cfg.sweeping
            || cfg.word_sampling
            || cfg.sample_mode == SampleMode::Words
            || cfg.exhaustive_inputs != 0
            || cfg.shared_sums
            || cfg.relational_lemmas
        {
            return Ok(Err(Unknown::Unsupported(
                "requested proof mode needs a standalone Question".into(),
            )));
        }
        for &fact in facts {
            let w = cx.width(fact)?;
            if w != Width::W1 {
                return Err(crate::WidthError::Mismatch {
                    left: 1,
                    right: w.bits(),
                }
                .into());
            }
        }
        let original: Vec<_> = facts.iter().chain(observations).copied().collect();
        let roots = if cfg.simplify || cfg.divisions {
            let engine = if cfg.simplify {
                simplifiers.engine(cfg.strict, cfg.proved_words)
            } else {
                simplifiers.divisions_only()
            };
            let run = crate::engine::Run::default().with_per_call(cfg.simplify_budget);
            engine
                .run(cx, &original, run)?
                .roots
                .iter()
                .map(|out| cx.id(out.expr))
                .collect::<Result<_, _>>()?
        } else {
            cx.ids(&original)?
        };
        let mut b = Blaster::new(cx, cfg.max_nodes);
        b.selector_hints = cfg.selector_branching;
        b.join_factoring = cfg.join_factoring;
        b.input_cancellation = cfg.input_cancellation;
        b.carry_save_multiplication = cfg.carry_save_multiplication;
        let mut outputs = Vec::with_capacity(roots.len());
        for root in roots {
            match b.blast(root) {
                Ok(bits) => outputs.push(bits),
                Err(e) => return Ok(Err(b.unknown(e)?)),
            }
        }
        if !b.ext_calls.is_empty() || !b.arrays.is_empty() {
            return Ok(Err(Unknown::Unsupported(
                "unexpanded extension or array operations need a standalone Question or Incremental"
                    .into(),
            )));
        }
        if b.g.len() > cfg.max_nodes {
            return Ok(Err(Unknown::TooLarge { nodes: b.g.len() }));
        }
        // Include symbols erased by simplification, with their declared bits (or zero).
        let ids = b.cx.symbols_in(&original)?;
        let mut symbols = Vec::with_capacity(ids.len());
        for id in ids {
            let key = b.cx.symbol_key(id).unwrap();
            let node = b.cx.find_symbol(key).unwrap().index();
            let bits = b.bits.remove(&node).unwrap_or_else(|| {
                b.cx.declared_at(node)
                    .map(|known| super::blast::konst(&known.known_one()))
                    .unwrap_or_default()
            });
            symbols.push((key.clone(), b.cx.width_of(node), bits));
        }
        symbols.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        let mut template = Solver::new();
        let all: Vec<_> = outputs.iter().flatten().copied().collect();
        let cnf = Cnf::encode_with_xor3(&b.g, &all, &mut template, false, cfg.xor3_encoding);
        for selector in b.selectors {
            if let Some(l) = cnf.mapped_lit(selector) {
                template.prefer_selector(l);
            }
        }
        Ok(Ok(Self {
            cx: b.cx,
            original,
            facts: facts.len(),
            outputs,
            symbols,
            sampling: (cfg.samples != 0).then_some((
                b.g,
                cfg.sample_mode,
                cfg.samples.div_ceil(64),
            )),
            cnf,
            template,
            limits: cfg.limits(),
        }))
    }

    /// Whether the facts hold with `observations[i] == value` for every `(i, value)`.
    /// `Ok(Some(model))` is a replayed witness; `Ok(None)` is unsatisfiable. An unknown
    /// (including budget exhaustion) is not a negative answer. Indices and widths are
    /// checked even if another binding is contradictory.
    pub fn check(
        &mut self,
        bindings: &[(usize, BitVec)],
    ) -> Result<Result<Option<Model>, Unknown>, Error> {
        let mut required: Vec<_> = self.outputs[..self.facts]
            .iter()
            .map(|bits| bits[0])
            .collect();
        for &(i, value) in bindings {
            let bits = self.outputs[self.facts..]
                .get(i)
                .ok_or_else(|| Error::Unsupported("unknown observation index".into()))?;
            if usize::from(value.width().bits()) != bits.len() {
                return Err(crate::WidthError::Mismatch {
                    left: bits.len() as u16,
                    right: value.width().bits(),
                }
                .into());
            }
            for (j, &bit) in bits.iter().enumerate() {
                required.push(bit ^ u32::from(value.bit(j as u16) != Some(true)));
            }
        }
        required.sort_unstable();
        required.dedup();
        if required.first() == Some(&super::aig::FALSE)
            || required.windows(2).any(|p| p[0] ^ 1 == p[1])
        {
            return Ok(Ok(None));
        }
        let required = required
            .strip_prefix(&[super::aig::TRUE])
            .unwrap_or(&required);
        if required.is_empty() {
            let model = Question::counterexample(&self.symbols, |l| l == super::aig::TRUE);
            return self.replay(bindings, model);
        }
        if let Some((g, mode, batches)) = &self.sampling {
            for batch in 0..*batches {
                let vals = g.eval_words(|k| match mode {
                    SampleMode::Random => super::sample(batch, k),
                    _ => super::small_sample(batch, k),
                });
                let lanes = required
                    .iter()
                    .fold(u64::MAX, |a, &l| a & Aig::word(&vals, l));
                if lanes != 0 {
                    let lane = lanes.trailing_zeros();
                    let model = Question::counterexample(&self.symbols, |l| {
                        Aig::word(&vals, l) >> lane & 1 != 0
                    });
                    return self.replay(bindings, model);
                }
            }
        }
        if self.limits.conflicts == 0 || self.limits.propagations == 0 {
            return Ok(Err(Unknown::Budget {
                conflicts: 0,
                propagations: 0,
            }));
        }
        // This search is disposable. Bind all selected bits at level zero, before
        // propagation, rather than paying a separate assumption level per output bit.
        let mut solver = self.template.clone();
        for &l in required {
            if !solver.bind_root(self.cnf.lit(l)) {
                return Ok(Ok(None));
            }
        }
        match solver.solve_within(self.limits) {
            sat::Answer::Unsat => Ok(Ok(None)),
            sat::Answer::Unknown => Ok(Err(Unknown::Budget {
                conflicts: solver.conflicts - self.template.conflicts,
                propagations: solver.propagations - self.template.propagations,
            })),
            sat::Answer::Sat(values) => {
                let model = Question::counterexample(&self.symbols, |l| self.cnf.value(l, &values));
                self.replay(bindings, model)
            }
        }
    }

    fn replay(
        &mut self,
        bindings: &[(usize, BitVec)],
        model: Model,
    ) -> Result<Result<Option<Model>, Unknown>, Error> {
        let roots: Vec<_> = self.original[..self.facts]
            .iter()
            .copied()
            .chain(bindings.iter().map(|&(i, _)| self.original[self.facts + i]))
            .collect();
        let env = crate::FnEnv(|key: &SymbolKey, _| {
            model
                .binary_search_by(|(k, _)| k.cmp(key))
                .ok()
                .map(|i| model[i].1)
        });
        let values = self.cx.eval(&roots, &env)?;
        if values[..self.facts].iter().any(BitVec::is_zero)
            || bindings
                .iter()
                .zip(&values[self.facts..])
                .any(|((_, want), got)| want != got)
        {
            return Err(Error::Contract(
                "prepared model fails the original constraints".into(),
            ));
        }
        Ok(Ok(Some(model)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testutil::Rng;
    use crate::{ParseOptions, Width};

    /// A circuit that grows by related predicates (sums, products, selections sharing
    /// operands, so that a later predicate's gates look into an earlier one's) answers each
    /// subset as a circuit built for that subset alone does; a model satisfies what was asked
    /// and a core is unsatisfiable alone.
    /// A question's allowance of nodes is on top of the circuit as it is: a circuit that has
    /// grown past one allowance still takes the next question.
    #[test]
    fn a_question_is_allowed_its_nodes_on_top_of_the_circuit() {
        let o = ParseOptions::width(Width::W64);
        let mut cx = Context::new();
        let mut inc = Incremental::new(1 << 20).with_question_nodes(2_000);
        let sum = cx.parse("x + y == 12345", &o).unwrap();
        for i in 0..40u64 {
            let e = cx.parse(&format!("x * {} == {i}", 2 * i + 1), &o).unwrap();
            let a = inc
                .solve(&mut cx, &[sum, e], Limits::conflicts(10_000))
                .unwrap();
            assert!(matches!(a, Answer::Sat(_)), "question {i}: {a:?}");
        }
        assert!(inc.nodes() > 2_000);
    }

    #[test]
    fn a_grown_circuit_answers_as_a_fresh_one() {
        let o = ParseOptions::width(Width::W8);
        // First, predicates whose gates share inner conjunctions with gates encoded before
        // them. (The encoder once read a new gate through one encoded earlier, down to
        // operands that had no variable; the floating-point cases of the transformation
        // verifier's tests, which ask their questions of one solver, are what found it.)
        {
            let mut cx = Context::new();
            let mut inc = Incremental::new(1 << 20);
            let p1 = cx.parse("((a & b) & c) == 0x41", &o).unwrap();
            let p2 = cx.parse("((a & b) ^ c) == 0x3e", &o).unwrap();
            let p3 = cx
                .parse("select((a & b) == c, a, b) + ((a & b) & c) == 0x40", &o)
                .unwrap();
            let limits = Limits::conflicts(100_000);
            for subset in [vec![p1], vec![p1, p2], vec![p2, p3], vec![p1, p2, p3]] {
                let mut all = cx.bool(true).unwrap();
                for &e in &subset {
                    all = cx.bin(crate::BinOp::And, all, e).unwrap();
                }
                let cfg = crate::prove::Config::default().with_simplify(false);
                let fresh = crate::prove::satisfy(&mut cx, all, &cfg).unwrap().unwrap();
                match inc.solve(&mut cx, &subset, limits).unwrap() {
                    Answer::Sat(m) => {
                        assert!(fresh.is_some());
                        for v in cx.eval(&subset, m.as_slice()).unwrap() {
                            assert!(!v.is_zero());
                        }
                    }
                    Answer::Unsat(_) => assert!(fresh.is_none()),
                    Answer::Unknown(why) => panic!("{why:?}"),
                }
            }
        }
        let mut rng = Rng(0x1c);
        let (mut sat, mut unsat) = (0, 0);
        for round in 0..150 {
            let mut cx = Context::new();
            let mut inc = Incremental::new(1 << 20);
            let limits = Limits::conflicts(200_000);
            let mut pick = |n: u64| rng.below(n);
            let names = ["a", "b", "c"];
            let mut terms: Vec<String> = names.iter().map(|s| s.to_string()).collect();
            let mut asked: Vec<Expr> = Vec::new();
            for step in 0..6 {
                // A new term over earlier ones, then a predicate about it.
                let (x, y) = (
                    terms[pick(terms.len() as u64) as usize].clone(),
                    terms[pick(terms.len() as u64) as usize].clone(),
                );
                let k = pick(256);
                let t = match pick(7) {
                    0 => format!("({x} + {y})"),
                    1 => format!("({x} - {y} + {k})"),
                    2 => format!("({x} * {y})"),
                    3 => format!("({x} ^ {y} ^ {k})"),
                    4 => format!("select({x} <u {y}, {x}, {y} + 1)"),
                    5 => format!("(({x} & {y}) | ({x} & {k}) | ({y} & {k}))"),
                    _ => format!("({x} >>u 1) + ({y} << 1)"),
                };
                terms.push(t.clone());
                let p = match pick(4) {
                    0 => format!("{t} == {k}"),
                    1 => format!("{t} <u {}", k | 1),
                    2 => format!("{t} != {x}"),
                    _ => format!("({t} & 1) == {}", k & 1),
                };
                asked.push(cx.parse(&p, &o).unwrap());
                // The whole set, and a subset that leaves earlier predicates out.
                for subset in [asked.clone(), asked[step / 2..].to_vec()] {
                    let fresh = {
                        let mut all = cx.bool(true).unwrap();
                        for &e in &subset {
                            all = cx.bin(crate::BinOp::And, all, e).unwrap();
                        }
                        let cfg = crate::prove::Config::default().with_simplify(false);
                        crate::prove::satisfy(&mut cx, all, &cfg).unwrap().unwrap()
                    };
                    match inc.solve(&mut cx, &subset, limits).unwrap() {
                        Answer::Sat(m) => {
                            sat += 1;
                            assert!(fresh.is_some(), "round {round}: sat, fresh says unsat");
                            for v in cx.eval(&subset, m.as_slice()).unwrap() {
                                assert!(!v.is_zero(), "round {round}: the model fails");
                            }
                        }
                        Answer::Unsat(core) => {
                            unsat += 1;
                            assert!(fresh.is_none(), "round {round}: unsat, fresh says sat");
                            let mut all = cx.bool(true).unwrap();
                            for &k in &core {
                                all = cx.bin(crate::BinOp::And, all, subset[k]).unwrap();
                            }
                            let cfg = crate::prove::Config::default();
                            let alone = crate::prove::satisfy(&mut cx, all, &cfg).unwrap();
                            assert_eq!(alone, Ok(None), "round {round}: the core is satisfiable");
                        }
                        Answer::Unknown(why) => panic!("round {round}: {why:?}"),
                    }
                }
            }
        }
        assert!(sat > 300 && unsat > 100, "{sat} {unsat}");
    }

    #[test]
    fn forget_since_prunes_added_gate_counts() {
        let o = ParseOptions::width(Width::W16);
        let mut cx = Context::new();
        let a = cx.parse("x + y == 7", &o).unwrap();
        let mut inc = Incremental::new(1 << 20);
        assert!(matches!(
            inc.solve(&mut cx, &[a], Limits::conflicts(1_000)).unwrap(),
            Answer::Sat(_)
        ));
        let cp = cx.checkpoint();
        let b = cx.parse("x * y == 12", &o).unwrap();
        assert!(matches!(
            inc.solve(&mut cx, &[a, b], Limits::conflicts(1_000))
                .unwrap(),
            Answer::Sat(_)
        ));
        assert!(inc.nodes_of(&cx, &[b]).unwrap() > 0);
        inc.forget_since(cp);
        cx.rollback(cp).unwrap();
        let c = cx.parse("x ^ y == 5", &o).unwrap();
        // Before `c` is blasted, `nodes_of` must not report stale gate counts from rolled-back `b`.
        assert_eq!(inc.nodes_of(&cx, &[c]).unwrap(), 0);
    }
}
