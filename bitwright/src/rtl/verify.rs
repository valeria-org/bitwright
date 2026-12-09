//! Formal verification over [`TransitionSystem`]: Bounded Model Checking (BMC), k-induction
//! with lazy simple-path refinement, combinational equivalence checking (CEC), and sequential
//! equivalence checking (SEC).

use std::collections::HashMap;

use crate::BitVec;
use crate::error::Error;
use crate::expr::{ArrayExpr, ConcreteArray, Context, Expr, SymbolKey};
use crate::hash::IdMap;
use crate::prove::{self, Incremental, IncrementalAnswer, Limits, Outcome, Unknown};
use crate::solve::Backend;

use super::{Trace, TransitionSystem};

/// Outcome of bounded model checking, k-induction, or sequential equivalence checking.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum VerifyResult {
    /// Safety (or sequential equivalence) holds for all reachable cycles (proved at induction
    /// depth `depth`, or trivially when there are no bad signals).
    Safe {
        /// Induction depth `k` at which safety was proved.
        depth: usize,
    },
    /// A bad property was violated at cycle `depth`; `trace` is independently verified via
    /// [`TransitionSystem::simulate`].
    Unsafe {
        /// Cycle at which the violation occurred.
        depth: usize,
        /// Independently replayed concrete counterexample trace.
        trace: Trace,
    },
    /// Neither proved safe nor refuted within the configured depth / solver limits.
    Unknown {
        /// Deepest cycle checked before stopping.
        depth: usize,
        /// Reason verification stopped.
        reason: Unknown,
    },
}

/// Configuration for Bounded Model Checking ([`bmc`]).
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct BmcConfig {
    /// Maximum cycle depth `k` to unroll (`0..=max_depth`).
    pub max_depth: usize,
    /// Maximum AIG gates permitted in the incremental unrolling circuit.
    pub max_nodes: usize,
    /// Per-step SAT search limits.
    pub limits: Limits,
    /// Optional external SAT backend (e.g., CaDiCaL).
    pub backend: Option<Backend>,
}

impl Default for BmcConfig {
    fn default() -> Self {
        BmcConfig {
            max_depth: 32,
            max_nodes: 1 << 21,
            limits: Limits::conflicts(100_000),
            backend: None,
        }
    }
}

setters!(BmcConfig {
    with_max_depth: max_depth: usize,
    with_max_nodes: max_nodes: usize,
    with_limits: limits: Limits,
    with_backend: backend ? Backend,
});

/// Configuration for k-induction ([`k_induction`]) and sequential equivalence checking
/// ([`check_seq_equiv`]).
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct KIndConfig {
    /// Maximum induction depth `k` (`0..=max_k`).
    pub max_k: usize,
    /// Maximum AIG gates permitted in each incremental solver (base and inductive step).
    pub max_nodes: usize,
    /// Per-step SAT search limits.
    pub limits: Limits,
    /// Enable lazy simple-path refinement (blocks repeated states observed in inductive
    /// counterexamples rather than adding $O(k^2)$ eager inequalities).
    pub simple_path: bool,
    /// Optional external SAT backend.
    pub backend: Option<Backend>,
}

impl Default for KIndConfig {
    fn default() -> Self {
        KIndConfig {
            max_k: 32,
            max_nodes: 1 << 21,
            limits: Limits::conflicts(100_000),
            simple_path: true,
            backend: None,
        }
    }
}

setters!(KIndConfig {
    with_max_k: max_k: usize,
    with_max_nodes: max_nodes: usize,
    with_limits: limits: Limits,
    with_simple_path: simple_path: bool,
    with_backend: backend ? Backend,
});

/// Incremental relational unroller allocating fresh per-cycle symbols in $O(k \cdot |T|)$.
struct Unroller {
    include_init: bool,
    /// Per step `t`: `(input_syms, state_syms, array_state_syms)`.
    frames: Vec<(Vec<Expr>, Vec<Expr>, Vec<ArrayExpr>)>,
    /// Next-state expressions computed from frame `t` (substituted with frame `t`'s symbols).
    next_states: Vec<Vec<Option<Expr>>>,
    next_arrays: Vec<Vec<Option<ArrayExpr>>>,
    /// Permanent assertions accumulated across steps (`init`, transitions, constraints).
    clauses: Vec<Expr>,
    /// Disjunction of all bad signals at each step `t`.
    bads: Vec<Expr>,
    /// Negated bad signals for earlier steps `0..t`.
    not_bads: Vec<Expr>,
}

impl Unroller {
    fn new(include_init: bool) -> Self {
        Unroller {
            include_init,
            frames: Vec::new(),
            next_states: Vec::new(),
            next_arrays: Vec::new(),
            clauses: Vec::new(),
            bads: Vec::new(),
            not_bads: Vec::new(),
        }
    }

    fn unroll_next(&mut self, cx: &mut Context, ts: &TransitionSystem) -> Result<(), Error> {
        let step = self.frames.len();
        let mut repl: IdMap<u32, u32> = IdMap::default();

        let mut in_syms = Vec::with_capacity(ts.inputs.len());
        for (_, sym) in &ts.inputs {
            let w = cx.width(*sym)?;
            let fresh = cx.fresh_symbol(w)?;
            repl.insert(cx.id(*sym)?, cx.id(fresh)?);
            in_syms.push(fresh);
        }
        let mut st_syms = Vec::with_capacity(ts.states.len());
        for st in &ts.states {
            let w = cx.width(st.symbol)?;
            let fresh = cx.fresh_symbol(w)?;
            repl.insert(cx.id(st.symbol)?, cx.id(fresh)?);
            st_syms.push(fresh);
        }
        let mut arr_syms = Vec::with_capacity(ts.array_states.len());
        for ast in &ts.array_states {
            let (iw, ew) = cx.array_sort(ast.symbol)?;
            let fresh = cx.fresh_array_symbol(iw, ew)?;
            repl.insert(cx.array_id(ast.symbol)?, cx.array_id(fresh)?);
            arr_syms.push(fresh);
        }

        let subst_expr = |cx: &mut Context, e: Expr| -> Result<Expr, Error> {
            let id = cx.id(e)?;
            let nid = cx.substitute_ids(&[id], &repl)?[0];
            Ok(cx.handle(nid))
        };
        let subst_arr = |cx: &mut Context, a: ArrayExpr| -> Result<ArrayExpr, Error> {
            let id = cx.array_id(a)?;
            let nid = cx.substitute_ids(&[id], &repl)?[0];
            Ok(cx.array_handle(nid))
        };

        if step == 0 {
            if self.include_init {
                for &ic in &ts.init_constraints {
                    self.clauses.push(subst_expr(cx, ic)?);
                }
                for (st, &cur) in ts.states.iter().zip(&st_syms) {
                    if let Some(init_e) = st.init {
                        let init_sub = subst_expr(cx, init_e)?;
                        self.clauses.push(cx.eq(cur, init_sub)?);
                    }
                }
                for (ast, &cur) in ts.array_states.iter().zip(&arr_syms) {
                    if let Some(init_a) = ast.init {
                        let init_sub = subst_arr(cx, init_a)?;
                        self.clauses.push(cx.array_eq(cur, init_sub)?);
                    }
                }
            }
        } else {
            let prev_st = &self.next_states[step - 1];
            for (&cur, &prev_next) in st_syms.iter().zip(prev_st) {
                if let Some(ne) = prev_next {
                    self.clauses.push(cx.eq(cur, ne)?);
                }
            }
            let prev_arr = &self.next_arrays[step - 1];
            for (&cur, &prev_next) in arr_syms.iter().zip(prev_arr) {
                if let Some(na) = prev_next {
                    self.clauses.push(cx.array_eq(cur, na)?);
                }
            }
        }

        for &c in &ts.constraints {
            self.clauses.push(subst_expr(cx, c)?);
        }

        let mut any_bad = cx.bool(false)?;
        for (_, b) in &ts.bad {
            let bs = subst_expr(cx, *b)?;
            any_bad = cx.or(any_bad, bs)?;
        }
        let not_bad = cx.not(any_bad)?;
        self.bads.push(any_bad);
        self.not_bads.push(not_bad);

        let mut next_st = Vec::with_capacity(ts.states.len());
        for st in &ts.states {
            next_st.push(match st.next {
                Some(e) => Some(subst_expr(cx, e)?),
                None => None,
            });
        }
        let mut next_arr = Vec::with_capacity(ts.array_states.len());
        for ast in &ts.array_states {
            next_arr.push(match ast.next {
                Some(a) => Some(subst_arr(cx, a)?),
                None => None,
            });
        }

        self.frames.push((in_syms, st_syms, arr_syms));
        self.next_states.push(next_st);
        self.next_arrays.push(next_arr);
        Ok(())
    }

    /// Reconstructs and independently simulates a counterexample trace from a SAT model.
    fn extract_verified_trace(
        &self,
        cx: &mut Context,
        ts: &TransitionSystem,
        model: &[(SymbolKey, BitVec)],
        array_model: Option<&[(SymbolKey, ConcreteArray)]>,
        depth: usize,
    ) -> Result<Trace, Error> {
        let bv_map: HashMap<&SymbolKey, BitVec> = model.iter().map(|(k, v)| (k, *v)).collect();
        let arr_map: HashMap<&SymbolKey, &ConcreteArray> = array_model
            .unwrap_or(&[])
            .iter()
            .map(|(k, v)| (k, v))
            .collect();

        let lookup_bv = |cx: &Context, sym: Expr| -> Result<BitVec, Error> {
            let w = cx.width(sym)?;
            let sid = cx.symbol_id(sym)?.expect("fresh symbol");
            let key = cx.symbol_key(sid).unwrap();
            Ok(bv_map.get(key).copied().unwrap_or_else(|| BitVec::zero(w)))
        };
        let lookup_arr = |cx: &Context, sym: ArrayExpr| -> Result<ConcreteArray, Error> {
            let (iw, ew) = cx.array_sort(sym)?;
            let aid = cx.array_id(sym)?;
            let key = cx
                .array_symbol_key(crate::ArraySymbolId(cx.node(aid).a))
                .unwrap();
            Ok(arr_map
                .get(key)
                .map(|a| (*a).clone())
                .unwrap_or_else(|| ConcreteArray::constant(iw, BitVec::zero(ew))))
        };

        let (_, st0, arr0) = &self.frames[0];
        let mut init_states = Vec::with_capacity(ts.states.len());
        for (st, &s0) in ts.states.iter().zip(st0) {
            init_states.push((st.name.clone(), lookup_bv(cx, s0)?));
        }
        let mut init_arrays = Vec::with_capacity(ts.array_states.len());
        for (ast, &a0) in ts.array_states.iter().zip(arr0) {
            init_arrays.push((ast.name.clone(), lookup_arr(cx, a0)?));
        }

        let mut input_steps = Vec::with_capacity(depth + 1);
        let mut array_steps = Vec::with_capacity(depth + 1);
        for (t, (ins, sts, arrays)) in self.frames.iter().enumerate().take(depth + 1) {
            let mut row = Vec::with_capacity(ts.inputs.len());
            let mut array_row = Vec::new();
            for ((name, _), &sym) in ts.inputs.iter().zip(ins) {
                row.push((name.clone(), lookup_bv(cx, sym)?));
            }
            // Supply unconstrained state register values (`next == None`) at cycles > 0.
            if t > 0 {
                for (st, &sym) in ts.states.iter().zip(sts) {
                    if st.next.is_none() {
                        row.push((st.name.clone(), lookup_bv(cx, sym)?));
                    }
                }
                for (st, &sym) in ts.array_states.iter().zip(arrays) {
                    if st.next.is_none() {
                        array_row.push((st.name.clone(), lookup_arr(cx, sym)?));
                    }
                }
            }
            input_steps.push(row);
            array_steps.push(array_row);
        }

        let trace = ts.simulate_with_array_steps(
            cx,
            &init_states,
            &init_arrays,
            &input_steps,
            &array_steps,
        )?;
        if trace.bad_index.is_none() {
            return Err(Error::Contract(
                "BMC counterexample trace did not trigger any bad signal on simulation".into(),
            ));
        }
        Ok(trace)
    }

    /// Reads the concrete state tuple `(bv_states, arr_states)` at step `t` from a SAT model.
    fn state_at(
        &self,
        cx: &Context,
        model: &[(SymbolKey, BitVec)],
        array_model: Option<&[(SymbolKey, ConcreteArray)]>,
        t: usize,
    ) -> Result<(Vec<BitVec>, Vec<ConcreteArray>), Error> {
        let bv_map: HashMap<&SymbolKey, BitVec> = model.iter().map(|(k, v)| (k, *v)).collect();
        let arr_map: HashMap<&SymbolKey, &ConcreteArray> = array_model
            .unwrap_or(&[])
            .iter()
            .map(|(k, v)| (k, v))
            .collect();
        let (_, sts, arrs) = &self.frames[t];
        let mut bvs = Vec::with_capacity(sts.len());
        for &sym in sts {
            let w = cx.width(sym)?;
            let sid = cx.symbol_id(sym)?.expect("fresh symbol");
            let key = cx.symbol_key(sid).unwrap();
            bvs.push(bv_map.get(key).copied().unwrap_or_else(|| BitVec::zero(w)));
        }
        let mut cas = Vec::with_capacity(arrs.len());
        for &sym in arrs {
            let (iw, ew) = cx.array_sort(sym)?;
            let aid = cx.array_id(sym)?;
            let key = cx
                .array_symbol_key(crate::ArraySymbolId(cx.node(aid).a))
                .unwrap();
            cas.push(
                arr_map
                    .get(key)
                    .map(|a| (*a).clone())
                    .unwrap_or_else(|| ConcreteArray::constant(iw, BitVec::zero(ew))),
            );
        }
        Ok((bvs, cas))
    }

    /// Builds the 1-bit predicate `state[i] != state[j]` across all BV and array states.
    fn states_differ(&self, cx: &mut Context, i: usize, j: usize) -> Result<Expr, Error> {
        let (_, si, ai) = &self.frames[i];
        let (_, sj, aj) = &self.frames[j];
        let mut diff = cx.bool(false)?;
        for (&a, &b) in si.iter().zip(sj) {
            let ne = cx.ne(a, b)?;
            diff = cx.or(diff, ne)?;
        }
        for (&a, &b) in ai.iter().zip(aj) {
            let eq = cx.array_eq(a, b)?;
            let ne = cx.not(eq)?;
            diff = cx.or(diff, ne)?;
        }
        Ok(diff)
    }
}

fn make_incremental(
    backend: Option<&Backend>,
    max_nodes: usize,
) -> Incremental<Box<dyn prove::Backend>> {
    let sat: Box<dyn prove::Backend> = match backend {
        Some(make) => make.make(),
        None => Box::new(prove::sat::Solver::new()),
    };
    Incremental::on(sat, max_nodes)
}

/// Runs Bounded Model Checking (BMC) on `ts` for cycles `0..=cfg.max_depth`.
///
/// Returns [`VerifyResult::Unsafe`] with an independently simulated counterexample [`Trace`] if
/// any bad signal is reachable within `cfg.max_depth`, or [`VerifyResult::Unknown`] if no
/// violation is found up to `max_depth` (BMC alone is bounded and does not prove unbounded safety
/// unless `ts.bad` is empty).
pub fn bmc(
    cx: &mut Context,
    ts: &TransitionSystem,
    cfg: &BmcConfig,
) -> Result<VerifyResult, Error> {
    ts.validate(cx)?;
    if ts.bad.is_empty() {
        return Ok(VerifyResult::Safe { depth: 0 });
    }
    let mut inc = make_incremental(cfg.backend.as_ref(), cfg.max_nodes);
    let mut unroller = Unroller::new(true);

    for k in 0..=cfg.max_depth {
        unroller.unroll_next(cx, ts)?;
        let mut query = Vec::with_capacity(unroller.clauses.len() + k + 1);
        query.extend_from_slice(&unroller.clauses);
        query.extend_from_slice(&unroller.not_bads[..k]);
        query.push(unroller.bads[k]);
        match inc.solve(cx, &query, cfg.limits)? {
            IncrementalAnswer::Sat(model) => {
                let trace = unroller.extract_verified_trace(
                    cx,
                    ts,
                    &model,
                    inc.array_model().map(Vec::as_slice),
                    k,
                )?;
                return Ok(VerifyResult::Unsafe { depth: k, trace });
            }
            IncrementalAnswer::Unsat(_) => {}
            IncrementalAnswer::Unknown(reason) => {
                return Ok(VerifyResult::Unknown { depth: k, reason });
            }
        }
    }
    Ok(VerifyResult::Unknown {
        depth: cfg.max_depth,
        reason: Unknown::Unsupported(format!(
            "no counterexample found up to BMC bound {}",
            cfg.max_depth
        )),
    })
}

/// Runs k-induction with optional lazy simple-path refinement on `ts` for `k = 0..=cfg.max_k`.
///
/// Uses two persistent [`Incremental`] solvers (base case from `init`, inductive step from an
/// arbitrary state) and blocks only repeated state pairs actually observed in inductive
/// counterexamples.
pub fn k_induction(
    cx: &mut Context,
    ts: &TransitionSystem,
    cfg: &KIndConfig,
) -> Result<VerifyResult, Error> {
    ts.validate(cx)?;
    if ts.bad.is_empty() {
        return Ok(VerifyResult::Safe { depth: 0 });
    }
    let mut base_inc = make_incremental(cfg.backend.as_ref(), cfg.max_nodes);
    let mut step_inc = make_incremental(cfg.backend.as_ref(), cfg.max_nodes);
    let mut base_u = Unroller::new(true);
    let mut step_u = Unroller::new(false);
    let mut simple_path_clauses: Vec<Expr> = Vec::new();
    let has_states = !ts.states.is_empty() || !ts.array_states.is_empty();
    let sp_start = usize::from(!ts.init_constraints.is_empty());

    for k in 0..=cfg.max_k {
        // 1. Base case: check reachability of `bad_k` from `init`.
        base_u.unroll_next(cx, ts)?;
        let mut base_query = Vec::with_capacity(base_u.clauses.len() + k + 1);
        base_query.extend_from_slice(&base_u.clauses);
        base_query.extend_from_slice(&base_u.not_bads[..k]);
        base_query.push(base_u.bads[k]);
        match base_inc.solve(cx, &base_query, cfg.limits)? {
            IncrementalAnswer::Sat(model) => {
                let trace = base_u.extract_verified_trace(
                    cx,
                    ts,
                    &model,
                    base_inc.array_model().map(Vec::as_slice),
                    k,
                )?;
                return Ok(VerifyResult::Unsafe { depth: k, trace });
            }
            IncrementalAnswer::Unsat(_) => {}
            IncrementalAnswer::Unknown(reason) => {
                return Ok(VerifyResult::Unknown { depth: k, reason });
            }
        }

        // 2. Inductive step: starting from an arbitrary state, assume `!bad_0..k`, test `bad_k`.
        step_u.unroll_next(cx, ts)?;
        let mut sp_rounds = 0u32;
        loop {
            let mut step_query =
                Vec::with_capacity(step_u.clauses.len() + k + simple_path_clauses.len() + 1);
            step_query.extend_from_slice(&step_u.clauses);
            step_query.extend_from_slice(&step_u.not_bads[..k]);
            step_query.extend_from_slice(&simple_path_clauses);
            step_query.push(step_u.bads[k]);
            match step_inc.solve(cx, &step_query, cfg.limits)? {
                IncrementalAnswer::Unsat(_) => {
                    return Ok(VerifyResult::Safe { depth: k });
                }
                IncrementalAnswer::Sat(model) => {
                    // Lazy simple-path refinement: check for repeated states in `sp_start..=k`.
                    if cfg.simple_path && has_states && k > sp_start && sp_rounds < 64 {
                        let arr_m = step_inc.array_model().map(Vec::as_slice);
                        let mut states = Vec::with_capacity(k + 1 - sp_start);
                        for t in sp_start..=k {
                            states.push((t, step_u.state_at(cx, &model, arr_m, t)?));
                        }
                        let mut dup: Option<(usize, usize)> = None;
                        'outer: for a in 0..states.len() {
                            for b in (a + 1)..states.len() {
                                let (ref bva, ref ara) = states[a].1;
                                let (ref bvb, ref arb) = states[b].1;
                                if bva == bvb
                                    && ara.iter().zip(arb).all(|(x, y)| x.extensional_eq(y))
                                {
                                    dup = Some((states[a].0, states[b].0));
                                    break 'outer;
                                }
                            }
                        }
                        if let Some((i, j)) = dup {
                            let ne = step_u.states_differ(cx, i, j)?;
                            if !simple_path_clauses.contains(&ne) {
                                simple_path_clauses.push(ne);
                                sp_rounds += 1;
                                continue;
                            }
                        }
                    }
                    break;
                }
                IncrementalAnswer::Unknown(reason) => {
                    return Ok(VerifyResult::Unknown { depth: k, reason });
                }
            }
        }
    }

    Ok(VerifyResult::Unknown {
        depth: cfg.max_k,
        reason: Unknown::Unsupported(format!(
            "k-induction did not close within max_k = {}",
            cfg.max_k
        )),
    })
}

/// Combinational Equivalence Checking (CEC): checks pairwise equality of two output vectors.
pub fn check_comb_equiv(
    cx: &mut Context,
    lhs: &[Expr],
    rhs: &[Expr],
    cfg: &prove::Config,
) -> Result<Outcome, Error> {
    if lhs.len() != rhs.len() {
        return Err(Error::Unsupported(format!(
            "combinational equivalence output count mismatch: {} vs {}",
            lhs.len(),
            rhs.len()
        )));
    }
    let mut all_eq = cx.bool(true)?;
    for (&a, &b) in lhs.iter().zip(rhs) {
        let eq = cx.eq(a, b)?;
        all_eq = cx.and(all_eq, eq)?;
    }
    prove::valid(cx, all_eq, cfg)
}

/// Sequential Equivalence Checking (SEC): constructs [`TransitionSystem::miter`] and runs
/// [`k_induction`].
pub fn check_seq_equiv(
    cx: &mut Context,
    lhs: &TransitionSystem,
    rhs: &TransitionSystem,
    cfg: &KIndConfig,
) -> Result<VerifyResult, Error> {
    let miter = TransitionSystem::miter(cx, lhs, rhs)?;
    k_induction(cx, &miter, cfg)
}
