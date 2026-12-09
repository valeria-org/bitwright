//! Hardware / RTL sequential circuits, AIGER & BTOR2 formats, formal verification (BMC,
//! k-induction, combinational & sequential equivalence checking), and hardware-cost equality
//! saturation.

pub mod aiger;
pub mod btor2;
#[cfg(feature = "eqsat")]
pub mod optimize;
#[cfg(feature = "prove")]
pub mod verify;

use std::collections::HashMap;

use crate::error::Error;
use crate::expr::{ArrayExpr, ConcreteArray, Context, Expr, OpCode, SymbolKey};
use crate::hash::IdMap;
use crate::{BitVec, Width};

/// A bit-vector sequential state variable (register / latch).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateVar {
    /// Human-readable register name.
    pub name: String,
    /// Current-state symbol (`OpCode::Sym`).
    pub symbol: Expr,
    /// Optional initial-value expression at cycle 0 (`None` means arbitrary initial state).
    pub init: Option<Expr>,
    /// Optional next-state transition expression (`None` means arbitrary next state / free input).
    pub next: Option<Expr>,
}

/// An array-sorted sequential state variable (memory / register file).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrayState {
    /// Human-readable memory name.
    pub name: String,
    /// Current-state array symbol (`OpCode::ArrSym`).
    pub symbol: ArrayExpr,
    /// Optional initial array expression at cycle 0 (`None` means arbitrary initial contents).
    pub init: Option<ArrayExpr>,
    /// Optional next-state array expression (`None` means arbitrary next contents).
    pub next: Option<ArrayExpr>,
}

/// A word-level and/or array-level synchronous transition system.
#[derive(Clone, Debug, Default)]
pub struct TransitionSystem {
    /// Primary bit-vector inputs `(name, symbol)`.
    pub inputs: Vec<(String, Expr)>,
    /// Bit-vector state registers.
    pub states: Vec<StateVar>,
    /// Array-sorted state memories.
    pub array_states: Vec<ArrayState>,
    /// 1-bit predicates assumed to hold at cycle 0 only.
    pub init_constraints: Vec<Expr>,
    /// 1-bit invariant assumptions holding at every cycle.
    pub constraints: Vec<Expr>,
    /// 1-bit safety violation signals `(name, expr)`: the system is safe iff none ever reaches 1.
    pub bad: Vec<(String, Expr)>,
    /// Named outputs `(name, expr)` (for simulation, AIGER/BTOR2 export, and CEC/SEC miters).
    pub outputs: Vec<(String, Expr)>,
}

/// Concrete signal values at a single clock cycle of a [`Trace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepValuation {
    /// Primary input values at this cycle.
    pub inputs: Vec<(String, BitVec)>,
    /// Bit-vector state register values at the start of this cycle.
    pub states: Vec<(String, BitVec)>,
    /// Array state contents at the start of this cycle.
    pub array_states: Vec<(String, ConcreteArray)>,
    /// Output values evaluated at this cycle.
    pub outputs: Vec<(String, BitVec)>,
    /// Bad-property flags evaluated at this cycle.
    pub bad: Vec<(String, bool)>,
}

/// A finite concrete execution trace of a [`TransitionSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trace {
    /// Cycle-by-cycle valuations (`steps[0]` is cycle 0).
    pub steps: Vec<StepValuation>,
    /// Index of the first bad property triggered on the final step, if any.
    pub bad_index: Option<usize>,
}

impl TransitionSystem {
    /// An empty transition system.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a primary bit-vector input.
    pub fn add_input(&mut self, name: impl Into<String>, symbol: Expr) -> &mut Self {
        self.inputs.push((name.into(), symbol));
        self
    }

    /// Adds a bit-vector state variable.
    pub fn add_state(&mut self, state: StateVar) -> &mut Self {
        self.states.push(state);
        self
    }

    /// Adds an array state variable.
    pub fn add_array_state(&mut self, state: ArrayState) -> &mut Self {
        self.array_states.push(state);
        self
    }

    /// Adds a 1-bit cycle-0 initial constraint.
    pub fn add_init_constraint(&mut self, pred: Expr) -> &mut Self {
        self.init_constraints.push(pred);
        self
    }

    /// Adds a 1-bit per-cycle environment constraint.
    pub fn add_constraint(&mut self, pred: Expr) -> &mut Self {
        self.constraints.push(pred);
        self
    }

    /// Adds a 1-bit bad-state safety signal.
    pub fn add_bad(&mut self, name: impl Into<String>, pred: Expr) -> &mut Self {
        self.bad.push((name.into(), pred));
        self
    }

    /// Adds a named output signal.
    pub fn add_output(&mut self, name: impl Into<String>, expr: Expr) -> &mut Self {
        self.outputs.push((name.into(), expr));
        self
    }

    /// Validates that every expression belongs to `cx` and has consistent widths/sorts.
    pub fn validate(&self, cx: &Context) -> Result<(), Error> {
        for (_, inp) in &self.inputs {
            let id = cx.id(*inp)?;
            if cx.node(id).op != OpCode::Sym {
                return Err(Error::Unsupported("input must be a symbol".into()));
            }
        }
        for st in &self.states {
            let sid = cx.id(st.symbol)?;
            if cx.node(sid).op != OpCode::Sym {
                return Err(Error::Unsupported("state variable must be a symbol".into()));
            }
            let sw = cx.width_of(sid);
            if let Some(init) = st.init {
                let iw = cx.width(init)?;
                if iw != sw {
                    return Err(crate::WidthError::Mismatch {
                        left: sw.bits(),
                        right: iw.bits(),
                    }
                    .into());
                }
            }
            if let Some(next) = st.next {
                let nw = cx.width(next)?;
                if nw != sw {
                    return Err(crate::WidthError::Mismatch {
                        left: sw.bits(),
                        right: nw.bits(),
                    }
                    .into());
                }
            }
        }
        for ast in &self.array_states {
            let sid = cx.array_id(ast.symbol)?;
            if cx.node(sid).op != OpCode::ArrSym {
                return Err(Error::Unsupported(
                    "array state variable must be an array symbol".into(),
                ));
            }
            let sort = cx.array_sort(ast.symbol)?;
            if let Some(init) = ast.init
                && cx.array_sort(init)? != sort
            {
                return Err(Error::Unsupported("array init sort mismatch".into()));
            }
            if let Some(next) = ast.next
                && cx.array_sort(next)? != sort
            {
                return Err(Error::Unsupported("array next sort mismatch".into()));
            }
        }
        for &p in self
            .init_constraints
            .iter()
            .chain(&self.constraints)
            .chain(self.bad.iter().map(|(_, e)| e))
        {
            let w = cx.width(p)?;
            if w != Width::W1 {
                return Err(crate::WidthError::Mismatch {
                    left: 1,
                    right: w.bits(),
                }
                .into());
            }
        }
        for (_, out) in &self.outputs {
            let _ = cx.width(*out)?;
        }
        Ok(())
    }

    /// Constructs the sequential equivalence checking (SEC) product miter of `lhs` and `rhs`.
    ///
    /// Inputs and outputs are paired positionally and must match in count and width. The two
    /// state spaces are kept disjoint by renaming `rhs` state symbols to fresh symbols, and the
    /// resulting miter has a single `bad` signal asserted whenever any output pair disagrees.
    pub fn miter(
        cx: &mut Context,
        lhs: &TransitionSystem,
        rhs: &TransitionSystem,
    ) -> Result<TransitionSystem, Error> {
        lhs.validate(cx)?;
        rhs.validate(cx)?;
        if lhs.inputs.len() != rhs.inputs.len() {
            return Err(Error::Unsupported(format!(
                "miter input count mismatch: {} vs {}",
                lhs.inputs.len(),
                rhs.inputs.len()
            )));
        }
        if lhs.outputs.len() != rhs.outputs.len() {
            return Err(Error::Unsupported(format!(
                "miter output count mismatch: {} vs {}",
                lhs.outputs.len(),
                rhs.outputs.len()
            )));
        }
        let mut repl: IdMap<u32, u32> = IdMap::default();
        for ((_, li), (_, ri)) in lhs.inputs.iter().zip(&rhs.inputs) {
            let (lw, rw) = (cx.width(*li)?, cx.width(*ri)?);
            if lw != rw {
                return Err(crate::WidthError::Mismatch {
                    left: lw.bits(),
                    right: rw.bits(),
                }
                .into());
            }
            let (lid, rid) = (cx.id(*li)?, cx.id(*ri)?);
            if rid != lid {
                repl.insert(rid, lid);
            }
        }
        let mut out = TransitionSystem::new();
        out.inputs = lhs.inputs.clone();
        out.states = lhs.states.clone();
        out.array_states = lhs.array_states.clone();
        out.init_constraints = lhs.init_constraints.clone();
        out.constraints = lhs.constraints.clone();

        // Allocate fresh state symbols for `rhs` so state spaces never collide.
        let mut rhs_state_syms = Vec::with_capacity(rhs.states.len());
        for st in &rhs.states {
            let w = cx.width(st.symbol)?;
            let fresh = cx.fresh_symbol(w)?;
            repl.insert(cx.id(st.symbol)?, cx.id(fresh)?);
            rhs_state_syms.push(fresh);
        }
        let mut rhs_arr_syms = Vec::with_capacity(rhs.array_states.len());
        for ast in &rhs.array_states {
            let (iw, ew) = cx.array_sort(ast.symbol)?;
            let fresh = cx.fresh_array_symbol(iw, ew)?;
            repl.insert(cx.array_id(ast.symbol)?, cx.array_id(fresh)?);
            rhs_arr_syms.push(fresh);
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

        for (st, fresh) in rhs.states.iter().zip(rhs_state_syms) {
            let init = match st.init {
                Some(e) => Some(subst_expr(cx, e)?),
                None => None,
            };
            let next = match st.next {
                Some(e) => Some(subst_expr(cx, e)?),
                None => None,
            };
            out.states.push(StateVar {
                name: format!("rhs.{}", st.name),
                symbol: fresh,
                init,
                next,
            });
        }
        for (ast, fresh) in rhs.array_states.iter().zip(rhs_arr_syms) {
            let init = match ast.init {
                Some(a) => Some(subst_arr(cx, a)?),
                None => None,
            };
            let next = match ast.next {
                Some(a) => Some(subst_arr(cx, a)?),
                None => None,
            };
            out.array_states.push(ArrayState {
                name: format!("rhs.{}", ast.name),
                symbol: fresh,
                init,
                next,
            });
        }
        for &c in &rhs.init_constraints {
            out.init_constraints.push(subst_expr(cx, c)?);
        }
        for &c in &rhs.constraints {
            out.constraints.push(subst_expr(cx, c)?);
        }

        let mut any_diff = cx.bool(false)?;
        for ((lname, lo), (_, ro)) in lhs.outputs.iter().zip(&rhs.outputs) {
            let (lw, rw) = (cx.width(*lo)?, cx.width(*ro)?);
            if lw != rw {
                return Err(crate::WidthError::Mismatch {
                    left: lw.bits(),
                    right: rw.bits(),
                }
                .into());
            }
            let ro_sub = subst_expr(cx, *ro)?;
            let diff = cx.ne(*lo, ro_sub)?;
            out.outputs.push((format!("diff.{lname}"), diff));
            any_diff = cx.or(any_diff, diff)?;
        }
        out.add_bad("miter_neq", any_diff);
        Ok(out)
    }

    /// Deterministically simulates this transition system for `input_steps.len()` clock cycles.
    ///
    /// Initial state registers use `init_states` / `init_arrays` when provided (falling back to
    /// evaluating `init`, or zero if unconstrained). State registers without a `next` function
    /// read their value from `input_steps[t]` by state name when present, or hold their previous
    /// value otherwise.
    pub fn simulate(
        &self,
        cx: &mut Context,
        init_states: &[(String, BitVec)],
        init_arrays: &[(String, ConcreteArray)],
        input_steps: &[Vec<(String, BitVec)>],
    ) -> Result<Trace, Error> {
        self.simulate_with_array_steps(cx, init_states, init_arrays, input_steps, &[])
    }

    /// Simulates as in [`Self::simulate`], also supplying named values for array
    /// states without a next function. At cycle `t > 0` such a state takes its
    /// value from `array_steps[t]` if supplied, otherwise it retains its contents.
    pub fn simulate_with_array_steps(
        &self,
        cx: &mut Context,
        init_states: &[(String, BitVec)],
        init_arrays: &[(String, ConcreteArray)],
        input_steps: &[Vec<(String, BitVec)>],
        array_steps: &[Vec<(String, ConcreteArray)>],
    ) -> Result<Trace, Error> {
        self.validate(cx)?;
        let mut cur_states: Vec<BitVec> = Vec::with_capacity(self.states.len());
        let mut cur_arrays: Vec<ConcreteArray> = Vec::with_capacity(self.array_states.len());

        // Seed initial state values from explicit overrides first, then evaluate `init` exprs.
        let mut init_env: HashMap<SymbolKey, BitVec> = HashMap::new();
        if let Some(step0) = input_steps.first() {
            for (name, sym) in &self.inputs {
                let sid = cx.symbol_id(*sym)?.expect("validated symbol");
                let key = cx.symbol_key(sid).unwrap().clone();
                let w = cx.width(*sym)?;
                let v = step0
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| *v)
                    .unwrap_or_else(|| BitVec::zero(w));
                init_env.insert(key, v);
            }
        }
        for st in &self.states {
            let sid = cx.symbol_id(st.symbol)?.expect("validated symbol");
            let key = cx.symbol_key(sid).unwrap().clone();
            let w = cx.width(st.symbol)?;
            let v = init_states
                .iter()
                .find(|(n, _)| n == &st.name)
                .map(|(_, v)| *v)
                .unwrap_or_else(|| BitVec::zero(w));
            init_env.insert(key, v);
        }
        let mut init_arr_env: Vec<(SymbolKey, ConcreteArray)> = Vec::new();
        for ast in &self.array_states {
            let aid = cx.array_id(ast.symbol)?;
            let key = cx
                .array_symbol_key(crate::ArraySymbolId(cx.node(aid).a))
                .unwrap()
                .clone();
            let (iw, ew) = cx.array_sort(ast.symbol)?;
            let ca = init_arrays
                .iter()
                .find(|(n, _)| n == &ast.name)
                .map(|(_, a)| a.clone())
                .unwrap_or_else(|| ConcreteArray::constant(iw, BitVec::zero(ew)));
            init_arr_env.push((key, ca));
        }

        for st in &self.states {
            let v = if let Some((_, explicit)) = init_states.iter().find(|(n, _)| n == &st.name) {
                *explicit
            } else if let Some(init_e) = st.init {
                cx.eval_with_arrays(&[init_e], &init_env, &init_arr_env)?[0]
            } else {
                BitVec::zero(cx.width(st.symbol)?)
            };
            cur_states.push(v);
        }
        for ast in &self.array_states {
            let ca = if let Some((_, explicit)) = init_arrays.iter().find(|(n, _)| n == &ast.name) {
                explicit.clone()
            } else if let Some(init_a) = ast.init {
                cx.eval_array(init_a, &init_env, &init_arr_env)?
            } else {
                let (iw, ew) = cx.array_sort(ast.symbol)?;
                ConcreteArray::constant(iw, BitVec::zero(ew))
            };
            cur_arrays.push(ca);
        }

        let mut steps = Vec::with_capacity(input_steps.len());
        let mut bad_index = None;

        for (step_idx, step_in) in input_steps.iter().enumerate() {
            let mut env: HashMap<SymbolKey, BitVec> = HashMap::new();
            let mut step_inputs = Vec::with_capacity(self.inputs.len());
            for (name, sym) in &self.inputs {
                let sid = cx.symbol_id(*sym)?.expect("validated symbol");
                let key = cx.symbol_key(sid).unwrap().clone();
                let w = cx.width(*sym)?;
                let v = step_in
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| *v)
                    .unwrap_or_else(|| BitVec::zero(w));
                env.insert(key, v);
                step_inputs.push((name.clone(), v));
            }
            let mut step_states = Vec::with_capacity(self.states.len());
            for (st, cur_v) in self.states.iter().zip(&mut cur_states) {
                if step_idx > 0
                    && st.next.is_none()
                    && let Some((_, free_v)) = step_in.iter().find(|(n, _)| n == &st.name)
                {
                    *cur_v = *free_v;
                }
                let sid = cx.symbol_id(st.symbol)?.expect("validated symbol");
                let key = cx.symbol_key(sid).unwrap().clone();
                env.insert(key, *cur_v);
                step_states.push((st.name.clone(), *cur_v));
            }
            let mut arr_env: Vec<(SymbolKey, ConcreteArray)> =
                Vec::with_capacity(self.array_states.len());
            let mut step_arrays = Vec::with_capacity(self.array_states.len());
            for (ast, cur_a) in self.array_states.iter().zip(&mut cur_arrays) {
                if step_idx > 0
                    && ast.next.is_none()
                    && let Some((_, value)) = array_steps
                        .get(step_idx)
                        .and_then(|row| row.iter().find(|(name, _)| name == &ast.name))
                {
                    cur_a.clone_from(value);
                }
                let aid = cx.array_id(ast.symbol)?;
                let key = cx
                    .array_symbol_key(crate::ArraySymbolId(cx.node(aid).a))
                    .unwrap()
                    .clone();
                arr_env.push((key, cur_a.clone()));
                step_arrays.push((ast.name.clone(), cur_a.clone()));
            }

            let out_exprs: Vec<Expr> = self.outputs.iter().map(|(_, e)| *e).collect();
            let out_vals = cx.eval_with_arrays(&out_exprs, &env, &arr_env)?;
            let step_outputs: Vec<(String, BitVec)> = self
                .outputs
                .iter()
                .zip(out_vals)
                .map(|((n, _), v)| (n.clone(), v))
                .collect();

            let bad_exprs: Vec<Expr> = self.bad.iter().map(|(_, e)| *e).collect();
            let bad_vals = cx.eval_with_arrays(&bad_exprs, &env, &arr_env)?;
            let mut step_bad = Vec::with_capacity(self.bad.len());
            for (bi, ((n, _), v)) in self.bad.iter().zip(bad_vals).enumerate() {
                let hit = !v.is_zero();
                if hit && bad_index.is_none() {
                    bad_index = Some(bi);
                }
                step_bad.push((n.clone(), hit));
            }

            steps.push(StepValuation {
                inputs: step_inputs,
                states: step_states,
                array_states: step_arrays,
                outputs: step_outputs,
                bad: step_bad,
            });

            // Advance sequential state for the next cycle.
            if step_idx + 1 < input_steps.len() {
                let mut next_states = cur_states.clone();
                for (k, st) in self.states.iter().enumerate() {
                    if let Some(next_e) = st.next {
                        next_states[k] = cx.eval_with_arrays(&[next_e], &env, &arr_env)?[0];
                    }
                }
                let mut next_arrays = cur_arrays.clone();
                for (k, ast) in self.array_states.iter().enumerate() {
                    if let Some(next_a) = ast.next {
                        next_arrays[k] = cx.eval_array(next_a, &env, &arr_env)?;
                    }
                }
                cur_states = next_states;
                cur_arrays = next_arrays;
            }
        }

        Ok(Trace { steps, bad_index })
    }
}
