//! Proofs, synthesis, equality saturation, memory, lifted code and compiler transformations.

use std::sync::Mutex;

use bitwright::cases::{self, Case};
use bitwright::eqsat::{
    CostModel, CostNode, CostOp, ExtractionMode, SaturateConfig, Saturator, SearchRun,
};
use bitwright::memory::{Endian, Memory, Version};
use bitwright::prove::{self, Outcome as ProofOutcome};
use bitwright::synth::{self, SynthOp};
use bitwright::{BinOp, CmpOp, Context, Expr, SymbolKey, UnOp, Width};
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyTuple};

use super::{
    OrRaise, PyAssumptions, PyBudget, PyContext, PyEngine, PyExpr, key_name, lock, to_int, width,
    wrap,
};

// ----- proofs, synthesis, saturation --------------------------------------------------------

/// Whether `a` and `b` are equal for every value of their symbols, by bitwright's own
/// bit-blaster and SAT solver: True (proved), a dict of symbol values where they differ
/// (checked by evaluation), or None (not decided within `conflicts`).
#[pyfunction]
#[pyo3(signature = (a, b, *, conflicts = 1_000_000))]
pub(super) fn equivalent<'py>(
    py: Python<'py>,
    a: PyRef<'_, PyExpr>,
    b: PyRef<'_, PyExpr>,
    conflicts: u64,
) -> PyResult<Bound<'py, PyAny>> {
    if !a.cx.is(&b.cx) {
        return Err(PyValueError::new_err("expressions of two contexts"));
    }
    let cx = a.cx.bind(py).get();
    let (ea, eb) = (a.e, b.e);
    let cfg = prove::Config::default().with_max_conflicts(conflicts);
    let out = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            prove::equal(&mut c, ea, eb, &cfg)
        })
        .or_raise()?;
    match out {
        ProofOutcome::Proved(_) => Ok(true.into_pyobject(py)?.to_owned().into_any()),
        ProofOutcome::Refuted(model) => {
            let d = PyDict::new(py);
            for (k, v) in &model {
                let key: Bound<'py, PyAny> = match k {
                    SymbolKey::Str(s) => s.as_ref().into_pyobject(py)?.into_any(),
                    other => key_name(other).into_pyobject(py)?.into_any(),
                };
                d.set_item(key, to_int(py, v)?)?;
            }
            Ok(d.into_any())
        }
        _ => Ok(py.None().into_bound(py)),
    }
}

fn cmp_op_name(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "eq",
        CmpOp::Ult => "ult",
        CmpOp::Ule => "ule",
        CmpOp::Slt => "slt",
        CmpOp::Sle => "sle",
        _ => "other",
    }
}

fn cost_op_name(op: CostOp) -> &'static str {
    match op {
        CostOp::Const => "const",
        CostOp::Symbol => "symbol",
        CostOp::Un(u) => u.name(),
        CostOp::Bin(b) => b.name(),
        CostOp::Cmp(c) => cmp_op_name(c),
        CostOp::Zext { .. } => "zext",
        CostOp::Sext { .. } => "sext",
        CostOp::Extract { .. } => "extract",
        CostOp::Concat { .. } => "concat",
        CostOp::Select(_) => "select",
        _ => "other",
    }
}

fn synth_op_name(op: SynthOp) -> &'static str {
    match op {
        SynthOp::Const => "const",
        SynthOp::Var => "var",
        SynthOp::Un(u) => u.name(),
        SynthOp::Bin(b) => b.name(),
        SynthOp::Cmp(c) => cmp_op_name(c),
        SynthOp::Select => "select",
        SynthOp::Cast => "cast",
        _ => "other",
    }
}

fn parse_un_ops(names: &[String]) -> PyResult<Vec<UnOp>> {
    names
        .iter()
        .map(|name| {
            UnOp::ALL
                .into_iter()
                .find(|o| o.name() == name)
                .ok_or_else(|| PyValueError::new_err(format!("unknown unary operator {name:?}")))
        })
        .collect()
}

fn parse_bin_ops(names: &[String]) -> PyResult<Vec<BinOp>> {
    names
        .iter()
        .map(|name| {
            BinOp::ALL
                .into_iter()
                .find(|o| o.name() == name)
                .ok_or_else(|| PyValueError::new_err(format!("unknown binary operator {name:?}")))
        })
        .collect()
}

/// Operand-aware e-node description passed to `saturate(..., cost_node_fn=...)`.
#[pyclass(frozen, name = "CostNode", module = "bitwright")]
#[derive(Debug)]
pub(super) struct PyCostNode {
    /// Operator name (`"add"`, `"mul"`, `"extract"`, `"const"`, `"symbol"`, ...).
    #[pyo3(get)]
    op: &'static str,
    /// Result width in bits.
    #[pyo3(get)]
    width: u16,
    /// Known constant values for up to 3 operands (`(int | None, int | None, int | None)`).
    #[pyo3(get)]
    operand_consts: Py<PyTuple>,
    /// Own constant value when `op == "const"`, else None.
    #[pyo3(get)]
    const_val: Option<Py<PyAny>>,
}

#[pymethods]
impl PyCostNode {
    fn __repr__(&self) -> String {
        format!("<bitwright.CostNode {}:{}>", self.op, self.width)
    }
}

impl PyCostNode {
    fn from_node(py: Python<'_>, n: &CostNode) -> PyResult<Self> {
        let mut ops: Vec<Py<PyAny>> = Vec::with_capacity(3);
        for c in &n.operand_consts {
            match c {
                Some(v) => ops.push(to_int(py, v)?.unbind()),
                None => ops.push(py.None()),
            }
        }
        let operand_consts = PyTuple::new(py, ops)?.unbind();
        let const_val = n
            .const_val
            .as_ref()
            .map(|v| to_int(py, v).map(Bound::unbind))
            .transpose()?;
        Ok(PyCostNode {
            op: cost_op_name(n.op),
            width: n.width.bits(),
            operand_consts,
            const_val,
        })
    }
}

/// A proved cheaper expression over the variables and constants of `e`, or None.
///
/// `mixed_widths=True` allows intermediate casts. `bit_work=True` also enables
/// mixed widths and scores binary operations by width. It excludes `cost_fn`.
#[pyfunction]
#[pyo3(signature = (
    e,
    *,
    max_size = 7,
    rotations = false,
    bitops = false,
    extended = false,
    mixed_widths = false,
    bit_work = false,
    assumptions = None,
    cost_fn = None,
    allowed_un = None,
    allowed_bin = None,
    comparisons = None,
    selects = None,
    max_consts = None,
    conflicts = None,
    propagations = None,
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn synthesize(
    py: Python<'_>,
    e: PyRef<'_, PyExpr>,
    max_size: u8,
    rotations: bool,
    bitops: bool,
    extended: bool,
    mixed_widths: bool,
    bit_work: bool,
    assumptions: Option<&PyAssumptions>,
    cost_fn: Option<Py<PyAny>>,
    allowed_un: Option<Vec<String>>,
    allowed_bin: Option<Vec<String>>,
    comparisons: Option<bool>,
    selects: Option<bool>,
    max_consts: Option<usize>,
    conflicts: Option<u64>,
    propagations: Option<u64>,
) -> PyResult<Option<PyExpr>> {
    let mut cfg = if extended {
        synth::Config::extended()
    } else {
        synth::Config::default()
    }
    .with_max_size(max_size)
    .with_mixed_widths(mixed_widths);
    if bit_work {
        if cost_fn.is_some() {
            return Err(PyValueError::new_err(
                "`bit_work` and `cost_fn` are mutually exclusive",
            ));
        }
        cfg = cfg.with_bit_work();
    }
    if rotations {
        cfg = cfg.with_rotations(true);
    }
    if bitops {
        cfg = cfg.with_bitops(true);
    }
    if let Some(v) = comparisons {
        cfg = cfg.with_comparisons(v);
    }
    if let Some(v) = selects {
        cfg = cfg.with_selects(v);
    }
    if let Some(v) = max_consts {
        cfg = cfg.with_max_consts(v);
    }
    if let Some(v) = conflicts {
        cfg = cfg.with_conflicts(v);
    }
    if let Some(v) = propagations {
        cfg = cfg.with_propagations(v);
    }
    if let Some(names) = allowed_un {
        cfg = cfg.with_allowed_un(parse_un_ops(&names)?);
    }
    if let Some(names) = allowed_bin {
        cfg = cfg.with_allowed_bin(parse_bin_ops(&names)?);
    }
    if let Some(cb) = cost_fn {
        if !cb.bind(py).is_callable() {
            return Err(PyTypeError::new_err("cost_fn must be callable"));
        }
        cfg = cfg.with_cost_fn(move |op, w| {
            Python::attach(|py| match cb.call1(py, (synth_op_name(op), w.bits())) {
                Ok(v) => match v.extract::<u64>(py) {
                    Ok(cost) => cost,
                    Err(err) => {
                        err.write_unraisable(py, Some(cb.bind(py)));
                        1
                    }
                },
                Err(err) => {
                    err.write_unraisable(py, Some(cb.bind(py)));
                    1
                }
            })
        });
    }
    let cxb = e.cx.bind(py);
    let cx = cxb.get();
    let x = e.e;
    let out = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            if let Some(a) = assumptions {
                let ag = a.a.lock().unwrap_or_else(|p| p.into_inner());
                synth::synthesize_with(&mut c, x, &cfg, &ag)
            } else {
                synth::synthesize(&mut c, x, &cfg)
            }
        })
        .or_raise()?;
    let c = cx.lock(py)?;
    out.map(|s| wrap(cxb, &c, s)).transpose()
}

#[allow(clippy::too_many_arguments)]
fn build_saturator(
    py: Python<'_>,
    groups: Option<Vec<String>>,
    dag: bool,
    extended: bool,
    latency: bool,
    bit_work: bool,
    cost_fn: Option<Py<PyAny>>,
    cost_node_fn: Option<Py<PyAny>>,
    iterations: Option<u8>,
) -> PyResult<Saturator> {
    const CORE_GROUPS: &[&str] = &[
        "eqsat.assoc",
        "eqsat.distrib",
        "eqsat.distrib_and",
        "eqsat.distrib_or",
        "eqsat.negation",
        "eqsat.cancel",
    ];
    const EXTENDED_GROUPS: &[&str] = &[
        "eqsat.casts",
        "eqsat.shifts",
        "eqsat.select",
        "eqsat.cmp",
        "eqsat.bitops",
        "eqsat.facts",
    ];
    if bit_work && (latency || cost_fn.is_some() || cost_node_fn.is_some()) {
        return Err(PyValueError::new_err(
            "`bit_work` cannot be combined with `latency`, `cost_fn` or `cost_node_fn`",
        ));
    }
    if cost_fn.is_some() && cost_node_fn.is_some() {
        return Err(PyValueError::new_err(
            "pass at most one of `cost_fn` and `cost_node_fn`",
        ));
    }
    let names: Vec<String> = match groups {
        Some(g) => g,
        None if extended => CORE_GROUPS
            .iter()
            .chain(EXTENDED_GROUPS.iter())
            .map(|s| (*s).to_string())
            .collect(),
        None => CORE_GROUPS.iter().map(|s| (*s).to_string()).collect(),
    };
    let mut needs_extended = extended;
    for name in &names {
        if EXTENDED_GROUPS.contains(&name.as_str()) {
            needs_extended = true;
        } else if !CORE_GROUPS.contains(&name.as_str()) {
            return Err(PyValueError::new_err(format!(
                "unknown eqsat group {name:?}"
            )));
        }
    }
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let mut cfg = if needs_extended {
        SaturateConfig::extended()
    } else {
        SaturateConfig::default()
    };
    if let Some(iters) = iterations {
        cfg = cfg.with_iterations(iters);
    }
    let (mut sat, _) = Saturator::builtin_groups(&refs, cfg);
    if bit_work {
        return Ok(sat.with_cost_model(CostModel::bit_work()));
    }
    let mode = if dag {
        ExtractionMode::Dag
    } else {
        ExtractionMode::Tree
    };
    let mut model = if let Some(cb) = cost_node_fn {
        if !cb.bind(py).is_callable() {
            return Err(PyTypeError::new_err("cost_node_fn must be callable"));
        }
        CostModel::custom_node(move |node| {
            Python::attach(|py| {
                let Ok(py_node) = PyCostNode::from_node(py, node) else {
                    return 1;
                };
                let Ok(obj) = Py::new(py, py_node) else {
                    return 1;
                };
                match cb.call1(py, (obj,)) {
                    Ok(v) => match v.extract::<u64>(py) {
                        Ok(cost) => cost,
                        Err(err) => {
                            err.write_unraisable(py, Some(cb.bind(py)));
                            1
                        }
                    },
                    Err(err) => {
                        err.write_unraisable(py, Some(cb.bind(py)));
                        1
                    }
                }
            })
        })
    } else if let Some(cb) = cost_fn {
        if !cb.bind(py).is_callable() {
            return Err(PyTypeError::new_err("cost_fn must be callable"));
        }
        CostModel::custom(move |op, w| {
            Python::attach(|py| match cb.call1(py, (cost_op_name(op), w.bits())) {
                Ok(v) => match v.extract::<u64>(py) {
                    Ok(cost) => cost,
                    Err(err) => {
                        err.write_unraisable(py, Some(cb.bind(py)));
                        1
                    }
                },
                Err(err) => {
                    err.write_unraisable(py, Some(cb.bind(py)));
                    1
                }
            })
        })
    } else {
        CostModel::ast_size()
    };
    model = model.with_mode(mode).with_latency(latency);
    sat = sat.with_cost_model(model);
    Ok(sat)
}

/// The equality-saturation search's candidate for `e` over the built-in equations (every
/// group of `eqsat.bwr`, or the ones named), or None when it finds nothing cheaper.
/// `bit_work=True` scores binary operations by width and counts shared nodes once.
/// It excludes latency and custom cost callbacks.
#[pyfunction]
#[pyo3(signature = (
    e,
    *,
    groups = None,
    dag = false,
    extended = false,
    latency = false,
    bit_work = false,
    assumptions = None,
    cost_fn = None,
    cost_node_fn = None,
    iterations = None,
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn saturate(
    py: Python<'_>,
    e: PyRef<'_, PyExpr>,
    groups: Option<Vec<String>>,
    dag: bool,
    extended: bool,
    latency: bool,
    bit_work: bool,
    assumptions: Option<&PyAssumptions>,
    cost_fn: Option<Py<PyAny>>,
    cost_node_fn: Option<Py<PyAny>>,
    iterations: Option<u8>,
) -> PyResult<Option<PyExpr>> {
    let sat = build_saturator(
        py,
        groups,
        dag,
        extended,
        latency,
        bit_work,
        cost_fn,
        cost_node_fn,
        iterations,
    )?;
    let cxb = e.cx.bind(py);
    let cx = cxb.get();
    let x = e.e;
    let out = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            let a = assumptions.map(|a| a.a.lock().unwrap_or_else(|p| p.into_inner()));
            let mut run = SearchRun::default();
            if let Some(a) = &a {
                run = run.with_assumptions(a);
            }
            sat.search(&mut c, &[x], run)
        })
        .or_raise()?;
    let c = cx.lock(py)?;
    out.roots[0].candidate.map(|s| wrap(cxb, &c, s)).transpose()
}

/// Joint multi-root equality saturation over expressions of one context (with `dag=True` by
/// default so shared subterms across roots are factored once).
/// `bit_work=True` scores binary operations by width and counts shared nodes once.
/// It excludes latency and custom cost callbacks.
#[pyfunction]
#[pyo3(signature = (
    exprs,
    *,
    groups = None,
    dag = true,
    extended = false,
    latency = false,
    bit_work = false,
    assumptions = None,
    cost_fn = None,
    cost_node_fn = None,
    iterations = None,
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn saturate_batch(
    py: Python<'_>,
    exprs: Vec<PyRef<'_, PyExpr>>,
    groups: Option<Vec<String>>,
    dag: bool,
    extended: bool,
    latency: bool,
    bit_work: bool,
    assumptions: Option<&PyAssumptions>,
    cost_fn: Option<Py<PyAny>>,
    cost_node_fn: Option<Py<PyAny>>,
    iterations: Option<u8>,
) -> PyResult<Vec<Option<PyExpr>>> {
    let sat = build_saturator(
        py,
        groups,
        dag,
        extended,
        latency,
        bit_work,
        cost_fn,
        cost_node_fn,
        iterations,
    )?;
    let Some(first) = exprs.first() else {
        return Ok(Vec::new());
    };
    for e in &exprs[1..] {
        if !e.cx.is(&first.cx) {
            return Err(PyValueError::new_err("expressions of two contexts"));
        }
    }
    let cxb = first.cx.bind(py);
    let cx = cxb.get();
    let roots: Vec<Expr> = exprs.iter().map(|e| e.e).collect();
    let out = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            let a = assumptions.map(|a| a.a.lock().unwrap_or_else(|p| p.into_inner()));
            let mut run = SearchRun::default();
            if let Some(a) = &a {
                run = run.with_assumptions(a);
            }
            sat.search(&mut c, &roots, run)
        })
        .or_raise()?;
    let c = cx.lock(py)?;
    out.roots
        .iter()
        .map(|r| r.candidate.map(|s| wrap(cxb, &c, s)).transpose())
        .collect()
}

// ----- case decomposition -------------------------------------------------------------------

/// One leaf of a case tree: `(path_of_(guard, holds), leaf_expr)`.
type CaseLeaf = (Vec<(PyExpr, bool)>, PyExpr);

/// A case tree produced by `decompose`: either a leaf value or a split on a 1-bit `guard`.
#[pyclass(frozen, name = "Case", module = "bitwright")]
#[derive(Debug)]
pub(super) struct PyCase {
    cx: Py<PyContext>,
    case: Case,
}

#[pymethods]
impl PyCase {
    /// True when this node is a single leaf expression (no further guard split).
    #[getter]
    fn is_leaf(&self) -> bool {
        matches!(self.case, Case::Leaf(_))
    }

    /// The leaf expression if `is_leaf`, else None.
    #[getter]
    fn expr(&self, py: Python<'_>) -> PyResult<Option<PyExpr>> {
        match self.case {
            Case::Leaf(e) => {
                let cxb = self.cx.bind(py);
                let c = cxb.get().lock(py)?;
                Ok(Some(wrap(cxb, &c, e)?))
            }
            Case::Split { .. } => Ok(None),
        }
    }

    /// The 1-bit split condition if not a leaf, else None.
    #[getter]
    fn guard(&self, py: Python<'_>) -> PyResult<Option<PyExpr>> {
        match self.case {
            Case::Split { guard, .. } => {
                let cxb = self.cx.bind(py);
                let c = cxb.get().lock(py)?;
                Ok(Some(wrap(cxb, &c, guard)?))
            }
            Case::Leaf(_) => Ok(None),
        }
    }

    /// The sub-case where `guard` holds, or None for a leaf.
    #[getter]
    fn then_case(&self, py: Python<'_>) -> Option<PyCase> {
        match &self.case {
            Case::Split { then, .. } => Some(PyCase {
                cx: self.cx.clone_ref(py),
                case: (**then).clone(),
            }),
            Case::Leaf(_) => None,
        }
    }

    /// The sub-case where `guard` does not hold, or None for a leaf.
    #[getter]
    fn else_case(&self, py: Python<'_>) -> Option<PyCase> {
        match &self.case {
            Case::Split { els, .. } => Some(PyCase {
                cx: self.cx.clone_ref(py),
                case: (**els).clone(),
            }),
            Case::Leaf(_) => None,
        }
    }

    /// Each leaf with the path of `(guard, holds)` conditions leading to it.
    fn leaves(&self, py: Python<'_>) -> PyResult<Vec<CaseLeaf>> {
        let cxb = self.cx.bind(py);
        let c = cxb.get().lock(py)?;
        self.case
            .leaves()
            .into_iter()
            .map(|(path, leaf)| {
                let p = path
                    .into_iter()
                    .map(|(g, holds)| Ok((wrap(cxb, &c, g)?, holds)))
                    .collect::<PyResult<Vec<_>>>()?;
                Ok((p, wrap(cxb, &c, leaf)?))
            })
            .collect()
    }

    /// Distinct unsigned constant values of the leaves (ascending), or None if any leaf is not
    /// constant.
    fn values<'py>(&self, py: Python<'py>) -> PyResult<Option<Vec<Bound<'py, PyAny>>>> {
        let cxb = self.cx.bind(py);
        let c = cxb.get().lock(py)?;
        match self.case.values(&c) {
            Some(vs) => Ok(Some(
                vs.iter()
                    .map(|v| to_int(py, v))
                    .collect::<PyResult<Vec<_>>>()?,
            )),
            None => Ok(None),
        }
    }

    /// The single unsigned constant value when every leaf is that constant, else None.
    fn constant<'py>(&self, py: Python<'py>) -> PyResult<Option<Bound<'py, PyAny>>> {
        let cxb = self.cx.bind(py);
        let c = cxb.get().lock(py)?;
        self.case.constant(&c).map(|v| to_int(py, &v)).transpose()
    }

    /// Maximum number of condition splits along any root-to-leaf path.
    fn depth(&self) -> usize {
        self.case.depth()
    }

    /// Reconstructs the case tree as a single nested `select` expression.
    fn to_expr(&self, py: Python<'_>) -> PyResult<PyExpr> {
        let cxb = self.cx.bind(py);
        let mut c = cxb.get().lock(py)?;
        let e = self.case.to_expr(&mut c).or_raise()?;
        wrap(cxb, &c, e)
    }

    fn __repr__(&self) -> String {
        format!(
            "<bitwright.Case: {} leaves, depth {}>",
            self.case.leaves().len(),
            self.case.depth()
        )
    }
}

/// Decomposes `expr` into a guarded case tree simplified by `engine` (default: standard engine).
#[pyfunction]
#[pyo3(signature = (
    expr,
    *,
    engine = None,
    assumptions = None,
    max_depth = 4,
    max_leaves = 16,
    max_guard_nodes = 64,
    candidates = 32,
    budget = None,
))]
#[allow(clippy::too_many_arguments)]
pub(super) fn decompose(
    py: Python<'_>,
    expr: PyRef<'_, PyExpr>,
    engine: Option<&PyEngine>,
    assumptions: Option<&PyAssumptions>,
    max_depth: u8,
    max_leaves: usize,
    max_guard_nodes: u32,
    candidates: usize,
    budget: Option<&PyBudget>,
) -> PyResult<PyCase> {
    let mut cfg = cases::Config::default()
        .with_max_depth(max_depth)
        .with_max_leaves(max_leaves)
        .with_max_guard_nodes(max_guard_nodes)
        .with_candidates(candidates);
    if let Some(b) = budget {
        cfg = cfg.with_budget(b.b);
    }
    let eng = engine.map_or_else(bitwright::engine::Engine::standard, |e| e.engine.clone());
    let cxb = expr.cx.bind(py);
    let cx = cxb.get();
    let x = expr.e;
    let dec = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            let a = assumptions.map(|a| a.a.lock().unwrap_or_else(|p| p.into_inner()));
            cases::decompose(&mut c, &eng, x, a.as_deref(), &cfg)
        })
        .or_raise()?;
    Ok(PyCase {
        cx: expr.cx.clone_ref(py),
        case: dec.cases,
    })
}

// ----- memory -------------------------------------------------------------------------------

/// A memory of a context: loads and stores as expressions (see the book's Memory chapter).
/// `store` moves it to a new version; `load` reads the current one.
#[pyclass(frozen, name = "Memory", module = "bitwright")]
#[derive(Debug)]
pub(super) struct PyMemory {
    cx: Py<PyContext>,
    m: Mutex<(Memory, Version, Vec<Version>)>,
}

#[pymethods]
impl PyMemory {
    /// A memory of `ctx` from `addr_width`-bit addresses to `cell_width`-bit cells, all unknown
    /// (the symbols `name.0`, `name.1`, …), or zero with `zeroed`, or lazy SMT array-backed with
    /// `lazy`.
    #[new]
    #[pyo3(signature = (ctx, name = "mem", addr_width = 64, cell_width = 8, *, big_endian = false, zeroed = false, lazy = false))]
    fn new(
        ctx: Py<PyContext>,
        name: &str,
        addr_width: u16,
        cell_width: u16,
        big_endian: bool,
        zeroed: bool,
        lazy: bool,
    ) -> PyResult<Self> {
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        let mut m = Memory::new(name, width(addr_width)?, width(cell_width)?, endian);
        if zeroed {
            m = m.zeroed();
        }
        if lazy {
            m = m.lazy();
        }
        let v = m.initial();
        Ok(PyMemory {
            cx: ctx,
            m: Mutex::new((m, v, vec![v])),
        })
    }

    /// Known contents: `data` (bytes, for 8-bit cells) from address `start` on. Before any
    /// load or store.
    fn set_bytes(&self, py: Python<'_>, start: u128, data: Vec<u8>) -> PyResult<()> {
        let mut g = lock(py, &self.m)?;
        let (m, v, versions) = &mut *g;
        let taken = std::mem::replace(m, Memory::new("tmp", Width::W8, Width::W8, Endian::Little));
        *m = taken.with_bytes(start, &data).or_raise()?;
        *v = m.initial();
        versions.clear();
        versions.push(*v);
        Ok(())
    }

    /// Records the current version and returns its handle (0 is the initial version).
    fn snapshot(&self, py: Python<'_>) -> PyResult<u32> {
        let mut g = lock(py, &self.m)?;
        let (_, v, versions) = &mut *g;
        if let Some(pos) = versions.iter().position(|&x| x == *v) {
            return Ok(pos as u32);
        }
        let pos = u32::try_from(versions.len())
            .map_err(|_| PyValueError::new_err("too many memory snapshots"))?;
        versions.push(*v);
        Ok(pos)
    }

    /// Restores the current version to a previously recorded snapshot.
    fn restore(&self, py: Python<'_>, version: u32) -> PyResult<()> {
        let mut g = lock(py, &self.m)?;
        let (_, v, versions) = &mut *g;
        *v = versions
            .get(version as usize)
            .copied()
            .ok_or_else(|| PyValueError::new_err(format!("unknown memory snapshot {version}")))?;
        Ok(())
    }

    /// Joins two branch snapshots under 1-bit condition `cond` (`cond ? v_then : v_else`).
    fn merge(
        &self,
        py: Python<'_>,
        cond: PyRef<'_, PyExpr>,
        v_then: u32,
        v_else: u32,
    ) -> PyResult<()> {
        if !self.cx.is(&cond.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let ce = cond.e;
        let cx = self.cx.bind(py).get();
        let mut c = cx.lock(py)?;
        let mut g = lock(py, &self.m)?;
        let (m, v, versions) = &mut *g;
        let vt = versions
            .get(v_then as usize)
            .copied()
            .ok_or_else(|| PyValueError::new_err(format!("unknown memory snapshot {v_then}")))?;
        let ve = versions
            .get(v_else as usize)
            .copied()
            .ok_or_else(|| PyValueError::new_err(format!("unknown memory snapshot {v_else}")))?;
        *v = m.merge(&mut c, ce, vt, ve).or_raise()?;
        Ok(())
    }

    /// Fills `cells` consecutive cells starting at `addr` with `cell_value` (of cell width).
    fn memset(
        &self,
        py: Python<'_>,
        addr: PyRef<'_, PyExpr>,
        cell_value: PyRef<'_, PyExpr>,
        cells: u16,
    ) -> PyResult<()> {
        if !self.cx.is(&addr.cx) || !self.cx.is(&cell_value.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let (a, cv) = (addr.e, cell_value.e);
        let cx = self.cx.bind(py).get();
        let mut c = cx.lock(py)?;
        let mut g = lock(py, &self.m)?;
        let (m, v, _) = &mut *g;
        *v = m.memset(&mut c, *v, a, cv, cells).or_raise()?;
        Ok(())
    }

    /// Copies `cells` cells from `src` to `dst` (snapshot semantics: safe when ranges overlap).
    fn memcpy(
        &self,
        py: Python<'_>,
        dst: PyRef<'_, PyExpr>,
        src: PyRef<'_, PyExpr>,
        cells: u16,
    ) -> PyResult<()> {
        if !self.cx.is(&dst.cx) || !self.cx.is(&src.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let (d, s) = (dst.e, src.e);
        let cx = self.cx.bind(py).get();
        let mut c = cx.lock(py)?;
        let mut g = lock(py, &self.m)?;
        let (m, v, _) = &mut *g;
        *v = m.memcpy(&mut c, *v, d, s, cells).or_raise()?;
        Ok(())
    }

    /// Stores `value` (a whole number of cells) at `addr`.
    fn store(
        &self,
        py: Python<'_>,
        addr: PyRef<'_, PyExpr>,
        value: PyRef<'_, PyExpr>,
    ) -> PyResult<()> {
        if !self.cx.is(&addr.cx) || !self.cx.is(&value.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let (a, x) = (addr.e, value.e);
        let cx = self.cx.bind(py).get();
        let mut c = cx.lock(py)?;
        let mut g = lock(py, &self.m)?;
        let (m, v, _) = &mut *g;
        *v = m.store(&mut c, *v, a, x).or_raise()?;
        Ok(())
    }

    /// Stores `value` (a whole number of cells) at `addr`, overriding endianness.
    #[pyo3(signature = (addr, value, *, big_endian = false))]
    fn store_endian(
        &self,
        py: Python<'_>,
        addr: PyRef<'_, PyExpr>,
        value: PyRef<'_, PyExpr>,
        big_endian: bool,
    ) -> PyResult<()> {
        if !self.cx.is(&addr.cx) || !self.cx.is(&value.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        let (a, x) = (addr.e, value.e);
        let cx = self.cx.bind(py).get();
        let mut c = cx.lock(py)?;
        let mut g = lock(py, &self.m)?;
        let (m, v, _) = &mut *g;
        *v = m.store_endian(&mut c, *v, a, x, endian).or_raise()?;
        Ok(())
    }

    /// Loads `cells` cells at `addr`, as one value.
    #[pyo3(signature = (addr, cells = 1))]
    fn load(&self, py: Python<'_>, addr: PyRef<'_, PyExpr>, cells: u16) -> PyResult<PyExpr> {
        if !self.cx.is(&addr.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let a = addr.e;
        let cxb = self.cx.bind(py);
        let e = {
            let mut c = cxb.get().lock(py)?;
            let mut g = lock(py, &self.m)?;
            let (m, v, _) = &mut *g;
            m.load(&mut c, *v, a, cells).or_raise()?
        };
        let c = cxb.get().lock(py)?;
        wrap(cxb, &c, e)
    }

    /// Loads `cells` cells at `addr` as one value, overriding endianness.
    #[pyo3(signature = (addr, cells = 1, *, big_endian = false))]
    fn load_endian(
        &self,
        py: Python<'_>,
        addr: PyRef<'_, PyExpr>,
        cells: u16,
        big_endian: bool,
    ) -> PyResult<PyExpr> {
        if !self.cx.is(&addr.cx) {
            return Err(PyValueError::new_err("an expression of another context"));
        }
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        let a = addr.e;
        let cxb = self.cx.bind(py);
        let e = {
            let mut c = cxb.get().lock(py)?;
            let mut g = lock(py, &self.m)?;
            let (m, v, _) = &mut *g;
            m.load_endian(&mut c, *v, a, cells, endian).or_raise()?
        };
        let c = cxb.get().lock(py)?;
        wrap(cxb, &c, e)
    }

    /// The reads of unknown cells so far: (address, symbol) pairs.
    fn reads(&self, py: Python<'_>) -> PyResult<Vec<(PyExpr, PyExpr)>> {
        let list: Vec<(Expr, Expr)> = lock(py, &self.m)?.0.reads().to_vec();
        let cxb = self.cx.bind(py);
        let c = cxb.get().lock(py)?;
        list.into_iter()
            .map(|(a, s)| Ok((wrap(cxb, &c, a)?, wrap(cxb, &c, s)?)))
            .collect()
    }
}

// ----- lifted code --------------------------------------------------------------------------

/// A block of lifted code, read into expressions.
#[pyclass(frozen, name = "LiftedBlock", module = "bitwright")]
#[derive(Debug)]
pub(super) struct LiftedBlock {
    /// Registers read before written: name → the symbol of the value it had.
    #[pyo3(get)]
    inputs: Vec<(String, PyExpr)>,
    /// Registers written: name → final value, in the order first written.
    #[pyo3(get)]
    outputs: Vec<(String, PyExpr)>,
    /// Stores to memory: (address, value).
    #[pyo3(get)]
    stores: Vec<(PyExpr, PyExpr)>,
    /// Conditional exits: (condition, target).
    #[pyo3(get)]
    exits: Vec<(PyExpr, PyExpr)>,
    /// Where the block continues, when it says.
    #[pyo3(get)]
    next: Option<PyExpr>,
}

#[pymethods]
impl LiftedBlock {
    /// The final value of a register (any case), or None.
    fn register(&self, py: Python<'_>, name: &str) -> Option<PyExpr> {
        let find = |list: &[(String, PyExpr)]| {
            list.iter()
                .find(|(n, _)| n.eq_ignore_ascii_case(name))
                .map(|(_, e)| e.clone_ref(py))
        };
        find(&self.outputs).or_else(|| find(&self.inputs))
    }
}

impl PyExpr {
    fn clone_ref(&self, py: Python<'_>) -> PyExpr {
        PyExpr {
            cx: self.cx.clone_ref(py),
            e: self.e,
            width: self.width,
        }
    }
}

fn lifted(
    py: Python<'_>,
    ctx: &Bound<'_, PyContext>,
    read: impl FnOnce(&mut Context) -> Result<bitwright::lift::Block, bitwright::Error> + Send,
) -> PyResult<LiftedBlock> {
    let cx = ctx.get();
    let b = py
        .detach(|| {
            let mut c = cx.cx.lock().unwrap_or_else(|p| p.into_inner());
            read(&mut c)
        })
        .or_raise()?;
    let c = cx.lock(py)?;
    let w = |e: Expr| wrap(ctx, &c, e);
    Ok(LiftedBlock {
        inputs: b
            .inputs
            .iter()
            .map(|(n, e)| Ok((n.clone(), w(*e)?)))
            .collect::<PyResult<_>>()?,
        outputs: b
            .outputs
            .iter()
            .map(|(n, e)| Ok((n.clone(), w(*e)?)))
            .collect::<PyResult<_>>()?,
        stores: b
            .stores
            .iter()
            .map(|(a, v)| Ok((w(*a)?, w(*v)?)))
            .collect::<PyResult<_>>()?,
        exits: b
            .exits
            .iter()
            .map(|(a, v)| Ok((w(*a)?, w(*v)?)))
            .collect::<PyResult<_>>()?,
        next: b.next.map(w).transpose()?,
    })
}

/// Ghidra p-code, one operation per line (see the book's chapter on lifted code).
#[pyfunction]
pub(super) fn lift_pcode(
    py: Python<'_>,
    ctx: &Bound<'_, PyContext>,
    text: &str,
) -> PyResult<LiftedBlock> {
    let t = text.to_string();
    lifted(py, ctx, move |c| bitwright::lift::pcode(c, &t))
}

/// VEX IR as pyvex prints an IRSB.
#[pyfunction]
pub(super) fn lift_vex(
    py: Python<'_>,
    ctx: &Bound<'_, PyContext>,
    text: &str,
) -> PyResult<LiftedBlock> {
    let t = text.to_string();
    lifted(py, ctx, move |c| bitwright::lift::vex(c, &t))
}

/// A function of an LLVM IR module (the first, without `function`): its return value is the
/// output `ret`.
#[pyfunction]
#[pyo3(signature = (ctx, text, function = None))]
pub(super) fn lift_llvm(
    py: Python<'_>,
    ctx: &Bound<'_, PyContext>,
    text: &str,
    function: Option<String>,
) -> PyResult<LiftedBlock> {
    let t = text.to_string();
    lifted(py, ctx, move |c| {
        bitwright::lift::llvm(c, &t, function.as_deref())
    })
}

// ----- compiler transformations -------------------------------------------------------------

/// The verdict on one transformation or function pair.
#[pyclass(frozen, name = "TransformReport", module = "bitwright")]
#[derive(Debug)]
pub(super) struct TransformReport {
    /// Its name.
    #[pyo3(get)]
    name: String,
    /// `"valid"`, `"invalid"`, `"unknown"` or `"unsupported"`.
    #[pyo3(get)]
    verdict: &'static str,
    /// The report as the command line prints it (a counterexample for an invalid one).
    #[pyo3(get)]
    text: String,
}

#[pymethods]
impl TransformReport {
    fn __repr__(&self) -> String {
        format!("<bitwright.TransformReport {} {}>", self.verdict, self.name)
    }
}

fn report(r: &bitwright::transform::Report) -> TransformReport {
    use bitwright::transform::Verdict;
    TransformReport {
        name: r.name.clone(),
        verdict: match r.verdict() {
            Verdict::Valid => "valid",
            Verdict::Invalid(_) => "invalid",
            Verdict::Unknown(_) => "unknown",
            _ => "unsupported",
        },
        text: r.to_string(),
    }
}

fn transform_config(
    widths: Option<Vec<u16>>,
    conflicts: Option<u64>,
) -> bitwright::transform::Config {
    let mut cfg = bitwright::transform::Config::default();
    if let Some(w) = widths {
        cfg = cfg.with_widths(w);
    }
    if let Some(c) = conflicts {
        cfg = cfg.with_conflicts(c);
    }
    cfg
}

fn syntax(e: bitwright::transform::SyntaxError) -> PyErr {
    super::ParseError::new_err(e.to_string())
}

/// Verifies transformations in the syntax of the Alive paper (`Pre:`, source, `=>`, target):
/// a report each.
#[pyfunction]
#[pyo3(signature = (text, *, widths = None, conflicts = None))]
pub(super) fn verify_transforms(
    py: Python<'_>,
    text: &str,
    widths: Option<Vec<u16>>,
    conflicts: Option<u64>,
) -> PyResult<Vec<TransformReport>> {
    let ts = bitwright::transform::parse_transforms(text).map_err(syntax)?;
    let cfg = transform_config(widths, conflicts);
    Ok(py.detach(|| {
        ts.iter()
            .map(|t| report(&bitwright::transform::verify(t, &cfg)))
            .collect()
    }))
}

/// Translation validation: each function of `tgt` against the one of the same name in `src`
/// (or `@tgt` against `@src` of one module).
#[pyfunction]
#[pyo3(signature = (src, tgt = None, *, conflicts = None))]
pub(super) fn validate_functions(
    py: Python<'_>,
    src: &str,
    tgt: Option<&str>,
    conflicts: Option<u64>,
) -> PyResult<Vec<TransformReport>> {
    let cfg = transform_config(None, conflicts);
    let reports = py
        .detach(|| bitwright::transform::validate(src, tgt, &cfg))
        .map_err(syntax)?;
    Ok(reports.iter().map(report).collect())
}

/// A precondition inferred for a transformation.
#[pyclass(frozen, name = "InferredPrecondition", module = "bitwright")]
#[derive(Debug)]
pub(super) struct InferredPrecondition {
    /// The transformation's name.
    #[pyo3(get)]
    name: String,
    /// The precondition, or None (none needed, none found, or no symbolic constants).
    #[pyo3(get)]
    pre: Option<String>,
    /// Whether it admits every valid example seen.
    #[pyo3(get)]
    weakest: bool,
    /// The verdict of the transformation with it (None when there was nothing to verify).
    #[pyo3(get)]
    verdict: Option<&'static str>,
}

/// Infers the precondition of each transformation over its symbolic constants.
#[pyfunction]
pub(super) fn infer_preconditions(
    py: Python<'_>,
    text: &str,
) -> PyResult<Vec<InferredPrecondition>> {
    let ts = bitwright::transform::parse_transforms(text).map_err(syntax)?;
    let cfg = bitwright::transform::Config::default();
    py.detach(|| {
        ts.iter()
            .map(|t| {
                let i = bitwright::transform::infer(t, &cfg).map_err(PyValueError::new_err)?;
                Ok(InferredPrecondition {
                    name: t.name.clone(),
                    pre: i.pre,
                    weakest: i.weakest,
                    verdict: i.report.map(|r| report(&r).verdict),
                })
            })
            .collect()
    })
}
