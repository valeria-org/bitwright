//! Proofs, synthesis, memory, lifted code and compiler transformations (bitwright.h, their
//! sections).

use core::ffi::{c_char, c_int, c_void};
use std::ffi::CString;

use bw::cases::{self, Case};
use bw::eqsat::{
    CostModel, CostNode, CostOp, ExtractionMode, SaturateConfig, Saturator, SearchRun,
};
use bw::memory::{Endian, Memory, Version};
use bw::prove::{self, Outcome as ProofOutcome};

use super::{
    BINOPS, BW_ERR_SYNTAX, BwAssumptions, BwContext, BwEngine, BwEngineBuilder, BwValue, CMPOPS,
    Fail, KIND_BINARY, KIND_COMPARE, KIND_CONCAT, KIND_CONST, KIND_EXTRACT, KIND_SELECT, KIND_SEXT,
    KIND_SYMBOL, KIND_UNARY, KIND_ZEXT, Out, UNOPS, code_of, expr, exprs, get, get_mut, give,
    invalid, run, run_new, slice, text, value, width,
};

// ----- engine options -----------------------------------------------------------------------

/// # Safety
/// `b` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_engine_builder_set_float_values(b: *mut BwEngineBuilder, yes: bool) {
    if let Some(b) = unsafe { b.as_mut() } {
        b.float_values = yes;
    }
}

/// # Safety
/// `b` is live and `name` a string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_engine_builder_refuse(
    b: *mut BwEngineBuilder,
    name: *const c_char,
) -> c_int {
    run(|| {
        let b = unsafe { get_mut(b, "b") }?;
        b.refuse.push(unsafe { text(name, "name") }?.to_string());
        Ok(())
    })
}

/// # Safety
/// `b` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_engine_builder_set_classes(b: *mut BwEngineBuilder, yes: bool) {
    if let Some(b) = unsafe { b.as_mut() } {
        b.classes = yes;
    }
}

/// # Safety
/// `b` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_engine_builder_set_context_push(b: *mut BwEngineBuilder, yes: bool) {
    if let Some(b) = unsafe { b.as_mut() } {
        b.context_push = Some(yes);
    }
}

// ----- proofs and synthesis -----------------------------------------------------------------

const EQUIVALENT: c_int = 1;
const DIFFERENT: c_int = 0;
const UNDECIDED: c_int = -1;

/// # Safety
/// `cx` is live and `verdict` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_equivalent(
    cx: *mut BwContext,
    a: u64,
    b: u64,
    conflicts: u64,
    verdict: *mut c_int,
) -> c_int {
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(verdict, "verdict")?;
        let cfg = prove::Config::default().with_max_conflicts(conflicts);
        let v = match prove::equal(cx, expr(a)?, expr(b)?, &cfg)? {
            ProofOutcome::Proved(_) => EQUIVALENT,
            ProofOutcome::Refuted(_) => DIFFERENT,
            _ => UNDECIDED,
        };
        unsafe { out.set(v) };
        Ok(())
    })
}

/// # Safety
/// `cx` is live; `out` and `found` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_synthesize(
    cx: *mut BwContext,
    e: u64,
    max_size: u8,
    out: *mut u64,
    found: *mut bool,
) -> c_int {
    unsafe { bw_synthesize_ext(cx, e, max_size, false, false, out, found) }
}

/// # Safety
/// `cx` is live; `out` and `found` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_synthesize_ext(
    cx: *mut BwContext,
    e: u64,
    max_size: u8,
    rotations: bool,
    bitops: bool,
    out: *mut u64,
    found: *mut bool,
) -> c_int {
    let cfg = BwSynthConfig {
        max_size,
        rotations,
        bitops,
        ..bw_synth_config_default()
    };
    unsafe { bw_synthesize_with(cx, e, &cfg, core::ptr::null(), out, found) }
}

const SYNTH_DEFAULT: c_int = 0;
const SYNTH_MIXED: c_int = 1;
const SYNTH_BIT_WORK: c_int = 2;

/// `bw_synth_config`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct BwSynthConfig {
    pub(crate) max_size: u8,
    pub(crate) rotations: bool,
    pub(crate) bitops: bool,
    pub(crate) comparisons: bool,
    pub(crate) selects: bool,
    pub(crate) max_consts: usize,
    pub(crate) conflicts: u64,
    pub(crate) propagations: u64,
}

#[unsafe(no_mangle)]
pub extern "C" fn bw_synth_config_default() -> BwSynthConfig {
    let d = bw::synth::Config::default();
    BwSynthConfig {
        max_size: d.max_size,
        rotations: d.rotations,
        bitops: d.bitops,
        comparisons: d.comparisons,
        selects: d.selects,
        max_consts: d.max_consts,
        conflicts: d.conflicts,
        propagations: d.propagations,
    }
}

/// # Safety
/// `cx` is live; `cfg` and `a` are NULL or valid; `out` and `found` are valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_synthesize_with(
    cx: *mut BwContext,
    e: u64,
    cfg: *const BwSynthConfig,
    a: *const BwAssumptions,
    out: *mut u64,
    found: *mut bool,
) -> c_int {
    unsafe { bw_synthesize_mode(cx, e, SYNTH_DEFAULT, cfg, a, out, found) }
}

/// # Safety
/// `cx` is live; `cfg` and `a` are NULL or valid; `out` and `found` are valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_synthesize_mode(
    cx: *mut BwContext,
    e: u64,
    mode: c_int,
    cfg: *const BwSynthConfig,
    a: *const BwAssumptions,
    out: *mut u64,
    found: *mut bool,
) -> c_int {
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let (out, found) = (Out::new(out, "out")?, Out::new(found, "found")?);
        let sc = match unsafe { cfg.as_ref() } {
            Some(c) => bw::synth::Config::default()
                .with_max_size(c.max_size)
                .with_rotations(c.rotations)
                .with_bitops(c.bitops)
                .with_comparisons(c.comparisons)
                .with_selects(c.selects)
                .with_max_consts(c.max_consts)
                .with_conflicts(c.conflicts)
                .with_propagations(c.propagations),
            None => bw::synth::Config::default(),
        };
        let sc = match mode {
            SYNTH_DEFAULT => sc,
            SYNTH_MIXED => sc.with_mixed_widths(true),
            SYNTH_BIT_WORK => sc.with_bit_work(),
            other => return Err(invalid(format!("unknown synthesis mode {other}"))),
        };
        let x = expr(e)?;
        let s = match unsafe { a.as_ref() } {
            Some(a) => bw::synth::synthesize_with(cx, x, &sc, &a.a)?,
            None => bw::synth::synthesize(cx, x, &sc)?,
        };
        unsafe {
            out.set(s.unwrap_or(x).to_bits());
            found.set(s.is_some());
        }
        Ok(())
    })
}

// ----- equality saturation ------------------------------------------------------------------

const EQSAT_TREE: c_int = 0;
const EQSAT_DAG: c_int = 1;
const EQSAT_LATENCY: c_int = 2;
const EQSAT_BIT_WORK: c_int = 3;

/// `bw_cost_node`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct BwCostNode {
    pub(crate) kind: c_int,
    pub(crate) op: c_int,
    pub(crate) width: u16,
    pub(crate) has_const_val: bool,
    pub(crate) const_val: BwValue,
    pub(crate) has_operand_const: [bool; 3],
    pub(crate) operand_const: [BwValue; 3],
}

/// Callback scoring an e-node (`bw_cost_node_fn`).
pub type BwCostNodeFn = unsafe extern "C" fn(user: *mut c_void, node: *const BwCostNode) -> u64;

/// `bw_eqsat_config`.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct BwEqsatConfig {
    pub(crate) mode: c_int,
    pub(crate) extended: bool,
    pub(crate) iterations: u8,
    pub(crate) groups: *const *const c_char,
    pub(crate) n_groups: usize,
    pub(crate) cost_fn: Option<BwCostNodeFn>,
    pub(crate) cost_user: *mut c_void,
}

#[unsafe(no_mangle)]
pub extern "C" fn bw_eqsat_config_default() -> BwEqsatConfig {
    BwEqsatConfig {
        mode: EQSAT_TREE,
        extended: false,
        iterations: 0,
        groups: core::ptr::null(),
        n_groups: 0,
        cost_fn: None,
        cost_user: core::ptr::null_mut(),
    }
}

fn c_cost_node(n: &CostNode) -> BwCostNode {
    let (kind, op) = match n.op {
        CostOp::Const => (KIND_CONST, -1),
        CostOp::Symbol => (KIND_SYMBOL, -1),
        CostOp::Un(u) => (KIND_UNARY, code_of(&UNOPS, &u)),
        CostOp::Bin(b) => (KIND_BINARY, code_of(&BINOPS, &b)),
        CostOp::Cmp(c) => (KIND_COMPARE, code_of(&CMPOPS, &bw::CmpOpExt::from(c))),
        CostOp::Zext { .. } => (KIND_ZEXT, -1),
        CostOp::Sext { .. } => (KIND_SEXT, -1),
        CostOp::Extract { .. } => (KIND_EXTRACT, -1),
        CostOp::Concat { .. } => (KIND_CONCAT, -1),
        CostOp::Select(_) => (KIND_SELECT, -1),
        _ => (-1, -1),
    };
    let zero_val = BwValue {
        width: 0,
        limbs: [0; 8],
    };
    let (has_const_val, const_val) = match &n.const_val {
        Some(v) => (true, value(v)),
        None => (false, zero_val),
    };
    let mut has_operand_const = [false; 3];
    let mut operand_const = [zero_val; 3];
    for i in 0..3 {
        if let Some(v) = &n.operand_consts[i] {
            has_operand_const[i] = true;
            operand_const[i] = value(v);
        }
    }
    BwCostNode {
        kind,
        op,
        width: n.width.bits(),
        has_const_val,
        const_val,
        has_operand_const,
        operand_const,
    }
}

struct SendPtr(*mut c_void);
impl SendPtr {
    fn as_ptr(&self) -> *mut c_void {
        self.0
    }
}
// SAFETY: `bw_eqsat_config` requires `cost_fn` + `cost_user` to be safe during `bw_saturate`.
unsafe impl Send for SendPtr {}
unsafe impl Sync for SendPtr {}

/// # Safety
/// `cx` is live; `roots` holds `n` handles; `cfg` and `a` are NULL or valid; `out_roots` holds
/// `n` slots for writes; `changed` is NULL or valid for `n` writes.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn bw_saturate(
    cx: *mut BwContext,
    roots: *const u64,
    n: usize,
    cfg: *const BwEqsatConfig,
    a: *const BwAssumptions,
    out_roots: *mut u64,
    changed: *mut bool,
) -> c_int {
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
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let raw_roots = unsafe { slice(roots, n, "roots") }?;
        let es = exprs(raw_roots)?;
        if n > 0 && out_roots.is_null() {
            return Err(invalid("`out_roots` is NULL"));
        }
        if es.is_empty() {
            return Ok(());
        }
        let c = match unsafe { cfg.as_ref() } {
            Some(c) => *c,
            None => bw_eqsat_config_default(),
        };
        let names: Vec<String> = if c.n_groups > 0 {
            let ptrs = unsafe { slice(c.groups, c.n_groups, "cfg->groups") }?;
            ptrs.iter()
                .map(|&p| Ok(unsafe { text(p, "cfg->groups[i]") }?.to_string()))
                .collect::<super::Res<Vec<_>>>()?
        } else if c.extended {
            CORE_GROUPS
                .iter()
                .chain(EXTENDED_GROUPS.iter())
                .map(|s| (*s).to_string())
                .collect()
        } else {
            CORE_GROUPS.iter().map(|s| (*s).to_string()).collect()
        };
        let mut needs_extended = c.extended;
        for name in &names {
            if EXTENDED_GROUPS.contains(&name.as_str()) {
                needs_extended = true;
            } else if !CORE_GROUPS.contains(&name.as_str()) {
                return Err(invalid(format!("unknown eqsat group {name:?}")));
            }
        }
        let refs: Vec<&str> = names.iter().map(String::as_str).collect();
        let mut scfg = if needs_extended {
            SaturateConfig::extended()
        } else {
            SaturateConfig::default()
        };
        if c.iterations > 0 {
            scfg = scfg.with_iterations(c.iterations);
        }
        let (mut sat, _) = Saturator::builtin_groups(&refs, scfg);
        let (mode, latency) = match c.mode {
            EQSAT_TREE => (ExtractionMode::Tree, false),
            EQSAT_DAG | EQSAT_BIT_WORK => (ExtractionMode::Dag, false),
            EQSAT_LATENCY => (ExtractionMode::Tree, true),
            other => return Err(invalid(format!("unknown eqsat mode {other}"))),
        };
        let mut model = if let Some(f) = c.cost_fn {
            let user = SendPtr(c.cost_user);
            CostModel::custom_node(move |node| {
                let cn = c_cost_node(node);
                unsafe { f(user.as_ptr(), &cn) }
            })
        } else if c.mode == EQSAT_BIT_WORK {
            CostModel::bit_work()
        } else {
            CostModel::ast_size()
        };
        model = model.with_mode(mode).with_latency(latency);
        sat = sat.with_cost_model(model);
        let mut srun = SearchRun::default();
        if let Some(a) = unsafe { a.as_ref() } {
            srun = srun.with_assumptions(&a.a);
        }
        let rep = sat.search(cx, &es, srun)?;
        for (i, r) in rep.roots.iter().enumerate() {
            let out_e = r.candidate.unwrap_or(es[i]);
            unsafe {
                out_roots.add(i).write(out_e.to_bits());
                if !changed.is_null() {
                    changed.add(i).write(r.candidate.is_some());
                }
            }
        }
        Ok(())
    })
}

// ----- case decomposition -------------------------------------------------------------------

/// `bw_cases`.
#[derive(Debug)]
pub struct BwCases {
    case: Case,
    leaves: Vec<u64>,
}

/// # Safety
/// `cx` and `engine` are live; `a` is NULL or live; `out` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_decompose(
    cx: *mut BwContext,
    engine: *const BwEngine,
    e: u64,
    a: *const BwAssumptions,
    max_depth: u8,
    max_leaves: usize,
    out: *mut *mut BwCases,
) -> c_int {
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let engine = &unsafe { get(engine, "engine") }?.engine;
        let out = Out::new(out, "out")?;
        let mut cfg = cases::Config::default();
        if max_depth > 0 {
            cfg = cfg.with_max_depth(max_depth);
        }
        if max_leaves > 0 {
            cfg = cfg.with_max_leaves(max_leaves);
        }
        let assump = unsafe { a.as_ref() }.map(|x| &x.a);
        let dec = cases::decompose(cx, engine, expr(e)?, assump, &cfg)?;
        let leaves = dec
            .cases
            .leaves()
            .into_iter()
            .map(|(_, leaf)| leaf.to_bits())
            .collect();
        let boxed = Box::new(BwCases {
            case: dec.cases,
            leaves,
        });
        unsafe { out.set(Box::into_raw(boxed)) };
        Ok(())
    })
}

/// # Safety
/// `c` is NULL or from `bw_cases_decompose`, not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_free(c: *mut BwCases) {
    if !c.is_null() {
        drop(unsafe { Box::from_raw(c) });
    }
}

/// # Safety
/// `c` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_leaf_count(c: *const BwCases) -> usize {
    unsafe { c.as_ref() }.map_or(0, |c| c.leaves.len())
}

/// # Safety
/// `c` is live and `out` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_leaf(c: *const BwCases, i: usize, out: *mut u64) -> c_int {
    run(|| {
        let c = unsafe { get(c, "c") }?;
        let out = Out::new(out, "out")?;
        let e = *c
            .leaves
            .get(i)
            .ok_or_else(|| invalid(format!("no case leaf {i}")))?;
        unsafe { out.set(e) };
        Ok(())
    })
}

/// # Safety
/// `c` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_depth(c: *const BwCases) -> usize {
    unsafe { c.as_ref() }.map_or(0, |c| c.case.depth())
}

/// # Safety
/// `c` and `cx` are live; `out` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_cases_to_expr(
    c: *const BwCases,
    cx: *mut BwContext,
    out: *mut u64,
) -> c_int {
    run(|| {
        let c = unsafe { get(c, "c") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let e = c.case.to_expr(cx)?;
        unsafe { out.set(e.to_bits()) };
        Ok(())
    })
}

/// # Safety
/// `cx` is live, `script` is a string, `out` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_smtlib_run(
    cx: *mut BwContext,
    script: *const c_char,
    out: *mut *mut c_char,
) -> c_int {
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let script = unsafe { text(script, "script") }?;
        let out = Out::new(out, "out")?;
        let mut buf = String::new();
        let cfg = bw::solve::Config::default();
        bw::smtlib::run(cx, script, &cfg, &mut buf)?;
        unsafe { out.set(give(buf)) };
        Ok(())
    })
}

// ----- memory -------------------------------------------------------------------------------

/// `bw_memory`.
#[derive(Debug)]
pub struct BwMemory {
    m: Memory,
    v: Version,
    versions: Vec<Version>,
}

/// # Safety
/// `name` is a string.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_new(
    name: *const c_char,
    addr_width: u16,
    cell_width: u16,
    big_endian: bool,
) -> *mut BwMemory {
    run_new(|| {
        let name = unsafe { text(name, "name") }?;
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        let m = Memory::new(name, width(addr_width)?, width(cell_width)?, endian);
        let v = m.initial();
        Ok(BwMemory {
            m,
            v,
            versions: vec![v],
        })
    })
}

/// # Safety
/// `m` is NULL or a memory from `bw_memory_new`, not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_free(m: *mut BwMemory) {
    if !m.is_null() {
        drop(unsafe { Box::from_raw(m) });
    }
}

/// # Safety
/// `m` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_set_zeroed(m: *mut BwMemory) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let old = core::mem::replace(
            &mut m.m,
            Memory::new("tmp", bw::Width::W8, bw::Width::W8, Endian::Little),
        );
        m.m = old.zeroed();
        m.v = m.m.initial();
        m.versions.clear();
        m.versions.push(m.v);
        Ok(())
    })
}

/// # Safety
/// `m` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_set_lazy(m: *mut BwMemory) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let old = core::mem::replace(
            &mut m.m,
            Memory::new("tmp", bw::Width::W8, bw::Width::W8, Endian::Little),
        );
        m.m = old.lazy();
        m.v = m.m.initial();
        m.versions.clear();
        m.versions.push(m.v);
        Ok(())
    })
}

/// # Safety
/// `m` is live and `data` holds `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_set_bytes(
    m: *mut BwMemory,
    start: u64,
    data: *const u8,
    n: usize,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let data = unsafe { slice(data, n, "data") }?;
        let old = core::mem::replace(
            &mut m.m,
            Memory::new("tmp", bw::Width::W8, bw::Width::W8, Endian::Little),
        );
        m.m = old.with_bytes(u128::from(start), data)?;
        m.v = m.m.initial();
        m.versions.clear();
        m.versions.push(m.v);
        Ok(())
    })
}

/// # Safety
/// `m` is live and `out` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_snapshot(m: *mut BwMemory, out: *mut u32) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let out = Out::new(out, "out")?;
        let idx = if let Some(pos) = m.versions.iter().position(|&v| v == m.v) {
            pos as u32
        } else {
            let pos = u32::try_from(m.versions.len())
                .map_err(|_| invalid("too many memory snapshots"))?;
            m.versions.push(m.v);
            pos
        };
        unsafe { out.set(idx) };
        Ok(())
    })
}

/// # Safety
/// `m` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_restore(m: *mut BwMemory, version: u32) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let v = m
            .versions
            .get(version as usize)
            .copied()
            .ok_or_else(|| invalid(format!("unknown memory snapshot {version}")))?;
        m.v = v;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_merge(
    m: *mut BwMemory,
    cx: *mut BwContext,
    cond: u64,
    v_then: u32,
    v_else: u32,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let vt = m
            .versions
            .get(v_then as usize)
            .copied()
            .ok_or_else(|| invalid(format!("unknown memory snapshot {v_then}")))?;
        let ve = m
            .versions
            .get(v_else as usize)
            .copied()
            .ok_or_else(|| invalid(format!("unknown memory snapshot {v_else}")))?;
        m.v = m.m.merge(cx, expr(cond)?, vt, ve)?;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_memset(
    m: *mut BwMemory,
    cx: *mut BwContext,
    addr: u64,
    cell_value: u64,
    cells: u16,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        m.v = m.m.memset(cx, m.v, expr(addr)?, expr(cell_value)?, cells)?;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_memcpy(
    m: *mut BwMemory,
    cx: *mut BwContext,
    dst: u64,
    src: u64,
    cells: u16,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        m.v = m.m.memcpy(cx, m.v, expr(dst)?, expr(src)?, cells)?;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_store(
    m: *mut BwMemory,
    cx: *mut BwContext,
    addr: u64,
    value: u64,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        m.v = m.m.store(cx, m.v, expr(addr)?, expr(value)?)?;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_store_endian(
    m: *mut BwMemory,
    cx: *mut BwContext,
    addr: u64,
    value: u64,
    big_endian: bool,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        m.v =
            m.m.store_endian(cx, m.v, expr(addr)?, expr(value)?, endian)?;
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live and `out` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_load(
    m: *mut BwMemory,
    cx: *mut BwContext,
    addr: u64,
    cells: u16,
    out: *mut u64,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let e = m.m.load(cx, m.v, expr(addr)?, cells)?;
        unsafe { out.set(e.to_bits()) };
        Ok(())
    })
}

/// # Safety
/// `m` and `cx` are live and `out` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_memory_load_endian(
    m: *mut BwMemory,
    cx: *mut BwContext,
    addr: u64,
    cells: u16,
    big_endian: bool,
    out: *mut u64,
) -> c_int {
    run(|| {
        let m = unsafe { get_mut(m, "m") }?;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let endian = if big_endian {
            Endian::Big
        } else {
            Endian::Little
        };
        let e = m.m.load_endian(cx, m.v, expr(addr)?, cells, endian)?;
        unsafe { out.set(e.to_bits()) };
        Ok(())
    })
}

// ----- lifted code --------------------------------------------------------------------------

const LIFT_PCODE: c_int = 0;
const LIFT_VEX: c_int = 1;
const LIFT_LLVM: c_int = 2;

const PART_INPUTS: c_int = 0;
const PART_OUTPUTS: c_int = 1;
const PART_STORES: c_int = 2;
const PART_EXITS: c_int = 3;

/// `bw_lifted`.
#[derive(Debug)]
pub struct BwLifted {
    inputs: Vec<(CString, u64)>,
    outputs: Vec<(CString, u64)>,
    stores: Vec<(u64, u64)>,
    exits: Vec<(u64, u64)>,
    next: Option<u64>,
}

/// # Safety
/// `cx` is live, `code` a string, `function` NULL or a string, `out` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_lift(
    cx: *mut BwContext,
    from: c_int,
    code: *const c_char,
    function: *const c_char,
    out: *mut *mut BwLifted,
) -> c_int {
    run(|| {
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let code = unsafe { text(code, "code") }?;
        let function = if function.is_null() {
            None
        } else {
            Some(unsafe { text(function, "function") }?)
        };
        let out = Out::new(out, "out")?;
        let b = match from {
            LIFT_PCODE => bw::lift::pcode(cx, code)?,
            LIFT_VEX => bw::lift::vex(cx, code)?,
            LIFT_LLVM => bw::lift::llvm(cx, code, function)?,
            _ => return Err(invalid(format!("unknown front end {from}"))),
        };
        let names = |v: &[(String, bw::Expr)]| {
            v.iter()
                .map(|(n, e)| (super::c_string(n.as_str()), e.to_bits()))
                .collect()
        };
        let pairs = |v: &[(bw::Expr, bw::Expr)]| {
            v.iter().map(|(a, b)| (a.to_bits(), b.to_bits())).collect()
        };
        let l = BwLifted {
            inputs: names(&b.inputs),
            outputs: names(&b.outputs),
            stores: pairs(&b.stores),
            exits: pairs(&b.exits),
            next: b.next.map(|e| e.to_bits()),
        };
        unsafe { out.set(Box::into_raw(Box::new(l))) };
        Ok(())
    })
}

/// # Safety
/// `l` is NULL or from `bw_lift`, not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_lifted_free(l: *mut BwLifted) {
    if !l.is_null() {
        drop(unsafe { Box::from_raw(l) });
    }
}

/// # Safety
/// `l` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_lifted_count(l: *const BwLifted, part: c_int) -> usize {
    let Some(l) = (unsafe { l.as_ref() }) else {
        return 0;
    };
    match part {
        PART_INPUTS => l.inputs.len(),
        PART_OUTPUTS => l.outputs.len(),
        PART_STORES => l.stores.len(),
        PART_EXITS => l.exits.len(),
        _ => 0,
    }
}

/// # Safety
/// `l` is live; `name`, `a` and `b` are NULL or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_lifted_get(
    l: *const BwLifted,
    part: c_int,
    i: usize,
    name: *mut *const c_char,
    a: *mut u64,
    b: *mut u64,
) -> c_int {
    run(|| {
        let l = unsafe { get(l, "l") }?;
        let oob = || invalid(format!("no entry {i}"));
        let (n, x, y): (Option<&CString>, u64, u64) = match part {
            PART_INPUTS => {
                let (n, e) = l.inputs.get(i).ok_or_else(oob)?;
                (Some(n), *e, 0)
            }
            PART_OUTPUTS => {
                let (n, e) = l.outputs.get(i).ok_or_else(oob)?;
                (Some(n), *e, 0)
            }
            PART_STORES => {
                let (p, v) = l.stores.get(i).ok_or_else(oob)?;
                (None, *p, *v)
            }
            PART_EXITS => {
                let (c, t) = l.exits.get(i).ok_or_else(oob)?;
                (None, *c, *t)
            }
            _ => return Err(invalid(format!("unknown part {part}"))),
        };
        unsafe {
            if !name.is_null() {
                name.write(n.map_or(core::ptr::null(), |s| s.as_ptr()));
            }
            if !a.is_null() {
                a.write(x);
            }
            if !b.is_null() {
                b.write(y);
            }
        }
        Ok(())
    })
}

/// # Safety
/// `l` is live; `out` and `has` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_lifted_next(
    l: *const BwLifted,
    out: *mut u64,
    has: *mut bool,
) -> c_int {
    run(|| {
        let l = unsafe { get(l, "l") }?;
        let (out, has) = (Out::new(out, "out")?, Out::new(has, "has")?);
        unsafe {
            out.set(l.next.unwrap_or(0));
            has.set(l.next.is_some());
        }
        Ok(())
    })
}

// ----- compiler transformations -------------------------------------------------------------

/// `bw_transform_counts`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct BwTransformCounts {
    pub(crate) valid: u32,
    pub(crate) invalid: u32,
    pub(crate) undecided: u32,
}

fn tally(reports: &[bw::transform::Report]) -> (String, BwTransformCounts) {
    use bw::transform::Verdict;
    let mut text = String::new();
    let mut c = BwTransformCounts::default();
    for r in reports {
        text.push_str(&r.to_string());
        match r.verdict() {
            Verdict::Valid => c.valid += 1,
            Verdict::Invalid(_) => c.invalid += 1,
            _ => c.undecided += 1,
        }
    }
    (text, c)
}

fn syntax(e: bw::transform::SyntaxError) -> Fail {
    Fail(BW_ERR_SYNTAX, e.to_string())
}

fn config(conflicts: u64) -> bw::transform::Config {
    let cfg = bw::transform::Config::default();
    if conflicts == 0 {
        cfg
    } else {
        cfg.with_conflicts(conflicts)
    }
}

/// # Safety
/// `text` is a string; `report` and `counts` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_transform_verify(
    code: *const c_char,
    conflicts: u64,
    report: *mut *mut c_char,
    counts: *mut BwTransformCounts,
) -> c_int {
    run(|| {
        let code = unsafe { text(code, "text") }?;
        let (report, counts) = (Out::new(report, "report")?, Out::new(counts, "counts")?);
        let ts = bw::transform::parse_transforms(code).map_err(syntax)?;
        let cfg = config(conflicts);
        let reports: Vec<_> = ts.iter().map(|t| bw::transform::verify(t, &cfg)).collect();
        let (s, c) = tally(&reports);
        unsafe {
            report.set(give(s));
            counts.set(c);
        }
        Ok(())
    })
}

/// # Safety
/// `src` is a string, `tgt` NULL or a string; `report` and `counts` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_transform_validate(
    src: *const c_char,
    tgt: *const c_char,
    conflicts: u64,
    report: *mut *mut c_char,
    counts: *mut BwTransformCounts,
) -> c_int {
    run(|| {
        let src = unsafe { text(src, "src") }?;
        let tgt = if tgt.is_null() {
            None
        } else {
            Some(unsafe { text(tgt, "tgt") }?)
        };
        let (report, counts) = (Out::new(report, "report")?, Out::new(counts, "counts")?);
        let cfg = config(conflicts);
        let reports = bw::transform::validate(src, tgt, &cfg).map_err(syntax)?;
        let (s, c) = tally(&reports);
        unsafe {
            report.set(give(s));
            counts.set(c);
        }
        Ok(())
    })
}

/// # Safety
/// `text` is a string and `report` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_transform_infer(
    code: *const c_char,
    report: *mut *mut c_char,
) -> c_int {
    run(|| {
        let code = unsafe { text(code, "text") }?;
        let report = Out::new(report, "report")?;
        let ts = bw::transform::parse_transforms(code).map_err(syntax)?;
        let cfg = bw::transform::Config::default();
        let mut s = String::new();
        for t in &ts {
            let i =
                bw::transform::infer(t, &cfg).map_err(|e| Fail(super::BW_ERR_UNSUPPORTED, e))?;
            let verdict = i.report.as_ref().map(|r| match r.verdict() {
                bw::transform::Verdict::Valid => "valid",
                bw::transform::Verdict::Invalid(_) => "invalid",
                _ => "undecided",
            });
            s.push_str(&format!(
                "{}\t{}\t{}\n",
                t.name,
                i.pre.as_deref().unwrap_or("(none)"),
                verdict.unwrap_or("-")
            ));
        }
        unsafe { report.set(give(s)) };
        Ok(())
    })
}
