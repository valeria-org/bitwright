//! Hardware-cost equality saturation (area DAG cost and critical-path latency depth) over
//! [`TransitionSystem`] datapaths, with fail-closed CEC verification.

use crate::eqsat::{
    CostModel, CostNode, CostOp, ExtractionMode, SaturateConfig, Saturator, SearchRun,
};
use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::ops::{BinOp, UnOp};

use super::TransitionSystem;

/// Built-in hardware-aware [`CostModel`] presets for RTL datapath equality saturation.
#[derive(Copy, Clone, Debug)]
pub struct HardwareCost;

fn ceil_log2(w: u16) -> u64 {
    if w <= 1 {
        0
    } else {
        u64::from((w - 1).ilog2() + 1)
    }
}

fn has_const_shift_amount(node: &CostNode) -> bool {
    node.operand_consts[1].is_some()
}

fn area_cost(node: &CostNode) -> u64 {
    let w = u64::from(node.width.bits());
    match node.op {
        // Zero-cost wiring, constants, slices, and extensions.
        CostOp::Const
        | CostOp::Symbol
        | CostOp::Zext { .. }
        | CostOp::Sext { .. }
        | CostOp::Extract { .. }
        | CostOp::Concat { .. } => 0,
        CostOp::Un(UnOp::Not | UnOp::Bswap | UnOp::BitRev) => {
            if matches!(node.op, CostOp::Un(UnOp::Bswap | UnOp::BitRev)) {
                0
            } else {
                w
            }
        }
        CostOp::Un(UnOp::Neg) => 4 * w,
        CostOp::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz) => 3 * w,
        CostOp::Bin(BinOp::And | BinOp::Or) => w,
        CostOp::Bin(BinOp::Xor) => 2 * w,
        CostOp::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::RotL | BinOp::RotR) => {
            if has_const_shift_amount(node) {
                0
            } else {
                w * ceil_log2(node.width.bits()).max(1)
            }
        }
        CostOp::Bin(BinOp::Add | BinOp::Sub) => 4 * w,
        CostOp::Bin(BinOp::Mul | BinOp::UMulHi | BinOp::SMulHi) => {
            // Constant multiplication is much cheaper (shift-add) than full multiplier array.
            if node.operand_consts[0].is_some() || node.operand_consts[1].is_some() {
                4 * w
            } else {
                w.saturating_mul(w).min(100_000)
            }
        }
        CostOp::Bin(BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem) => {
            (2 * w).saturating_mul(w).min(200_000)
        }
        CostOp::Bin(BinOp::Pdep | BinOp::Pext) => 4 * w * ceil_log2(node.width.bits()).max(1),
        CostOp::Cmp(_) => 3 * w,
        CostOp::Select(_) => 2 * w,
    }
}

fn latency_cost(node: &CostNode) -> u64 {
    let w = node.width.bits();
    let lg = ceil_log2(w);
    match node.op {
        // Zero-delay wiring, constants, slices, bit-reversals, and constant shifts.
        CostOp::Const
        | CostOp::Symbol
        | CostOp::Zext { .. }
        | CostOp::Sext { .. }
        | CostOp::Extract { .. }
        | CostOp::Concat { .. }
        | CostOp::Un(UnOp::Bswap | UnOp::BitRev) => 0,
        CostOp::Un(UnOp::Not) | CostOp::Bin(BinOp::And | BinOp::Or) => 1,
        CostOp::Bin(BinOp::Xor) | CostOp::Select(_) => 2,
        CostOp::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::RotL | BinOp::RotR) => {
            if has_const_shift_amount(node) {
                0
            } else {
                lg.max(1) + 1
            }
        }
        CostOp::Un(UnOp::Neg) | CostOp::Bin(BinOp::Add | BinOp::Sub) | CostOp::Cmp(_) => lg + 2,
        CostOp::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz) => lg + 3,
        CostOp::Bin(BinOp::Mul | BinOp::UMulHi | BinOp::SMulHi) => 2 * lg + 4,
        CostOp::Bin(BinOp::UDiv | BinOp::URem | BinOp::SDiv | BinOp::SRem) => 4 * u64::from(w),
        CostOp::Bin(BinOp::Pdep | BinOp::Pext) => 2 * lg + 3,
    }
}

impl HardwareCost {
    /// Gate-area cost model with zero-cost wiring (`extract`, `concat`, `zext`, `sext`, constant
    /// shifts) under joint multi-root [`ExtractionMode::Dag`].
    pub fn area() -> CostModel {
        CostModel::custom_node(area_cost).with_mode(ExtractionMode::Dag)
    }

    /// Critical-path gate-delay model (`own + max(kids)`) with zero-delay wiring.
    pub fn latency() -> CostModel {
        CostModel::custom_node(latency_cost).with_latency(true)
    }
}

/// Configuration for [`optimize_system`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct OptimizeConfig {
    /// Hardware cost model (defaults to [`HardwareCost::area`]).
    pub cost: CostModel,
    /// Equality-saturation configuration (defaults to extended fragment with `cost`).
    pub saturate: SaturateConfig,
    /// Verify every modified root with [`prove::equal`](crate::prove::equal) before committing
    /// (fail-closed when enabled; requires feature `prove`).
    pub verify: bool,
    /// Prover configuration used when `verify` is `true`.
    #[cfg(feature = "prove")]
    pub prove: crate::prove::Config,
}

impl Default for OptimizeConfig {
    fn default() -> Self {
        OptimizeConfig {
            cost: HardwareCost::area(),
            saturate: SaturateConfig::extended(),
            verify: cfg!(feature = "prove"),
            #[cfg(feature = "prove")]
            prove: crate::prove::Config::default(),
        }
    }
}

impl OptimizeConfig {
    /// Sets the hardware [`CostModel`].
    #[must_use]
    pub fn with_cost(mut self, cost: CostModel) -> Self {
        self.cost = cost;
        self
    }

    /// Sets [`saturate`](Self::saturate).
    #[must_use]
    pub fn with_saturate(mut self, saturate: SaturateConfig) -> Self {
        self.saturate = saturate;
        self
    }

    /// Enables or disables fail-closed equivalence checking of every modified root.
    #[must_use]
    pub fn with_verify(mut self, verify: bool) -> Self {
        self.verify = verify;
        self
    }

    /// Sets [`prove`](Self::prove).
    #[cfg(feature = "prove")]
    #[must_use]
    pub fn with_prove(mut self, prove: crate::prove::Config) -> Self {
        self.prove = prove;
        self
    }
}

/// Summary of [`optimize_system`].
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct OptimizeReport {
    /// Number of roots whose expression was replaced by an improved candidate.
    pub modified_roots: usize,
    /// Number of modified roots independently proved equivalent before committing.
    pub verified_roots: usize,
    /// Number of candidates rejected because equivalence could not be proved.
    pub rejected_roots: usize,
}

const RTL_EQSAT_GROUPS: &[&str] = &[
    "eqsat.assoc",
    "eqsat.distrib",
    "eqsat.distrib_and",
    "eqsat.distrib_or",
    "eqsat.negation",
    "eqsat.cancel",
    "eqsat.casts",
    "eqsat.shifts",
    "eqsat.select",
    "eqsat.cmp",
    "eqsat.bitops",
];

/// Optimizes all bit-vector datapath roots (`state.next`, `outputs`, `bad`) of `ts` jointly via
/// equality saturation under `cfg.cost`. When `cfg.verify` is set (and feature `prove` is
/// enabled), every modified root is verified by combinational equivalence checking before
/// committing (fail-closed).
pub fn optimize_system(
    cx: &mut Context,
    ts: &mut TransitionSystem,
    cfg: &OptimizeConfig,
) -> Result<OptimizeReport, Error> {
    ts.validate(cx)?;

    enum Slot {
        StateNext(usize),
        Output(usize),
        Bad(usize),
    }

    let mut slots: Vec<Slot> = Vec::new();
    let mut roots: Vec<Expr> = Vec::new();
    for (idx, st) in ts.states.iter().enumerate() {
        if let Some(ne) = st.next {
            slots.push(Slot::StateNext(idx));
            roots.push(ne);
        }
    }
    for (idx, (_, oe)) in ts.outputs.iter().enumerate() {
        slots.push(Slot::Output(idx));
        roots.push(*oe);
    }
    for (idx, (_, be)) in ts.bad.iter().enumerate() {
        slots.push(Slot::Bad(idx));
        roots.push(*be);
    }
    if roots.is_empty() {
        return Ok(OptimizeReport::default());
    }

    let (sat, _) = Saturator::builtin_groups(RTL_EQSAT_GROUPS, cfg.saturate);
    let run = SearchRun::default().with_cost_model(cfg.cost.clone());
    let out = sat.search(cx, &roots, run)?;

    let mut report = OptimizeReport::default();
    for ((slot, &orig), ro) in slots.into_iter().zip(&roots).zip(&out.roots) {
        let Some(cand) = ro.candidate else {
            continue;
        };
        if cand == orig {
            continue;
        }
        #[cfg(feature = "prove")]
        if cfg.verify {
            match crate::prove::equal(cx, orig, cand, &cfg.prove)? {
                crate::prove::Outcome::Proved(_) => {
                    report.verified_roots += 1;
                }
                _ => {
                    report.rejected_roots += 1;
                    continue;
                }
            }
        }
        #[cfg(not(feature = "prove"))]
        if cfg.verify {
            report.rejected_roots += 1;
            continue;
        }
        match slot {
            Slot::StateNext(i) => ts.states[i].next = Some(cand),
            Slot::Output(i) => ts.outputs[i].1 = cand,
            Slot::Bad(i) => ts.bad[i].1 = cand,
        }
        report.modified_roots += 1;
    }

    Ok(report)
}
