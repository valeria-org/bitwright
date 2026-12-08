//! Equivalence certification, cost gating, and fail-closed trust enforcement for [`crate::recover`].

use crate::error::Error;
use crate::expr::{Bounded, Context, Expr};
use crate::facts::Assumptions;
use crate::prove::{self, Model, Outcome};
use crate::{BitVec, FnEnv, SymbolKey, Width};

use super::probe::{Probe, is_affine_in_bits};
use super::{Config, CostPolicy, Family, ProofMethod, Proved, Sampled, Stats};

/// Internal certification outcome for a single candidate expression.
pub(crate) enum Verdict {
    Proved(Proved),
    Sampled(Sampled),
    /// Prover produced a concrete counterexample (used by `Corrected` CEGIS refinement).
    Refuted(Model),
    Rejected,
}

/// Options controlling how a specific candidate is certified.
#[derive(Clone, Copy)]
pub(crate) struct CertifyOpts {
    /// Whether zero-SAT bit-affine basis agreement suffices when both DAGs are `affine_in_bits`.
    pub allow_algebraic_basis: bool,
    /// Whether this family permits `Recovery::Sampled` when `cfg.trust.sampled == true` and
    /// `Outcome::Unknown` occurs (strictly forbidden on `Refuted` or any input width > 64).
    pub allow_sampled: bool,
    /// Whether to enable `prove::Config::divisions = true` (used for `Family::Quotient`).
    pub enable_divisions: bool,
    /// Whether to retry with the full `cfg.prover` budget after the initial tier returns `Unknown`.
    pub allow_retry: bool,
    /// Number of independent sample points verified before invoking certification.
    pub samples_checked: usize,
}

/// Returns `true` when `candidate` satisfies `cfg.cost` relative to `target`.
pub(crate) fn passes_cost(
    cx: &mut Context,
    target: Expr,
    candidate: Expr,
    cost: CostPolicy,
    max_nodes: usize,
) -> Result<bool, Error> {
    if candidate == target {
        return Ok(false);
    }
    if cost == CostPolicy::Any {
        return Ok(true);
    }
    let cap = u32::try_from(max_nodes.saturating_add(16)).unwrap_or(u32::MAX);
    let orig_sz = match cx.dag_size(&[target], cap)? {
        Bounded::Exact(n) => n,
        Bounded::AtLeast(n) => n,
    };
    let cand_sz = match cx.dag_size(&[candidate], cap)? {
        Bounded::Exact(n) => n,
        Bounded::AtLeast(_) => return Ok(false),
    };
    Ok(match cost {
        CostPolicy::StrictlySmaller => cand_sz < orig_sz,
        CostPolicy::NoLarger => cand_sz <= orig_sz,
        CostPolicy::Any => true,
    })
}

/// Verify that `target` and `candidate` agree on `base_zero_point` and every single free unit bit
/// vector. Sound as a whole-domain proof ONLY when both DAGs satisfy `is_affine_in_bits`, all
/// inputs are `<= 64` bits, and `assumptions` has no relational/range constraints.
fn verify_affine_basis(
    cx: &mut Context,
    probe: &mut Probe,
    candidate: Expr,
) -> Result<bool, Error> {
    let root_mask = probe.root_mask;
    let keys_and_widths: Vec<(SymbolKey, Width)> = probe
        .inputs
        .iter()
        .map(|iv| (iv.key.clone(), iv.width))
        .collect();
    let eval_cand = |cx: &mut Context, point: &[u64]| -> Option<u64> {
        let env = FnEnv(|key: &SymbolKey, w: Width| {
            keys_and_widths
                .iter()
                .enumerate()
                .find(|(_, (k, kw))| k == key && *kw == w)
                .map(|(i, _)| BitVec::wrapping_from_u64(w, point[i]))
        });
        cx.eval(&[candidate], &env)
            .ok()?
            .first()
            .map(|bv| bv.limbs()[0] & root_mask)
    };

    let mut point = probe.base_zero_point();
    let Some(t0) = probe.eval(cx, &point) else {
        return Ok(false);
    };
    let Some(c0) = eval_cand(cx, &point) else {
        return Ok(false);
    };
    if t0 != c0 {
        return Ok(false);
    }
    for i in 0..probe.inputs.len() {
        let free = probe.inputs[i].free_mask;
        let base_i = point[i];
        let mut rem = free;
        while rem != 0 {
            let b = rem.trailing_zeros();
            rem &= rem - 1;
            point[i] = base_i ^ (1u64 << b);
            let Some(tv) = probe.eval(cx, &point) else {
                return Ok(false);
            };
            let Some(cv) = eval_cand(cx, &point) else {
                return Ok(false);
            };
            if tv != cv {
                return Ok(false);
            }
        }
        point[i] = base_i;
    }
    Ok(true)
}

/// Certify `candidate` against `probe.root` under optional `assumptions`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn certify(
    cx: &mut Context,
    probe: &mut Probe,
    candidate: Expr,
    family: Family,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    stats: &mut Stats,
    opts: CertifyOpts,
) -> Result<Verdict, Error> {
    stats.candidates_tried += 1;

    if cx.width(candidate)? != probe.root_width {
        return Ok(Verdict::Rejected);
    }
    if !passes_cost(cx, probe.root, candidate, cfg.cost, cfg.max_nodes)? {
        return Ok(Verdict::Rejected);
    }

    // Tier 0: Exact zero-SAT bit-affine basis proof when both DAGs are affine in their input bits.
    if opts.allow_algebraic_basis
        && !probe.any_input_gt_64
        && probe.is_pure_known_bits
        && !cfg.prover.certificate
    {
        let cand_id = cx.id(candidate)?;
        if is_affine_in_bits(cx, probe.root_id, cfg.max_nodes)
            && is_affine_in_bits(cx, cand_id, cfg.max_nodes)
            && verify_affine_basis(cx, probe, candidate)?
        {
            stats.proved = true;
            return Ok(Verdict::Proved(Proved {
                expr: candidate,
                family,
                method: ProofMethod::AlgebraicBasis,
                certificate: None,
            }));
        }
    }

    // Tier 1 & Tier 2: Bounded `prove::valid_under` / `prove::equal`.
    let eq = cx.eq(probe.root, candidate)?;
    let mut first = cfg.prover;
    if opts.enable_divisions {
        first.divisions = true;
        first.simplify = true;
    }
    if opts.allow_retry {
        let base_c = if probe.has_mul { 250 } else { 2_000 };
        let base_p = if probe.has_mul { 50_000 } else { 400_000 };
        first.max_conflicts = first.max_conflicts.min(base_c);
        first.max_propagations = first.max_propagations.min(base_p);
    }

    let mut last_unknown = None;
    let tiers: &[prove::Config] = if opts.allow_retry
        && (first.max_conflicts < cfg.prover.max_conflicts
            || first.max_propagations < cfg.prover.max_propagations)
    {
        let mut retry = cfg.prover;
        if opts.enable_divisions {
            retry.divisions = true;
            retry.simplify = true;
        }
        &[first, retry]
    } else {
        &[first]
    };

    for tier in tiers {
        stats.prover_calls += 1;
        let out = prove::valid_under(cx, eq, assumptions, tier)?;
        match out {
            Outcome::Proved(cert) => {
                stats.proved = true;
                return Ok(Verdict::Proved(Proved {
                    expr: candidate,
                    family,
                    method: ProofMethod::Prover,
                    certificate: cert,
                }));
            }
            Outcome::Refuted(model) => {
                // Fail-closed: a concrete counterexample NEVER becomes `Recovery::Sampled`.
                return Ok(Verdict::Refuted(model));
            }
            Outcome::Unknown(why) => {
                last_unknown = Some(why);
            }
        }
    }

    // Fail-closed opt-in `Recovery::Sampled`:
    // 1. Caller must explicitly opt in (`cfg.trust.sampled == true`).
    // 2. Family must permit sampled fallback.
    // 3. No input may exceed 64 bits (64-bit probing cannot observe upper bits >= 64).
    // 4. Assumptions must be absent or pure `KnownBits` (so every probed point is legal).
    // 5. Must have passed at least `cfg.check_points` verified evaluations.
    if opts.allow_sampled
        && cfg.trust.sampled
        && !probe.any_input_gt_64
        && probe.is_pure_known_bits
        && opts.samples_checked >= cfg.check_points
    {
        stats.sampled = true;
        return Ok(Verdict::Sampled(Sampled {
            expr: candidate,
            family,
            samples_checked: opts.samples_checked,
            unknown: last_unknown,
        }));
    }

    Ok(Verdict::Rejected)
}
