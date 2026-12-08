//! Black-box and grey-box fixed-width bit-vector template recovery with exact equivalence
//! certification (feature `prove`).
//!
//! Unlike [`crate::synth`], which searches a caller-constrained operator grammar for
//! size-minimal expressions, this module probes an existing [`Expr`] DAG directly (over a fast
//! compiled word evaluator with [`Context::eval`] fallback) to recover fresh constants and
//! structured multi-node closed forms — affine combinations, shifted bitwise networks, T-function
//! and xorshift chains, 4-constant encodings, keyed hash rounds, comparisons, multi-bound range
//! checks, CEGIS window-corrected sums, narrow selectors, and constant-divisor quotients — and
//! certifies every rewrite against the original expression.
//!
//! # Soundness and Trust Policy
//!
//! By default (`Config::default()`, which sets `Trust { sampled: false }`), every returned
//! rewrite is **strictly proved equivalent** to the input expression — either via a zero-SAT
//! bit-affine basis check ([`ProofMethod::AlgebraicBasis`]) or via [`crate::prove::valid_under`]
//! ([`ProofMethod::Prover`]).
//!
//! Callers who explicitly want a best-effort sampled fallback when the prover returns
//! [`crate::prove::Unknown`] may opt in via [`Config::with_trust`]`(Trust::default().with_sampled(true))`
//! and inspect [`Recovery::Sampled`] via [`recover_report`] / [`recover_report_with`]. Even when
//! `trust.sampled` is enabled, recovery **fails closed**:
//! - A prover refutation (`Outcome::Refuted`) **always** rejects the candidate.
//! - Any input symbol wider than 64 bits **forbids** [`Recovery::Sampled`].
//! - Non-`KnownBits` [`Assumptions`] **forbid** [`Recovery::Sampled`].
//! - Exact-only helpers [`recover`] and [`recover_with`] return `Option<Proved>` and statically
//!   cannot yield an unproved rewrite.

mod affine;
mod bitwise;
mod certify;
mod chain;
mod compare;
mod corrected;
mod encoding;
mod lowbits;
mod pair;
mod probe;
mod quotient;
mod range;

#[cfg(test)]
mod tests;

use crate::error::Error;
use crate::expr::{Context, Expr};
use crate::facts::Assumptions;
use crate::prove;

use certify::{CertifyOpts, Verdict, certify};
use probe::Probe;

pub use chain::Step as ChainStep;
pub use encoding::Encoding;
pub use quotient::Quotient;

/// Template family recovered for an expression.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Family {
    /// Constant value across all legal inputs.
    Constant,
    /// Single-term-per-input affine combination `k + Σ a_i * (((x_i & m_i) ^ flip_i) >> s_i)`.
    Affine,
    /// Multi-piece affine combination (e.g. rotated/swapped fields of one or more inputs).
    PiecewiseAffine,
    /// Low-bits affine sum under a constant high part: `(affine & (2^w - 1)) | high`.
    LowAffine,
    /// Masked XOR combination `k ^ (x_0 & m_0) ^ ...`.
    MaskedXor,
    /// Carry-out or shifted wide sum of an internal addition `(a + b) >> s`.
    CarriedSum,
    /// Shifted per-bit Boolean truth table over `1..=3` inputs.
    Bitwise,
    /// One-input T-function chain, shifted chain, xorshift encoding, or sentinel alignment.
    Chain,
    /// One-input 4-constant encoding `((x ^ k1) * a + b) ^ k2`.
    Encoding,
    /// Two- or three-input keyed hash round `(((x * a) join (y & ym)) * b) ^ c (^ tail)`.
    Pair,
    /// Single comparison over `1..=3` inputs (`a op b`, `x op C`, `(a - b) op C`, narrow slices).
    Compare,
    /// Conjunction of unsigned range/equality checks over one input and independent DAG parts.
    Range,
    /// Base affine sum plus masked-window equality delta corrections (refined via CEGIS).
    Corrected,
    /// Narrow `1..=5`-bit two-input selector `A(key) & (B(key) | value)`.
    LowBits,
    /// Constant-divisor unsigned quotient `k + a * (x /u d) + b * x`.
    Quotient,
}

/// How equivalence between the original expression and the recovered expression was established.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum ProofMethod {
    /// Proved by [`crate::prove::valid_under`] (simplifier + bit-blasting / SAT / ANF / divisions).
    Prover,
    /// Proved without SAT because both DAGs are affine in their `<= 64`-bit input bits and agree
    /// on the base point and every free unit-bit basis vector.
    AlgebraicBasis,
    /// Proved by exhaustive evaluation over all legal input assignments.
    Exhaustive,
}

/// A strictly proved equivalent rewrite.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Proved {
    pub expr: Expr,
    pub family: Family,
    pub method: ProofMethod,
    pub certificate: Option<prove::Certificate>,
}

/// A sampled candidate that agreed on every probed point while the prover returned `Unknown`.
/// Never returned unless [`Trust::sampled`] is explicitly enabled and all fail-closed guards hold.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Sampled {
    pub expr: Expr,
    pub family: Family,
    pub samples_checked: usize,
    pub unknown: Option<prove::Unknown>,
}

/// Outcome of a recovery attempt returned by [`recover_report`] / [`recover_report_with`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Recovery {
    Proved(Proved),
    Sampled(Sampled),
    None,
}

impl Recovery {
    /// The recovered expression, whether proved or sampled.
    pub fn expr(&self) -> Option<Expr> {
        match self {
            Recovery::Proved(p) => Some(p.expr),
            Recovery::Sampled(s) => Some(s.expr),
            Recovery::None => None,
        }
    }

    /// The proved recovery, if strictly proved.
    pub fn proved(&self) -> Option<&Proved> {
        match self {
            Recovery::Proved(p) => Some(p),
            _ => None,
        }
    }

    /// `true` iff a strictly proved rewrite was found.
    pub fn is_proved(&self) -> bool {
        matches!(self, Recovery::Proved(_))
    }

    /// The recovered template family, if any.
    pub fn family(&self) -> Option<Family> {
        match self {
            Recovery::Proved(p) => Some(p.family),
            Recovery::Sampled(s) => Some(s.family),
            Recovery::None => None,
        }
    }
}

/// Trust policy governing whether unproved sampled candidates may ever be surfaced.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct Trust {
    /// When `false` (the default), only strictly proved rewrites are returned.
    /// When `true`, families eligible for sampled fallback may return [`Recovery::Sampled`] on
    /// `Outcome::Unknown` (never on `Outcome::Refuted`, never if any input exceeds 64 bits, and
    /// never under non-`KnownBits` assumptions).
    pub sampled: bool,
}

setters!(Trust {
    with_sampled: sampled: bool,
});

/// Relative DAG-size policy required to accept a recovered expression.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum CostPolicy {
    /// Candidate DAG must have strictly fewer nodes than the target DAG (default).
    #[default]
    StrictlySmaller,
    /// Candidate DAG must have at most as many nodes as the target DAG.
    NoLarger,
    /// Accept any structurally distinct equivalent candidate regardless of DAG size.
    Any,
}

/// Which recovery families are enabled during a [`recover`] / [`recover_report`] run.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct Families {
    pub constant: bool,
    pub affine: bool,
    pub piecewise_affine: bool,
    pub low_affine: bool,
    pub masked_xor: bool,
    pub carried_sum: bool,
    pub bitwise: bool,
    pub chain: bool,
    pub encoding: bool,
    pub pair: bool,
    pub compare: bool,
    pub range: bool,
    pub corrected: bool,
    pub low_bits: bool,
    pub quotient: bool,
}

impl Families {
    /// Enable all recovery families.
    pub const fn all() -> Self {
        Families {
            constant: true,
            affine: true,
            piecewise_affine: true,
            low_affine: true,
            masked_xor: true,
            carried_sum: true,
            bitwise: true,
            chain: true,
            encoding: true,
            pair: true,
            compare: true,
            range: true,
            corrected: true,
            low_bits: true,
            quotient: true,
        }
    }

    /// Disable all recovery families (combine with `with_*` setters for targeted recovery).
    pub const fn none() -> Self {
        Families {
            constant: false,
            affine: false,
            piecewise_affine: false,
            low_affine: false,
            masked_xor: false,
            carried_sum: false,
            bitwise: false,
            chain: false,
            encoding: false,
            pair: false,
            compare: false,
            range: false,
            corrected: false,
            low_bits: false,
            quotient: false,
        }
    }
}

impl Default for Families {
    fn default() -> Self {
        Self::all()
    }
}

setters!(Families {
    with_constant: constant: bool,
    with_affine: affine: bool,
    with_piecewise_affine: piecewise_affine: bool,
    with_low_affine: low_affine: bool,
    with_masked_xor: masked_xor: bool,
    with_carried_sum: carried_sum: bool,
    with_bitwise: bitwise: bool,
    with_chain: chain: bool,
    with_encoding: encoding: bool,
    with_pair: pair: bool,
    with_compare: compare: bool,
    with_range: range: bool,
    with_corrected: corrected: bool,
    with_low_bits: low_bits: bool,
    with_quotient: quotient: bool,
});

/// Configuration for [`recover`], [`recover_with`], [`recover_report`], and [`recover_report_with`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Config {
    /// Maximum DAG nodes inspected in the target expression (default `512`).
    pub max_nodes: usize,
    /// Maximum distinct input symbols in the target expression (default `4`).
    pub max_vars: usize,
    /// Maximum total probe evaluations across all families (default `16_384`).
    pub max_evals: usize,
    /// Enabled template families (default: all).
    pub families: Families,
    /// Relative DAG-size acceptance policy (default: [`CostPolicy::StrictlySmaller`]).
    pub cost: CostPolicy,
    /// Trust policy (default: `Trust { sampled: false }`, strictly proved only).
    pub trust: Trust,
    /// Prover configuration ceiling for certification queries.
    pub prover: prove::Config,
    /// Maximum steps in a T-function chain (default `3`, clamped to `1..=4`).
    pub chain_max_steps: u8,
    /// Beam width for bit-by-bit Hensel lifting in `Chain` and `Encoding` (default `64`).
    pub beam_width: usize,
    /// Maximum window tests in `Corrected` CEGIS refinement (default `3`).
    pub corrected_max_tests: u8,
    /// Maximum independent DAG parts summed in `Range` bounds (default `6`).
    pub range_max_parts: usize,
    /// Maximum literals in a `Range` conjunction (default `12`).
    pub range_max_bounds: usize,
    /// Random verification points checked before invoking the prover (default `32`).
    pub check_points: usize,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_nodes: 512,
            max_vars: 4,
            max_evals: 16_384,
            families: Families::default(),
            cost: CostPolicy::default(),
            trust: Trust::default(),
            prover: prove::Config::default()
                .with_max_conflicts(20_000)
                .with_max_propagations(4_000_000),
            chain_max_steps: 3,
            beam_width: 64,
            corrected_max_tests: 3,
            range_max_parts: 6,
            range_max_bounds: 12,
            check_points: 32,
        }
    }
}

setters!(Config {
    with_max_nodes: max_nodes: usize,
    with_max_vars: max_vars: usize,
    with_max_evals: max_evals: usize,
    with_families: families: Families,
    with_cost: cost: CostPolicy,
    with_trust: trust: Trust,
    with_prover: prover: prove::Config,
    with_chain_max_steps: chain_max_steps: u8,
    with_beam_width: beam_width: usize,
    with_corrected_max_tests: corrected_max_tests: u8,
    with_range_max_parts: range_max_parts: usize,
    with_range_max_bounds: range_max_bounds: usize,
    with_check_points: check_points: usize,
});

/// Telemetry recorded during a recovery call.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Stats {
    pub evals: usize,
    pub candidates_tried: usize,
    pub prover_calls: usize,
    pub proved: bool,
    pub sampled: bool,
}

/// Detailed result returned by [`recover_report`] and [`recover_report_with`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Report {
    pub recovery: Recovery,
    pub stats: Stats,
}

/// Strictly proved recovery (unconditional): returns `Ok(Some(Proved))` only when an equivalent
/// simpler form is proved across all inputs.
pub fn recover(cx: &mut Context, e: Expr, cfg: &Config) -> Result<Option<Proved>, Error> {
    let mut exact_cfg = cfg.clone();
    exact_cfg.trust.sampled = false;
    Ok(recover_impl(cx, e, None, &exact_cfg)?
        .recovery
        .proved()
        .cloned())
}

/// Strictly proved recovery under `assumptions`: returns `Ok(Some(Proved))` only when an
/// equivalent form is proved valid under `assumptions`.
pub fn recover_with(
    cx: &mut Context,
    e: Expr,
    assumptions: &Assumptions,
    cfg: &Config,
) -> Result<Option<Proved>, Error> {
    let mut exact_cfg = cfg.clone();
    exact_cfg.trust.sampled = false;
    Ok(recover_impl(cx, e, Some(assumptions), &exact_cfg)?
        .recovery
        .proved()
        .cloned())
}

/// Full recovery report (unconditional), including [`Stats`] and opt-in [`Recovery::Sampled`]
/// when [`Trust::sampled`] is enabled and all fail-closed invariants hold.
pub fn recover_report(cx: &mut Context, e: Expr, cfg: &Config) -> Result<Report, Error> {
    recover_impl(cx, e, None, cfg)
}

/// Full recovery report under `assumptions`.
pub fn recover_report_with(
    cx: &mut Context,
    e: Expr,
    assumptions: &Assumptions,
    cfg: &Config,
) -> Result<Report, Error> {
    recover_impl(cx, e, Some(assumptions), cfg)
}

/// Targeted recovery restricted to constant/affine/piecewise/low-affine/masked-XOR/carried-sum.
pub fn recover_affine(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none()
        .with_constant(true)
        .with_affine(true)
        .with_piecewise_affine(true)
        .with_low_affine(true)
        .with_masked_xor(true)
        .with_carried_sum(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to shifted bitwise truth-table functions (`1..=3` inputs).
pub fn recover_bitwise(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_bitwise(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to one-input T-function, shifted, xorshift, or alignment chains.
pub fn recover_chain(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_chain(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to 4-constant `((x ^ k1) * a + b) ^ k2` encodings.
pub fn recover_encoding(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_encoding(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to 2- or 3-input keyed hash rounds.
pub fn recover_pair(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_pair(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to `1..=3`-input comparisons.
pub fn recover_compare(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_compare(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to grey-box range conjunctions.
pub fn recover_range(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_range(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to CEGIS window-corrected affine sums.
pub fn recover_corrected(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_corrected(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to narrow `1..=5`-bit two-input selectors `A(key) & (B(key) | val)`.
pub fn recover_low_bits(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_low_bits(true);
    recover_impl(cx, e, assumptions, &c)
}

/// Targeted recovery restricted to unsigned constant-divisor quotients `k + a * (x /u d) + b * x`.
pub fn recover_quotient(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut c = cfg.clone();
    c.families = Families::none().with_quotient(true);
    recover_impl(cx, e, assumptions, &c)
}

fn recover_impl(
    cx: &mut Context,
    e: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let mut stats = Stats::default();
    let Some(mut probe) = Probe::build(
        cx,
        e,
        assumptions,
        cfg.max_nodes,
        cfg.max_vars,
        cfg.max_evals,
    )?
    else {
        return Ok(Report {
            recovery: Recovery::None,
            stats,
        });
    };

    let fam = cfg.families;
    let mut first_sampled: Option<Sampled> = None;

    macro_rules! finish_proved {
        ($p:expr) => {{
            stats.evals = probe.evals_used;
            return Ok(Report {
                recovery: Recovery::Proved($p),
                stats,
            });
        }};
    }

    // 1. Constant recovery (cheapest).
    if fam.constant
        && let Some(k0) = affine::fit_constant(cx, &mut probe, cfg.check_points)
    {
        let cand = affine::Form::Const(k0).lower(cx, &probe)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: true,
            allow_sampled: false,
            enable_divisions: false,
            allow_retry: true,
            samples_checked: cfg.check_points + 1,
        };
        if let Verdict::Proved(p) = certify(
            cx,
            &mut probe,
            cand,
            Family::Constant,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            finish_proved!(p);
        }
    }

    // 2. Affine / MaskedXor / LowAffine / PiecewiseAffine (+ unit samples for Bitwise).
    let need_affine = fam.affine || fam.masked_xor || fam.low_affine || fam.piecewise_affine;
    let mut unit_samples = None;
    if need_affine && probe.n_inputs() > 0 {
        let (form, units) = affine::fit_affine_and_xor(
            cx,
            &mut probe,
            cfg.check_points,
            fam.masked_xor,
            fam.affine,
            fam.piecewise_affine,
            fam.low_affine,
        );
        unit_samples = units;
        if let Some(form) = form {
            let family = form.family();
            let cand = form.lower(cx, &probe)?;
            let opts = CertifyOpts {
                allow_algebraic_basis: true,
                allow_sampled: false,
                enable_divisions: false,
                allow_retry: true,
                samples_checked: cfg.check_points,
            };
            if let Verdict::Proved(p) = certify(
                cx,
                &mut probe,
                cand,
                family,
                assumptions,
                cfg,
                &mut stats,
                opts,
            )? {
                finish_proved!(p);
            }
        }
    }

    // 3. Bitwise shifted truth-table recovery (1..=3 inputs).
    if fam.bitwise
        && (1..=bitwise::MAX_INPUTS).contains(&probe.n_inputs())
        && let Some(bits_form) =
            bitwise::fit(cx, &mut probe, unit_samples.as_ref(), cfg.check_points)
    {
        let cand = bits_form.lower(cx, &probe)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: false,
            allow_sampled: false,
            enable_divisions: false,
            allow_retry: true,
            samples_checked: cfg.check_points,
        };
        if let Verdict::Proved(p) = certify(
            cx,
            &mut probe,
            cand,
            Family::Bitwise,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            finish_proved!(p);
        }
    }

    // 4. Compare recovery ({0, 1} output over 1..=3 equal-width inputs).
    if fam.compare {
        let candidates = compare::fit_candidates(cx, &mut probe);
        for form in candidates {
            let cand = compare::lower(cx, &probe, form)?;
            let opts = CertifyOpts {
                allow_algebraic_basis: false,
                allow_sampled: false,
                enable_divisions: false,
                allow_retry: true,
                samples_checked: cfg.check_points,
            };
            if let Verdict::Proved(p) = certify(
                cx,
                &mut probe,
                cand,
                Family::Compare,
                assumptions,
                cfg,
                &mut stats,
                opts,
            )? {
                finish_proved!(p);
            }
        }
    }

    // 5. Carried-sum grey-box recovery.
    if fam.carried_sum
        && let Some(cand) = affine::fit_carried_sum(cx, &mut probe)?
    {
        let opts = CertifyOpts {
            allow_algebraic_basis: false,
            allow_sampled: false,
            enable_divisions: false,
            allow_retry: true,
            samples_checked: 16,
        };
        if let Verdict::Proved(p) = certify(
            cx,
            &mut probe,
            cand,
            Family::CarriedSum,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            finish_proved!(p);
        }
    }

    // 6. Simultaneous 4-constant encoding `((x ^ k1) * a + b) ^ k2`.
    if fam.encoding
        && let Some((idx, enc, checked)) =
            encoding::fit_probe(cx, &mut probe, cfg.beam_width, cfg.check_points)
    {
        let cand = encoding::lower(cx, &probe, idx, enc)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: false,
            allow_sampled: false,
            enable_divisions: false,
            allow_retry: true,
            samples_checked: checked,
        };
        if let Verdict::Proved(p) = certify(
            cx,
            &mut probe,
            cand,
            Family::Encoding,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            finish_proved!(p);
        }
    }

    // 7. One-input T-function / shifted / xorshift / sentinel-alignment chain.
    if fam.chain
        && let Some(fit) = chain::fit_probe(
            cx,
            &mut probe,
            usize::from(cfg.chain_max_steps),
            cfg.beam_width,
            cfg.check_points,
        )
    {
        let cand = chain::lower(cx, &probe, fit.input_idx, &fit.steps)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: true,
            allow_sampled: fit.is_pure_t_fn,
            enable_divisions: false,
            allow_retry: true,
            samples_checked: fit.samples_checked,
        };
        match certify(
            cx,
            &mut probe,
            cand,
            Family::Chain,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            Verdict::Proved(p) => finish_proved!(p),
            Verdict::Sampled(s) => {
                first_sampled.get_or_insert(s);
            }
            Verdict::Refuted(_) | Verdict::Rejected => {}
        }
    }

    // 8. Two- or three-input keyed hash round.
    if fam.pair
        && let Some((pf, checked)) = pair::fit_probe(cx, &mut probe)
    {
        let cand = pair::lower(cx, &probe, pf)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: false,
            allow_sampled: true,
            enable_divisions: false,
            allow_retry: false,
            samples_checked: checked,
        };
        match certify(
            cx,
            &mut probe,
            cand,
            Family::Pair,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            Verdict::Proved(p) => finish_proved!(p),
            Verdict::Sampled(s) => {
                first_sampled.get_or_insert(s);
            }
            Verdict::Refuted(_) | Verdict::Rejected => {}
        }
    }

    // 9. Narrow 1..=5-bit two-input selector `A(key) & (B(key) | value)`.
    if fam.low_bits {
        let plans = lowbits::fit_candidates(
            cx,
            &mut probe,
            usize::from(cfg.chain_max_steps),
            cfg.beam_width,
        );
        for plan in plans {
            let cand = lowbits::lower(cx, &probe, &plan)?;
            let opts = CertifyOpts {
                allow_algebraic_basis: false,
                allow_sampled: false,
                enable_divisions: false,
                allow_retry: true,
                samples_checked: 32,
            };
            if let Verdict::Proved(p) = certify(
                cx,
                &mut probe,
                cand,
                Family::LowBits,
                assumptions,
                cfg,
                &mut stats,
                opts,
            )? {
                finish_proved!(p);
            }
        }
    }

    // 10. Unsigned constant-divisor quotient `k + a * (x /u d) + b * x` (exact via `divisions = true`).
    if fam.quotient
        && let Some((qf, checked)) = quotient::fit_probe(cx, &mut probe, cfg.check_points)
    {
        let cand = quotient::lower(cx, &probe, qf)?;
        let opts = CertifyOpts {
            allow_algebraic_basis: false,
            allow_sampled: true,
            enable_divisions: true,
            allow_retry: true,
            samples_checked: checked,
        };
        match certify(
            cx,
            &mut probe,
            cand,
            Family::Quotient,
            assumptions,
            cfg,
            &mut stats,
            opts,
        )? {
            Verdict::Proved(p) => finish_proved!(p),
            Verdict::Sampled(s) => {
                first_sampled.get_or_insert(s);
            }
            Verdict::Refuted(_) | Verdict::Rejected => {}
        }
    }

    // 11. CEGIS window-corrected affine sums.
    if fam.corrected {
        let max_tests = usize::from(cfg.corrected_max_tests);
        if let Some(mut cur) = corrected::fit_initial(cx, &mut probe, max_tests, cfg.check_points) {
            for _round in 0..=max_tests {
                let cand = cur.lower(cx, &probe)?;
                let family = if cur.tests.is_empty() {
                    Family::Affine
                } else {
                    Family::Corrected
                };
                let opts = CertifyOpts {
                    allow_algebraic_basis: false,
                    allow_sampled: false,
                    enable_divisions: false,
                    allow_retry: true,
                    samples_checked: cfg.check_points,
                };
                match certify(
                    cx,
                    &mut probe,
                    cand,
                    family,
                    assumptions,
                    cfg,
                    &mut stats,
                    opts,
                )? {
                    Verdict::Proved(p) => finish_proved!(p),
                    Verdict::Refuted(model) => {
                        let Some(cex) = corrected::model_to_point(&probe, &model) else {
                            break;
                        };
                        let Some(next) = corrected::refine(
                            cx,
                            &mut probe,
                            &cur,
                            &cex,
                            max_tests,
                            cfg.check_points,
                        ) else {
                            break;
                        };
                        cur = next;
                    }
                    Verdict::Sampled(_) | Verdict::Rejected => break,
                }
            }
        }
    }

    // 12. Grey-box `{0, 1}` range conjunctions over `1..=3` inputs.
    if fam.range {
        let candidates =
            range::fit_candidates(cx, &mut probe, cfg.range_max_parts, cfg.range_max_bounds);
        for (rf, checked) in candidates {
            let cand = range::lower(cx, &probe, &rf)?;
            let opts = CertifyOpts {
                allow_algebraic_basis: false,
                allow_sampled: true,
                enable_divisions: false,
                allow_retry: true,
                samples_checked: checked,
            };
            match certify(
                cx,
                &mut probe,
                cand,
                Family::Range,
                assumptions,
                cfg,
                &mut stats,
                opts,
            )? {
                Verdict::Proved(p) => finish_proved!(p),
                Verdict::Sampled(s) => {
                    first_sampled.get_or_insert(s);
                }
                Verdict::Refuted(_) | Verdict::Rejected => {}
            }
        }
    }

    stats.evals = probe.evals_used;
    let recovery = match first_sampled {
        Some(s) => Recovery::Sampled(s),
        None => Recovery::None,
    };
    Ok(Report { recovery, stats })
}

/// Segregated raw sample-only parameter-fitting helpers (no prover certification).
///
/// Use these only when fitting parameters against external `(input, output)` observations outside
/// a [`Context`]; callers are responsible for verifying any recovered parameters.
pub mod sample {
    pub use super::chain::{Step, run as run_chain};
    pub use super::encoding::Encoding;
    pub use super::quotient::Quotient;

    /// Hensel bit-lift of `((x ^ k1) * a + b) ^ k2 (mod 2^bits)` from `(x, y)` samples.
    pub fn lift_encoding(samples: &[(u64, u64)], bits: u32, beam_width: usize) -> Option<Encoding> {
        super::encoding::lift(samples, bits, beam_width)
    }

    /// Hensel bit-lift of a 1..=`max_steps` T-function chain from `(x, y)` samples.
    pub fn fit_chain(
        samples: &[(u64, u64)],
        bits: u32,
        max_steps: usize,
        beam_width: usize,
    ) -> Option<Vec<Step>> {
        super::chain::fit_t_chain(samples, bits, max_steps, beam_width)
    }

    /// Care-masked Hensel bit-lift of a T-function chain from `(x, y, care)` samples.
    pub fn fit_chain_masked(
        samples: &[(u64, u64, u64)],
        bits: u32,
        max_steps: usize,
        beam_width: usize,
    ) -> Option<Vec<Step>> {
        super::chain::fit_t_chain_masked(samples, bits, max_steps, beam_width)
    }

    /// Bisect-and-fit `k + a * (x /u d) + b * x (mod 2^out_bits)` against a black-box oracle.
    pub fn fit_quotient(
        in_bits: u32,
        out_bits: u32,
        check_points: usize,
        eval: impl FnMut(u64) -> Option<u64>,
    ) -> Option<Quotient> {
        super::quotient::fit_fn(in_bits, out_bits, check_points, eval).map(|(q, _)| q)
    }
}
