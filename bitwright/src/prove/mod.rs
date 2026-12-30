//! A native prover (feature `prove`): expressions are bit-blasted into an and-inverter graph,
//! encoded as clauses, and decided by bitwright's own CDCL SAT solver. A proof of validity comes
//! with a certificate, the clauses and a DRUP proof of their unsatisfiability, that an
//! independent checker ([`Certificate::check`]) verifies, and that any DRAT checker can read
//! ([`Certificate::dimacs`], [`Certificate::drat`]). A refutation comes with a counterexample:
//! a value for every symbol, checked by bitwright's evaluator before it is returned. A question
//! the search does not settle within its budget says why ([`Unknown`]), and a [`Question`]
//! goes on from where the search stopped, under a larger budget, without starting over.
//! For a small joint output superset above unresolved predicates, [`domain::analyze`]
//! preserves shared Boolean structure under explicit premises without solving reachability.
//!
//! No other solver is involved. Bit-vector operators are blasted with bitwright's total
//! semantics (SMT-LIB's); floating-point operators with IEEE 754's and bitwright's canonical
//! NaN ([`crate::fp`]); extension operations through their [`expand`](crate::ext::ExtOp::expand)
//! definition when they have one, or through Ackermann functional-consistency, declared
//! injectivity, and on-demand [`eval`](crate::ext::ExtOp::eval) refinement when they do not.
//!
//! ```
//! use bitwright::prove::{Config, Outcome, equal};
//! use bitwright::{Context, ParseOptions, Width};
//!
//! let mut cx = Context::new();
//! let o = ParseOptions::width(Width::W32);
//! let (a, b) = (cx.parse("(x ^ y) + 2 * (x & y)", &o)?, cx.parse("x + y", &o)?);
//! let Outcome::Proved(Some(cert)) = equal(&mut cx, a, b, &Config::default().with_certificate(true))? else {
//!     panic!("not proved")
//! };
//! assert!(cert.check().is_ok());
//! let c = cx.parse("x | y", &o)?;
//! assert!(matches!(equal(&mut cx, a, c, &Config::default())?, Outcome::Refuted(_)));
//! # Ok::<(), bitwright::Error>(())
//! ```

pub mod aig;
mod anf;
pub(crate) mod arrays;
pub mod blast;
pub(crate) mod cells;
mod cuts;
pub mod domain;
pub mod drup;
mod exhaustion;
pub mod finite;
mod fp;
mod incremental;
mod lanes;
pub(crate) mod lazy;
mod lean;
pub mod lrat;
pub(crate) mod miter;
pub mod mixer;
mod opaque;
pub(crate) mod order;
pub(crate) mod payload;
mod products;
pub(crate) mod prop;
pub(crate) mod read_eq;
mod relations;
pub(crate) mod relay;
mod respelled;
mod rule;
pub(crate) mod sample_words;
pub mod sat;
mod size;
mod split;
mod sums;
mod sweep;
#[cfg(test)]
mod tests;
pub(crate) mod word;

use crate::error::Error;
use crate::expr::{Context, Expr, ExtCallKey, OpCode};
use crate::facts::{Assumptions, KnownBits};
use crate::hash::{IdMap, IdSet};
use crate::threads::Threads;
use crate::{BitVec, SymbolKey, Width};

pub use crate::expr::Model;
pub use crate::invert::affine_bits::{AffineBitsCache, GuardPreimages};
pub use anf::Algebra;
pub use exhaustion::Exhaustion;
/// What an [`Incremental`] answers.
pub use incremental::Answer as IncrementalAnswer;
pub use incremental::{Incremental, Prepared};
pub(crate) use lean::lean_equation;
pub use lean::lean_theorem;
pub use rule::{RuleOutcome, WidthReport, rule, rule_all_widths};
pub(crate) use sample_words::{GuardTruth, guard_truth};
pub use sample_words::{SmallDomain, SmallDomainConfig};
pub use split::CaseSplits;

use aig::{Aig, Cnf, L};
use blast::Bits;
use sat::{Answer, Lit, Solver, Step};
pub use sat::{Backend, Limits};

/// How assignments are selected before SAT search. Sampling can find a concrete
/// counterexample. Complete ordered enumeration on the word path can also prove validity;
/// partial coverage and pseudorandom samples cannot.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum SampleMode {
    /// Seeded pseudorandom assignments, with all-zero and all-one unknown bits first.
    #[default]
    Random,
    /// Enumerate assignments from zero upwards over the circuit's unknown input bits,
    /// least significant input first. Useful for small integer witnesses in wide domains.
    /// Multiple symbols' unknown bits are concatenated in circuit input order; declared
    /// fixed bits retain their values. Higher unknown bits stay zero until reached.
    Small,
    /// Enumerate small values of reconstructed words: unknown bits of larger pure
    /// concatenations and standalone symbols are visited from low to high. A bounded
    /// portfolio varies words separately and together within the shared sample allowance.
    /// Shared bits keep one assignment. Uses the bounded word sampler when supported, falling
    /// back to [`Small`](Self::Small) circuit ordering for other graphs.
    Words,
}

/// How hard to try, and what to keep.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Config {
    /// The most conflicts the SAT solver may meet (then [`Unknown::Budget`]).
    pub max_conflicts: u64,
    /// The most propagations the SAT solver may do (then [`Unknown::Budget`]; `u64::MAX`, the
    /// default: no limit). A conflict costs more propagation on a larger circuit, so this bounds
    /// the time a question takes more closely than conflicts do, and as deterministically.
    pub max_propagations: u64,
    /// The most AIG nodes the question may take (then [`Unknown::TooLarge`]).
    pub max_nodes: usize,
    /// Keep a [`Certificate`] for a proof.
    pub certificate: bool,
    /// Simplify the question with bitwright's own engine before blasting it (the
    /// deobfuscation strategy, with the MBA service and its opaque-constant sweep when the `mba`
    /// feature is on): identities the engine settles at the word level (products of MBA, say,
    /// which bit-level SAT finds hard) are answered at once, and the rest is blasted smaller.
    /// Not with a certificate: a certificate is of the question as asked, with its symbols'
    /// declared known bits.
    pub simplify: bool,
    /// Simplify without the one pass of the engine that commits rewrites it has derived but
    /// neither proved nor matched against a proved rule: the limb-arithmetic pass
    /// ([`Phase::Words`](crate::engine::Phase), integer identities checked at sample points).
    /// An answer then rests only on proved rules, passes that are decision procedures or
    /// prove what they commit, and the search. Off by default: that pass is what decides
    /// limb multiplications no search finishes.
    pub strict: bool,
    /// Whether the simplifier's limb-arithmetic pass writes a result only once a circuit and
    /// a search have proved it ([`Strategy::words_proved`](crate::engine::Strategy)): between
    /// the default, which takes the pass's derivations as they are, and
    /// [`strict`](Self::strict), which leaves the pass out.
    pub proved_words: bool,
    /// The engine's budget for [`simplify`](Self::simplify): caps in the units of
    /// [`Budget`](crate::engine::Budget), counts of work and never time, so a question stops at
    /// the same place on every run. [`Budget::default`](crate::engine::Budget::default) (the
    /// default) is generous; [`with_simplify_fuel`](Self::with_simplify_fuel) scales every cap
    /// by one number. A simplification its budget stops keeps the rewrites it made, and the
    /// rest of the question is blasted as it stands; [`Stats::simplification`] says what was
    /// spent and which cap stopped it.
    ///
    /// A question of more than 1,024 nodes is given at most a quarter of the default at first,
    /// and fewer node visits in proportion to its size: most of a large question is left as it
    /// is by every pass, and the search is where it is decided. [`escalation`](Self::escalation)
    /// has the rest.
    pub simplify_budget: crate::engine::Budget,
    /// Assignments of the symbols to evaluate before the search, 64 at a time
    /// (in batches of 64, selected by [`sample_mode`](Self::sample_mode)): a refutation that a fraction of
    /// the values give is found without the search, which needs many conflicts for it on a
    /// large circuit. For deep integer questions with simplification and random sampling,
    /// one batch can probe comparison literals before simplifying; a miss is not a proof.
    /// With [`word_sampling`](Self::word_sampling), supported samples precede bit-blasting. 0: none.
    pub samples: u32,
    /// Assignment selection for [`samples`](Self::samples). Default: [`SampleMode::Random`].
    pub sample_mode: SampleMode,
    /// Add certified transitive bit-equality lemmas exposed by the asserted query. Cycle
    /// contradictions are detected regardless; additional lemmas are opt-in because their
    /// effect on arithmetic search depends on the workload.
    pub relational_lemmas: bool,
    /// Initially prefer the unknown bits of small shift counts as decisions. This specializes
    /// variable shifts during search without restricting which selector values are allowed.
    pub selector_branching: bool,
    /// Cancel a shared input through bounded XOR paths at every bitwise boundary. This can
    /// remove direct input dependencies through odd products, but changes arithmetic search
    /// behavior; opt-in pending workload-specific measurement.
    pub input_cancellation: bool,
    /// Factor ORs of XORs with a shared operand at one-valued equality target bits.
    /// Opt-in because the smaller encoding can alter longer arithmetic searches adversely.
    pub join_factoring: bool,
    /// Inline private intermediate XORs into three-input parity gates. This reduces encoding
    /// variables without changing the clause count, but its search performance is workload-dependent.
    pub xor3_encoding: bool,
    /// Compress modular multiplication columns before one final carry-propagating addition.
    /// Opt-in pending measurements on arithmetic search workloads.
    pub carry_save_multiplication: bool,
    /// Try samples directly on a bounded integer DAG of at most 64-bit words before
    /// bit-blasting. Ordered modes can prove after enumerating every legal input assignment;
    /// partial samples and unsupported DAGs use the circuit path. Certificates use that path
    /// even after complete enumeration.
    /// [`SampleMode::Words`] also enables this path.
    pub word_sampling: bool,
    /// Decide a question by evaluating it at every legal assignment when it has at most this
    /// many unknown input bits, before bit-blasting. It applies to bounded integer DAGs of at
    /// most 64-bit words, the same as [`word_sampling`](Self::word_sampling), and costs
    /// `2^bits` evaluations, in parallel unless a caller's deadline is supplied; it is not
    /// bounded by SAT search limits. A failing assignment is replayed on the original question.
    /// A proof asked for with a [`certificate`](Self::certificate) comes with an [`Exhaustion`],
    /// which checks the question's bit-blasted circuit at every assignment of its inputs,
    /// independently of the word-level decision. If that circuit has more inputs than this bound (it may keep bits
    /// the word program fixes from scoped assumptions as constrained inputs), the search
    /// decides the question instead. 0 (the default): never.
    pub exhaustive_inputs: u8,
    /// Write the sums of the question one way before blasting it: both sides read as linear
    /// forms over slices of their values (carries of limbs as the high digits they stand
    /// for), and built again in one order, so that what the two sides add up the same way is
    /// one circuit and what cancels is gone. An equality at every input; not for a
    /// [`certificate`](Self::certificate), which is of the question as asked. Opt-in: it
    /// helps where the two sides are one arithmetic written twice (a limb against its word),
    /// and changes the search elsewhere.
    pub shared_sums: bool,
    /// Read the divisions by constants that a compiler wrote as products by magic numbers
    /// (`trunc((zext(x) · M) >>u k)`, a multiply-high and a shift, the signed forms) as the
    /// divisions they are, before the question is blasted: the simplifier's division pass
    /// alone, for a question asked without the simplifier ([`simplify`](Self::simplify)
    /// reads them already). A multiplier's circuit against a divider's is beyond a search
    /// (the 32-bit quotient by 10 is undecided after 200,000 conflicts); read, both sides
    /// are one division. An equality at every input; not for a
    /// [`certificate`](Self::certificate). Opt-in.
    pub divisions: bool,
    /// Sweep the circuit before the first search: nodes that simulation shows equal (or
    /// complementary) are proved so one pair at a time, from the inputs up, by a solver of
    /// the circuit's clauses alone, and each equivalence is given to the search as clauses.
    /// Two circuits for one function often share most of their inner nodes (a prefix adder
    /// and `x + y` have the same carries), and a search over their miter alone rediscovers
    /// each of them inside one refutation: swept, the 64-bit prefix adder against `x + y`
    /// takes 0.29 M propagations instead of 0.54 M, the 32-bit SWAR population count against
    /// `popcnt` 24 k instead of 148 k, and a 64-bit MBA rewriting of `x - y` 0.56 M instead of
    /// 7.6 M.
    ///
    /// The circuit is simulated first, and only swept when the simulation shows enough of
    /// that sharing: classes of nodes that agree joining the two sides of an equality, at
    /// least 4 and one per 10 nodes private to a side (a question that is no equality: classes
    /// of two nodes or more, against all its nodes). Products, or the shift-and-xor addition
    /// loop against `x + y`, show little and are not swept; the simulation is all they cost.
    /// A sweep is part of preparing the question: it takes at most half of the configured
    /// limits ([`max_conflicts`](Self::max_conflicts), [`max_propagations`](Self::max_propagations))
    /// before any search, whatever the searches' own, so a question resumed in steps is swept
    /// as one asked at once; its work counts in the question's totals as work done before the
    /// first search; and with a [`certificate`](Self::certificate) its lemmas are logged so the
    /// certificate still checks. See [`Stats::sweeping`]. On by default.
    pub sweeping: bool,
    /// Split a question that the search leaves open, or whose circuit is too large, into the
    /// cases of the small 1-bit conditions of its simplified goal (see [`crate::cases`]), at
    /// most this many conditions deep, and decide each case as a question of its own: a case
    /// that fails refutes the question wherever its path of conditions can hold, which a
    /// search of those few conditions finds where no sample meets them, and the question holds
    /// when every case does. Needs [`simplify`](Self::simplify); not for a
    /// [`certificate`](Self::certificate). The cases share the SAT allowance **left** by the
    /// main search; even with none left, word-level path repair can refute. 0: never. 3 by default.
    pub case_splits: u8,
    /// Shared simplification cap for case discovery and all leaves, additionally limited
    /// to 8,192 fuel. With SAT exhausted, at most eight leaves share the remaining work.
    /// [`Budget::fuel`](crate::engine::Budget::fuel)`(1 << 18)` by default.
    pub case_budget: crate::engine::Budget,
    /// Decide a question by evaluating it at every legal assignment wherever that costs at
    /// most this much: `2^inputs` assignments times the instructions of its word program (the
    /// question's unknown input bits, for bounded integer DAGs of at most 64-bit words, as
    /// [`exhaustive_inputs`](Self::exhaustive_inputs)). A value read through a few bits of its
    /// inputs (a 16-bit field under a hash comparison) is then decided at once where a search
    /// would look for its one satisfying value. A failing assignment is replayed on the
    /// question as asked. Not for a [`certificate`](Self::certificate); a set
    /// `exhaustive_inputs` decides instead. 2^26 by default; 0: never. Automatic enumeration
    /// also admits at most 64 lane-instructions per configured unit of simplifier pass work.
    pub enumeration_work: u64,
    /// Try word-level recovery when the configured search runs out or its circuit is too large.
    /// A saturated search keeps its SAT state: try the operands of the residual comparison,
    /// enumeration and cases instead of preparing and searching a second full circuit.
    /// A question stopped before search can also be simplified again with semantic classes
    /// ([`Phase::Classes`](crate::engine::Phase)). Recovery gets the unspent simplification
    /// counters plus one sixteenth of the configured counters, never more than the original
    /// allowance, and at most one sixteenth of the original circuit cap per construction.
    /// After plain simplification, a deep comparison may try a second ordering within
    /// separate credit capped at the lesser of the caller's budget and 16,384 fuel.
    /// An original operand gets at most half that credit. A much smaller residual left by
    /// an unfinished word pass can use the full credit instead. Keep a proof or a smaller residual.
    /// Cases obey [`case_budget`](Self::case_budget); SAT budgets are not refilled. Needs [`simplify`](Self::simplify);
    /// not for a [`certificate`](Self::certificate). On by default; see [`Stats::escalated`].
    pub escalation: bool,
    /// Spend nothing on a check no search here decides: a comparison that no sample meets,
    /// that reads about as many input bits as it compares (so about one input meets it, and
    /// more than enumeration reaches), and whose every input bit moves many of the bits of
    /// the difference it compares, as a hash's or a subset sum's do. It is read by its values,
    /// never its spelling, and only where the simplifier cannot be what undoes it:
    ///
    /// - before simplifying, a check of more nodes than a quarter of
    ///   [`simplify_budget`](Self::simplify_budget)'s node visits. The question is asked
    ///   without it, by its two sides: the question with the check at the value every sample
    ///   gave it, and at the other. It holds where both do; a side's counterexample is the
    ///   question's where it gives the check that side's value; and where the common side
    ///   holds, the answer is [`Unknown::Guarded`] by the check: the question fails exactly
    ///   where the check passes and the other side fails. The check is neither simplified,
    ///   built into a circuit nor searched ([`Stats::opaque`]);
    /// - in the goal as the simplifier left it. Where the side the inputs take folds to
    ///   `true`, the answer is that guard, for [`Unknown::Opaque`], and no circuit is built.
    ///
    /// Needs [`simplify`](Self::simplify); not for a [`certificate`](Self::certificate). On
    /// by default.
    pub opaque_checks: bool,
    /// Decide the circuit by its algebraic normal form before any search: each node as a
    /// polynomial over GF(2) in the circuit's inputs, which is unique, so the question holds
    /// exactly when the polynomial of "the constraints hold and the goal does not" is zero,
    /// and one that is not names a counterexample (replayed on the question as asked). This
    /// decides what holds by the linearity of xor over conjunctions (carry-less products,
    /// the arithmetic of GF(2ⁿ), CRCs, masks split into xor shares), where clause learning
    /// needs conflicts exponential in the width. The allowance is in products of two
    /// monomials, and never less than one a node of the circuit; a circuit whose polynomials
    /// need more, or one of more than 1024 monomials (the carries of an addition do, from a
    /// few bits on), is left to the search at that cost and no more. Not for a
    /// [`certificate`](Self::certificate). 2^14 by default; 0: never. See [`Stats::algebra`].
    pub algebra_work: u64,
    /// Maximum total demanded free input bits tried by the early pre-simplification exhaustive
    /// evaluator on DAGs of up to 65,536 nodes (`0` disables the early pass; hard cap `16`;
    /// default `12`). Requires `enumeration_work != 0` and `!certificate`.
    pub early_enumeration_bits: u8,
    /// Match BV comparisons and 1-bit guards in the goal against algebraically or bit-sliced
    /// equivalent facts in `Assumptions` (and unify equivalent sibling `select` guards inside
    /// the goal) via bounded unconditional sub-proofs before simplification. On by default;
    /// requires [`simplify`](Self::simplify) and `!certificate`.
    pub respell: bool,
    /// Maximum active input bits solved by the bit-affine sum preimage solver before opaque
    /// checks (`0` disables; `1..=32` uses 2-way MITM, `33..=64` enables 4-way
    /// Schroeppel-Shamir; default `32`). Requires [`simplify`](Self::simplify) and `!certificate`.
    pub affine_bits_max_bits: u8,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_conflicts: 1_000_000,
            max_propagations: u64::MAX,
            max_nodes: 4_000_000,
            certificate: false,
            simplify: true,
            strict: false,
            proved_words: false,
            simplify_budget: crate::engine::Budget::default(),
            samples: 256,
            sample_mode: SampleMode::Random,
            relational_lemmas: false,
            selector_branching: false,
            input_cancellation: false,
            join_factoring: false,
            xor3_encoding: false,
            carry_save_multiplication: false,
            word_sampling: false,
            exhaustive_inputs: 0,
            shared_sums: false,
            divisions: false,
            sweeping: true,
            case_splits: 3,
            case_budget: crate::engine::Budget::fuel(1 << 18),
            enumeration_work: 1 << 26,
            escalation: true,
            opaque_checks: true,
            algebra_work: 1 << 14,
            early_enumeration_bits: 12,
            respell: true,
            affine_bits_max_bits: 32,
        }
    }
}

setters!(Config {
    with_max_conflicts: max_conflicts: u64,
    with_max_propagations: max_propagations: u64,
    with_max_nodes: max_nodes: usize,
    with_certificate: certificate: bool,
    with_simplify: simplify: bool,
    with_strict: strict: bool,
    with_proved_words: proved_words: bool,
    with_simplify_budget: simplify_budget: crate::engine::Budget,
    with_samples: samples: u32,
    with_sample_mode: sample_mode: SampleMode,
    with_relational_lemmas: relational_lemmas: bool,
    with_selector_branching: selector_branching: bool,
    with_input_cancellation: input_cancellation: bool,
    with_join_factoring: join_factoring: bool,
    with_xor3_encoding: xor3_encoding: bool,
    with_carry_save_multiplication: carry_save_multiplication: bool,
    with_word_sampling: word_sampling: bool,
    with_exhaustive_inputs: exhaustive_inputs: u8,
    with_shared_sums: shared_sums: bool,
    with_divisions: divisions: bool,
    with_sweeping: sweeping: bool,
    with_case_splits: case_splits: u8,
    with_case_budget: case_budget: crate::engine::Budget,
    with_enumeration_work: enumeration_work: u64,
    with_escalation: escalation: bool,
    with_opaque_checks: opaque_checks: bool,
    with_algebra_work: algebra_work: u64,
    with_early_enumeration_bits: early_enumeration_bits: u8,
    with_respell: respell: bool,
    with_affine_bits_max_bits: affine_bits_max_bits: u8,
});

impl Config {
    /// Sets [`simplify_budget`](Self::simplify_budget) to
    /// [`Budget::fuel`](crate::engine::Budget::fuel)`(fuel)`: `fuel` node visits of the engine
    /// and every other cap in proportion (the default is `1 << 22`).
    pub fn with_simplify_fuel(self, fuel: u64) -> Self {
        self.with_simplify_budget(crate::engine::Budget::fuel(fuel))
    }

    /// The search's limits: [`max_conflicts`](Self::max_conflicts) and
    /// [`max_propagations`](Self::max_propagations).
    pub fn limits(&self) -> Limits {
        Limits {
            conflicts: self.max_conflicts,
            propagations: self.max_propagations,
        }
    }
}

/// The engines that simplify questions (see [`Config::simplify`]), owned by whoever asks:
/// the deobfuscation strategy with the MBA service, built when first needed, and with them
/// the one thing they remember, the MBA solver's memo. The entry points of this module that
/// take none use one such set for the process; a caller that wants nothing shared with the
/// rest of the process (its statistics, its memory) makes its own and asks through
/// [`Question::valid_under_with`], [`valid_under_with`] or a [`batch::Session`](crate::batch),
/// which owns one. Answers are the same either way: the solver's memo returns what solving
/// again would, at the same cost.
pub struct Simplifiers {
    /// As asked for, strict, and with the limb pass proved; then the same three with the
    /// semantic classes stage, for a question's escalation (see [`Config::escalation`]).
    engines: [std::sync::OnceLock<crate::engine::Engine>; 6],
    divisions: std::sync::OnceLock<crate::engine::Engine>,
    /// The MBA phase, when not the prover's own.
    #[cfg(feature = "mba")]
    mba: Option<crate::mba::MbaConfig>,
    #[cfg(feature = "mba")]
    solver: Option<std::sync::Arc<dyn crate::mba::MbaSolver>>,
    /// [`Strategy::kept_steps`](crate::engine::Strategy::kept_steps) of the engines.
    kept_steps: u64,
    /// [`Strategy::basis_sums`](crate::engine::Strategy::basis_sums) of the engines, and of
    /// their solver where it is their own ([`NfOptions::basis_sums`](crate::mba::NfOptions)).
    basis_sums: bool,
}

impl core::fmt::Debug for Simplifiers {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Simplifiers").finish_non_exhaustive()
    }
}

impl Default for Simplifiers {
    fn default() -> Self {
        Simplifiers::new()
    }
}

impl Simplifiers {
    /// Engines of the prover's own configuration: the MBA service with its opaque-constant
    /// sweep, and a normal-form solver of their own.
    pub const fn new() -> Simplifiers {
        Simplifiers {
            engines: [
                std::sync::OnceLock::new(),
                std::sync::OnceLock::new(),
                std::sync::OnceLock::new(),
                std::sync::OnceLock::new(),
                std::sync::OnceLock::new(),
                std::sync::OnceLock::new(),
            ],
            divisions: std::sync::OnceLock::new(),
            #[cfg(feature = "mba")]
            mba: None,
            #[cfg(feature = "mba")]
            solver: None,
            kept_steps: crate::engine::KEPT_STEPS,
            basis_sums: true,
        }
    }

    /// Without sums over the basis of small bitwise functions in the engines' linear-MBA
    /// pass and, where the solver is their own, in its answers. A question built of one gives
    /// the search xors and ors where the conjunction form gives it ands: one of a
    /// devirtualizer's, proved in 0.13 s from the conjunction form at 20,000 propagations,
    /// was not proved at 10,000,000 from the basis form. Another host's questions (the
    /// same devirtualizer on another protector) prove as well with them: it is the host's
    /// choice, as in 0.32.1 they are on.
    pub fn with_basis_sums(mut self, on: bool) -> Self {
        self.basis_sums = on;
        self
    }

    /// With the MBA phase keeping a fragment with no simpler form from the questions above it
    /// from these solver steps ([`Strategy::kept_steps`](crate::engine::Strategy::kept_steps)),
    /// not the default 2^16. A host whose questions are large next to its fuel sets it lower:
    /// a devirtualizer's walk asked a third of its questions in the same time at 2^16, and as
    /// many as with 0.31 (and fewer that ran slow) at 2^12.
    pub fn with_kept_steps(mut self, steps: u64) -> Self {
        self.kept_steps = steps;
        self
    }

    /// With this configuration of the MBA phase instead of the prover's own (the default
    /// with the opaque-constant sweep). It changes what simplification makes of a question,
    /// so which questions are decided before the search.
    #[cfg(feature = "mba")]
    pub fn with_mba(mut self, mba: crate::mba::MbaConfig) -> Self {
        self.mba = Some(mba);
        self
    }

    /// With this MBA solver instead of a [`NormalFormSolver`](crate::mba::NormalFormSolver)
    /// of their own.
    #[cfg(feature = "mba")]
    pub fn with_mba_solver(mut self, solver: std::sync::Arc<dyn crate::mba::MbaSolver>) -> Self {
        self.solver = Some(solver);
        self
    }

    /// The engine for [`Config::strict`] and [`Config::proved_words`] as given: with `strict`
    /// without the pass that commits rewrites it has derived but neither proved nor matched
    /// against a proved rule ([`Phase::Words`](crate::engine::Phase)), or with `proved` with
    /// that pass writing only what a circuit and a search prove. It is the deobfuscation
    /// strategy without the semantic classes stage, which a question's escalation adds.
    pub fn engine(&self, strict: bool, proved: bool) -> &crate::engine::Engine {
        self.engine_of(strict, proved, false)
    }

    /// [`engine`](Self::engine), with the semantic classes stage where `classes`
    /// ([`Phase::Classes`](crate::engine::Phase)).
    pub(crate) fn engine_of(
        &self,
        strict: bool,
        proved: bool,
        classes: bool,
    ) -> &crate::engine::Engine {
        let which = if strict { 1 } else { 2 * usize::from(proved) } + 3 * usize::from(classes);
        self.engines[which].get_or_init(|| {
            #[cfg(feature = "mba")]
            let mut strategy = crate::engine::Strategy::deobfuscate().with_mba(
                (self.mba)
                    .unwrap_or_else(|| crate::mba::MbaConfig::default().with_opaque_sweep(true)),
            );
            #[cfg(not(feature = "mba"))]
            let mut strategy = crate::engine::Strategy::deobfuscate();
            if strict {
                (strategy.phases).retain(|p| !matches!(p, crate::engine::Phase::Words));
            }
            if classes {
                strategy.phases.push(crate::engine::Phase::Classes);
            }
            strategy.words_proved = proved;
            strategy.basis_sums = self.basis_sums;
            strategy.kept_steps = self.kept_steps;
            let builder = crate::engine::Engine::builder()
                .builtin()
                .strategy(strategy);
            #[cfg(feature = "mba")]
            let builder = match &self.solver {
                Some(s) => builder.mba_solver(s.clone()),
                None if !self.basis_sums => {
                    builder.mba_solver(std::sync::Arc::new(crate::mba::NormalFormSolver::new(
                        crate::mba::NfOptions::default().with_basis_sums(false),
                    )))
                }
                None => builder,
            };
            builder
                .build()
                .unwrap_or_else(|_| crate::engine::Engine::standard())
        })
    }

    /// The division pass alone ([`Config::divisions`]).
    fn divisions_only(&self) -> &crate::engine::Engine {
        self.divisions.get_or_init(|| {
            let strategy =
                crate::engine::Strategy::new("divisions", vec![crate::engine::Phase::Division]);
            crate::engine::Engine::builder()
                .builtin()
                .strategy(strategy)
                .build()
                .unwrap_or_else(|_| crate::engine::Engine::standard())
        })
    }

    /// Cheap structural folding without MBA or opaque sweeps, used to fold bit-slice
    /// conjunctions and lifted guard conjunctions before heavier phases.
    fn fast_fold(&self) -> &'static crate::engine::Engine {
        static FAST_FOLD: std::sync::LazyLock<crate::engine::Engine> =
            std::sync::LazyLock::new(|| {
                let strategy = crate::engine::Strategy::standard().with_max_rounds(2);
                crate::engine::Engine::builder()
                    .builtin()
                    .strategy(strategy)
                    .build()
                    .unwrap_or_else(|_| crate::engine::Engine::standard())
            });
        &FAST_FOLD
    }

    /// Minimal constant/mask/shift/select fold (no `Compares`/`Linear`/`Demanded`/`Mba`),
    /// used right after `specialize_under_guards` to collapse `(x & !m) | v` wrappers without
    /// altering range-check comparisons before `opaque_sweep`.
    fn mask_fold(&self) -> &'static crate::engine::Engine {
        static MASK_FOLD: std::sync::LazyLock<crate::engine::Engine> =
            std::sync::LazyLock::new(|| {
                let strategy = crate::engine::Strategy::new(
                    "mask_fold",
                    vec![
                        crate::engine::Phase::FactFold,
                        crate::engine::Phase::Local {
                            groups: vec![
                                "core.bitwise".to_owned(),
                                "core.casts".to_owned(),
                                "core.select".to_owned(),
                                "core.shift".to_owned(),
                            ],
                        },
                    ],
                )
                .with_max_rounds(1);
                crate::engine::Engine::builder()
                    .builtin()
                    .strategy(strategy)
                    .build()
                    .unwrap_or_else(|_| crate::engine::Engine::standard())
            });
        &MASK_FOLD
    }

    /// Simplifiers whose every engine is `engine`: an escalation's, which carries the engine
    /// of the question it escalates.
    fn of_engine(engine: crate::engine::Engine) -> Simplifiers {
        let s = Simplifiers::new();
        for slot in &s.engines {
            let _ = slot.set(engine.clone());
        }
        s
    }
}

/// The checks no search here decides that one question is asked without, one inside another
/// ([`Config::opaque_checks`]).
pub(crate) const OPAQUE_DEPTH: u8 = 4;

/// The search between two readings of a deadline ([`Question::solve_in_slices`]).
const SLICE: Limits = Limits {
    conflicts: 2_000,
    propagations: 2_000_000,
};

/// Reads a deadline now and then inside one step of preparing a question, which takes long on a
/// large circuit. Without a deadline it never rings, and what the step does is the same.
#[derive(Copy, Clone)]
pub(crate) struct Alarm<'a> {
    deadline: Option<crate::engine::Deadline<'a>>,
    /// The work until the next reading.
    left: u64,
}

impl<'a> Alarm<'a> {
    /// The work between two readings, in units of some ten nanoseconds.
    const EVERY: u64 = 1 << 12;

    pub(crate) const SILENT: Alarm<'static> = Alarm {
        deadline: None,
        left: u64::MAX,
    };

    pub(crate) fn new(deadline: Option<crate::engine::Deadline<'a>>) -> Alarm<'a> {
        let left = deadline.map_or(u64::MAX, |_| Self::EVERY);
        Alarm { deadline, left }
    }

    /// Whether the deadline was seen to pass, now that `work` more is about to be done.
    #[inline]
    pub(crate) fn rings(&mut self, work: u64) -> bool {
        if work < self.left {
            self.left -= work;
            return false;
        }
        self.left = Self::EVERY;
        self.passed()
    }

    #[cold]
    fn passed(&self) -> bool {
        (self.deadline).is_some_and(|d| d.clock.now_ticks() >= d.at)
    }
}

/// The engines of the entry points that are given none.
static PROCESS: Simplifiers = Simplifiers::new();

/// What a question is built with besides its configuration.
#[derive(Copy, Clone)]
pub(crate) struct Env<'a> {
    /// The engines that simplify it.
    pub(crate) simplifiers: &'a Simplifiers,
    /// Stops the simplification, and has the question answer [`Unknown::Deadline`].
    pub(crate) deadline: Option<crate::engine::Deadline<'a>>,
    /// Whether this is a question's escalation ([`Config::escalation`]): the values compared
    /// simplified first, the semantic classes stage, enumeration and the case stage.
    pub(crate) escalated: bool,
    /// Previous goal size and gate count for an oversized-circuit retry.
    pub(crate) after: Option<(u32, usize)>,
    /// The checks no search here decides that the question may still be asked without, one
    /// inside another ([`Config::opaque_checks`]).
    pub(crate) opaque: u8,
    /// Guard preventing recursive SIMD lane-decomposition attempts.
    pub(crate) in_lane_proof: bool,
    /// The solver that takes over a long search, if any.
    pub(crate) handover: Option<&'a relay::Handover>,
    /// From which size products and divisions start as unknowns ([`lazy`]). None unless asked
    /// for: a proof is then of the complete circuit.
    pub(crate) lazy: Option<lazy::Floor>,
    /// What an enumeration may start threads of. No answer depends on how many there are.
    pub(crate) threads: &'a Threads,
}

impl Env<'static> {
    pub(crate) fn process() -> Self {
        Env {
            simplifiers: &PROCESS,
            deadline: None,
            escalated: false,
            after: None,
            opaque: OPAQUE_DEPTH,
            in_lane_proof: false,
            handover: None,
            lazy: None,
            threads: &Threads::All,
        }
    }
}

/// The units of a counterexample split further into conjuncts, and compared with each other for
/// complements only a pair of them shows.
const MAX_UNITS: usize = 192;

/// The propagation work the units left by simplification may spend on the scope they are
/// sampled under. Any prefix of them is a sound scope, and each stays a clause of the search.
const MAX_UNIT_WORK: u64 = 1 << 17;

/// Keep a single-bit read at the root of its simplification: a leading `Not` changes
/// which word rewrites run before fuel runs out, but it need not be simplified itself.
fn simplify_goal(
    cx: &mut Context,
    goal: u32,
    engine: &crate::engine::Engine,
    run: crate::engine::Run<'_>,
) -> Result<crate::engine::RootOutcome, Error> {
    let n = cx.node(goal);
    if n.op != OpCode::Not || n.width != 1 || cx.node(n.a).op != OpCode::Extract {
        return Ok(engine.run(cx, &[cx.handle(goal)], run)?.roots[0]);
    }
    let mut out = engine.run(cx, &[cx.handle(n.a)], run)?.roots[0];
    out.expr = if out.changed {
        cx.not(out.expr)?
    } else {
        cx.handle(goal)
    };
    Ok(out)
}

/// Is an untried operand pass on the original still useful after predicate simplification?
/// `end` is absent when guards were lifted: the scoped residual is not the whole question.
fn needs_word_retry(
    cx: &mut Context,
    original: u32,
    residual: u32,
    end: Option<crate::engine::End>,
) -> Result<bool, Error> {
    use crate::engine::{End, Exhausted};
    if end == Some(End::Completed) && split::compares_leaves(cx, residual) {
        return Ok(false);
    }
    if matches!(
        end,
        Some(
            End::Completed
                | End::BudgetTerminated(
                    Exhausted::MbaSteps | Exhausted::MbaCalls | Exhausted::PassWork
                )
        )
    ) && split::reduced_ordering(cx, original, residual)?
    {
        return Ok(false);
    }
    // The membership tests still share one word. If they kept that structure but
    // shed most of the DAG, use the smaller circuit, even on a pass-work stop.
    // This does not turn the stop into a completed simplification.
    Ok(!(original != residual
        && matches!(
            end,
            Some(End::Completed | End::BudgetTerminated(Exhausted::PassWork))
        )
        && split::retains_word_membership(cx, original, residual)
        && split::more_than_halved(cx, original, residual, 2048)?))
}

/// `p` as the prover's simplifier leaves it within [`Config::simplify_budget`]: an expression
/// equal to `p` at every value of the symbols, which is what the prover builds its circuit
/// of. Asked again of an expression a question was posed about, it costs a lookup.
pub fn simplified(cx: &mut Context, p: Expr, cfg: &Config) -> Result<Expr, Error> {
    let run = crate::engine::Run::default().with_per_call(cfg.simplify_budget);
    let goal = cx.id(p)?;
    Ok(simplify_goal(cx, goal, PROCESS.engine(cfg.strict, cfg.proved_words), run)?.expr)
}

/// Clauses and a DRUP proof that they are unsatisfiable, or, for a proof by complete
/// enumeration ([`Config::exhaustive_inputs`]), the circuit to enumerate.
#[derive(Clone, Debug)]
pub struct Certificate {
    /// The number of variables.
    pub vars: u32,
    /// The clauses.
    pub clauses: Vec<Vec<Lit>>,
    /// The proof.
    pub proof: Vec<Step>,
    /// The circuit of a proof by complete enumeration. Such a certificate has no clauses or
    /// DRUP proof, so its [`dimacs`](Self::dimacs) and [`drat`](Self::drat) export nothing a
    /// DRAT checker would accept.
    pub exhaustion: Option<Exhaustion>,
}

impl Certificate {
    /// Checks the proof with the independent checker: the DRUP proof against the clauses, or
    /// the circuit of an [`Exhaustion`] at every assignment of its inputs.
    pub fn check(&self) -> Result<(), String> {
        match &self.exhaustion {
            Some(exhaustion) => exhaustion.check(),
            None => {
                drup::check(&self.clauses, &self.proof)?;
                // In the tests, every proof checked is checked as LRAT too.
                #[cfg(test)]
                lrat::check(&self.clauses, &self.lrat()?)?;
                Ok(())
            }
        }
    }

    /// The clauses in DIMACS CNF.
    pub fn dimacs(&self) -> String {
        let mut s = format!("p cnf {} {}\n", self.vars, self.clauses.len());
        for c in &self.clauses {
            for l in c {
                s.push_str(&l.dimacs().to_string());
                s.push(' ');
            }
            s.push_str("0\n");
        }
        s
    }

    /// The proof as LRAT ([`lrat`]): every learned clause with the clauses it follows from,
    /// found by checking the DRUP proof, for a checker that does no search (the text is
    /// [`lrat::to_text`], beside [`dimacs`](Self::dimacs)). An error when the proof does not
    /// check, or is one by enumeration.
    pub fn lrat(&self) -> Result<Vec<lrat::Step>, String> {
        match &self.exhaustion {
            Some(_) => Err("a proof by enumeration has no clauses".into()),
            None => lrat::from_drup(&self.clauses, &self.proof),
        }
    }

    /// The proof in DRAT's text format (additions, and deletions prefixed `d`).
    pub fn drat(&self) -> String {
        let mut s = String::new();
        for step in &self.proof {
            let (pre, c) = match step {
                Step::Add(c) => ("", c),
                Step::Delete(c) => ("d ", c),
            };
            s.push_str(pre);
            for l in c {
                s.push_str(&l.dimacs().to_string());
                s.push(' ');
            }
            s.push_str("0\n");
        }
        s
    }
}

/// The answer to a question.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Outcome {
    /// It holds for every value of the symbols (with a certificate, if asked for).
    Proved(Option<Certificate>),
    /// It fails at these values of the symbols (checked by evaluation).
    Refuted(Vec<(SymbolKey, BitVec)>),
    /// Not decided: why.
    Unknown(Unknown),
}

/// Why a question is not decided.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Unknown {
    /// The search reached a limit ([`Config::max_conflicts`] or
    /// [`Config::max_propagations`]) after this much work on the question: more may decide
    /// it, and a [`Question`] goes on from where it stopped.
    Budget {
        /// Conflicts met on the question.
        conflicts: u64,
        /// Propagations done on the question.
        propagations: u64,
    },
    /// The circuit needed more than [`Config::max_nodes`]: `nodes` had been built when blasting stopped.
    /// The same under any search budget with that cap.
    TooLarge {
        /// AIG nodes built.
        nodes: usize,
    },
    /// Something the prover does not reason about (an extension operation without an
    /// expansion, say). The same under any budget.
    Unsupported(String),
    /// A caller's deadline passed ([`crate::solve::Solver::check_within`]): more time may
    /// decide it. Unlike the budgets, this depends on timing.
    Deadline,
    /// The question turns on a check no search here decides ([`Config::opaque_checks`]): a
    /// hash of its inputs, or a subset sum of their bits, compared with a constant. No search
    /// was spent on it, and none would find where it holds. The same under any budget: a
    /// caller that retries undecided questions with more does not retry this one.
    Opaque,
    /// Not decided, for the reason `why`, but split into cases
    /// ([`Config::case_splits`], in the question's [escalation](Config::escalation)) every one
    /// of which is decided but those where `unless` holds: the question holds wherever
    /// `unless` (a 1-bit expression of the question's inputs, in its context) is false and
    /// the constraints hold. Where `exact`, it fails wherever `unless` and the constraints
    /// hold: the question is the negation of `unless`, the condition no search here decided
    /// (often a check of a hash, or of a subset sum, that some input passes or none does; where
    /// nothing split, the question's simplified goal negated). A caller that matches on the
    /// reason reads [`Unknown::reason`].
    Guarded {
        /// Where the question may fail.
        unless: Expr,
        /// Whether the question fails wherever `unless` holds.
        exact: bool,
        /// Why the cases where it holds are not decided.
        why: Box<Unknown>,
    },
}

impl Unknown {
    /// Whether a larger search budget may decide the question ([`Unknown::Budget`], or
    /// [`Unknown::Guarded`] for that reason).
    pub fn is_budget(&self) -> bool {
        match self {
            Unknown::Budget { .. } => true,
            Unknown::Guarded { why, .. } => why.is_budget(),
            _ => false,
        }
    }

    /// The reason itself: `why` of an [`Unknown::Guarded`], this one otherwise.
    pub fn reason(&self) -> &Unknown {
        match self {
            Unknown::Guarded { why, .. } => why.reason(),
            u => u,
        }
    }
}

impl core::fmt::Display for Unknown {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Unknown::Budget {
                conflicts,
                propagations,
            } => write!(
                f,
                "no answer within {conflicts} conflicts ({propagations} propagations)"
            ),
            Unknown::Deadline => write!(f, "the deadline passed"),
            Unknown::Opaque => write!(f, "it turns on a check no search here decides"),
            Unknown::TooLarge { nodes } => {
                write!(f, "the circuit is too large ({nodes} nodes built)")
            }
            Unknown::Unsupported(why) => f.write_str(why),
            Unknown::Guarded {
                exact: true, why, ..
            } => {
                write!(
                    f,
                    "{why}; it fails exactly where an undecided condition holds"
                )
            }
            Unknown::Guarded { why, .. } => {
                write!(
                    f,
                    "{why}; it holds wherever an undecided condition is false"
                )
            }
        }
    }
}

/// The work a question took, so far. Every count is of work done, not of time, and the same on
/// every run: a question asked the same way (in a context with the same history) reports the
/// same numbers, and the totals of one resumed in steps are those of one asked at once.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Stats {
    /// What simplifying the question took ([`Config::simplify`]).
    pub simplification: Simplification,
    /// What sweeping the circuit did ([`Config::sweeping`]); its conflicts, decisions,
    /// propagations and lemmas are also counted in the totals below.
    pub sweeping: Sweeping,
    /// What reading the circuit as polynomials over GF(2) did ([`Config::algebra_work`]).
    pub algebra: Algebra,
    /// What splitting the question into cases did ([`Config::case_splits`]); its searches
    /// are not counted in the totals below.
    pub cases: CaseSplits,
    /// Whether the question was asked again ([`Config::escalation`]); what that cost is not in
    /// the totals below, and its case stage is in [`cases`](Self::cases).
    pub escalated: bool,
    /// AIG nodes of the circuit (inputs and gates).
    pub nodes: usize,
    /// Whether the circuit is of the question with its sums written again
    /// ([`Config::shared_sums`]), and not of the question as asked (where that changed
    /// nothing, or made a circuit past [`Config::max_nodes`]).
    pub rewritten: bool,
    /// Assignments evaluated before search, including exhaustive enumeration and sampled batches.
    pub samples: u64,
    /// Variables of the clauses.
    pub vars: u32,
    /// Clauses of the question (not learned ones).
    pub clauses: usize,
    /// Learned clauses kept.
    pub learned: usize,
    /// Clauses learned in all, units included, whether kept or since deleted.
    pub lemmas: u64,
    /// Variables fixed for good: assigned with no decision made, by the clauses and the units
    /// learned so far. Of [`vars`](Self::vars), the part of the circuit the search has settled.
    pub fixed: usize,
    /// Conflicts.
    pub conflicts: u64,
    /// Decisions.
    pub decisions: u64,
    /// Propagations.
    pub propagations: u64,
    /// Searches run: [`Question::solve`] calls that searched (one that finds the question
    /// already decided, or that has a zero allowance, does not).
    pub searches: u32,
    /// The last search's conflicts: the marginal cost of its call. A search goes on from where
    /// the one before stopped, so these add up to [`conflicts`](Self::conflicts) and nothing
    /// is searched twice.
    pub last_conflicts: u64,
    /// The last search's decisions.
    pub last_decisions: u64,
    /// The last search's propagations (they add up to [`propagations`](Self::propagations)
    /// with the propagation of the clauses before any search).
    pub last_propagations: u64,
    /// Clauses the last search learned.
    pub last_lemmas: u64,
    /// Whether the question was asked by the two sides of a check no search here decides
    /// ([`Config::opaque_checks`]): search counts are cumulative across the two sides.
    pub opaque: bool,
}

impl Stats {
    /// These counts without the last search's own ([`searches`](Self::searches) and the
    /// `last_*` fields cleared): the work done in all, which is the same for a question
    /// resumed in steps and one asked at once under their combined limits.
    pub fn totals(self) -> Stats {
        Stats {
            searches: 0,
            last_conflicts: 0,
            last_decisions: 0,
            last_propagations: 0,
            last_lemmas: 0,
            ..self
        }
    }
}

/// What sweeping a question's circuit did ([`Config::sweeping`]).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Sweeping {
    /// Whether the circuit was swept: simulated, and its candidate pairs proved.
    pub ran: bool,
    /// Whether the circuit was simulated and judged not worth sweeping: too few classes of
    /// nodes that agree join the two sides of an equality (see [`Config::sweeping`]).
    pub skipped: bool,
    /// Classes of the first simulation that join the two sides of an equality (of a question
    /// that is not one: classes of two nodes or more).
    pub crossings: u64,
    /// Nodes proved equal to an earlier node, or its complement, or to a constant.
    pub merged: u64,
    /// Candidate pairs a counterexample told apart.
    pub separated: u64,
    /// Candidate pairs left undecided within their own conflict cap.
    pub undecided: u64,
    /// The sweep's conflicts.
    pub conflicts: u64,
    /// The sweep's propagations.
    pub propagations: u64,
}

/// What simplifying a question with bitwright's own engine took ([`Config::simplify`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Simplification {
    /// Whether the engine ran on the question.
    pub ran: bool,
    /// The work it did, in the units of its budget ([`Config::simplify_budget`]): every
    /// field counted, capped or not. Work the engine finished on the same nodes earlier in the
    /// same context is remembered there and not done again.
    pub spent: crate::engine::Budget,
    /// The cap that stopped it, if one did. The rewrites it made until then are kept, and the
    /// rest of the question is blasted as it stands; a larger budget may settle more.
    pub stopped: Option<crate::engine::Exhausted>,
    /// Whether it decided the question (the simplified question is true).
    pub decided: bool,
}

impl Default for Simplification {
    /// The engine did not run.
    fn default() -> Self {
        Simplification {
            ran: false,
            spent: crate::engine::Budget::ZERO,
            stopped: None,
            decided: false,
        }
    }
}

/// An unexpanded extension output modeled in the circuit via Ackermann congruence and
/// lazy point-evaluation refinement.
#[derive(Clone, Debug)]
pub(crate) struct ExtCall {
    pub(crate) node: u32,
    pub(crate) aux: u8,
    pub(crate) output: u8,
    pub(crate) args: Vec<u32>,
    pub(crate) arg_bits: Vec<Bits>,
    pub(crate) out_bits: Bits,
}

/// Beyond a small initial group the incremental solver relates only calls
/// whose active model violates congruence or a declared inverse property.
const EAGER_EXT_CALLS: usize = 4;

fn extension_bits(width: Width, bits: &[L]) -> KnownBits {
    let mut zeros = [0; crate::value::wide::MAX_LIMBS];
    let mut ones = [0; crate::value::wide::MAX_LIMBS];
    for (j, &l) in bits.iter().enumerate() {
        if l == aig::FALSE {
            zeros[j / 64] |= 1 << (j % 64);
        } else if l == aig::TRUE {
            ones[j / 64] |= 1 << (j % 64);
        }
    }
    KnownBits::from_masks(
        BitVec::wrapping_from_limbs(width, &zeros),
        BitVec::wrapping_from_limbs(width, &ones),
    )
}

fn model_word(cnf: &Cnf, model: &[bool], width: Width, bits: &[L]) -> BitVec {
    let mut limbs = [0; crate::value::wide::MAX_LIMBS];
    for (j, &l) in bits.iter().enumerate() {
        if cnf.value(l, model) {
            limbs[j / 64] |= 1 << (j % 64);
        }
    }
    BitVec::wrapping_from_limbs(width, &limbs)
}

/// One validated, multi-output application. Expanded expressions are lowered
/// only when used, so an unused sibling adds no gates or theory obligations.
#[derive(Debug)]
enum LoweredCall {
    Expanded(Box<[u32]>),
    Abstract(Box<[KnownBits]>),
}

/// The bits of expressions, blasted on demand.
pub(crate) struct Blaster<'c> {
    pub(crate) cx: &'c mut Context,
    pub(crate) g: Aig,
    bits: IdMap<u32, Bits>,
    /// Valid input literals from interrupted nodes. They can be reused on retry but
    /// are never visible to the encoder or to the completed expression cache.
    pending_inputs: IdMap<u32, Bits>,
    /// Each symbol met, with its bits.
    pub(crate) symbols: Vec<(u32, Bits)>,
    /// Unexpanded extension outputs abstracted as uninterpreted functions.
    pub(crate) ext_calls: Vec<ExtCall>,
    /// Functional-consistency and injectivity axioms (`1` = holds) over `ext_calls`.
    pub(crate) ext_axioms: Vec<L>,
    /// Lazy QF_ABV array theory state accumulated while blasting array nodes.
    pub(crate) arrays: arrays::ArrayState,
    selectors: Vec<L>,
    selector_hints: bool,
    input_cancellation: bool,
    join_factoring: bool,
    carry_save_multiplication: bool,
    compact_adders: bool,
    hardwire_declared: bool,
    /// Original extension node to its expansion in a reusable circuit.
    expansions: IdMap<u32, u32>,
    lowered: IdMap<ExtCallKey, LoweredCall>,
    expanding: IdSet<u32>,
    udivrem_bits_cache: IdMap<(Bits, Bits), (Bits, Bits)>,
    /// The floats read as such ([`fp`]).
    floats: fp::Forms,
    /// Where wide products and divisions go, unless they are built ([`lazy`]).
    pub(crate) records: Option<lazy::Records>,
    max_nodes: usize,
    /// Blasting stopped at `max_nodes`.
    too_large: bool,
    pub(crate) alarm: Alarm<'c>,
    /// Blasting stopped when `alarm` rang.
    late: bool,
}

impl<'c> Blaster<'c> {
    pub(crate) fn new(cx: &'c mut Context, max_nodes: usize) -> Blaster<'c> {
        Blaster {
            cx,
            g: Aig::new(),
            bits: IdMap::default(),
            pending_inputs: IdMap::default(),
            symbols: Vec::new(),
            ext_calls: Vec::new(),
            ext_axioms: Vec::new(),
            arrays: arrays::ArrayState::default(),
            selectors: Vec::new(),
            selector_hints: false,
            input_cancellation: false,
            join_factoring: false,
            carry_save_multiplication: false,
            compact_adders: false,
            hardwire_declared: true,
            expansions: IdMap::default(),
            lowered: IdMap::default(),
            expanding: IdSet::default(),
            udivrem_bits_cache: IdMap::default(),
            floats: fp::Forms::default(),
            records: None,
            max_nodes,
            too_large: false,
            alarm: Alarm::SILENT,
            late: false,
        }
    }

    /// A blaster that goes on from a circuit built before: its graph, the bits of the nodes
    /// blasted and the symbols met ([`into_parts`](Self::into_parts)). Symbol bits stay free
    /// inputs so [`Incremental`] can assume whatever known bits are declared at each check.
    pub(crate) fn resume(
        cx: &'c mut Context,
        mut g: Aig,
        bits: IdMap<u32, Bits>,
        symbols: Vec<(u32, Bits)>,
        ext_calls: Vec<ExtCall>,
        arrays: arrays::ArrayState,
        max_nodes: usize,
    ) -> Blaster<'c> {
        // An expression (including an expansion) can itself exceed the remaining
        // budget. The node loop checks refusal before caching each result.
        g.limit_nodes(max_nodes);
        Blaster {
            g,
            bits,
            symbols,
            ext_calls,
            arrays,
            hardwire_declared: false,
            ..Blaster::new(cx, max_nodes)
        }
    }

    /// The circuit, to [`resume`](Self::resume) from.
    #[allow(clippy::type_complexity)]
    pub(crate) fn into_parts(
        mut self,
    ) -> (
        Aig,
        IdMap<u32, Bits>,
        Vec<(u32, Bits)>,
        Vec<ExtCall>,
        Vec<L>,
        arrays::ArrayState,
    ) {
        self.g.release_limit();
        (
            self.g,
            self.bits,
            self.symbols,
            self.ext_calls,
            self.ext_axioms,
            self.arrays,
        )
    }

    /// The bits of node `root`.
    pub(crate) fn blast(&mut self, root: u32) -> Result<Bits, Error> {
        const MAX_SUM_TERMS: usize = 32;
        if self.floats.has_result(root) && !self.bits.contains_key(&root) {
            let bits = self.encode_result(root)?;
            self.bits.insert(root, bits);
        }
        let (bits, floats) = (&self.bits, &self.floats);
        let order = self.cx.post_order_ids_pruned(&[root], |e| {
            bits.contains_key(&e.index()) || floats.has_result(e.index())
        });
        if order.is_empty() {
            return Ok(self.bits[&root].clone());
        }
        let reads = fp::Reads::plan(self, &order, root);
        if let Some(reads) = &reads {
            self.encode_late(reads)?;
        }
        // Count local fanout within the un-memoized cone so single-parent `Add`/`Sub`/`Neg`
        // chains of >= 3 operands lower through one logarithmic-depth `blast::sum_csa` tree
        // without building dead intermediate ripple adders, while multi-parent sub-sums retain
        // full DAG sharing.
        let mut fanout: IdMap<u32, u32> = IdMap::default();
        *fanout.entry(root).or_default() += 1;
        for &i in &order {
            for c in self.cx.node(i).children() {
                *fanout.entry(c).or_default() += 1;
            }
        }
        let mut sum_interior: IdMap<u32, ()> = IdMap::default();
        let mut sum_plans: IdMap<u32, Vec<(bool, u32)>> = IdMap::default();
        let mut stack: Vec<(bool, u32)> = Vec::new();
        let mut claimed: Vec<u32> = Vec::new();
        for &u in order.iter().rev() {
            if sum_interior.contains_key(&u) {
                continue;
            }
            let un = self.cx.node(u);
            if !matches!(un.op, OpCode::Add | OpCode::Sub) {
                continue;
            }
            stack.clear();
            claimed.clear();
            let mut negated = false;
            if un.op == OpCode::Add {
                stack.push((false, un.b));
                stack.push((false, un.a));
            } else {
                stack.push((true, un.b));
                stack.push((false, un.a));
            }
            let mut items: Vec<(bool, u32)> = Vec::new();
            while let Some((neg, x)) = stack.pop() {
                let xn = self.cx.node(x);
                let can_flatten = !self.bits.contains_key(&x)
                    && fanout.get(&x).copied().unwrap_or(0) == 1
                    && !sum_interior.contains_key(&x);
                // Taking away costs what adding does, so what is negated is never worth an
                // adder of its own here, shared or not. (Short searches gain nothing by it, and
                // which models they find is a matter of the circuit's exact form: the kept
                // circuit leaves a shared negation as it is.)
                let negates = match xn.op {
                    OpCode::Neg => Some(xn.a),
                    OpCode::Mul if self.cx.const_val(xn.b).is_some_and(|c| c.is_ones()) => {
                        Some(xn.a)
                    }
                    _ => None,
                };
                if let Some(y) = negates.filter(|_| {
                    !self.bits.contains_key(&x)
                        && (self.compact_adders || xn.op == OpCode::Neg && can_flatten)
                }) {
                    negated = true;
                    if can_flatten {
                        sum_interior.insert(x, ());
                        claimed.push(x);
                        stack.push((!neg, y));
                    } else {
                        items.push((!neg, y));
                    }
                    continue;
                }
                match xn.op {
                    OpCode::Add
                        if can_flatten && items.len() + stack.len() + 2 <= MAX_SUM_TERMS =>
                    {
                        sum_interior.insert(x, ());
                        claimed.push(x);
                        stack.push((neg, xn.b));
                        stack.push((neg, xn.a));
                    }
                    OpCode::Sub
                        if can_flatten && items.len() + stack.len() + 2 <= MAX_SUM_TERMS =>
                    {
                        sum_interior.insert(x, ());
                        claimed.push(x);
                        stack.push((!neg, xn.b));
                        stack.push((neg, xn.a));
                    }
                    _ => items.push((neg, x)),
                }
            }
            if items.len() >= 3 || negated && self.compact_adders {
                sum_plans.insert(u, items);
            } else {
                for x in claimed.drain(..) {
                    sum_interior.remove(&x);
                }
            }
        }
        let mut sum_leaf_uses: IdMap<(bool, u32), u32> = IdMap::default();
        if self.compact_adders && !sum_plans.is_empty() {
            for items in sum_plans.values() {
                for &item in items {
                    *sum_leaf_uses.entry(item).or_default() += 1;
                }
            }
            for &u in &order {
                if sum_interior.contains_key(&u) || sum_plans.contains_key(&u) {
                    continue;
                }
                let un = self.cx.node(u);
                match un.op {
                    OpCode::Add => {
                        *sum_leaf_uses.entry((false, un.a)).or_default() += 1;
                        *sum_leaf_uses.entry((false, un.b)).or_default() += 1;
                    }
                    OpCode::Sub => {
                        *sum_leaf_uses.entry((false, un.a)).or_default() += 1;
                        *sum_leaf_uses.entry((true, un.b)).or_default() += 1;
                    }
                    _ => {}
                }
            }
        }
        let lower_signed_items =
            |g: &mut Aig, bits: &IdMap<u32, Bits>, slice: &[(bool, u32)], compact: bool| -> Bits {
                if let [(false, only)] = *slice {
                    return bits[&only].clone();
                }
                if let [(true, only)] = *slice {
                    let ob = &bits[&only];
                    let zero = vec![aig::FALSE; ob.len()];
                    return if compact {
                        blast::sub_compact(g, &zero, ob)
                    } else {
                        blast::sub(g, &zero, ob)
                    };
                }
                let mut terms = Vec::with_capacity(slice.len());
                let mut cin_bits = 0usize;
                for &(neg, leaf) in slice {
                    let lb = &bits[&leaf];
                    if neg {
                        terms.push(blast::not(g, lb));
                        cin_bits += 1;
                    } else {
                        terms.push(lb.clone());
                    }
                }
                if compact {
                    blast::sum_csa_compact(g, &terms, cin_bits)
                } else {
                    blast::sum_csa(g, &terms, cin_bits)
                }
            };
        // Single-parent `Popcnt(x)` consumed exclusively by `Extract(0, 1)` blasts directly as a
        // carry-free `(W - 1)`-gate balanced XOR parity tree instead of a full adder tree.
        let mut skip = sum_interior;
        let mut products = IdMap::default();
        let mut shared_products = IdMap::default();
        for &u in order.iter().rev() {
            let un = self.cx.node(u);
            if un.op == OpCode::Extract
                && un.b == 0
                && un.width == 1
                && !self.bits.contains_key(&un.a)
                && self.cx.node(un.a).op == OpCode::Popcnt
                && fanout.get(&un.a).copied().unwrap_or(0) == 1
            {
                skip.insert(un.a, ());
            } else if matches!(
                un.op,
                OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Extract | OpCode::And
            ) && self.cx.meta[u as usize].ops & (1u128 << OpCode::Mul as u8) != 0
                && !skip.contains_key(&u)
                && let Some(plan) = products::Plan::find(
                    self.cx,
                    un,
                    &fanout,
                    &self.bits,
                    &mut skip,
                    &mut shared_products,
                )
            {
                products.insert(u, plan);
            }
        }
        let mut built = self.g.len();
        for i in order {
            if self.bits.contains_key(&i) || skip.contains_key(&i) {
                continue;
            }
            // (Most of an operation's gates can be there already.)
            if self.alarm.rings(256 + (self.g.len() - built) as u64) {
                self.late = true;
                return Err(Error::Unsupported("the deadline passed".into()));
            }
            built = self.g.len();
            if self.g.len() > self.max_nodes {
                self.too_large = true;
                return Err(Error::Unsupported("the circuit is too large".into()));
            }
            if let Some(reads) = &reads
                && !self.read_floats(reads, i)?
            {
                continue;
            }
            let b = if let Some(plan) = products.get(&i) {
                let Some(bits) = self.g.bounded_gates(self.max_nodes, |g| {
                    plan.lower(
                        g,
                        &self.bits,
                        self.carry_save_multiplication,
                        &mut shared_products,
                        self.records.as_mut(),
                    )
                }) else {
                    self.too_large = true;
                    return Err(Error::Unsupported("the circuit is too large".into()));
                };
                bits
            } else if let Some(items) = sum_plans.remove(&i) {
                if self.compact_adders {
                    let mut shared = Vec::new();
                    let mut priv_items = Vec::new();
                    for item in items {
                        if sum_leaf_uses.get(&item).copied().unwrap_or(0) > 1 {
                            shared.push(item);
                        } else {
                            priv_items.push(item);
                        }
                    }
                    shared.sort_by(|&(na, la), &(nb, lb)| {
                        na.cmp(&nb).then_with(|| self.cx.order(la, lb))
                    });
                    if shared.is_empty() {
                        lower_signed_items(&mut self.g, &self.bits, &priv_items, true)
                    } else if priv_items.is_empty() {
                        lower_signed_items(&mut self.g, &self.bits, &shared, true)
                    } else if let [(true, px)] = *priv_items.as_slice() {
                        let sb = lower_signed_items(&mut self.g, &self.bits, &shared, true);
                        blast::sub_compact(&mut self.g, &sb, &self.bits[&px])
                    } else if let [(true, sx)] = *shared.as_slice() {
                        let pb = lower_signed_items(&mut self.g, &self.bits, &priv_items, true);
                        blast::sub_compact(&mut self.g, &pb, &self.bits[&sx])
                    } else {
                        let sb = lower_signed_items(&mut self.g, &self.bits, &shared, true);
                        let pb = lower_signed_items(&mut self.g, &self.bits, &priv_items, true);
                        blast::add_compact(&mut self.g, &sb, &pb)
                    }
                } else {
                    lower_signed_items(&mut self.g, &self.bits, &items, false)
                }
            } else {
                self.node(i)?
            };
            if self.g.refused_gate() {
                self.too_large = true;
                return Err(Error::Unsupported("the circuit is too large".into()));
            }
            self.bits.insert(i, b);
        }
        Ok(self.bits[&root].clone())
    }

    /// Allocate the unknown bits only. Unlike AND gates, inputs have no structural
    /// hash, so preserve the valid prefix separately for incremental retries.
    fn input_bits(&mut self, i: u32, w: usize, known: Option<KnownBits>) -> Result<Bits, Error> {
        let mut bits = self
            .pending_inputs
            .remove(&i)
            .unwrap_or_else(|| Vec::with_capacity(w));
        let built = self.g.bounded_gates(self.max_nodes, |g| {
            for j in bits.len()..w {
                let bit = match known {
                    Some(k) if k.known_one().bit(j as u16) == Some(true) => aig::TRUE,
                    Some(k) if k.known_zero().bit(j as u16) == Some(true) => aig::FALSE,
                    _ => g.input(),
                };
                if g.refused_gate() {
                    break;
                }
                bits.push(bit);
            }
        });
        if built.is_none() {
            if !self.hardwire_declared && !bits.is_empty() {
                self.pending_inputs.insert(i, bits);
            }
            self.too_large = true;
            return Err(Error::Unsupported("the circuit is too large".into()));
        }
        Ok(bits)
    }

    fn node(&mut self, i: u32) -> Result<Bits, Error> {
        use blast::*;
        let n = self.cx.node(i);
        let w = usize::from(n.width);
        let g = &mut self.g;
        Ok(match n.op {
            OpCode::Const => konst(&self.cx.const_val(i).unwrap_or(BitVec::zero(Width::W1))),
            OpCode::Sym => {
                // Declarations are part of a symbol's meaning, including in certificate
                // mode. Only its unknown bits are inputs of the circuit, unless the circuit
                // is kept across checks (`Incremental`), where declarations are assumed per
                // solve so changes or withdrawals stay sound.
                let known = self
                    .hardwire_declared
                    .then(|| self.cx.declared_at(i))
                    .flatten();
                let b = self.input_bits(i, w, known)?;
                self.symbols.push((i, b.clone()));
                b
            }
            OpCode::Not => not(g, &self.bits[&n.a]),
            OpCode::Neg => neg(g, &self.bits[&n.a]),
            OpCode::Popcnt => popcnt(g, &self.bits[&n.a]),
            OpCode::Clz => clz(g, &self.bits[&n.a]),
            OpCode::Ctz => ctz(g, &self.bits[&n.a]),
            OpCode::Bswap => bswap(&self.bits[&n.a]),
            OpCode::BitRev => bitrev(&self.bits[&n.a]),
            OpCode::Zext | OpCode::Sext => {
                let low = &self.bits[&n.a];
                let fill = if n.op == OpCode::Sext {
                    low[low.len() - 1]
                } else {
                    aig::FALSE
                };
                let mut out = Vec::with_capacity(w);
                out.extend_from_slice(low);
                out.resize(w, fill);
                out
            }
            OpCode::Extract => {
                let lo = n.b as usize;
                if lo == 0
                    && w == 1
                    && !self.bits.contains_key(&n.a)
                    && self.cx.node(n.a).op == OpCode::Popcnt
                {
                    let src = self.cx.node(n.a).a;
                    vec![parity(g, &self.bits[&src])]
                } else {
                    let a = &self.bits[&n.a];
                    a[lo..lo + w].to_vec()
                }
            }
            OpCode::Concat => {
                let mut out = Vec::with_capacity(w);
                out.extend_from_slice(&self.bits[&n.b]);
                out.extend_from_slice(&self.bits[&n.a]);
                out
            }
            OpCode::Select => mux(g, self.bits[&n.a][0], &self.bits[&n.b], &self.bits[&n.c]),
            OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle => {
                let (a, b) = (&self.bits[&n.a], &self.bits[&n.b]);
                let r = match n.op {
                    OpCode::Eq if self.join_factoring => eq_factored(g, a, b),
                    OpCode::Ne if self.join_factoring => eq_factored(g, a, b) ^ 1,
                    OpCode::Eq => eq(g, a, b),
                    OpCode::Ne => eq(g, a, b) ^ 1,
                    OpCode::Ult => ult(g, a, b),
                    OpCode::Ule => ule(g, a, b),
                    OpCode::Slt => slt(g, a, b),
                    _ => sle(g, a, b),
                };
                vec![r]
            }
            op if op.as_bin().is_some() => {
                let (a, b) = (&self.bits[&n.a], &self.bits[&n.b]);
                if self.selector_hints && matches!(op, OpCode::Shl | OpCode::LShr | OpCode::AShr) {
                    let unknown: Vec<_> = b
                        .iter()
                        .copied()
                        .filter(|&l| l > aig::TRUE)
                        .take(5)
                        .collect();
                    if !unknown.is_empty() && unknown.len() <= 4 {
                        self.selectors.extend(unknown);
                    }
                }
                let records = &mut self.records;
                match op {
                    OpCode::UMulHi | OpCode::SMulHi
                        if let Some(high) =
                            lazy::high_product(records.as_mut(), g, a, b, op == OpCode::SMulHi) =>
                    {
                        high
                    }
                    OpCode::Add if self.compact_adders => add_compact(g, a, b),
                    OpCode::Add => add(g, a, b),
                    OpCode::Sub if self.compact_adders => sub_compact(g, a, b),
                    OpCode::Sub => sub(g, a, b),
                    OpCode::Mul => products::multiply(
                        g,
                        a,
                        b,
                        self.carry_save_multiplication,
                        records.as_mut(),
                    ),
                    OpCode::UMulHi if self.carry_save_multiplication => {
                        mulhi_carry_save(g, a, b, false)
                    }
                    OpCode::UMulHi => mulhi(g, a, b, false),
                    OpCode::SMulHi if self.carry_save_multiplication => {
                        mulhi_carry_save(g, a, b, true)
                    }
                    OpCode::SMulHi => mulhi(g, a, b, true),
                    OpCode::UDiv | OpCode::URem => {
                        let key = (a.clone(), b.clone());
                        let qr = if let Some(entry) = self.udivrem_bits_cache.get(&key) {
                            entry
                        } else {
                            let Some(built) = g.bounded_gates(self.max_nodes, |g| {
                                lazy::division(records.as_mut(), g, a, b)
                            }) else {
                                self.too_large = true;
                                return Err(Error::Unsupported("the circuit is too large".into()));
                            };
                            self.udivrem_bits_cache.entry(key).or_insert(built)
                        };
                        if op == OpCode::UDiv {
                            qr.0.clone()
                        } else {
                            qr.1.clone()
                        }
                    }
                    OpCode::SDiv | OpCode::SRem => {
                        let Some(bits) = g.bounded_gates(self.max_nodes, |g| {
                            let divide = |g: &mut Aig, a: &[L], b: &[L]| {
                                lazy::division(records.as_mut(), g, a, b)
                            };
                            if op == OpCode::SDiv {
                                sdiv_by(g, a, b, divide)
                            } else {
                                srem_by(g, a, b, divide)
                            }
                        }) else {
                            self.too_large = true;
                            return Err(Error::Unsupported("the circuit is too large".into()));
                        };
                        bits
                    }
                    OpCode::And => and(g, a, b),
                    OpCode::Or => or(g, a, b),
                    OpCode::Xor if self.input_cancellation => xor_cancel_input(g, a, b),
                    OpCode::Xor => xor(g, a, b),
                    OpCode::Shl => shift(g, a, b, true, aig::FALSE),
                    OpCode::LShr => shift(g, a, b, false, aig::FALSE),
                    OpCode::AShr => shift(g, a, b, false, a[a.len() - 1]),
                    OpCode::RotL => rotate(g, a, b, true),
                    OpCode::RotR => rotate(g, a, b, false),
                    OpCode::Pdep => pdep(g, a, b),
                    _ => pext(g, a, b),
                }
            }
            OpCode::ArrSym => {
                let entry = &self.cx.arr_symbols.entries[n.a as usize];
                let key = entry.key.clone();
                let (idx_w, elem_w) = (entry.index_width, entry.elem_width);
                self.arrays.record_sym(i, key, idx_w, elem_w);
                Vec::new()
            }
            OpCode::ArrConst => {
                let idx_w = Width::new(n.b as u16)?;
                let elem_w = self.cx.width_of(i);
                let val_bits = self.bits[&n.a].clone();
                self.arrays.record_const(i, idx_w, elem_w, val_bits);
                Vec::new()
            }
            OpCode::ArrStore => {
                let idx_w = self.cx.width_of(n.b);
                let elem_w = self.cx.width_of(n.c);
                let idx_bits = self.bits[&n.b].clone();
                let val_bits = self.bits[&n.c].clone();
                self.arrays
                    .record_store(i, n.a, n.b, idx_w, elem_w, idx_bits, val_bits);
                Vec::new()
            }
            OpCode::ArrIte => {
                let (idx_w, elem_w) = self
                    .cx
                    .array_sort_of(i)
                    .ok_or_else(|| Error::Contract("array ite without sort".into()))?;
                let cond_bit = self.bits[&n.a][0];
                self.arrays.record_ite(i, idx_w, elem_w, cond_bit, n.b, n.c);
                Vec::new()
            }
            OpCode::ArrSelect => {
                let idx_w = self.cx.width_of(n.b);
                let elem_w = self.cx.width_of(i);
                let idx_bits = self.bits[&n.b].clone();
                let out_bits = self.input_bits(i, w, None)?;
                self.arrays
                    .record_select(i, n.a, n.b, idx_w, elem_w, idx_bits, out_bits.clone());
                out_bits
            }
            OpCode::ArrEq => {
                let (idx_w, elem_w) = self
                    .cx
                    .array_sort_of(n.a)
                    .ok_or_else(|| Error::Contract("array eq without sort".into()))?;
                let eq_bit = self.input_bits(i, 1, None)?[0];
                self.arrays.record_eq(i, n.a, n.b, idx_w, elem_w, eq_bit);
                vec![eq_bit]
            }
            op if op.as_ext().is_some() => self.ext(i)?,
            _ => self.float_node(i)?,
        })
    }

    /// Keep a projection's lowering edge only after its whole body succeeded.
    fn blast_expansion(&mut self, i: u32, body: u32) -> Result<Bits, Error> {
        if !self.expanding.insert(i) {
            return Err(Error::Contract("recursive extension expansion".into()));
        }
        let bits = self.blast(body);
        self.expanding.remove(&i);
        let bits = bits?;
        if !self.hardwire_declared {
            self.expansions.insert(i, body);
        }
        Ok(bits)
    }

    /// An extension output, through the operation's expansion when available, or via
    /// Ackermann functional-consistency and declared injectivity axioms.
    fn ext(&mut self, i: u32) -> Result<Bits, Error> {
        let n = self.cx.node(i);
        let Some((_, k)) = n.op.as_ext() else {
            return Err(Error::Unsupported("not an extension output".into()));
        };
        let key = n.ext_key();
        let changed = || Error::Contract("extension output missing or changed width".into());
        let cached = match self.lowered.get(&key) {
            Some(LoweredCall::Expanded(ids)) => {
                let &body = ids
                    .get(k)
                    .filter(|&&id| self.cx.wid(id) == n.width)
                    .ok_or_else(changed)?;
                return self.blast_expansion(i, body);
            }
            Some(LoweredCall::Abstract(outs)) => Some(
                *outs
                    .get(k)
                    .filter(|kb| kb.width().bits() == n.width)
                    .ok_or_else(changed)?,
            ),
            None => None,
        };
        let arg_ids: Vec<u32> = n.children().collect();
        let reg = self
            .cx
            .registry
            .clone()
            .ok_or_else(|| Error::Unsupported("an extension without its registry".into()))?;
        let op = reg
            .op_at(n.aux)
            .ok_or_else(|| Error::Unsupported("an extension without its operation".into()))?;
        let arg_widths: Vec<_> = arg_ids.iter().map(|&c| self.cx.width_of(c)).collect();
        let sig = if cached.is_some() {
            None
        } else {
            let sig = op.signature(&arg_widths).map_err(Error::Contract)?;
            if sig.len() > crate::ext::MAX_OUTPUTS || sig.width(k) != Some(self.cx.width_of(i)) {
                return Err(Error::Contract(format!(
                    "invalid signature for `{}`",
                    op.name()
                )));
            }
            let args: Vec<_> = arg_ids.iter().map(|&c| self.cx.handle(c)).collect();
            if let Some(ex) = op.expand(self.cx, &args) {
                let outs = ex?;
                if outs.len() != sig.len() {
                    return Err(Error::Contract(format!(
                        "`{}` expanded to {} outputs, expected {}",
                        op.name(),
                        outs.len(),
                        sig.len()
                    )));
                }
                let ids = self.cx.ids(&outs)?;
                for (j, &id) in ids.iter().enumerate() {
                    if self.cx.array_sort_of(id).is_some()
                        || sig.width(j) != Some(self.cx.width_of(id))
                    {
                        return Err(Error::Contract(format!(
                            "`{}` expansion output {j} has the wrong width",
                            op.name()
                        )));
                    }
                }
                let body = ids[k];
                if ids.len() > 1 {
                    self.lowered
                        .insert(key, LoweredCall::Expanded(ids.into_boxed_slice()));
                }
                return self.blast_expansion(i, body);
            }
            Some(sig)
        };
        let w = usize::from(n.width);
        let arg_bits: Vec<Bits> = arg_ids.iter().map(|&c| self.bits[&c].clone()).collect();
        // Hardwire any known output bits from `ExtOp::known_bits` directly to AIG constants.
        let eager = self.hardwire_declared || self.ext_calls.len() < EAGER_EXT_CALLS;
        let arg_kbs: Vec<KnownBits> = if eager || cached.is_none() {
            arg_ids
                .iter()
                .zip(&arg_bits)
                .map(|(&cid, bits)| {
                    let from_bits = extension_bits(self.cx.width_of(cid), bits);
                    if self.hardwire_declared
                        && let Ok(f) = self.cx.facts(self.cx.handle(cid))
                    {
                        from_bits.meet(&f.known()).unwrap_or(from_bits)
                    } else {
                        from_bits
                    }
                })
                .collect()
        } else {
            Vec::new()
        };
        let out_kb = if let Some(sig) = sig {
            let outs = crate::ext::run_known_bits(op, &sig, &arg_kbs).map_err(Error::Contract)?;
            let kb = outs[k];
            if outs.len() > 1 {
                self.lowered
                    .insert(key, LoweredCall::Abstract(outs.into_boxed_slice()));
            }
            kb
        } else {
            cached.expect("signature checked for uncached calls")
        };
        let out_bits = self.input_bits(i, w, Some(out_kb))?;
        // A refusal produces temporary false literals. Stage the axioms for this
        // call so none of them reach the reusable SAT search unless all succeed.
        let axioms = self.g.bounded_gates(self.max_nodes, |g| {
            let mut axioms = Vec::new();
            if !eager {
                return axioms;
            }
            for prev in &self.ext_calls {
                if prev.aux != n.aux
                    || usize::from(prev.output) != k
                    || prev.arg_bits.len() != arg_bits.len()
                    || prev
                        .arg_bits
                        .iter()
                        .zip(&arg_bits)
                        .any(|(a, b)| a.len() != b.len())
                {
                    continue;
                }
                // Compare each argument only once, for both congruence and injectivity.
                let mut equal = [aig::TRUE; crate::ext::MAX_ARGS];
                let mut same_args = aig::TRUE;
                for (j, (a, b)) in prev.arg_bits.iter().zip(&arg_bits).enumerate() {
                    equal[j] = blast::eq(g, a, b);
                    same_args = g.and(same_args, equal[j]);
                    if g.refused_gate() {
                        return axioms;
                    }
                }
                let same_out = blast::eq(g, &prev.out_bits, &out_bits);
                let cong = g.or(same_args ^ 1, same_out);
                if g.refused_gate() {
                    return axioms;
                }
                if cong != aig::TRUE {
                    axioms.push(cong);
                }
                // A fixed sibling can use its known bits only if both calls share it.
                let mut kbs = [KnownBits::unknown(Width::W1); crate::ext::MAX_ARGS];
                let kbs = &mut kbs[..arg_ids.len()];
                for (j, kb) in kbs.iter_mut().enumerate() {
                    *kb = if prev.args[j] == arg_ids[j] {
                        arg_kbs[j]
                    } else {
                        KnownBits::unknown(arg_widths[j])
                    };
                }
                for m in 0..arg_ids.len() {
                    let fixed = kbs[m];
                    kbs[m] = KnownBits::unknown(arg_widths[m]);
                    let inv = op.invertible(k as u8, m as u8, kbs);
                    kbs[m] = fixed;
                    if inv == crate::ext::Invertible::No {
                        continue;
                    }
                    let mut premise = same_out;
                    for (j, &eq) in equal[..arg_ids.len()].iter().enumerate() {
                        if j != m {
                            premise = g.and(premise, eq);
                        }
                    }
                    let inj = g.or(premise ^ 1, equal[m]);
                    if g.refused_gate() {
                        return axioms;
                    }
                    if inj != aig::TRUE {
                        axioms.push(inj);
                    }
                }
            }
            axioms
        });
        let Some(axioms) = axioms else {
            if !self.hardwire_declared {
                self.pending_inputs.insert(i, out_bits);
            }
            self.too_large = true;
            return Err(Error::Unsupported("the circuit is too large".into()));
        };
        self.ext_axioms.extend(axioms);
        self.ext_calls.push(ExtCall {
            node: i,
            aux: n.aux,
            output: k as u8,
            args: arg_ids,
            arg_bits,
            out_bits: out_bits.clone(),
        });
        Ok(out_bits)
    }

    /// Why blasting failed with `e`: [`Unknown::TooLarge`] past `max_nodes`, else the reason
    /// of an unsupported operation. Other errors are errors.
    fn unknown(&self, e: Error) -> Result<Unknown, Error> {
        match e {
            _ if self.late => Ok(Unknown::Deadline),
            _ if self.too_large => Ok(Unknown::TooLarge {
                nodes: self.g.len(),
            }),
            Error::Unsupported(why) => Ok(Unknown::Unsupported(why)),
            e => Err(e),
        }
    }
}

/// Where a SAT-solved question stands.
struct Search {
    solver: relay::Relay,
    cnf: Cnf,
    /// What the sweep cost ([`Config::sweeping`]), counted in the totals.
    swept: sweep::Work,
    ext_calls: Vec<ExtCall>,
    arrays: arrays::ArrayState,
    /// The operations that are not in the circuit, and which of them the question reads.
    records: Option<(lazy::Records, Vec<u32>)>,
    /// Retained AIG and its construction cap for the refinement of arrays and records.
    aig: Option<(Aig, usize)>,
    certificate: bool,
    uf_refinements: u32,
    arr_refinements: u32,
}

/// A question, blasted and encoded once, then decided in as many steps as its caller likes: a
/// search that ends on its limits stops where it is, keeping what it learned, and the next
/// [`solve`](Self::solve) goes on from there. Asking under 5,000 conflicts, then 15,000 more,
/// costs what asking under 20,000 once does, and answers the same.
///
/// ```
/// use bitwright::prove::{Config, Limits, Outcome, Question};
/// use bitwright::{Context, ParseOptions, Width};
///
/// let mut cx = Context::new();
/// let o = ParseOptions::width(Width::W16);
/// let p = cx.parse("x * x != 0x1234", &o)?;
/// // Without the engine's simplification first, which decides it by residues, and without
/// // evaluating all 2^16 inputs, which decides it too.
/// let cfg = Config::default()
///     .with_samples(0)
///     .with_simplify(false)
///     .with_enumeration_work(0);
/// let mut q = Question::valid(&mut cx, p, &cfg)?;
/// let mut out = q.solve(&mut cx, Limits::conflicts(10))?;
/// while let Outcome::Unknown(why) = &out {
///     assert!(why.is_budget());
///     out = q.solve(&mut cx, Limits::conflicts(10))?;
/// }
/// assert!(matches!(out, Outcome::Proved(_))); // 0x1234 is not a square mod 2^16
/// assert!(q.stats().conflicts > 0);
/// # Ok::<(), bitwright::Error>(())
/// ```
pub struct Question {
    /// The question as asked (with the constraints, as `¬(c1 ∧ …) ∨ p`), checked by evaluation.
    root: Expr,
    /// Each symbol of the question with its bits (one the circuit does not read takes its
    /// declared ones, or 0 without a declaration).
    symbols: Vec<(SymbolKey, Width, Bits)>,
    search: Option<Box<Search>>,
    outcome: Option<Outcome>,
    stats: Stats,
    /// The case stage, until the search runs out or the circuit is too large
    /// ([`Config::case_splits`]); an escalation's.
    cases: Option<Box<split::CaseStage>>,
    /// The question asked again, until the search runs out or the circuit is too large
    /// ([`Config::escalation`]).
    escalation: Option<Box<Escalation>>,
    /// Where the question may fail, and whether it does wherever that holds, as its case
    /// stage or its escalation's left it ([`Unknown::Guarded`]).
    guard: Option<(Expr, bool)>,
    /// The question by the two sides of a check no search here decides
    /// ([`Config::opaque_checks`]).
    sides: Option<Box<Sides>>,
    /// Concrete array model reconstructed alongside a refutation of an array formula.
    array_model: Option<crate::ArrayModel>,
    /// Whether another solver took over the search.
    handed_over: bool,
    /// Whether an operation the question reads was not complete in the circuit when its
    /// answer was found ([`Env::lazy`]).
    abstracted: bool,
    /// The question with complete circuits, while it may still be tried.
    complete: Option<Complete>,
    /// What that second search took, counted in the [`totals`](Self::totals).
    complete_work: [u64; 4],
    /// The goal and constraints of the form the circuit was not built from, where simplifying
    /// left the question with two.
    other: Option<(u32, Vec<u32>)>,
}

/// A second search of a question, over its complete circuit ([`Env::lazy`]), beside a long one
/// over unknown operations. A model of some circuits is a matter of deciding their inputs,
/// which facts told one candidate at a time come too late. It begins after [`COMPLETE_AFTER`]
/// and goes on by turns with the first, for a share of the work that one has done
/// ([`COMPLETE_SHARE`]): so about that is the most a question takes longer.
enum Complete {
    /// What to ask, in what configuration, and after how much work of the first search
    /// ([`COMPLETE_AFTER`]).
    Waiting(Expr, Box<Config>, Limits),
    /// The second search, and what is left to it.
    Asked(Box<Question>, Limits),
}

/// A question asked by the two sides of a check no search here decides
/// ([`Config::opaque_checks`]): the question with the check replaced by each of its values.
/// It holds where both sides do; a side that fails at an assignment fails the question where
/// the check has that side's value there; and where the common side holds, the question
/// fails exactly at the needle, where the other side does ([`Unknown::Guarded`]).
struct Sides {
    /// Where the check has the value no point read gave it (the needle).
    at_needle: Expr,
    /// The question with the check at that value.
    needle_p: Expr,
    /// The question with the check at the value every point read gave it.
    common: Question,
    /// The question at the needle (`needle_p`), asked once `common` is proved.
    needle: Question,
}

/// What a question's escalation is built of ([`Config::escalation`]).
struct Escalation {
    /// The predicate as asked.
    p: Expr,
    assumptions: Option<Assumptions>,
    cfg: Config,
    /// The engine with the semantic classes stage.
    engine: crate::engine::Engine,
    /// Residual goal, constraints, and number of caller-supplied (not lifted) constraints.
    residual: Option<(u32, Vec<u32>, usize)>,
    /// A folded predicate and its equivalent comparison with the selector still explicit.
    selected_form: Option<(u32, u32)>,
    /// Cumulative counts, including preparation, at which the primary search can escalate.
    threshold: Limits,
    /// [`Env::lazy`] of the question.
    lazy: Option<lazy::Floor>,
    /// [`Env::threads`] of the question.
    threads: Threads,
}

/// The most nodes of a question that is simplified within the whole of its configured budget.
const WHOLE_BUDGET_NODES: u32 = 1 << 10;

/// `cfg` with a simplification budget in proportion to the size of `goal`.
///
/// A question of a few hundred nodes is hard for its arithmetic, which is what the simplifier
/// is for, and the search of its circuit rarely is what takes the time. In a large one most
/// nodes are left as they are by every phase, and the whole budget is spent on looking at them
/// before the search has seen the question at all. So a large question has about one visit of
/// each phase for each node, over a base that lets a question of a few thousand nodes converge,
/// and never more than a quarter of the default budget. The work inside the passes is bounded
/// by that quarter alone: a few nodes can need most of it (a feedback register written out,
/// 5,400 nodes, folds in 10 million units at 70,000 visits).
fn sized_config(cx: &mut Context, goal: u32, cfg: &Config) -> Result<Config, Error> {
    // (A tree of so few nodes is not counted, which would leave its size for the simplifier to
    // find for nothing: a question and its negation are to spend the same.)
    if !cfg.simplify || cfg.certificate || cx.meta[goal as usize].tree <= WHOLE_BUDGET_NODES {
        return Ok(*cfg);
    }
    let goal = cx.handle(goal);
    let nodes = match cx.dag_size(&[goal], 1 << 16)? {
        crate::Bounded::Exact(n) if n <= WHOLE_BUDGET_NODES => return Ok(*cfg),
        crate::Bounded::Exact(n) | crate::Bounded::AtLeast(n) => u64::from(n),
    };
    let most = crate::engine::Budget::fuel(1 << 20);
    let visits = ((1 << 18) + 16 * nodes).min(most.node_visits);
    let budget = crate::engine::Budget::fuel(visits).with_pass_work(most.pass_work);
    Ok(cfg.with_simplify_budget(cfg.simplify_budget.min(&budget)))
}

/// Limits for recovery, not another copy of every budget for each stage.
fn recovery_config(cfg: &Config, spent: &crate::engine::Budget, left: Limits) -> Config {
    let budget = cfg.simplify_budget;
    Config {
        simplify_budget: budget
            .saturating_sub(spent)
            .saturating_add(&split::share(&budget, 16))
            .min(&budget),
        enumeration_work: cfg
            .enumeration_work
            .min(budget.pass_work.saturating_mul(64)),
        // An explicit input-width enumeration was already available on the first attempt.
        exhaustive_inputs: 0,
        // Preparation itself is expensive even when no SAT propagation is left.
        max_nodes: cfg.max_nodes / 16,
        max_conflicts: left.conflicts.min(cfg.max_conflicts),
        max_propagations: left.propagations.min(cfg.max_propagations),
        sweeping: false,
        ..*cfg
    }
}

impl core::fmt::Debug for Question {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Question")
            .field("outcome", &self.outcome)
            .field("stats", &self.stats)
            .finish_non_exhaustive()
    }
}

impl Question {
    /// Whether the 1-bit `p` is true for every value of its symbols agreeing with their
    /// declared known bits.
    pub fn valid(cx: &mut Context, p: Expr, cfg: &Config) -> Result<Question, Error> {
        Question::valid_under(cx, p, None, cfg)
    }

    /// Whether `a` and `b` (of one width) are equal for every value of their symbols agreeing
    /// with their declared known bits.
    pub fn equal(cx: &mut Context, a: Expr, b: Expr, cfg: &Config) -> Result<Question, Error> {
        let (ai, bi) = (cx.id(a)?, cx.id(b)?);
        if cx.wid(ai) != cx.wid(bi) {
            return Err(crate::WidthError::Mismatch {
                left: cx.wid(ai),
                right: cx.wid(bi),
            }
            .into());
        }
        let p = cx.c_cmp(crate::CmpOp::Eq, ai, bi)?;
        let p = cx.handle(p);
        Question::valid(cx, p, cfg)
    }

    /// Whether `p` is true wherever the constraints of `assumptions` hold. Complete original
    /// facts are retained, including partial masks, signed/unsigned
    /// intervals and unsigned strides; they remain in certificates and counterexample replay.
    /// The question is simplified (see [`Config::simplify`]), optionally sampled at the word level, then
    /// blasted, sampled (see [`Config::samples`]) and encoded here; each stage may decide it.
    pub fn valid_under(
        cx: &mut Context,
        p: Expr,
        assumptions: Option<&Assumptions>,
        cfg: &Config,
    ) -> Result<Question, Error> {
        Self::valid_under_with_pairs(cx, p, assumptions, &[], cfg)
    }

    /// Ask the original question after applying explicitly supplied, exhaustively checked
    /// finite-domain pair facts. Verification costs are separate from this query's budget.
    /// Models are replayed on the original predicate. Certificate requests retain the
    /// original bit-blast path and do not use these word-level facts.
    pub fn valid_with_pairs(
        cx: &mut Context,
        p: Expr,
        pairs: &[finite::CheckedPair],
        cfg: &Config,
    ) -> Result<Question, Error> {
        Self::valid_under_with_pairs(cx, p, None, pairs, cfg)
    }

    /// [`valid_with_pairs`](Self::valid_with_pairs) under explicit assumptions.
    pub fn valid_under_with_pairs(
        cx: &mut Context,
        p: Expr,
        assumptions: Option<&Assumptions>,
        pairs: &[finite::CheckedPair],
        cfg: &Config,
    ) -> Result<Question, Error> {
        Self::build(cx, p, assumptions, pairs, cfg, Env::process())
    }

    /// [`valid_under`](Self::valid_under), simplified by the caller's engines and not the
    /// process's: the same question, answer and statistics.
    pub fn valid_under_with(
        cx: &mut Context,
        p: Expr,
        assumptions: Option<&Assumptions>,
        cfg: &Config,
        simplifiers: &Simplifiers,
    ) -> Result<Question, Error> {
        let env = Env {
            simplifiers,
            ..Env::process()
        };
        Self::build(cx, p, assumptions, &[], cfg, env)
    }

    /// The question, built with `env`.
    pub(crate) fn build(
        cx: &mut Context,
        p: Expr,
        assumptions: Option<&Assumptions>,
        pairs: &[finite::CheckedPair],
        cfg: &Config,
        env: Env<'_>,
    ) -> Result<Question, Error> {
        let pi = cx.id(p)?;
        if cx.wid(pi) != 1 {
            return Err(crate::WidthError::Mismatch {
                left: 1,
                right: cx.wid(pi),
            }
            .into());
        }
        let (given, sized) = (cfg, sized_config(cx, pi, cfg)?);
        let cfg = &sized;
        let mut q = Question {
            root: p,
            symbols: Vec::new(),
            search: None,
            outcome: None,
            stats: Stats::default(),
            cases: None,
            escalation: None,
            guard: None,
            sides: None,
            array_model: None,
            handed_over: false,
            abstracted: false,
            complete: None,
            complete_work: [0; 4],
            other: None,
        };
        let decided = |mut q: Question, o: Outcome| {
            // A stopped walk can already have folded the last node. Check
            // the deadline before publishing any early proof or model,
            // including results from alternate simplification attempts.
            q.outcome = Some(
                if !matches!(o, Outcome::Unknown(_))
                    && env.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
                {
                    if q.stats.simplification.decided {
                        q.stats.simplification.decided = false;
                        q.stats.simplification.stopped = Some(crate::engine::Exhausted::Deadline);
                    }
                    Outcome::Unknown(Unknown::Deadline)
                } else {
                    o
                },
            );
            Ok(q)
        };
        let late = || env.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
        // Exact original constraints, including masks, signed/unsigned bounds and strides.
        let mut cons: Vec<u32> = Vec::new();
        if let Some(a) = assumptions {
            for predicate in a.predicates(cx)? {
                cons.push(cx.id(predicate)?);
            }
        }
        let external_constraints = cons.len();
        // The root checked by evaluation: `p` where the constraints hold, as `¬(c1 ∧ …) ∨ p`.
        let mut root = pi;
        for &c in &cons {
            let nc = cx.c_un(crate::UnOp::Not, c)?;
            root = cx.c_bin(crate::BinOp::Or, nc, root)?;
        }
        q.root = cx.handle(root);
        // The question simplified (not for a certificate, which must be of the question itself).
        let mut goal_node = pi;
        if !cfg.certificate {
            for pair in pairs {
                let rewritten = pair.simplify(cx, cx.handle(goal_node))?;
                goal_node = cx.id(rewritten)?;
            }
            if cx
                .const_val(goal_node)
                .is_some_and(|value| !value.is_zero())
            {
                return decided(q, Outcome::Proved(None));
            }
        }
        if let Some(d) = env.deadline
            && d.clock.now_ticks() >= d.at
        {
            return decided(q, Outcome::Unknown(Unknown::Deadline));
        }
        // Early demanded-bits exhaustive evaluation on large DAGs (`<= 65,536` nodes) whose
        // demanded input support is small (`<= early_enumeration_bits`), before expensive
        // simplification or bit-blasting.
        if !cfg.certificate
            && !env.escalated
            && cfg.enumeration_work != 0
            && (cfg.simplify || cfg.exhaustive_inputs != 0)
            && (cfg.early_enumeration_bits != 0 || cfg.exhaustive_inputs != 0)
            && let Some((outcome, evaluated, _, has_disjoint)) = sample_words::try_early_enumerate(
                cx,
                goal_node,
                &cons,
                assumptions,
                cfg,
                env.deadline,
                env.threads,
            )
        {
            q.stats.samples = q.stats.samples.saturating_add(evaluated);
            match outcome {
                Outcome::Proved(_) => return decided(q, Outcome::Proved(None)),
                Outcome::Refuted(mut model) => {
                    complete_model(cx, q.root, &mut model)?;
                    if has_disjoint {
                        if let Some(o) = q.try_refuted(cx, model)? {
                            return decided(q, o);
                        }
                    } else {
                        let o = q.refuted(cx, model)?;
                        return decided(q, o);
                    }
                }
                Outcome::Unknown(Unknown::Deadline) => {
                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                }
                Outcome::Unknown(_) => {}
            }
        }
        // Deep comparisons already have an operand-first simplification path.
        // Try the linear proof on their residual instead of walking them twice.
        if cfg.simplify
            && !cfg.certificate
            && cons.is_empty()
            && !env.escalated
            && !(cfg.escalation
                && split::prefer_terms(cx, goal_node)
                && split::word_trial_cap(cx, goal_node, cfg)?.is_some())
            && try_prove_linear_goal(cx, goal_node, cfg, &mut q.stats.simplification)?
        {
            q.stats.rewritten = true;
            return decided(q, Outcome::Proved(None));
        }
        if cfg.simplify
            && !cfg.certificate
            && !env.escalated
            && !env.in_lane_proof
            && try_prove_common_mul_factor(
                cx,
                goal_node,
                assumptions,
                cfg,
                env,
                &mut q.stats.simplification,
            )?
        {
            q.stats.rewritten = true;
            return decided(q, Outcome::Proved(None));
        }
        // Reserve at least one ordinary circuit batch. Sample the *original implication*
        // so even constraints hidden inside the predicate participate in witness validation.
        // With external premises, reserve the second batch for the scoped
        // sampler below: it numbers only the coordinates left free by those premises.
        // Exhaustive evaluation is charged to enumeration_work, independently of sampled batches.
        let mut remaining_samples = u64::from(cfg.samples);
        let mut guard_sampled = false;
        let guard_budget = if external_constraints == 0 {
            cfg.samples
        } else {
            64
        };
        if cfg.simplify
            && !cfg.certificate
            && !cfg.word_sampling
            && cfg.sample_mode == SampleMode::Random
            && cfg.samples >= 128
            && !env.escalated
            && let Some((tested, model)) = sample_words::guard_samples(cx, root, guard_budget)
        {
            q.stats.samples += tested;
            remaining_samples = remaining_samples.saturating_sub(tested);
            guard_sampled = true;
            if let Some(mut model) = model {
                // A narrow slice of a wide word can omit whole input symbols.
                complete_model(cx, q.root, &mut model)?;
                let outcome = q.refuted(cx, model)?;
                return decided(q, outcome);
            }
        }
        // Exact preimage rewriting for bit-table affine sum guards (`S(v) == K`), run BEFORE
        // `opaque::find` so solvable bit-table hashes are decided instead of reported `Opaque`.
        if cfg.affine_bits_max_bits != 0 && !env.escalated && cfg.simplify && !cfg.certificate {
            let next = crate::invert::affine_bits::rewrite_guards(
                cx,
                goal_node,
                cfg.affine_bits_max_bits,
                None,
                env.deadline,
            )?;
            if next != goal_node {
                goal_node = next;
                q.stats.rewritten = true;
                if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                    return decided(q, Outcome::Proved(None));
                }
            }
        }
        // A check no search here decides that the simplifier cannot be what undoes: one of
        // more nodes than it may visit four times over, or of `opaque::LARGE`. The question
        // is asked without it, by its two sides, before anything is spent on simplifying it.
        if cfg.opaque_checks
            && !env.escalated
            && cfg.simplify
            && !cfg.certificate
            && env.opaque != 0
            && let Some(check) = opaque::find(
                cx,
                goal_node,
                assumptions,
                (cfg.simplify_budget.node_visits / 4).clamp(1, opaque::LARGE),
                cfg.affine_bits_max_bits != 0,
                &late,
            )?
        {
            let goal = cx.handle(goal_node);
            let g = cx.handle(check.node);
            let side = |cx: &mut Context, value: bool| -> Result<Expr, Error> {
                let k = cx.bool(value)?;
                Ok(cx.substitute(&[goal], &[(g, k)])?[0])
            };
            let (common_p, needle_p) = (side(cx, check.common)?, side(cx, !check.common)?);
            let inner = Env {
                opaque: env.opaque - 1,
                after: None,
                ..env
            };
            let at_needle = match check.common {
                true => cx.un(crate::UnOp::Not, g)?,
                false => g,
            };
            let common = Question::build(cx, common_p, assumptions, &[], cfg, inner)?;
            // (A side that fails where the check has its common value fails the question; the
            // other side is then not asked.)
            match common.outcome() {
                Some(Outcome::Refuted(model)) => {
                    let o = q
                        .side_refuted(cx, model.clone())?
                        .unwrap_or(Outcome::Unknown(Unknown::Opaque));
                    q.stats = Stats {
                        opaque: true,
                        ..common.stats
                    };
                    return decided(q, o);
                }
                Some(Outcome::Unknown(Unknown::Guarded { unless, why, .. })) => {
                    let combined = cx.bin(crate::BinOp::Or, at_needle, *unless)?;
                    q.stats = Stats {
                        opaque: true,
                        ..common.stats
                    };
                    return decided(
                        q,
                        Outcome::Unknown(Unknown::Guarded {
                            unless: combined,
                            exact: false,
                            why: why.clone(),
                        }),
                    );
                }
                Some(Outcome::Unknown(u)) => {
                    q.stats = Stats {
                        opaque: true,
                        ..common.stats
                    };
                    return decided(q, Outcome::Unknown(u.clone()));
                }
                Some(Outcome::Proved(_)) | None => {}
            }
            let needle = Question::build(cx, needle_p, assumptions, &[], cfg, inner)?;
            q.sides = Some(Box::new(Sides {
                at_needle,
                needle_p,
                common,
                needle,
            }));
            q.sides_step(cx, None, env.deadline)?;
            return Ok(q);
        }
        // Comparison-directed lanes can miss an interval on a computed word, or a
        // payload under a few bit tests or tag constraints. Move one ordinary batch
        // before simplification; the final circuit still has a batch on a miss.
        if guard_sampled
            && remaining_samples > 64
            && external_constraints != 0
            && (sample_words::excludes_interval(cx, pi)
                || cons.len() <= 4
                    && cons.iter().all(|&i| {
                        let n = cx.node(i);
                        let n = if n.op == OpCode::Not { cx.node(n.a) } else { n };
                        if n.op == OpCode::Extract && n.width == 1 {
                            return true;
                        }
                        if matches!(
                            n.op,
                            OpCode::Eq
                                | OpCode::Ne
                                | OpCode::Ult
                                | OpCode::Ule
                                | OpCode::Slt
                                | OpCode::Sle
                        ) {
                            let is_sym_or_slice = |id: u32| {
                                let m = cx.node(id);
                                m.op == OpCode::Sym
                                    || (m.op == OpCode::Extract && cx.node(m.a).op == OpCode::Sym)
                            };
                            return (is_sym_or_slice(n.a) && cx.node(n.b).op == OpCode::Const)
                                || (is_sym_or_slice(n.b) && cx.node(n.a).op == OpCode::Const);
                        }
                        false
                    }))
            && let Some(trial) =
                sample_words::try_sample(cx, pi, &cons, assumptions, &cfg.with_samples(64))
        {
            q.stats.samples += trial.samples;
            remaining_samples = remaining_samples.saturating_sub(trial.samples);
            if let Some(mut model) = trial.model {
                complete_model(cx, q.root, &mut model)?;
                let outcome = q.refuted(cx, model)?;
                return decided(q, outcome);
            }
        }
        let mut joint_fallback: Option<u32> = None;
        let mut owned_assumptions: Option<Assumptions> = None;
        let mut selected_form = None;
        if cfg.simplify && !cfg.certificate {
            let mut allowance = crate::engine::Allowance::new(cfg.simplify_budget);
            allowance.spend(&q.stats.simplification.spent);
            if !env.escalated
                && assumptions.is_none_or(Assumptions::is_empty)
                && pairs.is_empty()
                && !env.in_lane_proof
            {
                let folded = word::constant(cx, goal_node, cfg, &mut allowance, env.deadline)?;
                q.stats.simplification.spent = allowance.spent();
                if env.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                    q.stats.simplification.stopped = Some(crate::engine::Exhausted::Deadline);
                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                }
                // Refutations still need a model checked on q.root.
                if folded == Some(true) {
                    q.stats.rewritten = true;
                    q.stats.simplification.ran = true;
                    q.stats.simplification.decided = true;
                    return decided(q, Outcome::Proved(None));
                }
            }
            let engine = (env.simplifiers).engine_of(cfg.strict, cfg.proved_words, env.escalated);
            if cfg.respell && !env.escalated {
                let next = respelled::before_simplification(
                    cx,
                    goal_node,
                    assumptions,
                    &[],
                    cfg,
                    engine,
                    &mut allowance,
                    env.deadline,
                )?;
                if next != goal_node {
                    goal_node = next;
                    q.stats.rewritten = true;
                    if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                        q.stats.simplification = Simplification {
                            ran: true,
                            spent: allowance.spent(),
                            stopped: None,
                            decided: true,
                        };
                        return decided(q, Outcome::Proved(None));
                    }
                }
            }
            // One batch of samples of the question as asked before any simplification: one
            // that fails at random points is refuted for the cost of evaluating it.
            if env.escalated
                && cfg.sample_mode == SampleMode::Random
                && !cfg.word_sampling
                && remaining_samples >= 64
                && let Some(trial) = sample_words::try_sample(
                    cx,
                    pi,
                    &cons,
                    assumptions,
                    &Config {
                        samples: 64,
                        ..*cfg
                    },
                )
            {
                q.stats.samples += trial.samples;
                remaining_samples = remaining_samples.saturating_sub(trial.samples);
                if let Some(mut model) = trial.model {
                    complete_model(cx, q.root, &mut model)?;
                    let outcome = q.refuted(cx, model)?;
                    return decided(q, outcome);
                }
            }
            if !env.escalated
                && (cfg.simplify_budget.node_visits >= 65_536
                    || (cfg.simplify_budget.node_visits >= 16_384
                        && cx.node(goal_node).op == OpCode::Eq))
            {
                let mut roots_handles = Vec::with_capacity(1 + cons.len());
                roots_handles.push(cx.handle(goal_node));
                for &c in &cons {
                    roots_handles.push(cx.handle(c));
                }
                let (max_dag, max_nodes, max_conflicts, max_props) =
                    if cfg.simplify_budget.node_visits >= 262_144 || !cons.is_empty() {
                        (1_536u32, 32_768usize, 512u64, 32_768u64)
                    } else {
                        (1_024u32, 16_384usize, 256u64, 8_192u64)
                    };
                if matches!(
                    cx.dag_size(&roots_handles, max_dag)?,
                    crate::expr::Bounded::Exact(n) if n >= 128 && n <= max_dag
                ) {
                    match try_bounded_sat_probe(
                        cx,
                        goal_node,
                        &cons,
                        cfg,
                        env.deadline,
                        true,
                        cfg.max_nodes.min(max_nodes),
                        cfg.max_conflicts.min(max_conflicts),
                        cfg.max_propagations.min(max_props),
                        true,
                        false,
                    )? {
                        Some(ProbeOutcome::Proved) => {
                            return decided(q, Outcome::Proved(None));
                        }
                        Some(ProbeOutcome::Refuted(mut model)) => {
                            complete_model(cx, q.root, &mut model)?;
                            if let Some(outcome) = q.try_refuted(cx, model)? {
                                return decided(q, outcome);
                            }
                        }
                        // (Simplification comes next: the circuit built after it is another.)
                        Some(ProbeOutcome::Undecided(_)) | None => {}
                    }
                    if late() {
                        return decided(q, Outcome::Unknown(Unknown::Deadline));
                    }
                }
            }
            // A lone expensive word compared to a literal can normalize better before
            // guard lifting. Keep the predicate-first order for compound sibling checks.
            // This is primary preparation in either escalation mode, on the same allowance.
            let mut units = if env.escalated {
                None
            } else {
                Some(extract_counterexample_conjuncts(cx, goal_node, 128)?)
            };
            let guarded_word = units
                .as_deref()
                .filter(|_| assumptions.is_none() && split::prefer_terms(cx, goal_node))
                .and_then(|u| lone_guarded_word(cx, u));
            if env.escalated || guarded_word == Some(GuardedWord::OperandFirst) {
                let run = crate::engine::Run::default()
                    .with_per_call(split::half(&cfg.simplify_budget))
                    .with_allowance(&mut allowance);
                let run = match assumptions {
                    Some(a) => run.with_assumptions(a),
                    None => run,
                };
                let run = match env.deadline {
                    Some(d) => run.with_deadline(d),
                    None => run,
                };
                let next = split::simplify_terms(cx, engine, goal_node, run, false)?;
                if next != goal_node {
                    goal_node = next;
                    units = None;
                }
                if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                    q.stats.simplification = Simplification {
                        ran: true,
                        spent: allowance.spent(),
                        stopped: None,
                        decided: true,
                    };
                    return decided(q, Outcome::Proved(None));
                }
            }

            // Decompose top-level negated conjunctions `~(c1 & ... & ck)` and disjunctions
            // `d1 | ... | dk` into counterexample conjuncts `u1 & ... & uk` (`!goal <=> /\ ui`).
            // Lifting simple guard conjuncts (`#sym == K`, `trunc<1>(#sym)`, constant bounds)
            // into a scoped `Assumptions` overlay lets `Engine` specialize heavy sibling
            // subgraphs (such as multi-round hashes or subset-sum guards) in one pass while
            // retaining every guard in `cons` as a level-0 unit clause for sampling and SAT.
            let mut initial_units = match units {
                Some(units) => units,
                None => extract_counterexample_conjuncts(cx, goal_node, 128)?,
            };
            if word::conflict(
                cx,
                cx.meta[root as usize].ops | cx.meta[goal_node as usize].ops,
                &initial_units,
                &cons[..external_constraints],
                &mut allowance,
            )
            .is_some()
            {
                // Earlier preparation may have returned the original goal
                // on a deadline. Do not cache a decision past that stop.
                let expired = env.deadline.is_some_and(|d| d.clock.now_ticks() >= d.at);
                q.stats.simplification = Simplification {
                    ran: true,
                    spent: allowance.spent(),
                    stopped: expired.then_some(crate::engine::Exhausted::Deadline),
                    decided: !expired,
                };
                if expired {
                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                }
                return decided(q, Outcome::Proved(None));
            }
            if let Some(scope) = assumptions {
                let before = initial_units.len();
                if !split::prune_congruent(cx, scope, &mut initial_units, &mut allowance) {
                    q.stats.simplification = Simplification {
                        ran: true,
                        spent: allowance.spent(),
                        stopped: None,
                        decided: true,
                    };
                    return decided(q, Outcome::Proved(None));
                }
                if initial_units.len() != before {
                    // All removed units hold under the original constraints in cons.
                    // Even when nothing remains, SAT must still find a model of cons.
                    let mut bad = cx.mk_const_u64(1, 1)?;
                    for &unit in &initial_units {
                        bad = cx.c_bin(crate::BinOp::And, bad, unit)?;
                    }
                    goal_node = cx.c_un(crate::UnOp::Not, bad)?;
                }
            }
            let mut handled_by_clause_lift = false;
            if initial_units.len() >= 2 {
                let mut deduped = Vec::with_capacity(initial_units.len());
                let mut contradicted = false;
                for u in initial_units {
                    if let Some(cv) = cx.const_val(u) {
                        if cv.is_zero() {
                            contradicted = true;
                            break;
                        }
                        continue;
                    }
                    if deduped
                        .iter()
                        .any(|&prev| cx.are_bitwise_complements(prev, u))
                    {
                        contradicted = true;
                        break;
                    }
                    if !deduped.contains(&u) {
                        deduped.push(u);
                    }
                }
                if contradicted {
                    q.stats.simplification = Simplification {
                        ran: true,
                        spent: allowance.spent(),
                        stopped: None,
                        decided: true,
                    };
                    return decided(q, Outcome::Proved(None));
                }
                if cfg.respell && !env.escalated && deduped.len() >= 2 && deduped.len() <= 16 {
                    let mut changed_units = false;
                    let mut shared_proofs = respelled::MAX_PROOFS;
                    let mut extras = Vec::with_capacity(deduped.len().saturating_sub(1));
                    for idx in 0..deduped.len() {
                        if shared_proofs == 0 {
                            break;
                        }
                        extras.clear();
                        for (j, &u) in deduped.iter().enumerate() {
                            if j != idx {
                                extras.push((u, true));
                            }
                        }
                        let next = respelled::before_simplification_with_budget(
                            cx,
                            deduped[idx],
                            assumptions,
                            &extras,
                            cfg,
                            engine,
                            &mut allowance,
                            env.deadline,
                            &mut shared_proofs,
                        )?;
                        if next != deduped[idx] {
                            deduped[idx] = next;
                            changed_units = true;
                            if cx.const_val(next).is_some_and(|v| v.is_zero()) {
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: None,
                                    decided: true,
                                };
                                return decided(q, Outcome::Proved(None));
                            }
                        }
                    }
                    if changed_units {
                        q.stats.rewritten = true;
                        let mut bad = cx.mk_const_u64(1, 1)?;
                        for &unit in &deduped {
                            bad = cx.c_bin(crate::BinOp::And, bad, unit)?;
                        }
                        goal_node = cx.c_un(crate::UnOp::Not, bad)?;
                        if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                            q.stats.simplification = Simplification {
                                ran: true,
                                spent: allowance.spent(),
                                stopped: None,
                                decided: true,
                            };
                            return decided(q, Outcome::Proved(None));
                        }
                    }
                }
                let mut guard_idxs: Vec<usize> = (0..deduped.len())
                    .filter(|&idx| is_liftable_guard(cx, deduped[idx]))
                    .collect();
                guard_idxs.sort_by_key(|&idx| (cx.meta[deduped[idx] as usize].tree, idx));
                if guard_idxs.len() > 48 {
                    guard_idxs.truncate(48);
                }
                if !guard_idxs.is_empty() {
                    handled_by_clause_lift = true;
                    // Keep at least one conjunct outside `f_units` when all conjuncts matched
                    // `is_liftable_guard`, unless `Assumptions` itself detects infeasibility.
                    let mut in_f = vec![false; deduped.len()];
                    for &idx in &guard_idxs {
                        in_f[idx] = true;
                    }
                    let mut check_all_f = assumptions.cloned().unwrap_or_default();
                    for &idx in &guard_idxs {
                        check_all_f.assume_true(cx, cx.handle(deduped[idx]))?;
                        if check_all_f.is_infeasible() {
                            q.stats.simplification = Simplification {
                                ran: true,
                                spent: allowance.spent(),
                                stopped: None,
                                decided: true,
                            };
                            return decided(q, Outcome::Proved(None));
                        }
                    }
                    if in_f.iter().all(|&b| b)
                        && let Some(&drop_idx) = guard_idxs.last()
                    {
                        in_f[drop_idx] = false;
                    }
                    let mut f_units: Vec<u32> = (0..deduped.len())
                        .filter(|&i| in_f[i])
                        .map(|i| deduped[i])
                        .collect();
                    let mut r_units: Vec<u32> = (0..deduped.len())
                        .filter(|&i| !in_f[i])
                        .map(|i| deduped[i])
                        .collect();

                    // Use the original equality classes before normalizing their units.
                    // If we removed a holdout from the scope above, check_all_f contains
                    // that holdout too: its consequences are not available here.
                    if guard_idxs.len() == f_units.len()
                        && !split::prune_congruent(cx, &check_all_f, &mut r_units, &mut allowance)
                    {
                        q.stats.simplification = Simplification {
                            ran: true,
                            spent: allowance.spent(),
                            stopped: None,
                            decided: true,
                        };
                        return decided(q, Outcome::Proved(None));
                    }

                    // Simplify lifted small guards in `f_units` as a single conjunction under
                    // external `assumptions` only (without spending MBA solver calls) before
                    // seeding `eff`, so declared-bit / constant facts fold away trivial guards.
                    if !f_units.is_empty() {
                        // Specialize non-equality guards under equality guards in `f_units`
                        // (without rewriting the equality guards themselves) so bitmask
                        // equalities like `(x & 17) == 1` fold dependent shift/bit guards
                        // before seeding `eff`.
                        let eq_guards: Vec<u32> = f_units
                            .iter()
                            .copied()
                            .filter(|&u| cx.node(u).op == OpCode::Eq)
                            .collect();
                        if !eq_guards.is_empty() {
                            let base_assump = assumptions.cloned().unwrap_or_default();
                            for u in &mut f_units {
                                if cx.node(*u).op != OpCode::Eq
                                    && let Some(spec) =
                                        crate::engine::pass::context::specialize_under_guards(
                                            cx,
                                            *u,
                                            &eq_guards,
                                            &base_assump,
                                        )?
                                {
                                    *u = spec;
                                }
                            }
                        }
                        let mut f_conj = f_units[0];
                        for &u in &f_units[1..] {
                            f_conj = cx.c_bin(crate::BinOp::And, f_conj, u)?;
                        }
                        let f_budget = crate::engine::Budget::fuel(2048).min(&cfg.simplify_budget);
                        let run = crate::engine::Run::default()
                            .with_per_call(f_budget)
                            .with_allowance(&mut allowance);
                        let run = match assumptions {
                            Some(a) => run.with_assumptions(a),
                            None => run,
                        };
                        let run = match env.deadline {
                            Some(d) => run.with_deadline(d),
                            None => run,
                        };
                        let f_ro = env
                            .simplifiers
                            .fast_fold()
                            .run(cx, &[cx.handle(f_conj)], run)?
                            .roots[0];
                        if f_ro.end
                            == crate::engine::End::BudgetTerminated(
                                crate::engine::Exhausted::Deadline,
                            )
                        {
                            q.stats.simplification = Simplification {
                                ran: true,
                                spent: allowance.spent(),
                                stopped: Some(crate::engine::Exhausted::Deadline),
                                decided: false,
                            };
                            return decided(q, Outcome::Unknown(Unknown::Deadline));
                        }
                        let f_id = cx.id(f_ro.expr)?;
                        let mut next_f = Vec::with_capacity(f_units.len());
                        let mut f_stack = vec![f_id];
                        while let Some(cur) = f_stack.pop() {
                            if cx.node(cur).op == OpCode::And && next_f.len() < 64 {
                                let cn = cx.node(cur);
                                f_stack.push(cn.b);
                                f_stack.push(cn.a);
                                continue;
                            }
                            if let Some(cv) = cx.const_val(cur) {
                                if cv.is_zero() {
                                    q.stats.simplification = Simplification {
                                        ran: true,
                                        spent: allowance.spent(),
                                        stopped: None,
                                        decided: true,
                                    };
                                    return decided(q, Outcome::Proved(None));
                                }
                                continue;
                            }
                            if !next_f.contains(&cur) {
                                next_f.push(cur);
                            }
                        }
                        f_units = next_f;
                    }

                    let mut eff = assumptions.cloned().unwrap_or_default();
                    for &f in &f_units {
                        eff.assume_true(cx, cx.handle(f))?;
                        if eff.is_infeasible() {
                            q.stats.simplification = Simplification {
                                ran: true,
                                spent: allowance.spent(),
                                stopped: None,
                                decided: true,
                            };
                            return decided(q, Outcome::Proved(None));
                        }
                    }

                    // Simplify the remaining counterexample conjuncts as ONE single negated
                    // conjunction `~(r_1 & ... & r_k)` under `eff` so `Engine` owns shared
                    // sub-DAGs without multi-root `Others` pinning and traverses them once.
                    let mut last_end = crate::engine::End::Completed;
                    let mut r_goal_opt: Option<u32> = None;
                    if !r_units.is_empty() {
                        let mut r_conj = r_units[0];
                        for &u in &r_units[1..] {
                            r_conj = cx.c_bin(crate::BinOp::And, r_conj, u)?;
                        }
                        // Push lifted guard bit-mask / relational facts (and symbol bit-facts from
                        // `eff`) structurally into `r_conj` before simplification, so partial
                        // bitmask equalities like `(trunc<8>(x) & 17) == 16` pin bits directly in
                        // `r_conj` for local folding and opaque-sweep sampling.
                        if let Some(spec) = crate::engine::pass::context::specialize_under_guards(
                            cx, r_conj, &f_units, &eff,
                        )? {
                            if cx.const_val(spec).is_some_and(|v| v.is_zero()) {
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: None,
                                    decided: true,
                                };
                                return decided(q, Outcome::Proved(None));
                            }
                            r_conj = spec;
                        }
                        let mut s = cx.c_un(crate::UnOp::Not, r_conj)?;
                        // Collapse `(x & !m) | v` masks, constant shifts, and trivial selects
                        // BEFORE `opaque_sweep`/`Phase::Mba` without rewriting range comparisons.
                        {
                            let fold_budget =
                                crate::engine::Budget::fuel(4096).min(&cfg.simplify_budget);
                            let fold_run = crate::engine::Run::default()
                                .with_per_call(fold_budget)
                                .with_allowance(&mut allowance)
                                .with_assumptions(&eff);
                            let fold_run = match env.deadline {
                                Some(d) => fold_run.with_deadline(d),
                                None => fold_run,
                            };
                            let fold_ro = env
                                .simplifiers
                                .mask_fold()
                                .run(cx, &[cx.handle(s)], fold_run)?
                                .roots[0];
                            if fold_ro.end
                                == crate::engine::End::BudgetTerminated(
                                    crate::engine::Exhausted::Deadline,
                                )
                            {
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: Some(crate::engine::Exhausted::Deadline),
                                    decided: false,
                                };
                                return decided(q, Outcome::Unknown(Unknown::Deadline));
                            }
                            s = cx.id(fold_ro.expr)?;
                            if let Some(cv) = cx.const_val(s)
                                && !cv.is_zero()
                            {
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: None,
                                    decided: true,
                                };
                                return decided(q, Outcome::Proved(None));
                            }
                        }
                        if cx.const_val(s).is_none() {
                            for pass_round in 0..3u8 {
                                let prev = s;
                                let run = crate::engine::Run::default()
                                    .with_per_call(cfg.simplify_budget)
                                    .with_allowance(&mut allowance)
                                    .with_assumptions(&eff);
                                let run = match env.deadline {
                                    Some(d) => run.with_deadline(d),
                                    None => run,
                                };
                                let ro = engine.run(cx, &[cx.handle(s)], run)?.roots[0];
                                s = cx.id(ro.expr)?;
                                last_end = ro.end;
                                if last_end
                                    == crate::engine::End::BudgetTerminated(
                                        crate::engine::Exhausted::Deadline,
                                    )
                                {
                                    q.stats.simplification = Simplification {
                                        ran: true,
                                        spent: allowance.spent(),
                                        stopped: Some(crate::engine::Exhausted::Deadline),
                                        decided: false,
                                    };
                                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                                }
                                if let Some(cv) = cx.const_val(s) {
                                    if !cv.is_zero() {
                                        q.stats.simplification = Simplification {
                                            ran: true,
                                            spent: allowance.spent(),
                                            stopped: None,
                                            decided: true,
                                        };
                                        return decided(q, Outcome::Proved(None));
                                    }
                                    // `s == 0`: `r_conj` simplified to `true` under `eff`, so only
                                    // `f_units` remain in the counterexample conjunction.
                                    break;
                                }
                                let hit_mba_cap = matches!(
                                    last_end,
                                    crate::engine::End::BudgetTerminated(
                                        crate::engine::Exhausted::MbaSteps
                                            | crate::engine::Exhausted::MbaCalls
                                    )
                                );
                                if s == prev || !hit_mba_cap || pass_round == 2 {
                                    break;
                                }
                            }
                        }
                        if cx.const_val(s).is_none() {
                            r_goal_opt = Some(s);
                        }
                    }

                    // Re-extract any conjuncts from `r_goal_opt` to expose unit constraints and
                    // check pairwise complements with `f_units`.
                    let mut all_units = f_units;
                    let mut held: IdSet<u32> = all_units.iter().copied().collect();
                    // Before the first unit, which would otherwise count the work anew if a
                    // symbol was declared since the assumptions were made.
                    eff.refresh(cx)?;
                    let lifted = eff.propagation_work();
                    if let Some(s) = r_goal_opt {
                        let mut flat_stack = extract_counterexample_conjuncts(cx, s, 128)?;
                        flat_stack.reverse();
                        while let Some(cur) = flat_stack.pop() {
                            if cx.node(cur).op == OpCode::And && all_units.len() < MAX_UNITS {
                                let cn = cx.node(cur);
                                flat_stack.push(cn.b);
                                flat_stack.push(cn.a);
                                continue;
                            }
                            if let Some(cv) = cx.const_val(cur) {
                                if cv.is_zero() {
                                    q.stats.simplification = Simplification {
                                        ran: true,
                                        spent: allowance.spent(),
                                        stopped: None,
                                        decided: true,
                                    };
                                    return decided(q, Outcome::Proved(None));
                                }
                                continue;
                            }
                            if held.contains(&cur) {
                                continue;
                            }
                            // A long conjunction has a unit for every assertion: its
                            // negation is looked up, and the spellings only a comparison of
                            // two units sees are looked for among the first.
                            let negated = cx.c_un(crate::UnOp::Not, cur)?;
                            if held.contains(&negated)
                                || (all_units.iter().take(MAX_UNITS))
                                    .any(|&prev| cx.are_bitwise_complements(prev, cur))
                            {
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: None,
                                    decided: true,
                                };
                                return decided(q, Outcome::Proved(None));
                            }
                            if eff.propagation_work() - lifted < MAX_UNIT_WORK
                                && is_liftable_guard(cx, cur)
                            {
                                eff.assume_true(cx, cx.handle(cur))?;
                                if eff.is_infeasible() {
                                    q.stats.simplification = Simplification {
                                        ran: true,
                                        spent: allowance.spent(),
                                        stopped: None,
                                        decided: true,
                                    };
                                    return decided(q, Outcome::Proved(None));
                                }
                            }
                            held.insert(cur);
                            all_units.push(cur);
                        }
                    }

                    q.stats.simplification = Simplification {
                        ran: true,
                        spent: allowance.spent(),
                        stopped: match last_end {
                            crate::engine::End::BudgetTerminated(why) => Some(why),
                            _ => None,
                        },
                        decided: false,
                    };
                    if let Some(last_u) = all_units.pop() {
                        let given: IdSet<u32> = cons.iter().copied().collect();
                        cons.extend(all_units.into_iter().filter(|u| !given.contains(u)));
                        goal_node = cx.c_un(crate::UnOp::Not, last_u)?;
                    } else {
                        // Every conjunct simplified to `true`, so `!goal` reduces to `cons`.
                        goal_node = cx.mk_const_u64(1, 0)?;
                    }
                    owned_assumptions = Some(eff);
                    let can_run_mixer = last_end == crate::engine::End::Completed
                        || matches!(
                            last_end,
                            crate::engine::End::BudgetTerminated(
                                crate::engine::Exhausted::MbaSteps
                                    | crate::engine::Exhausted::MbaCalls
                            )
                        );
                    if can_run_mixer
                        && (mixer::may_contain_mixer(cx, goal_node)
                            || cons.iter().any(|&c| mixer::may_contain_mixer(cx, c)))
                    {
                        let mut bad = cx.c_un(crate::UnOp::Not, goal_node)?;
                        for &c in &cons {
                            bad = cx.c_bin(crate::BinOp::And, bad, c)?;
                        }
                        let joint_imp = cx.c_un(crate::UnOp::Not, bad)?;
                        let domain_fuel = cfg
                            .simplify_budget
                            .pass_work
                            .saturating_sub(allowance.spent().pass_work)
                            .min(1 << 20);
                        let after = mixer::simplify_predicate_on(
                            cx,
                            cx.handle(joint_imp),
                            assumptions,
                            domain_fuel,
                            env.threads,
                        )?;
                        let after_id = cx.id(after)?;
                        if cx.const_val(after_id).is_some_and(|v| !v.is_zero()) {
                            q.stats.rewritten = true;
                            q.stats.simplification.decided = true;
                            q.stats.simplification.stopped = None;
                            return decided(q, Outcome::Proved(None));
                        }
                    }
                }
            }

            // One capped alternative, either before or after the predicate, never both.
            // A miss spends none of the predicate pass's allowance.
            let word_trial = |cx: &mut Context, base, predicate| -> Result<_, Error> {
                let budget = cfg.simplify_budget.min(&crate::engine::Budget::fuel(16384));
                let mut credit = crate::engine::Allowance::new(budget);
                let resume = base != pi;
                let run = crate::engine::Run {
                    per_call: if resume { budget } else { split::half(&budget) },
                    allowance: Some(&mut credit),
                    assumptions,
                    deadline: env.deadline,
                    ..Default::default()
                };
                let mut alt = split::simplify_terms(cx, engine, base, run, true)?;
                let result = if !cx.is_const(alt) && (resume || alt != pi && alt != predicate) {
                    let run = crate::engine::Run {
                        per_call: budget,
                        allowance: Some(&mut credit),
                        assumptions,
                        deadline: env.deadline,
                        ..Default::default()
                    };
                    let out = simplify_goal(cx, alt, engine, run)?;
                    alt = cx.id(out.expr)?;
                    Some(out)
                } else {
                    None
                };
                Ok((alt, credit.spent(), result))
            };
            let mut early_word = None;
            let mut primary_end = None;
            if !handled_by_clause_lift {
                // On large goals with bit-slice / select guards, run a fast non-MBA structural
                // fold BEFORE `word_trial` and the full simplifier so coalesced bit-slice
                // equalities (e.g. `#x == K` from disjoint `extract` checks) are exposed to
                // guard-directed sampling before spending MBA budget on a refutable DAG.
                {
                    let ops = cx.meta[goal_node as usize].ops;
                    let has_guard_ops = ops
                        & ((1u128 << (OpCode::Extract as u32))
                            | (1u128 << (OpCode::Select as u32)))
                        != 0;
                    if has_guard_ops
                        && cfg.simplify_budget.node_visits >= 65536
                        && !matches!(
                            cx.dag_size_ids(&[goal_node], 256, &mut || Ok::<(), Error>(()))?,
                            crate::expr::Bounded::Exact(_)
                        )
                    {
                        let fold_budget =
                            crate::engine::Budget::fuel(8192).min(&cfg.simplify_budget);
                        let fold_run = crate::engine::Run::default()
                            .with_per_call(fold_budget)
                            .with_allowance(&mut allowance);
                        let fold_run = match assumptions {
                            Some(a) => fold_run.with_assumptions(a),
                            None => fold_run,
                        };
                        let fold_run = match env.deadline {
                            Some(d) => fold_run.with_deadline(d),
                            None => fold_run,
                        };
                        let fold_ro = env
                            .simplifiers
                            .fast_fold()
                            .run(cx, &[cx.handle(goal_node)], fold_run)?
                            .roots[0];
                        if fold_ro.end
                            == crate::engine::End::BudgetTerminated(
                                crate::engine::Exhausted::Deadline,
                            )
                        {
                            q.stats.simplification = Simplification {
                                ran: true,
                                spent: allowance.spent(),
                                stopped: Some(crate::engine::Exhausted::Deadline),
                                decided: false,
                            };
                            return decided(q, Outcome::Unknown(Unknown::Deadline));
                        }
                        let folded = cx.id(fold_ro.expr)?;
                        if folded != goal_node {
                            if cx.const_val(folded).is_some_and(|v| !v.is_zero()) {
                                q.stats.rewritten = true;
                                q.stats.simplification = Simplification {
                                    ran: true,
                                    spent: allowance.spent(),
                                    stopped: None,
                                    decided: true,
                                };
                                return decided(q, Outcome::Proved(None));
                            }
                            if !cfg.word_sampling
                                && cfg.sample_mode == SampleMode::Random
                                && cfg.samples >= 64
                            {
                                let mut folded_root = folded;
                                if !cons.is_empty() {
                                    let mut bad = cx.c_un(crate::UnOp::Not, folded)?;
                                    for &c in &cons {
                                        bad = cx.c_bin(crate::BinOp::And, bad, c)?;
                                    }
                                    folded_root = cx.c_un(crate::UnOp::Not, bad)?;
                                }
                                if let Some((tested, model)) =
                                    sample_words::guard_samples(cx, folded_root, 64)
                                {
                                    q.stats.samples += tested;
                                    remaining_samples = remaining_samples.saturating_sub(tested);
                                    if let Some(mut model) = model {
                                        complete_model(cx, q.root, &mut model)?;
                                        if let Some(outcome) = q.try_refuted(cx, model)? {
                                            q.stats.simplification = Simplification {
                                                ran: true,
                                                spent: allowance.spent(),
                                                stopped: None,
                                                decided: false,
                                            };
                                            return decided(q, outcome);
                                        }
                                    }
                                }
                            }
                            let old_sz = cx
                                .dag_size_ids(&[goal_node], 1 << 16, &mut || Ok::<(), Error>(()))?;
                            let new_sz =
                                cx.dag_size_ids(&[folded], 1 << 16, &mut || Ok::<(), Error>(()))?;
                            if let (crate::expr::Bounded::Exact(o), crate::expr::Bounded::Exact(n)) =
                                (old_sz, new_sz)
                                && n < o
                            {
                                goal_node = folded;
                                q.stats.rewritten = true;
                            }
                        }
                    }
                }
                let mut prepared = None;
                if !env.escalated
                    && cfg.escalation
                    && goal_node == pi
                    && split::prefer_terms(cx, pi)
                    && let Some(cap) = split::word_trial_cap(cx, pi, cfg)?
                {
                    use crate::engine::{End, Exhausted};
                    let (mut alt, spent, mut result) = word_trial(cx, pi, pi)?;
                    // Even when the trial stopped, a selected literal comparison can
                    // already be exactly its guard (or one guarded comparison). Keep
                    // the actual stop and apply that identity, not another traversal.
                    let selected = if let Some(out) = result.as_mut()
                        && matches!(
                            out.end,
                            End::BudgetTerminated(
                                Exhausted::MbaSteps | Exhausted::MbaCalls | Exhausted::PassWork
                            )
                        )
                        && let Some(s) = split::selected_comparison(cx, alt)?
                    {
                        selected_form = Some((s, alt));
                        alt = s;
                        out.expr = cx.handle(s);
                        out.changed = true;
                        true
                    } else {
                        false
                    };
                    if cx.const_val(alt).is_some_and(|v| !v.is_zero()) {
                        q.stats.simplification = Simplification {
                            ran: true,
                            spent: allowance.spent().saturating_add(&spent),
                            stopped: None,
                            decided: true,
                        };
                        return decided(q, Outcome::Proved(None));
                    }
                    // A completed comparison on the reduced word is already a predicate
                    // pass under the caller's assumptions. A small ordering test exposed
                    // by MBA also keeps its predicate result, including the stop reason.
                    let end = result.map(|out| out.end);
                    if alt != pi
                        && (selected
                            || if cap != 0 {
                                matches!(
                                    cx.dag_size(&[cx.handle(alt)], cap)?,
                                    crate::Bounded::Exact(_)
                                )
                            } else {
                                match end {
                                    Some(End::Completed) => {
                                        split::more_than_halved(cx, pi, alt, 2048)?
                                    }
                                    Some(End::BudgetTerminated(
                                        Exhausted::MbaSteps | Exhausted::MbaCalls,
                                    )) => split::reduced_ordering(cx, pi, alt)?,
                                    _ => false,
                                }
                            })
                    {
                        goal_node = alt;
                        // The large-goal route retains its full predicate pass on a miss.
                        if selected || cap == 0 || end == Some(End::Completed) {
                            prepared = result;
                        }
                    }
                    early_word = Some((alt, spent));
                }
                let first_budget = if !cons.is_empty() && cfg.simplify_budget.node_visits >= 65536 {
                    let b = cfg.simplify_budget;
                    crate::engine::Budget {
                        node_visits: (b.node_visits / 2).max(1),
                        candidates: (b.candidates / 2).max(1),
                        match_steps: (b.match_steps / 2).max(1),
                        rewrites: (b.rewrites / 2).max(1),
                        new_nodes: (b.new_nodes / 2).max(1),
                        fact_work: (b.fact_work / 2).max(1),
                        pass_work: (b.pass_work / 2).max(1),
                        mba_calls: (b.mba_calls / 2).max(1),
                        mba_steps: (b.mba_steps / 2).max(1),
                        eqsat_nodes: (b.eqsat_nodes / 2).max(1),
                        eqsat_work: (b.eqsat_work / 2).max(1),
                    }
                } else {
                    cfg.simplify_budget
                };
                let run = crate::engine::Run::default()
                    .with_per_call(first_budget)
                    .with_allowance(&mut allowance);
                let run = match assumptions {
                    Some(a) => run.with_assumptions(a),
                    None => run,
                };
                let run = match env.deadline {
                    Some(d) => run.with_deadline(d),
                    None => run,
                };
                let mut out = match prepared {
                    Some(out) => out,
                    None => simplify_goal(cx, goal_node, engine, run)?,
                };
                let mut s = cx.id(out.expr)?;
                let mut proved = cx.const_val(s).is_some_and(|v| !v.is_zero());
                // When MBA solver calls/steps stop round 0 early while the cheap algebraic passes
                // still have budget, give `s` follow-up pass(es) within the same allowance so
                // sweep/linear/compares/poly/linear_mba can finish simplifying what was exposed.
                if !proved
                    && s != goal_node
                    && matches!(
                        out.end,
                        crate::engine::End::BudgetTerminated(
                            crate::engine::Exhausted::MbaSteps | crate::engine::Exhausted::MbaCalls
                        )
                    )
                {
                    for _ in 0..2 {
                        let prev = s;
                        let run = crate::engine::Run::default()
                            .with_per_call(cfg.simplify_budget)
                            .with_allowance(&mut allowance);
                        let run = match env.deadline {
                            Some(d) => run.with_deadline(d),
                            None => run,
                        };
                        let run = match assumptions {
                            Some(a) => run.with_assumptions(a),
                            None => run,
                        };
                        let next = engine.run(cx, &[cx.handle(s)], run)?.roots[0];
                        s = cx.id(next.expr)?;
                        if cx.const_val(s).is_some_and(|v| !v.is_zero()) {
                            proved = true;
                            out = next;
                            break;
                        }
                        if s == prev {
                            break;
                        }
                    }
                }
                // When assumptions are present and simplifying the goal alone did not decide it,
                // simplify the joint counterexample `!goal & c1 & c2 & ...` within the remaining
                // allowance so guard/field specialization and cross-conjunct MBA cancellation see
                // both the goal and its assumptions together. Skip when the simplified goal
                // already hit a budget cap and contains an opaque guard that the post-simplify
                // opaque check will isolate immediately.
                let skip_joint_opaque = cfg.opaque_checks
                    && !env.escalated
                    && !cfg.certificate
                    && env.opaque != 0
                    && matches!(out.end, crate::engine::End::BudgetTerminated(_))
                    && opaque::find(cx, s, assumptions, 1, false, &late)?.is_some();
                if !proved
                    && !cons.is_empty()
                    && !skip_joint_opaque
                    && !matches!(
                        out.end,
                        crate::engine::End::BudgetTerminated(crate::engine::Exhausted::Deadline)
                            | crate::engine::End::Declined(_)
                    )
                {
                    let mut bad = cx.c_un(crate::UnOp::Not, s)?;
                    for &c in &cons {
                        bad = cx.c_bin(crate::BinOp::And, bad, c)?;
                    }
                    let run = crate::engine::Run::default()
                        .with_per_call(cfg.simplify_budget)
                        .with_allowance(&mut allowance);
                    let run = match env.deadline {
                        Some(d) => run.with_deadline(d),
                        None => run,
                    };
                    let joint = engine.run(cx, &[cx.handle(bad)], run)?.roots[0];
                    let reduced = cx.id(joint.expr)?;
                    if cx.const_val(reduced).is_some_and(|v| v.is_zero()) {
                        proved = true;
                        s = cx.mk_const_u64(1, 1)?;
                        out = joint;
                    } else {
                        if out.end == crate::engine::End::Completed
                            && joint.end != crate::engine::End::Completed
                        {
                            out.end = joint.end;
                        }
                        // Keep separate `cons` as unit assertions when they fit the circuit cap,
                        // reserving `!reduced` for when raw assumptions would exceed `max_nodes`.
                        if reduced != bad {
                            joint_fallback = Some(cx.c_un(crate::UnOp::Not, reduced)?);
                        }
                    }
                }
                // For a compound word equality `a == b` left open after separate simplification,
                // simplify `a - b` in the remaining allowance so MBA normal forms see both sides
                // together. Only when both sides are non-leaf operations.
                if !proved
                    && cons.is_empty()
                    && !matches!(
                        out.end,
                        crate::engine::End::BudgetTerminated(crate::engine::Exhausted::Deadline)
                            | crate::engine::End::Declined(_)
                    )
                    && cx.node(s).op == OpCode::Eq
                {
                    let eq = cx.node(s);
                    if cx.wid(eq.a) > 1
                        && cx.node(eq.a).op.arity() > 0
                        && cx.node(eq.b).op.arity() > 0
                    {
                        let diff = cx.c_bin(crate::BinOp::Sub, eq.a, eq.b)?;
                        let run = crate::engine::Run::default()
                            .with_per_call(cfg.simplify_budget)
                            .with_allowance(&mut allowance);
                        let run = match env.deadline {
                            Some(d) => run.with_deadline(d),
                            None => run,
                        };
                        let res = engine.run(cx, &[cx.handle(diff)], run)?.roots[0];
                        let reduced = cx.id(res.expr)?;
                        if let Some(v) = cx.const_val(reduced) {
                            if v.is_zero() {
                                proved = true;
                                s = cx.mk_const_u64(1, 1)?;
                                out = res;
                            } else {
                                s = cx.mk_const_u64(1, 0)?;
                            }
                        } else if out.end == crate::engine::End::Completed
                            && res.end != crate::engine::End::Completed
                        {
                            out.end = res.end;
                        } else {
                            // Also try `a ^ b` when either side is rooted in a bitwise/GF(2)/
                            // permutation/select op so GF(2) and gated-XOR passes see both sides
                            // without an intervening `Sub`.
                            let gf2_like = |op: OpCode| {
                                matches!(
                                    op,
                                    OpCode::Xor
                                        | OpCode::Not
                                        | OpCode::And
                                        | OpCode::Or
                                        | OpCode::Shl
                                        | OpCode::LShr
                                        | OpCode::AShr
                                        | OpCode::RotL
                                        | OpCode::RotR
                                        | OpCode::Bswap
                                        | OpCode::BitRev
                                        | OpCode::Pdep
                                        | OpCode::Pext
                                        | OpCode::Extract
                                        | OpCode::Concat
                                        | OpCode::Zext
                                        | OpCode::Sext
                                        | OpCode::Select
                                )
                            };
                            if gf2_like(cx.node(eq.a).op) || gf2_like(cx.node(eq.b).op) {
                                let xdiff = cx.c_bin(crate::BinOp::Xor, eq.a, eq.b)?;
                                let run = crate::engine::Run::default()
                                    .with_per_call(cfg.simplify_budget)
                                    .with_allowance(&mut allowance);
                                let run = match env.deadline {
                                    Some(d) => run.with_deadline(d),
                                    None => run,
                                };
                                let xres = engine.run(cx, &[cx.handle(xdiff)], run)?.roots[0];
                                let xred = cx.id(xres.expr)?;
                                if let Some(v) = cx.const_val(xred) {
                                    if v.is_zero() {
                                        proved = true;
                                        s = cx.mk_const_u64(1, 1)?;
                                        out = xres;
                                    } else {
                                        s = cx.mk_const_u64(1, 0)?;
                                    }
                                }
                            }
                            if !proved && out.end != crate::engine::End::Completed {
                                let run = crate::engine::Run::default()
                                    .with_per_call(cfg.simplify_budget)
                                    .with_allowance(&mut allowance);
                                let run = match env.deadline {
                                    Some(d) => run.with_deadline(d),
                                    None => run,
                                };
                                let top = engine.run(cx, &[cx.handle(s)], run)?.roots[0];
                                s = cx.id(top.expr)?;
                                if top.end == crate::engine::End::Completed {
                                    out.end = top.end;
                                }
                                if cx.const_val(s).is_some_and(|v| !v.is_zero()) {
                                    proved = true;
                                    out = top;
                                }
                            }
                            if !proved
                                && matches!(
                                    cx.dag_size(&[cx.handle(s)], 256)?,
                                    crate::expr::Bounded::Exact(_)
                                )
                            {
                                // Sound proof-only affine rebasing: rewrite `(x << k) + c` as `y << k`
                                // with `x = y - (c >> k)` when `c` has at least `k` trailing zeros.
                                // Proving the rebased difference zero proves the original equality;
                                // a nonzero result is ignored since `x` may be a constrained subterm.
                                let nodes = cx.post_order_ids(&[s]);
                                let mut attempts = 0usize;
                                for sum in nodes {
                                    let sn = cx.node(sum);
                                    if sn.op != OpCode::Add || sn.width > 512 {
                                        continue;
                                    }
                                    let shifted = cx.node(sn.a);
                                    if shifted.op != OpCode::Shl {
                                        continue;
                                    }
                                    let Some(k) = cx.const_val(shifted.b).and_then(|v| v.to_u64())
                                    else {
                                        continue;
                                    };
                                    let Some(c) = cx.const_val(sn.b) else {
                                        continue;
                                    };
                                    if k == 0
                                        || k >= u64::from(sn.width)
                                        || crate::facts::known::trailing_zeros(&c) < k as u32
                                    {
                                        continue;
                                    }
                                    let w = cx.width_of(shifted.a);
                                    let fresh = cx.fresh_symbol(w)?;
                                    let y = cx.id(fresh)?;
                                    let bias =
                                        cx.mk_const(&crate::facts::known::bv_lshr(&c, k as u32))?;
                                    let original = cx.c_bin(crate::BinOp::Sub, y, bias)?;
                                    let rebased = cx.c_bin(crate::BinOp::Shl, y, shifted.b)?;
                                    let unshifted = cx.c_bin(crate::BinOp::Sub, rebased, sn.b)?;
                                    let mut repl = IdMap::default();
                                    repl.insert(sum, rebased);
                                    repl.insert(sn.a, unshifted);
                                    repl.insert(shifted.a, original);
                                    let cand = cx.substitute_ids(&[diff], &repl)?[0];
                                    let run = crate::engine::Run::default()
                                        .with_per_call(cfg.simplify_budget)
                                        .with_allowance(&mut allowance);
                                    let run = match env.deadline {
                                        Some(d) => run.with_deadline(d),
                                        None => run,
                                    };
                                    let r = engine.run(cx, &[cx.handle(cand)], run)?.roots[0];
                                    let rv = cx.id(r.expr)?;
                                    if cx.const_val(rv).is_some_and(|v| v.is_zero()) {
                                        proved = true;
                                        s = cx.mk_const_u64(1, 1)?;
                                        out = r;
                                        break;
                                    }
                                    if r.end != crate::engine::End::Completed {
                                        if out.end == crate::engine::End::Completed {
                                            out.end = r.end;
                                        }
                                        break;
                                    }
                                    attempts += 1;
                                    if attempts == 4 {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                }
                q.stats.simplification = Simplification {
                    ran: true,
                    spent: early_word.map_or_else(
                        || allowance.spent(),
                        |(_, spent)| allowance.spent().saturating_add(&spent),
                    ),
                    stopped: if proved {
                        None
                    } else {
                        match out.end {
                            crate::engine::End::BudgetTerminated(why) => Some(why),
                            _ => None,
                        }
                    },
                    decided: proved,
                };
                let can_run_mixer = out.end == crate::engine::End::Completed
                    || matches!(
                        out.end,
                        crate::engine::End::BudgetTerminated(
                            crate::engine::Exhausted::MbaSteps | crate::engine::Exhausted::MbaCalls
                        )
                    );
                if !proved && can_run_mixer && mixer::may_contain_mixer(cx, s) {
                    let domain_fuel = cfg
                        .simplify_budget
                        .pass_work
                        .saturating_sub(allowance.spent().pass_work)
                        .min(1 << 20);
                    let after = mixer::simplify_predicate_on(
                        cx,
                        cx.handle(s),
                        assumptions,
                        domain_fuel,
                        env.threads,
                    )?;
                    let after_id = cx.id(after)?;
                    if after_id != s {
                        q.stats.rewritten = true;
                        s = after_id;
                    }
                    proved = cx.const_val(s).is_some_and(|v| !v.is_zero());
                    if proved {
                        q.stats.simplification.decided = true;
                        q.stats.simplification.stopped = None;
                    }
                }
                if proved {
                    return decided(q, Outcome::Proved(None));
                }
                // Stopped by its caller: what is left would be built and searched for nobody.
                if out.end
                    == crate::engine::End::BudgetTerminated(crate::engine::Exhausted::Deadline)
                {
                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                }
                // A result that relies on constraints holds where they do, which is all a proof
                // under them needs.
                goal_node = s;
                primary_end = Some(out.end);
            }
            // A guarded word already took its chosen route. In particular, don't
            // rewalk an unscoped operand after simplifying its bit test under guards.
            if !env.escalated
                && guarded_word.is_none()
                && cfg.escalation
                && !cx.is_const(goal_node)
                && split::prefer_terms(cx, pi)
                && (early_word.is_some() || needs_word_retry(cx, pi, goal_node, primary_end)?)
            {
                let alt = if let Some((alt, _)) = early_word {
                    alt
                } else {
                    let cmp = cx.node(pi);
                    let residual_cap = match q.stats.simplification.stopped {
                        // The ordinary passes shrank the predicate but left no work for MBA.
                        Some(crate::engine::Exhausted::PassWork)
                            if q.stats.simplification.spent.mba_steps == 0 =>
                        {
                            2048
                        }
                        // A surviving comparison may benefit from one uninterrupted
                        // operand call; a lone extracted bit has no separate operand.
                        Some(
                            crate::engine::Exhausted::MbaSteps | crate::engine::Exhausted::MbaCalls,
                        ) if matches!(cx.node(goal_node).op, OpCode::Eq | OpCode::Ne)
                            && cx.wid(cx.node(goal_node).a) > 1 =>
                        {
                            64
                        }
                        _ => 0,
                    };
                    let base = if residual_cap != 0
                        && goal_node != pi
                        && cons.is_empty()
                        && matches!(cmp.op, OpCode::Eq | OpCode::Ne)
                        && cx.is_const(cmp.b)
                        && split::more_than_halved(cx, pi, goal_node, residual_cap)?
                    {
                        goal_node
                    } else {
                        pi
                    };
                    let (alt, spent, _) = word_trial(cx, base, goal_node)?;
                    q.stats.simplification.spent =
                        q.stats.simplification.spent.saturating_add(&spent);
                    alt
                };
                if cx.const_val(alt).is_some_and(|v| !v.is_zero()) {
                    q.stats.simplification.decided = true;
                    q.stats.simplification.stopped = None;
                    return decided(q, Outcome::Proved(None));
                }
                if alt != pi
                    && alt != goal_node
                    && let crate::Bounded::Exact(size) = cx.dag_size(&[cx.handle(alt)], 4096)?
                    && matches!(
                        cx.dag_size(&[cx.handle(goal_node)], size)?,
                        crate::Bounded::AtLeast(_)
                    )
                {
                    goal_node = alt;
                }
            }
        }
        // Only questions that need a search or a retry have to retain this state.
        let prepare = |residual, threshold| {
            (!env.escalated && cfg.escalation && cfg.simplify && !cfg.certificate).then(|| {
                Box::new(Escalation {
                    p,
                    assumptions: assumptions.cloned(),
                    // What the question's size kept from its first attempt is left to this one.
                    cfg: *given,
                    engine: env
                        .simplifiers
                        .engine_of(cfg.strict, cfg.proved_words, true)
                        .clone(),
                    residual,
                    selected_form,
                    threshold,
                    lazy: env.lazy,
                    threads: env.threads.clone(),
                })
            })
        };
        let eff_assumptions: Option<&Assumptions> = owned_assumptions.as_ref().or(assumptions);
        if cfg.divisions && !cfg.simplify && !cfg.certificate {
            let run = crate::engine::Run::default().with_per_call(cfg.simplify_budget);
            let run = match assumptions {
                Some(a) => run.with_assumptions(a),
                None => run,
            };
            let goal = cx.handle(goal_node);
            let out = env
                .simplifiers
                .divisions_only()
                .run(cx, &[goal], run)?
                .roots[0];
            goal_node = cx.id(out.expr)?;
            if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                q.stats.rewritten = true;
                return decided(q, Outcome::Proved(None));
            }
        }
        if let Some(d) = env.deadline
            && d.clock.now_ticks() >= d.at
        {
            return decided(q, Outcome::Unknown(Unknown::Deadline));
        }
        if cfg.simplify
            && !cfg.certificate
            && goal_node != root
            && external_constraints == 0
            && cons.is_empty()
            && !env.escalated
            && try_prove_linear_goal(cx, goal_node, cfg, &mut q.stats.simplification)?
        {
            q.stats.rewritten = true;
            return decided(q, Outcome::Proved(None));
        }
        if cfg.simplify
            && !cfg.certificate
            && !env.escalated
            && !env.in_lane_proof
            && try_prove_common_mul_factor(
                cx,
                goal_node,
                assumptions,
                cfg,
                env,
                &mut q.stats.simplification,
            )?
        {
            q.stats.rewritten = true;
            return decided(q, Outcome::Proved(None));
        }
        let mut word_sampled = false;
        let explicit_word_sample = cfg.word_sampling || cfg.sample_mode == SampleMode::Words;
        // Simplification can expose a literal compared with a selected payload. Random
        // words rarely equal that literal; use one remaining batch to repair a selected arm.
        let n = cx.node(goal_node);
        if goal_node != root
            && cons.is_empty()
            && cfg.simplify
            && !cfg.certificate
            && !explicit_word_sample
            && cfg.sample_mode == SampleMode::Random
            && remaining_samples > 64
            && n.op == OpCode::Ne
            && matches!(
                (cx.node(n.a).op, cx.node(n.b).op),
                (OpCode::Select, OpCode::Const) | (OpCode::Const, OpCode::Select)
            )
            && let Some((tested, model)) = sample_words::guard_samples(cx, goal_node, 64)
        {
            q.stats.samples += tested;
            remaining_samples = remaining_samples.saturating_sub(tested);
            guard_sampled = true;
            if let Some(mut model) = model {
                complete_model(cx, q.root, &mut model)?;
                let outcome = q.refuted(cx, model)?;
                return decided(q, outcome);
            }
        }
        let run_post_simp_word_sample = explicit_word_sample
            || (cfg.simplify
                && !cfg.certificate
                && cfg.samples >= 128
                && (!guard_sampled || owned_assumptions.is_some()));
        if run_post_simp_word_sample && remaining_samples != 0 {
            let post_cfg = cfg.with_samples(remaining_samples as u32);
            let trial_opt = if explicit_word_sample {
                sample_words::try_sample(cx, goal_node, &cons, eff_assumptions, &post_cfg)
            } else {
                sample_words::try_sample_post_simplify(
                    cx,
                    goal_node,
                    &cons,
                    eff_assumptions,
                    &post_cfg,
                )
            };
            if let Some(trial) = trial_opt {
                q.stats.samples += trial.samples;
                word_sampled = true;
                if let Some(mut model) = trial.model {
                    complete_model(cx, q.root, &mut model)?;
                    let outcome = q.refuted(cx, model)?;
                    return decided(q, outcome);
                }
                if trial.complete && !cfg.certificate {
                    return decided(q, Outcome::Proved(None));
                }
            }
        }
        // Every legal assignment, when there are few enough. A proof that asks for a
        // certificate takes it from the circuit below, which is checked independently.
        let mut exhausted = false;
        if (cfg.exhaustive_inputs != 0
            || (env.escalated && cfg.enumeration_work != 0 && !cfg.certificate))
            && let Some((outcome, evaluated)) = sample_words::try_enumerate(
                cx,
                goal_node,
                &cons,
                eff_assumptions,
                cfg,
                env.deadline,
                env.threads,
            )
        {
            q.stats.samples += evaluated;
            match outcome {
                Outcome::Refuted(mut model) => {
                    complete_model(cx, q.root, &mut model)?;
                    let outcome = q.refuted(cx, model)?;
                    return decided(q, outcome);
                }
                Outcome::Proved(_) if cfg.certificate => exhausted = true,
                other => return decided(q, other),
            }
        }
        // Rewrite any bit-table hash guards exposed by simplification before post-simplification
        // `opaque::find` can classify them as `Unknown::Opaque`.
        if cfg.affine_bits_max_bits != 0 && cfg.simplify && !cfg.certificate {
            let next = crate::invert::affine_bits::rewrite_guards(
                cx,
                goal_node,
                cfg.affine_bits_max_bits,
                None,
                env.deadline,
            )?;
            if next != goal_node {
                goal_node = next;
                q.stats.rewritten = true;
                if cx.const_val(goal_node).is_some_and(|v| !v.is_zero()) {
                    return decided(q, Outcome::Proved(None));
                }
            }
        }
        // A check no search here decides that only the simplified goal shows: where the side
        // the inputs take holds, the question is its guard.
        if cfg.opaque_checks
            && cfg.simplify
            && !cfg.certificate
            && env.opaque != 0
            && let Some(check) = opaque::find(cx, goal_node, eff_assumptions, 0, false, &late)?
        {
            let engine = (env.simplifiers).engine_of(cfg.strict, cfg.proved_words, env.escalated);
            let side_budget = split::half(&cfg.simplify_budget);
            let per_side = split::half(&side_budget);
            let mut side_credit = crate::engine::Allowance::new(side_budget);
            let goal = cx.handle(goal_node);
            let g = cx.handle(check.node);
            let mut sides = [goal; 2];
            for (side, value) in sides.iter_mut().zip([check.common, !check.common]) {
                let k = cx.bool(value)?;
                let s = cx.substitute(&[goal], &[(g, k)])?[0];
                let run = crate::engine::Run::default()
                    .with_per_call(per_side)
                    .with_allowance(&mut side_credit);
                let run = match eff_assumptions {
                    Some(a) => run.with_assumptions(a),
                    None => run,
                };
                let run = match env.deadline {
                    Some(d) => run.with_deadline(d),
                    None => run,
                };
                let out = engine.run(cx, &[s], run)?.roots[0];
                if out.end
                    == crate::engine::End::BudgetTerminated(crate::engine::Exhausted::Deadline)
                {
                    return decided(q, Outcome::Unknown(Unknown::Deadline));
                }
                *side = out.expr;
            }
            let [common, needle] = sides;
            if cx.as_const(common)?.is_some_and(|v| !v.is_zero()) {
                // Where the check has the value no point gave it.
                let mut at_needle = match check.common {
                    true => cx.un(crate::UnOp::Not, g)?,
                    false => g,
                };
                for &unit in &cons[external_constraints..] {
                    at_needle = cx.bin(crate::BinOp::And, at_needle, cx.handle(unit))?;
                }
                let outcome = match cx.as_const(needle)? {
                    Some(v) if !v.is_zero() => Outcome::Proved(None),
                    Some(_) => Outcome::Unknown(Unknown::Guarded {
                        unless: at_needle,
                        exact: true,
                        why: Box::new(Unknown::Opaque),
                    }),
                    None => {
                        let fails = cx.un(crate::UnOp::Not, needle)?;
                        Outcome::Unknown(Unknown::Guarded {
                            unless: cx.bin(crate::BinOp::And, at_needle, fails)?,
                            exact: true,
                            why: Box::new(Unknown::Opaque),
                        })
                    }
                };
                // A first attempt hands the question to its escalation at once, unsearched: a
                // simplification that sees more may still remove the check.
                if matches!(outcome, Outcome::Unknown(_)) {
                    q.escalation = prepare(None, cfg.limits());
                    if let Some(e) = &mut q.escalation {
                        // The two sides often fold on substitution, leaving almost their
                        // entire allowance. Spend that credit on the *original* operands:
                        // the predicate's exhausted simplification may have obscured them.
                        // Only caller assumptions hold here, not facts lifted from !p.
                        let mut run = crate::engine::Run::default()
                            .with_per_call(side_budget)
                            .with_allowance(&mut side_credit);
                        if let Some(a) = assumptions {
                            run = run.with_assumptions(a);
                        }
                        if let Some(d) = env.deadline {
                            run = run.with_deadline(d);
                        }
                        let reduced = split::simplify_terms(cx, &e.engine, pi, run, false)?;
                        e.p = cx.handle(reduced);
                    }
                }
                if q.escalation.is_some()
                    && let Some(o) = q.escalate(cx, cfg.limits(), None, env.deadline)?
                {
                    return decided(q, o);
                }
                return decided(q, outcome);
            }
        }
        if env.escalated && cfg.case_splits != 0 && cfg.simplify && !cfg.certificate {
            q.cases = Some(Box::new(split::CaseStage {
                engine: (env.simplifiers)
                    .engine_of(cfg.strict, cfg.proved_words, true)
                    .clone(),
                goal: goal_node,
                source: pi,
                cons: cons.clone(),
                external_constraints,
                cfg: Config {
                    simplify_budget: cfg
                        .simplify_budget
                        .saturating_sub(&q.stats.simplification.spent),
                    ..*cfg
                },
            }));
        }
        // A form of fewer operations can have the larger circuit, and a search pays for the
        // circuit. The simplified form is built unless it is clearly the larger one: by more
        // than a twentieth, as the estimate is no more exact than that. Recovery after a
        // search works on operations, so it keeps the simplified one.
        let mut simplified: Option<(u32, Vec<u32>)> = None;
        if cfg.simplify
            && !cfg.certificate
            && !env.escalated
            && (goal_node != pi || cons.len() != external_constraints)
        {
            let mut roots = vec![goal_node];
            roots.extend_from_slice(&cons);
            let gates = size::gates(cx, &roots);
            roots.truncate(1 + external_constraints);
            roots[0] = pi;
            let given = cons[..external_constraints].to_vec();
            let asked = size::gates(cx, &roots);
            if gates > asked.saturating_add(asked / 20) {
                q.other = Some((goal_node, cons.clone()));
                simplified = Some((goal_node, core::mem::replace(&mut cons, given)));
                goal_node = pi;
            } else {
                q.other = Some((pi, given));
            }
        }
        if !cfg.certificate {
            // Factor common sub-sums across single-use `Add` chains before bit-blasting so
            // multi-round state words share one ripple/carry circuit instead of duplicating it.
            let mut sum_roots = Vec::with_capacity(2 + cons.len());
            sum_roots.push(goal_node);
            sum_roots.extend_from_slice(&cons);
            if let Some(jf) = joint_fallback {
                sum_roots.push(jf);
            }
            let share_cap = if cfg.escalation {
                1usize << 19
            } else {
                cfg.max_nodes.saturating_mul(4).min(1 << 19)
            };
            if let Some((factored, _)) =
                crate::engine::pass::cse::share_sums(cx, &sum_roots, share_cap)?
            {
                goal_node = factored[0];
                let cons_end = 1 + cons.len();
                cons.copy_from_slice(&factored[1..cons_end]);
                if joint_fallback.is_some() {
                    joint_fallback = Some(factored[cons_end]);
                }
            }
            // SIMD / packed-lane single-lane generalization before full-word blasting.
            if let Some(outcome) = lanes::try_prove(cx, &q, goal_node, &cons, cfg, &env)? {
                return decided(q, outcome);
            }
        }
        // The question as asked, where writing its sums again changes it.
        let asked = goal_node;
        // After exhausting node visits the recovery has only a small fraction of
        // those visits left. Spend them on the residual, not on a second traversal
        // from the original predicate. Keep all caller and lifted constraints.
        let use_residual = q.stats.simplification.ran
            && matches!(
                q.stats.simplification.stopped,
                None | Some(crate::engine::Exhausted::NodeVisits)
            );
        if cfg.shared_sums && !cfg.certificate {
            goal_node = sums::shared(cx, goal_node)?;
            if cx
                .const_val(goal_node)
                .is_some_and(|value| !value.is_zero())
            {
                q.stats.rewritten = true;
                return decided(q, Outcome::Proved(None));
            }
        }
        // An escalation of a question whose circuit passed its cap, with a goal not half the
        // size of that question's: blasting it would pass the cap again.
        if let Some((size, nodes)) = env.after
            && !matches!(
                cx.dag_size(&[cx.handle(goal_node)], size / 2)?,
                crate::Bounded::Exact(n) if n < size / 2
            )
        {
            if let Some(o) = q.run_cases(cx, cfg.limits(), true, env.deadline)? {
                return decided(q, o);
            }
            let why = q.guarded(Unknown::TooLarge { nodes });
            return decided(q, Outcome::Unknown(why));
        }
        // (A search over unknown products starts with what this trial does.)
        let mut probed: Option<Box<Probed>> = None;
        if !cfg.certificate && env.lazy.is_none() && has_heavy_div_or_mul(cx, goal_node, &cons) {
            // What it built is what is built next, if nothing was left out and no option asks
            // for another circuit.
            let same = !cfg.selector_branching
                && !cfg.input_cancellation
                && !cfg.join_factoring
                && !cfg.carry_save_multiplication
                && !cuts::constant_true(cx, goal_node);
            match try_bounded_sat_probe(
                cx,
                goal_node,
                &cons,
                cfg,
                env.deadline,
                true,
                cfg.max_nodes.min(32_768),
                cfg.max_conflicts.min(2_048),
                cfg.max_propagations.min(32_768),
                false,
                same,
            )? {
                Some(ProbeOutcome::Proved) => return decided(q, Outcome::Proved(None)),
                Some(ProbeOutcome::Undecided(circuit)) => probed = Some(circuit),
                Some(ProbeOutcome::Refuted(_)) | None => {}
            }
            if late() {
                return decided(q, Outcome::Unknown(Unknown::Deadline));
            }
        }
        let mut use_cons = true;
        let mut tried_asked = false;
        let mut compact_retry = false;
        let mut encoded = None;
        let (mut b, goal, extra) = loop {
            if let Some(p) = probed.take() {
                encoded = Some(p.encoded);
                let b = Blaster {
                    g: p.g,
                    bits: p.bits,
                    symbols: p.symbols,
                    compact_adders: true,
                    alarm: Alarm::new(env.deadline),
                    ..Blaster::new(cx, cfg.max_nodes)
                };
                break (b, p.goal, p.extra);
            }
            // A certificate must encode the question's own circuit, not an uncertified cut.
            let constant_goal = !cfg.certificate && cuts::constant_true(cx, goal_node);
            let mut b = Blaster::new(cx, cfg.max_nodes);
            b.alarm = Alarm::new(env.deadline);
            b.selector_hints = cfg.selector_branching;
            b.input_cancellation = cfg.input_cancellation || compact_retry;
            b.join_factoring = cfg.join_factoring || compact_retry;
            b.carry_save_multiplication = cfg.carry_save_multiplication || compact_retry;
            b.compact_adders = !cfg.certificate;
            // A certificate is of the complete circuit.
            b.records = env
                .lazy
                .filter(|_| !cfg.certificate)
                .map(lazy::Records::new);
            if constant_goal {
                b.bits.insert(goal_node, vec![aig::TRUE]);
            }
            let mut blasted = || -> Result<(L, Vec<L>), Error> {
                let goal = b.blast(goal_node)?[0];
                let mut extra = Vec::new();
                if use_cons {
                    for &c in &cons {
                        extra.push(b.blast(c)?[0]);
                    }
                }
                extra.extend_from_slice(&b.ext_axioms);
                Ok((goal, extra))
            };
            let blasted = blasted();
            if b.late {
                return decided(q, Outcome::Unknown(Unknown::Deadline));
            }
            match blasted {
                Ok((goal, extra)) if b.g.len() <= cfg.max_nodes => break (b, goal, extra),
                // (Written again by shared_sums the circuit is too large: try the question as
                // asked with its original constraints before falling back to the joint form.)
                _ if !compact_retry && goal_node != asked && !tried_asked && use_cons => {
                    goal_node = asked;
                    tried_asked = true;
                }
                // If raw assumptions pushed the circuit past `max_nodes`, try the simplified
                // joint implication instead of failing with `TooLarge`. Never fall back from
                // the joint form to `asked` with dropped constraints.
                _ if joint_fallback.is_some() => {
                    goal_node = joint_fallback.take().unwrap();
                    use_cons = false;
                    tried_asked = true;
                }
                // Before giving up with `TooLarge`, retry circuit construction once with
                // shared sum prefixes, carry-save multiplication, and join factoring when
                // certificates are not requested and any of those compacting modes were off.
                ref res
                    if !compact_retry
                        && !cfg.certificate
                        && (cfg.escalation || cfg.max_nodes >= 16_384)
                        && (!cfg.shared_sums
                            || !cfg.carry_save_multiplication
                            || !cfg.join_factoring)
                        && (b.too_large || res.is_ok()) =>
                {
                    compact_retry = true;
                    if !cfg.shared_sums {
                        goal_node = sums::shared(cx, goal_node)?;
                        if cx
                            .const_val(goal_node)
                            .is_some_and(|value| !value.is_zero())
                        {
                            q.stats.rewritten = true;
                            return decided(q, Outcome::Proved(None));
                        }
                        let mut retry_roots = Vec::with_capacity(1 + cons.len());
                        retry_roots.push(goal_node);
                        if use_cons {
                            retry_roots.extend_from_slice(&cons);
                        }
                        if let Some((factored, _)) =
                            crate::engine::pass::cse::share_sums(cx, &retry_roots, 1 << 19)?
                        {
                            goal_node = factored[0];
                            if use_cons {
                                cons.copy_from_slice(&factored[1..]);
                            }
                        }
                    }
                }
                Ok(_) => {
                    let nodes = b.g.len();
                    drop(b);
                    let (goal, cons) = simplified.take().unwrap_or((asked, cons));
                    q.escalation = prepare(
                        use_residual.then_some((goal, cons, external_constraints)),
                        cfg.limits(),
                    );
                    if let Some(o) =
                        q.escalate_large(cx, goal_node, nodes, cfg.limits(), env.deadline)?
                    {
                        return decided(q, o);
                    }
                    let why = q.guarded(Unknown::TooLarge { nodes });
                    return decided(q, Outcome::Unknown(why));
                }
                Err(e) => {
                    let why = b.unknown(e)?;
                    drop(b);
                    // (A circuit that passed its cap while it was built, as one that did after.)
                    if let Unknown::TooLarge { nodes } = why {
                        let (goal, cons) = simplified.take().unwrap_or((asked, cons));
                        q.escalation = prepare(
                            use_residual.then_some((goal, cons, external_constraints)),
                            cfg.limits(),
                        );
                        if let Some(o) =
                            q.escalate_large(cx, goal_node, nodes, cfg.limits(), env.deadline)?
                        {
                            return decided(q, o);
                        }
                    }
                    let why = q.guarded(why);
                    return decided(q, Outcome::Unknown(why));
                }
            }
        };
        q.stats.nodes = b.g.len();
        q.stats.rewritten = goal_node != asked;
        // Every symbol of the question, with its bits if the circuit reads it. (Marked by
        // symbol index: a search of the list per symbol took 12 s on a question of 64 000
        // symbols that simplification had already decided.)
        let mut listed = vec![false; b.cx.symbol_count()];
        for (s, bits) in &b.symbols {
            let h = b.cx.handle(*s);
            let id =
                b.cx.symbol_id(h)?
                    .ok_or_else(|| Error::Contract("a symbol without its key".into()))?;
            let key =
                b.cx.symbol_key(id)
                    .cloned()
                    .ok_or_else(|| Error::Contract("a symbol without its key".into()))?;
            listed[id.index() as usize] = true;
            q.symbols.push((key, b.cx.width_of(*s), bits.clone()));
        }
        for id in b.cx.symbols_in(&[q.root])? {
            if !core::mem::replace(&mut listed[id.index() as usize], true)
                && let (Some(k), Some(w)) = (b.cx.symbol_key(id).cloned(), b.cx.symbol_width(id))
            {
                let bits =
                    b.cx.find_symbol(&k)
                        .and_then(|e| b.cx.declared_at(e.index()))
                        .map(|known| blast::konst(&known.known_one()))
                        .unwrap_or_default();
                q.symbols.push((k, w, bits));
            }
        }
        let has_uf = !b.ext_calls.is_empty();
        let has_arrays = !b.arrays.is_empty();
        let records = b.records.take().filter(|r| !r.is_empty());
        if records.is_some() && b.g.len() < FOLD_NODES {
            let mut ids = vec![goal_node];
            if use_cons {
                ids.extend_from_slice(&cons);
            }
            let constant = constant_when_complete(b.cx, &ids, false);
            if constant[0] == Some(aig::TRUE) || constant[1..].contains(&Some(aig::FALSE)) {
                return decided(q, Outcome::Proved(None));
            }
        }
        if has_arrays && cfg.certificate {
            return decided(
                q,
                Outcome::Unknown(Unknown::Unsupported(
                    "certificates are not supported for formulas with arrays".into(),
                )),
            );
        }
        if exhausted && !has_uf && !has_arrays {
            let exhaustion = Exhaustion::of(&b.g, goal, &extra);
            if exhaustion.inputs() <= u32::from(cfg.exhaustive_inputs.min(63)) {
                let cert = Certificate {
                    vars: 0,
                    clauses: Vec::new(),
                    proof: Vec::new(),
                    exhaustion: Some(exhaustion),
                };
                return decided(q, Outcome::Proved(Some(cert)));
            }
        }
        // Sampled: a lane where the constraints hold and the goal does not refutes it.
        let batches = if word_sampled || has_arrays {
            0
        } else {
            (remaining_samples as u32).div_ceil(64)
        };
        let pinned_inputs = match eff_assumptions {
            Some(eff) if batches > 0 && !eff.is_empty() => pins(&mut b, eff),
            _ => Vec::new(),
        };
        let mut alarm = Alarm::new(env.deadline);
        for batch in 0..batches {
            if alarm.rings(b.g.len() as u64 / 8) {
                return decided(q, Outcome::Unknown(Unknown::Deadline));
            }
            let input = |k: u32| {
                if let Some(&Some(bit_val)) = pinned_inputs.get(k as usize) {
                    return if bit_val { u64::MAX } else { 0 };
                }
                match cfg.sample_mode {
                    SampleMode::Random => sample(batch, k),
                    SampleMode::Small | SampleMode::Words => small_sample(batch, k),
                }
            };
            let vals = match &records {
                Some(records) => records.simulate(&b.g, input),
                None => b.g.eval_words(input),
            };
            q.stats.samples += 64;
            let mut bad = !Aig::word(&vals, goal);
            for &e in &extra {
                bad &= Aig::word(&vals, e);
            }
            if bad != 0 {
                if has_uf {
                    let mut mask = bad;
                    while mask != 0 {
                        let lane = mask.trailing_zeros();
                        mask &= mask - 1;
                        let ce = Question::counterexample(&q.symbols, |l| {
                            (Aig::word(&vals, l) >> lane) & 1 == 1
                        });
                        if let Some(o) = q.try_refuted(b.cx, ce)? {
                            return decided(q, o);
                        }
                    }
                } else {
                    let lane = bad.trailing_zeros();
                    let ce = Question::counterexample(&q.symbols, |l| {
                        (Aig::word(&vals, l) >> lane) & 1 == 1
                    });
                    let o = q.refuted(b.cx, ce)?;
                    return decided(q, o);
                }
            }
        }
        // Decided as polynomials over GF(2), where those stay small: no search.
        if cfg.algebra_work != 0 && !cfg.certificate && !has_arrays {
            // (A product a node at least: a circuit whose polynomials are no larger than it
            // is is decided at any size, for less than writing its clauses takes.)
            let allowance = cfg.algebra_work.max(b.g.len() as u64);
            let (verdict, algebra) = anf::decide(&b.g, goal, &extra, allowance, alarm);
            q.stats.algebra = algebra;
            let decided_here = match verdict {
                anf::Verdict::Valid => Some(Outcome::Proved(None)),
                anf::Verdict::Deadline => Some(Outcome::Unknown(Unknown::Deadline)),
                // (The outputs of uninterpreted calls are inputs of the circuit, tied by
                // clauses only the search adds: an assignment of them is not a model.)
                anf::Verdict::Fails(ones) if !has_uf => {
                    let inputs: Vec<u32> = (0..b.g.len() as u32)
                        .filter(|&n| b.g.is_input(n as usize))
                        .collect();
                    let vals =
                        b.g.eval_all(|k| ones.binary_search(&inputs[k as usize]).is_ok());
                    let ce = Question::counterexample(&q.symbols, |l| Aig::value(&vals, l));
                    q.try_refuted(b.cx, ce)?
                }
                _ => None,
            };
            match decided_here {
                Some(o) => return decided(q, o),
                None => q.stats.algebra.decided = false,
            }
        }
        // A certificate needs the proof only bitwright's own search logs.
        let handover = env.handover.filter(|_| !cfg.certificate).cloned();
        let mut roots = vec![goal];
        roots.extend_from_slice(&extra);
        if has_uf && !cfg.certificate {
            for call in &b.ext_calls {
                for ab in &call.arg_bits {
                    for &l in ab {
                        if l > aig::TRUE {
                            roots.push(l);
                        }
                    }
                }
                for &l in &call.out_bits {
                    if l > aig::TRUE {
                        roots.push(l);
                    }
                }
            }
        }
        if has_arrays {
            b.arrays
                .encode_roots_since(arrays::ArrayMark::default(), &mut roots);
        }
        let records = records.map(|records| {
            let read = records.read_by(&b.g, roots.iter().copied());
            records.operands(read.iter().copied(), &mut roots);
            (records, read)
        });
        let (mut cnf, mut solver) = match encoded {
            Some(encoded) => encoded,
            None => {
                let mut solver = Solver::new();
                if cfg.certificate {
                    solver.log_proof();
                }
                let (keep, xor3) = (cfg.certificate, cfg.xor3_encoding);
                match Cnf::encode_until(&b.g, &roots, &mut solver, keep, xor3, &mut alarm) {
                    Some(cnf) => (cnf, solver),
                    None => return decided(q, Outcome::Unknown(Unknown::Deadline)),
                }
            }
        };
        // Swept once, as part of preparing the question: within half of the configured limits,
        // whatever the searches' own, so a question resumed in steps is swept as one asked at
        // once. With another solver to follow, the sweep stays as short as the search here.
        let most = handover.as_ref().map_or(cfg.limits(), |h| h.share());
        let share = Limits {
            conflicts: cfg.max_conflicts.min(most.conflicts) / 2,
            propagations: cfg.max_propagations.min(most.propagations) / 2,
        };
        let mut swept = sweep::Work::default();
        let mut plan = None;
        if cfg.sweeping && !has_arrays && share.conflicts != 0 && share.propagations != 0 {
            // The two sides of an equality, whose inner nodes a sweep can merge across.
            let sides = match b.cx.node(goal_node) {
                n if n.op == OpCode::Eq => match (b.literals(n.a), b.literals(n.b)) {
                    (Some(x), Some(y)) => Some((x, y)),
                    _ => None,
                },
                _ => None,
            };
            let words: Vec<_> = b.symbols.iter().map(|(_, bits)| &bits[..]).collect();
            // (Before anything is asserted: the sweep's solver has the circuit's clauses alone.)
            plan = sweep::Plan::new(&b.g, &cnf, &solver, &words, sides, &mut swept, &mut alarm);
        }
        for &e in &extra {
            cnf.assert(e, &mut solver);
        }
        cnf.assert(goal ^ 1, &mut solver);
        let mut asserted = vec![goal ^ 1];
        asserted.extend_from_slice(&extra);
        relations::strengthen(&b.g, &asserted, &cnf, &mut solver, cfg.relational_lemmas);
        if cfg.selector_branching {
            for &l in &b.selectors {
                if let Some(l) = cnf.mapped_lit(l) {
                    solver.prefer_selector(l);
                }
            }
        }
        if let Some(plan) = plan {
            plan.sweep(&mut solver, share, env.deadline, &mut swept);
        }
        if cfg.sweeping && !has_arrays {
            q.stats.sweeping = Sweeping {
                ran: swept.ran,
                skipped: swept.skipped,
                crossings: swept.crossings,
                merged: swept.merged,
                separated: swept.separated,
                undecided: swept.undecided,
                conflicts: swept.conflicts,
                propagations: swept.propagations,
            };
        }
        q.stats.vars = solver.num_vars();
        q.stats.clauses = cnf.emitted();
        q.stats.learned = solver.num_learnts();
        q.stats.lemmas = solver.lemmas + swept.lemmas;
        q.stats.fixed = solver.num_fixed();
        q.stats.conflicts = swept.conflicts;
        q.stats.decisions = swept.decisions;
        q.stats.propagations = solver.propagations + swept.propagations;
        if records.is_some() {
            let mut whole = goal_node;
            if use_cons {
                for &c in &cons {
                    let nc = b.cx.c_un(crate::UnOp::Not, c)?;
                    whole = b.cx.c_bin(crate::BinOp::Or, nc, whole)?;
                }
            }
            let trial = Config {
                simplify: false,
                divisions: false,
                shared_sums: false,
                samples: 0,
                enumeration_work: 0,
                exhaustive_inputs: 0,
                algebra_work: 0,
                sweeping: false,
                case_splits: 0,
                escalation: false,
                opaque_checks: false,
                respell: false,
                affine_bits_max_bits: 0,
                max_nodes: cfg.max_nodes.min(COMPLETE_NODES),
                ..*cfg
            };
            q.complete = Some(Complete::Waiting(
                b.cx.handle(whole),
                Box::new(trial),
                COMPLETE_AFTER,
            ));
        }
        q.escalation = prepare(
            Some(match simplified {
                Some((goal, cons)) => (goal, cons, external_constraints),
                None if use_cons => (goal_node, cons, external_constraints),
                None => (goal_node, Vec::new(), 0),
            }),
            cfg.limits(),
        );
        q.search = Some(Box::new(Search {
            solver: relay::Relay::new(solver, handover),
            cnf,
            swept,
            ext_calls: b.ext_calls,
            arrays: b.arrays,
            aig: (has_arrays || records.is_some()).then_some((b.g, cfg.max_nodes)),
            records,
            certificate: cfg.certificate,
            uf_refinements: 0,
            arr_refinements: 0,
        }));
        Ok(q)
    }

    /// Searches within `limits` more work (counted from this call): the answer, or
    /// [`Unknown::Budget`] with the work done on the question so far, and the next call goes on
    /// from there. Once decided (here or when built), the answer is kept and returned again.
    /// `cx` is the context the question was built in.
    pub fn solve(&mut self, cx: &mut Context, limits: Limits) -> Result<Outcome, Error> {
        self.solve_until(cx, limits, None)
    }

    /// Searches within the remainder of `cfg`'s limits after deducting work already performed
    /// during question construction (such as circuit sweeping), so `valid_under`, `equal`,
    /// `circuit_equality`, and `Solver::check_within` all enforce the same `1.0×` total budget.
    fn solve_remaining(&mut self, cx: &mut Context, cfg: &Config) -> Result<Outcome, Error> {
        if let Some(o) = &self.outcome {
            return Ok(o.clone());
        }
        let total = cfg.limits();
        let rem = Limits {
            conflicts: total.conflicts.saturating_sub(self.stats.conflicts),
            propagations: total.propagations.saturating_sub(self.stats.propagations),
        };
        self.solve(cx, rem)
    }

    /// [`solve_until`](Self::solve_until) `total` is spent, in slices where there is a
    /// deadline: a search does not look at it. The answer and the work are the same, or it is
    /// [`Unknown::Deadline`] at most a slice after it passed.
    pub(crate) fn solve_in_slices(
        &mut self,
        cx: &mut Context,
        total: Limits,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Outcome, Error> {
        let before = self.stats();
        if self.outcome().is_none() && deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return Ok(Outcome::Unknown(Unknown::Deadline));
        }
        loop {
            let now = self.stats();
            // What is left of the limits, counted from the first search as one search's are.
            let left = Limits {
                conflicts: (total.conflicts).saturating_sub(now.conflicts - before.conflicts),
                propagations: (total.propagations)
                    .saturating_sub(now.propagations - before.propagations),
            };
            // (A limit used up leaves nothing to slice: the search says so itself.)
            let slice = if deadline.is_none() || left.conflicts == 0 || left.propagations == 0 {
                left
            } else {
                Limits {
                    conflicts: left.conflicts.min(SLICE.conflicts),
                    propagations: left.propagations.min(SLICE.propagations),
                }
            };
            match self.solve_until(cx, slice, deadline)? {
                Outcome::Unknown(why)
                    if matches!(why.reason(), Unknown::Budget { .. }) && slice != left =>
                {
                    if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                        return Ok(Outcome::Unknown(Unknown::Deadline));
                    }
                    let after = self.stats();
                    if self.outcome().is_some()
                        || (after.conflicts, after.propagations)
                            == (now.conflicts, now.propagations)
                    {
                        return Ok(Outcome::Unknown(why));
                    }
                }
                o => return Ok(o),
            }
        }
    }

    pub(crate) fn solve_until(
        &mut self,
        cx: &mut Context,
        limits: Limits,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Outcome, Error> {
        if let Some(o) = &self.outcome {
            return Ok(o.clone());
        }
        if self.sides.is_some()
            && let Some(o) = self.sides_step(cx, Some(limits), deadline)?
        {
            return Ok(o);
        }
        if self.search.is_none() {
            return Err(Error::Contract(
                "a question neither decided nor open".into(),
            ));
        }
        let before = self.totals();
        // A zero allowance pauses the question without searching.
        let searching = limits.conflicts != 0 && limits.propagations != 0;
        self.stats.searches += u32::from(searching);
        let mut rem_limits = limits;
        let spent = |l: Limits| l.conflicts == 0 || l.propagations == 0;
        let o = loop {
            let rem_before = rem_limits;
            let mut step = rem_limits;
            if searching && let Some(ahead) = self.before_complete() {
                if ahead.conflicts == 0 || ahead.propagations == 0 {
                    if let Some(o) = self.complete_step(cx, &mut rem_limits, deadline)? {
                        self.refresh_stats(before);
                        if matches!(o, Outcome::Unknown(_)) {
                            return Ok(o);
                        }
                        self.abstracted = false;
                        break o;
                    }
                    if !spent(rem_limits) {
                        continue;
                    }
                    step.conflicts = 0;
                } else {
                    step.conflicts = step.conflicts.min(ahead.conflicts);
                    step.propagations = step.propagations.min(ahead.propagations);
                }
            }
            let answer = {
                let s = self.search.as_mut().expect("checked");
                let step_before = (s.solver.conflicts(), s.solver.propagations());
                let ans = s.solver.solve_within(step);
                let dc = s.solver.conflicts() - step_before.0;
                let dp = s.solver.propagations() - step_before.1;
                rem_limits.conflicts = rem_limits.conflicts.saturating_sub(dc);
                rem_limits.propagations = rem_limits.propagations.saturating_sub(dp);
                ans
            };
            let after = if searching {
                self.refresh_stats(before)
            } else {
                self.totals()
            };
            match answer {
                // (The end of a step before the trial, not of the caller's limits.)
                Answer::Unknown if step != rem_before && !spent(rem_limits) => {}
                Answer::Unknown => {
                    // A cancellation slice is a pause, not a fresh simplification budget.
                    if searching
                        && self.escalation.as_ref().is_none_or(|e| {
                            after[0] >= e.threshold.conflicts
                                || after[2] >= e.threshold.propagations
                        })
                        && let Some(o) = self.escalate(cx, rem_limits, None, deadline)?
                    {
                        if matches!(o, Outcome::Unknown(Unknown::Deadline)) {
                            return Ok(o);
                        }
                        break o;
                    }
                    return Ok(Outcome::Unknown(self.guarded(Unknown::Budget {
                        conflicts: after[0],
                        propagations: after[2],
                    })));
                }
                Answer::Unsat => {
                    self.abstracted = self.open_records();
                    let s = self.search.as_mut().expect("checked");
                    let cert = s.solver.own.take_proof().map(|proof| Certificate {
                        vars: s.solver.own.num_vars(),
                        clauses: core::mem::take(&mut s.cnf.clauses),
                        proof,
                        exhaustion: None,
                    });
                    break Outcome::Proved(cert);
                }
                Answer::Sat(model) => {
                    let has_uf = !self.search.as_ref().expect("checked").ext_calls.is_empty();
                    let has_arrays = !self.search.as_ref().expect("checked").arrays.is_empty();
                    let has_records = self.search.as_ref().expect("checked").records.is_some();
                    let ce = {
                        let cnf = &self.search.as_ref().expect("checked").cnf;
                        Question::counterexample(&self.symbols, |l| cnf.value(l, &model))
                    };
                    if !has_uf && !has_arrays && !has_records {
                        break self.refuted(cx, ce)?;
                    }
                    self.abstracted = self.open_records();
                    if has_arrays {
                        let res = {
                            let s = self.search.as_mut().expect("checked");
                            let (g, max_nodes) = s.aig.as_mut().expect("retained for arrays");
                            let result = s.arrays.check_and_refine(
                                cx,
                                g,
                                &mut s.cnf,
                                &mut s.solver,
                                &model,
                                None,
                                *max_nodes,
                                deadline,
                            );
                            self.stats.nodes = g.len();
                            result
                        };
                        match res {
                            Err(Unknown::Deadline) => {
                                return Ok(Outcome::Unknown(Unknown::Deadline));
                            }
                            Err(why) => break Outcome::Unknown(why),
                            Ok(arrays::RefineResult::Refined) => {
                                let s = self.search.as_mut().expect("checked");
                                s.arr_refinements += 1;
                                if s.arr_refinements >= arrays::MAX_ARRAY_REFINEMENTS {
                                    break Outcome::Unknown(Unknown::Budget {
                                        conflicts: after[0],
                                        propagations: after[2],
                                    });
                                }
                                if rem_limits.conflicts == 0 || rem_limits.propagations == 0 {
                                    return Ok(Outcome::Unknown(Unknown::Budget {
                                        conflicts: after[0],
                                        propagations: after[2],
                                    }));
                                }
                                continue;
                            }
                            Ok(arrays::RefineResult::Consistent(arr_model)) => {
                                if let Some(refuted) = self.try_refuted_with_arrays(
                                    cx,
                                    ce.clone(),
                                    &arr_model,
                                    deadline,
                                )? {
                                    if matches!(refuted, Outcome::Unknown(Unknown::Deadline)) {
                                        return Ok(refuted);
                                    }
                                    self.array_model = Some(arr_model);
                                    break refuted;
                                }
                                if !has_uf && !has_records {
                                    return Err(Error::Contract(format!(
                                        "the prover's array counterexample does not refute {}",
                                        cx.display(self.root)
                                    )));
                                }
                            }
                        }
                    } else if let Some(refuted) = self.try_refuted(cx, ce.clone())? {
                        break refuted;
                    }
                    if has_records {
                        // No model: the outputs of some product or division are not what its
                        // operands make.
                        let s = self.search.as_mut().expect("checked");
                        let (g, max_nodes) = s.aig.as_mut().expect("retained for records");
                        let (records, read) = s.records.as_mut().expect("checked");
                        let told =
                            records.refine(g, &mut s.cnf, &mut s.solver, &model, read, *max_nodes);
                        self.stats.nodes = g.len();
                        match told {
                            Err(why) => {
                                // As for a circuit too large to begin with.
                                match self.escalate(cx, rem_limits, None, deadline)? {
                                    Some(o @ Outcome::Unknown(Unknown::Deadline)) => {
                                        return Ok(o);
                                    }
                                    Some(o) => break o,
                                    None => break Outcome::Unknown(self.guarded(why)),
                                }
                            }
                            Ok(0) if !has_uf => {
                                return Err(Error::Contract(format!(
                                    "the prover's counterexample does not refute {}",
                                    cx.display(self.root)
                                )));
                            }
                            Ok(0) => {}
                            Ok(_) if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) => {
                                return Ok(Outcome::Unknown(Unknown::Deadline));
                            }
                            Ok(_) => continue,
                        }
                    }
                    let s = self.search.as_mut().expect("checked");
                    if s.certificate || s.uf_refinements >= 256 {
                        break Outcome::Unknown(Unknown::Unsupported(
                            "an extension operation has no expansion to reason about".into(),
                        ));
                    }
                    if !refine_ext_calls(&s.ext_calls, &s.cnf, &mut s.solver, cx, &model)? {
                        break Outcome::Unknown(Unknown::Unsupported(
                            "an extension operation has no expansion to reason about".into(),
                        ));
                    }
                    s.uf_refinements += 1;
                    if rem_limits.conflicts == 0 || rem_limits.propagations == 0 {
                        return Ok(Outcome::Unknown(Unknown::Budget {
                            conflicts: after[0],
                            propagations: after[2],
                        }));
                    }
                }
            }
        };
        self.search = None;
        self.outcome = Some(o.clone());
        Ok(o)
    }

    /// The question's conflicts, decisions, propagations and lemmas: its solver's, its sweep's
    /// and those of its second search ([`Complete`]).
    fn totals(&self) -> [u64; 4] {
        let s = self.search.as_ref().expect("an open question");
        [
            s.solver.conflicts() + s.swept.conflicts + self.complete_work[0],
            s.solver.own.decisions + s.swept.decisions + self.complete_work[1],
            s.solver.propagations() + s.swept.propagations + self.complete_work[2],
            s.solver.own.lemmas + s.swept.lemmas + self.complete_work[3],
        ]
    }

    /// Reads the counts of a search that began at `before` ([`totals`](Self::totals)): those
    /// of now.
    fn refresh_stats(&mut self, before: [u64; 4]) -> [u64; 4] {
        let after = self.totals();
        let s = self.search.as_ref().expect("an open question");
        self.stats.learned = s.solver.own.num_learnts();
        self.stats.fixed = s.solver.own.num_fixed();
        self.handed_over = s.solver.handed_over();
        [
            self.stats.conflicts,
            self.stats.decisions,
            self.stats.propagations,
            self.stats.lemmas,
        ] = after;
        self.stats.last_conflicts = after[0] - before[0];
        self.stats.last_decisions = after[1] - before[1];
        self.stats.last_propagations = after[2] - before[2];
        self.stats.last_lemmas = after[3] - before[3];
        after
    }

    /// What the search does before it is the turn of the one over the complete circuit
    /// ([`Complete`]): nothing if it is now, None if there is none to come.
    fn before_complete(&self) -> Option<Limits> {
        let s = &self.search.as_ref()?.solver;
        // (Another solver took over a long search: it gets the rest.)
        if s.handed_over() {
            return None;
        }
        match self.complete.as_ref()? {
            Complete::Waiting(.., after) => self.open_records().then(|| Limits {
                conflicts: after.conflicts.saturating_sub(s.conflicts()),
                propagations: after.propagations.saturating_sub(s.propagations()),
            }),
            Complete::Asked(q, _) => {
                let due = q.complete_cost().saturating_mul(COMPLETE_SHARE);
                let ahead = due.saturating_sub(s.propagations());
                Some(Limits {
                    conflicts: u64::MAX,
                    // (Not in turns too short to be worth the change.)
                    propagations: if ahead == 0 {
                        0
                    } else {
                        ahead.max(COMPLETE_TURN)
                    },
                })
            }
        }
    }

    /// The work of building the question's circuit and searching it, in propagations: they
    /// take the two searches the same time, though a larger circuit's miss the cache more.
    fn complete_cost(&self) -> u64 {
        (self.stats.propagations)
            .saturating_add((self.stats.nodes as u64).saturating_mul(GATE_PROPAGATIONS))
    }

    /// Goes on with the search over the complete circuit for its turn, within `limits`, which
    /// it takes its work from: the answer, where it has one. It is forgotten once its own
    /// limits end, or at once if its circuit is too large beside the first search's.
    fn complete_step(
        &mut self,
        cx: &mut Context,
        limits: &mut Limits,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        let own = self.search.as_ref().map_or(0, |s| s.solver.propagations());
        let (mut q, left) = match self.complete.take() {
            Some(Complete::Asked(q, left)) => (q, left),
            Some(Complete::Waiting(p, mut cfg, _)) => {
                // (Building it is part of its share too.)
                let share = usize::try_from(own / COMPLETE_SHARE / GATE_PROPAGATIONS);
                let most = (self.stats.nodes.saturating_mul(COMPLETE_GROWTH))
                    .min(share.unwrap_or(usize::MAX))
                    .max(COMPLETE_SMALL);
                cfg.max_nodes = cfg.max_nodes.min(most);
                let env = Env {
                    deadline,
                    opaque: 0,
                    ..Env::process()
                };
                let q = Question::build(cx, p, None, &[], &cfg, env)?;
                (Box::new(q), COMPLETE_LIMITS)
            }
            None => return Ok(None),
        };
        let count = |s: &Stats| [s.conflicts, s.decisions, s.propagations, s.lemmas];
        let before = count(&q.stats);
        let turn = (own / COMPLETE_SHARE).saturating_sub(q.complete_cost());
        let step = Limits {
            conflicts: left.conflicts.min(limits.conflicts),
            propagations: (left.propagations)
                .min(limits.propagations)
                .min(turn.max(COMPLETE_TURN / COMPLETE_SHARE)),
        };
        let out = q.solve_until(cx, step, deadline)?;
        let after = count(&q.stats);
        let work: [u64; 4] = core::array::from_fn(|k| after[k] - before[k]);
        let minus = |a: Limits| Limits {
            conflicts: a.conflicts.saturating_sub(work[0]),
            propagations: a.propagations.saturating_sub(work[2]),
        };
        for (all, more) in self.complete_work.iter_mut().zip(work) {
            *all += more;
        }
        *limits = minus(*limits);
        let left = minus(left);
        match out {
            Outcome::Proved(_) => Ok(Some(Outcome::Proved(None))),
            Outcome::Refuted(mut model) => {
                complete_model(cx, self.root, &mut model)?;
                let arrays = q.take_array_model().unwrap_or_default();
                let refuted = self.try_refuted_with_arrays(cx, model, &arrays, deadline)?;
                if !arrays.is_empty() && matches!(refuted, Some(Outcome::Refuted(_))) {
                    self.array_model = Some(arrays);
                }
                Ok(refuted)
            }
            Outcome::Unknown(why) => {
                let paused = matches!(why, Unknown::Deadline).then_some(Outcome::Unknown(why));
                if q.outcome().is_none() && left.conflicts != 0 && left.propagations != 0 {
                    self.complete = Some(Complete::Asked(q, left));
                }
                Ok(paused)
            }
        }
    }

    /// The answer by the two sides of the question's check ([`Sides`]), each searched within
    /// what `limits` leave (`None`: neither is searched): `None` where nothing was asked and
    /// nothing is decided, else the answer, kept where it is final.
    fn sides_step(
        &mut self,
        cx: &mut Context,
        limits: Option<Limits>,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        let Some(mut s) = self.sides.take() else {
            return Ok(None);
        };
        let answer = self.sides_ask(cx, &mut s, limits, deadline)?;
        let proved = matches!(s.common.outcome(), Some(Outcome::Proved(_)));
        let asked = if proved { &s.needle } else { &s.common };
        self.stats = Stats {
            opaque: true,
            conflicts: s
                .common
                .stats
                .conflicts
                .saturating_add(s.needle.stats.conflicts),
            propagations: s
                .common
                .stats
                .propagations
                .saturating_add(s.needle.stats.propagations),
            decisions: s
                .common
                .stats
                .decisions
                .saturating_add(s.needle.stats.decisions),
            ..asked.stats
        };
        match &answer {
            Some((o, true)) => self.outcome = Some(o.clone()),
            _ => self.sides = Some(s),
        }
        Ok(answer.map(|(o, _)| o))
    }

    /// [`sides_step`](Self::sides_step) of `s`: the answer, and whether it is final.
    fn sides_ask(
        &self,
        cx: &mut Context,
        s: &mut Sides,
        limits: Option<Limits>,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<(Outcome, bool)>, Error> {
        let mut left = limits;
        // A side's answer where it is decided (`Ok`); else what a search within what is left
        // of the limits said, if there are any.
        let mut ask = |cx: &mut Context, q: &mut Question| -> Result<Result<Outcome, _>, Error> {
            if let Some(o) = q.outcome() {
                return Ok(Ok(o.clone()));
            }
            let Some(l) = left else {
                return Ok(Err(None));
            };
            let before = q.stats;
            let o = q.solve_until(cx, l, deadline)?;
            left = Some(Limits {
                conflicts: (l.conflicts).saturating_sub(q.stats.conflicts - before.conflicts),
                propagations: (l.propagations)
                    .saturating_sub(q.stats.propagations - before.propagations),
            });
            Ok(match q.outcome() {
                Some(_) => Ok(o),
                None => Err(Some((o, false))),
            })
        };
        let common = match ask(cx, &mut s.common)? {
            Ok(o) => o,
            Err(open) => return Ok(open),
        };
        let unknown = |u| Ok(Some((Outcome::Unknown(u), true)));
        match common {
            Outcome::Refuted(model) => Ok(Some(match self.side_refuted(cx, model)? {
                Some(o) => (o, true),
                // (The model meets the check: it says nothing of this side.)
                None => (Outcome::Unknown(Unknown::Opaque), true),
            })),
            // Where this side holds but under a guard, so does the question, away from the
            // needle.
            Outcome::Unknown(Unknown::Guarded { unless, why, .. }) => unknown(Unknown::Guarded {
                unless: cx.bin(crate::BinOp::Or, s.at_needle, unless)?,
                exact: false,
                why,
            }),
            Outcome::Unknown(u) => unknown(u),
            Outcome::Proved(_) => {
                let needle = match ask(cx, &mut s.needle)? {
                    Ok(o) => o,
                    Err(open) => return Ok(open),
                };
                // Where the question fails: at the needle, where its side does.
                let fails = |cx: &mut Context| -> Result<Expr, Error> {
                    if cx.as_const(s.needle_p)?.is_some_and(|v| v.is_zero()) {
                        return Ok(s.at_needle);
                    }
                    let not = cx.un(crate::UnOp::Not, s.needle_p)?;
                    cx.bin(crate::BinOp::And, s.at_needle, not)
                };
                match needle {
                    Outcome::Proved(_) => Ok(Some((Outcome::Proved(None), true))),
                    Outcome::Refuted(model) => match self.side_refuted(cx, model)? {
                        Some(o) => Ok(Some((o, true))),
                        None => unknown(Unknown::Guarded {
                            unless: fails(cx)?,
                            exact: true,
                            why: Box::new(Unknown::Opaque),
                        }),
                    },
                    Outcome::Unknown(Unknown::Guarded { unless, exact, why }) => {
                        unknown(Unknown::Guarded {
                            unless: cx.bin(crate::BinOp::And, s.at_needle, unless)?,
                            exact,
                            why,
                        })
                    }
                    Outcome::Unknown(u) => unknown(Unknown::Guarded {
                        unless: fails(cx)?,
                        exact: true,
                        why: Box::new(u),
                    }),
                }
            }
        }
    }

    /// The answer, once decided.
    pub fn outcome(&self) -> Option<&Outcome> {
        self.outcome.as_ref()
    }

    /// Concrete array values reconstructed alongside a refutation of an array formula, if any.
    pub fn array_model(&self) -> Option<&crate::ArrayModel> {
        self.array_model.as_ref()
    }

    /// Whether another solver did part of the search ([`Env::handover`]).
    pub(crate) fn handed_over(&self) -> bool {
        self.handed_over
    }

    /// Whether the search reads an operation that is not complete in its circuit.
    fn open_records(&self) -> bool {
        (self.search.as_ref())
            .and_then(|s| s.records.as_ref())
            .is_some_and(|(records, read)| records.any_open(read))
    }

    /// Whether the answer was found with a product or division it reads not complete in the
    /// circuit ([`Env::lazy`]).
    pub(crate) fn abstracted(&self) -> bool {
        self.abstracted
    }

    /// The answer was found by `other`, a question with the same answers.
    pub(crate) fn answered_by(&mut self, other: &Question) {
        self.abstracted = other.abstracted;
    }

    pub(crate) fn take_array_model(&mut self) -> Option<crate::ArrayModel> {
        self.array_model.take()
    }

    /// The question in the form its circuit was not built from, once, if simplifying it left
    /// two: an expression that holds exactly where the question does.
    pub(crate) fn other_form(&mut self, cx: &mut Context) -> Result<Option<Expr>, Error> {
        let Some((goal, cons)) = self.other.take() else {
            return Ok(None);
        };
        let mut fails = cx.c_un(crate::UnOp::Not, goal)?;
        for c in cons {
            fails = cx.c_bin(crate::BinOp::And, fails, c)?;
        }
        let holds = cx.c_un(crate::UnOp::Not, fails)?;
        Ok(Some(cx.handle(holds)))
    }

    /// A counterexample of [`other_form`](Self::other_form) as one of this question, or
    /// `None` where evaluating the question does not confirm it.
    pub(crate) fn refuted_by(
        &self,
        cx: &mut Context,
        mut model: Model,
        arrays: &[(SymbolKey, crate::ConcreteArray)],
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        complete_model(cx, self.root, &mut model)?;
        self.try_refuted_with_arrays(cx, model, arrays, deadline)
    }

    /// What of its limits is left to this question where another search shares them: with it,
    /// the search ends and the recovery ([`Config::escalation`]) has its turn.
    pub(crate) fn share(&mut self, limits: Limits) {
        if let Some(e) = &mut self.escalation {
            e.threshold = limits;
        }
    }

    /// The work done on the question so far.
    pub fn stats(&self) -> Stats {
        self.stats
    }

    /// The counterexample an assignment of the circuit's inputs gives.
    fn counterexample(symbols: &[(SymbolKey, Width, Bits)], bit: impl Fn(L) -> bool) -> Model {
        symbols
            .iter()
            .map(|(k, w, bits)| {
                let mut limbs = [0u64; 8];
                for (j, &b) in bits.iter().enumerate() {
                    if bit(b) {
                        limbs[j / 64] |= 1 << (j % 64);
                    }
                }
                (k.clone(), BitVec::wrapping_from_limbs(*w, &limbs))
            })
            .collect()
    }

    /// The question's escalation, once ([`Config::escalation`]), or, for an escalation, its
    /// case stage, within `limits`: the answer, where it decides. `too_large` where the
    /// question's circuit passed its cap.
    fn escalate(
        &mut self,
        cx: &mut Context,
        limits: Limits,
        too_large: Option<(u32, usize)>,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return Ok(Some(Outcome::Unknown(Unknown::Deadline)));
        }
        let Some(e) = self.escalation.take() else {
            return self.run_cases(cx, limits, too_large.is_some(), deadline);
        };
        self.stats.escalated = true;
        let cfg = recovery_config(&e.cfg, &self.stats.simplification.spent, limits);
        let selected_form = e.selected_form;
        if let Some((goal, cons, external_constraints)) = e.residual {
            // The circuit was saturated or too large. Work on the word residual and
            // its paths, retaining lifted units, including in any returned guard.
            let mut allowance = crate::engine::Allowance::new(cfg.simplify_budget);
            let mut run = crate::engine::Run::default()
                .with_per_call(
                    split::half(&cfg.simplify_budget).min(&crate::engine::Budget::fuel(8192)),
                )
                .with_allowance(&mut allowance);
            if let Some(a) = e.assumptions.as_ref() {
                run = run.with_assumptions(a);
            }
            if let Some(d) = deadline {
                run = run.with_deadline(d);
            }
            let reduced = split::simplify_terms(cx, &e.engine, goal, run, false)?;
            let changed = reduced != goal;
            let goal = reduced;
            if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
                return Ok(Some(Outcome::Unknown(Unknown::Deadline)));
            }
            if cx.const_val(goal).is_some_and(|v| !v.is_zero()) {
                return Ok(Some(Outcome::Proved(None)));
            }
            // A specialized path may expose a witness directly, even when neither a
            // second SAT propagation nor a complete enumeration is affordable.
            if changed
                && cfg.samples >= 64
                && let Some(trial) = sample_words::try_sample(
                    cx,
                    goal,
                    &cons,
                    e.assumptions.as_ref(),
                    &cfg.with_samples(64),
                )
            {
                self.stats.samples += trial.samples;
                if let Some(mut model) = trial.model {
                    complete_model(cx, self.root, &mut model)?;
                    return Ok(Some(self.refuted(cx, model)?));
                }
                if trial.complete {
                    return Ok(Some(Outcome::Proved(None)));
                }
            }
            if cfg.enumeration_work != 0
                && let Some((out, evaluated)) = sample_words::try_enumerate(
                    cx,
                    goal,
                    &cons,
                    e.assumptions.as_ref(),
                    &cfg,
                    deadline,
                    &e.threads,
                )
            {
                self.stats.samples += evaluated;
                return Ok(Some(match out {
                    Outcome::Refuted(mut model) => {
                        complete_model(cx, self.root, &mut model)?;
                        self.refuted(cx, model)?
                    }
                    other => other,
                }));
            }
            // Word-level propagation local search on the negated goal + constraints catches wide
            // nonlinear/division/shift counterexamples when bit-blasting exceeded node/conflict caps.
            if !cfg.certificate && cfg.samples > 0 {
                let not_goal = cx.not(cx.handle(goal))?;
                let mut preds = Vec::with_capacity(1 + cons.len());
                preds.push(not_goal);
                for &c in &cons {
                    preds.push(cx.handle(c));
                }
                match prop::search(cx, &preds, &[], prop::PropBudget::moves(512), deadline)? {
                    Ok(Some(mut model)) => {
                        complete_model(cx, self.root, &mut model)?;
                        if let Some(refuted) = self.try_refuted(cx, model)? {
                            return Ok(Some(refuted));
                        }
                    }
                    Err(Unknown::Deadline) => {
                        return Ok(Some(Outcome::Unknown(Unknown::Deadline)));
                    }
                    _ => {}
                }
            }
            // Full enumeration was unaffordable. On a few words try small values of
            // each independently; a joint prefix can leave every later word at zero.
            // Replay the actual constrained question, not a branch stripped of its guard.
            if cfg.enumeration_work != 0
                && cfg.sample_mode == SampleMode::Random
                && cfg.samples >= 64
                && too_large.is_none() // the symbol list is built after blasting
                && self.symbols.len() <= 4
                && let Some(trial) = sample_words::try_sample(
                    cx,
                    goal,
                    &cons,
                    e.assumptions.as_ref(),
                    &cfg.with_sample_mode(SampleMode::Words)
                        .with_samples(cfg.samples.min(256)),
                )
            {
                self.stats.samples += trial.samples;
                if let Some(mut model) = trial.model {
                    complete_model(cx, self.root, &mut model)?;
                    return Ok(Some(self.refuted(cx, model)?));
                }
                if trial.complete {
                    return Ok(Some(Outcome::Proved(None)));
                }
            }
            if cfg.case_splits == 0 {
                return Ok(None);
            }
            let case_credit =
                split::residual_case_budget(cx, cx.id(e.p)?, &e.cfg, allowance.remaining());
            // Folding a comparison of selected literals can leave just the guard
            // (or its negation). Discovery splits on subterms, never on its root.
            // If that exact fold survived recovery, expose the selector again for
            // discovery alone, within the same case budget and constraints.
            let case_goal = match selected_form {
                Some((folded, form)) if folded == goal => form,
                _ => goal,
            };
            self.cases = Some(Box::new(split::CaseStage {
                engine: e.engine,
                goal: case_goal,
                source: cx.id(e.p)?,
                cons,
                external_constraints,
                cfg: Config {
                    simplify_budget: case_credit,
                    ..cfg
                },
            }));
            return self.run_cases(cx, cfg.limits(), too_large.is_some(), deadline);
        }
        let simplifiers = Simplifiers::of_engine(e.engine);
        let env = Env {
            simplifiers: &simplifiers,
            deadline,
            escalated: true,
            after: too_large,
            // Never spawn more subtree retries with independent simplification budgets.
            // On the special unsearched retry, recheck the residual opaque guard rather
            // than encoding it if normalization did not remove it.
            opaque: u8::from(too_large.is_none()),
            in_lane_proof: false,
            // The other solver already searched the circuit this question comes from.
            handover: None,
            lazy: e.lazy,
            threads: &e.threads,
        };
        let mut again = Question::build(cx, e.p, e.assumptions.as_ref(), &[], &cfg, env)?;
        let out = again.solve_until(cx, cfg.limits(), deadline)?;
        self.stats.cases = again.stats.cases;
        self.abstracted = again.abstracted;
        Ok(match out {
            Outcome::Proved(c) => Some(Outcome::Proved(c)),
            Outcome::Refuted(model) => self.side_refuted(cx, model)?,
            Outcome::Unknown(Unknown::Guarded { unless, exact, .. }) => {
                self.guard = Some((unless, exact));
                None
            }
            Outcome::Unknown(Unknown::Deadline) => Some(Outcome::Unknown(Unknown::Deadline)),
            Outcome::Unknown(_) => None,
        })
    }

    /// [`escalate`](Self::escalate) for a question whose circuit passed its cap with `goal`,
    /// at `nodes` gates.
    fn escalate_large(
        &mut self,
        cx: &mut Context,
        goal: u32,
        nodes: usize,
        limits: Limits,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        if self.escalation.is_none() {
            return self.run_cases(cx, limits, true, deadline);
        }
        let size = match cx.dag_size(&[cx.handle(goal)], u32::MAX)? {
            crate::Bounded::Exact(n) | crate::Bounded::AtLeast(n) => n,
        };
        self.escalate(cx, limits, Some((size, nodes)), deadline)
    }

    /// `why`, with the question's guard where its cases left one ([`Unknown::Guarded`]).
    fn guarded(&self, why: Unknown) -> Unknown {
        match self.guard {
            Some((unless, exact)) => Unknown::Guarded {
                unless,
                exact,
                why: Box::new(why),
            },
            None => why,
        }
    }

    /// The case stage, once ([`Config::case_splits`]), within `limits`: the answer, where it
    /// decides. `large` where the question's circuit passed its cap.
    fn run_cases(
        &mut self,
        cx: &mut Context,
        limits: Limits,
        large: bool,
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        let Some(stage) = self.cases.take() else {
            return Ok(None);
        };
        // A word model has no valuation for array reads. Sending an
        // array here after SAT budget exhaustion can turn an unknown
        // into a scalar evaluator error during case sampling.
        if cx.has_arrays(self.root.index())
            || cx.has_arrays(stage.goal)
            || cx.has_arrays(stage.source)
            || stage.cons.iter().any(|&v| cx.has_arrays(v))
        {
            return Ok(None);
        }
        Ok(
            match stage.run(cx, limits, &mut self.stats.cases, large, deadline)? {
                split::Verdict::Deadline => Some(Outcome::Unknown(Unknown::Deadline)),
                split::Verdict::Proved => Some(Outcome::Proved(None)),
                split::Verdict::Refuted(mut model) => {
                    complete_model(cx, self.root, &mut model)?;
                    self.try_refuted(cx, model)?
                }
                split::Verdict::Open(guard) => {
                    self.guard = guard;
                    None
                }
            },
        )
    }

    /// [`try_refuted`](Self::try_refuted) of a model of one side of the question's check: the
    /// symbols only the check reads take their declared values, or 0.
    fn side_refuted(&self, cx: &mut Context, mut model: Model) -> Result<Option<Outcome>, Error> {
        complete_model(cx, self.root, &mut model)?;
        self.try_refuted(cx, model)
    }

    /// `Some(Refuted(ce))` if `ce` refutes `self.root` under `cx.eval`, else `None`.
    fn try_refuted(&self, cx: &mut Context, ce: Model) -> Result<Option<Outcome>, Error> {
        self.try_refuted_with_arrays(cx, ce, &[], None)
    }

    fn try_refuted_with_arrays(
        &self,
        cx: &mut Context,
        ce: Model,
        arrays: &[(SymbolKey, crate::ConcreteArray)],
        deadline: Option<crate::engine::Deadline<'_>>,
    ) -> Result<Option<Outcome>, Error> {
        let mut env: std::collections::HashMap<SymbolKey, BitVec> =
            std::collections::HashMap::with_capacity(ce.len());
        for (k, v) in &ce {
            env.entry(k.clone()).or_insert(*v);
        }
        let Some(v) = cx.eval_with_arrays_until(&[self.root], &env, arrays, deadline)? else {
            return Ok(Some(Outcome::Unknown(Unknown::Deadline)));
        };
        Ok(v[0].is_zero().then_some(Outcome::Refuted(ce)))
    }

    /// `Refuted(ce)`, checked by bitwright's evaluator: a solver or blaster bug cannot produce a
    /// false refutation unnoticed.
    fn refuted(&self, cx: &mut Context, ce: Model) -> Result<Outcome, Error> {
        match self.try_refuted(cx, ce)? {
            Some(o) => Ok(o),
            None => Err(Error::Contract(format!(
                "the prover's counterexample does not refute {}",
                cx.display(self.root)
            ))),
        }
    }
}

/// The values `scope` gives inputs of the circuit, by their place among all of them (none at
/// all where it gives none). Not every input is a symbol's: those of [`lazy`] operations and of
/// calls lie between.
fn pins(b: &mut Blaster<'_>, scope: &Assumptions) -> Vec<Option<bool>> {
    let mut pinned: IdMap<u32, bool> = IdMap::default();
    for (symbol, bits) in &b.symbols {
        let symbol = b.cx.handle(*symbol);
        let Ok(Some((facts, _))) = b.cx.facts_under(symbol, scope) else {
            continue;
        };
        let known = facts.known();
        for (j, &l) in bits.iter().enumerate() {
            if l > aig::TRUE
                && let Some(value) = known.bit(j as u16)
            {
                pinned.insert(l >> 1, value);
            }
        }
    }
    if pinned.is_empty() {
        return Vec::new();
    }
    (0..b.g.len())
        .filter(|&n| b.g.is_input(n))
        .map(|n| pinned.get(&(n as u32)).copied())
        .collect()
}

/// What the search over unknown operations does before one over the complete circuit begins
/// beside it ([`Complete`]): a second or so, in which most of what it decides is decided.
const COMPLETE_AFTER: Limits = Limits {
    conflicts: 20_000,
    propagations: 10_000_000,
};
/// The second search does one part of work, the building of its circuit included, for so many
/// of the first's. (On the longest of 145 queries with wide arithmetic and of 18 with
/// floating-point numbers it takes a quarter to a third more time; at 3 that is up to a half,
/// at 2 four fifths, and at 10 s none of them solves more than one query more.)
const COMPLETE_SHARE: u64 = 4;
/// The most that second search does.
const COMPLETE_LIMITS: Limits = Limits {
    conflicts: 30_000,
    propagations: 30_000_000,
};
/// The propagations of a turn, at least.
const COMPLETE_TURN: u64 = 1_000_000;
/// The gates of the largest circuit it builds, and how many times those of the first search's.
const COMPLETE_NODES: usize = 1 << 21;
const COMPLETE_GROWTH: usize = 4;
/// A circuit of so few gates is always built: beside the search before it that is nothing.
const COMPLETE_SMALL: usize = 1 << 16;
/// What building and encoding a gate takes, in propagations, about.
const GATE_PROPAGATIONS: u64 = 3;

/// The gates of a complete circuit built only to see whether it folds: a divider of 64 bits
/// written out and the one it is compared with are within them.
const FOLD_NODES: usize = 1 << 17;

/// The literals of predicates `ids` that are constant in their complete circuits as these are
/// built, within [`FOLD_NODES`] for all. A question that writes out what an operation's
/// circuit does (long division beside `udiv`) has the same gates twice, which no fact about
/// unknown outputs shows. `kept`: for a circuit kept across checks, where declared bits are
/// not part of a symbol. (Adders stay as written, not compact: a compact one shares no gates
/// with the rows of a divider.)
fn constant_when_complete(cx: &mut Context, ids: &[u32], kept: bool) -> Vec<Option<L>> {
    let mut b = Blaster::new(cx, FOLD_NODES);
    b.hardwire_declared = !kept;
    b.g.limit_nodes(FOLD_NODES);
    ids.iter()
        .map(|&i| {
            let bits = b.blast(i).ok()?;
            (bits[0] <= aig::TRUE).then_some(bits[0])
        })
        .collect()
}

/// Ask for a concrete inverse only where it was declared for these siblings.
/// Both local search and SAT refinement verify the proposed replacement.
fn ext_preimage(
    op: &dyn crate::ext::ExtOp,
    output: u8,
    pos: usize,
    args: &[BitVec],
    target: &BitVec,
) -> Option<BitVec> {
    let mut kbs = [KnownBits::unknown(Width::W1); crate::ext::MAX_ARGS];
    for (j, value) in args.iter().enumerate() {
        kbs[j] = if j == pos {
            KnownBits::unknown(value.width())
        } else {
            KnownBits::constant(value)
        };
    }
    if op.invertible(output, pos as u8, &kbs[..args.len()]) == crate::ext::Invertible::No {
        return None;
    }
    let pre = op.invert(output, pos as u8, args, target)?;
    if pre.width() != args[pos].width() {
        return None;
    }
    let mut check = args.to_vec();
    check[pos] = pre;
    let outs = crate::ext::run_eval(op, &check).ok()?;
    (outs.get(usize::from(output)) == Some(target)).then_some(pre)
}

/// Adds universally valid point-evaluation clauses `(args == model_args) => (out == eval(model_args))`
/// (and backward preimage clauses via `ExtOp::invert` for injective/bijective ops) for every
/// unexpanded extension output whose SAT assignment in `model` disagrees with evaluating the
/// operation directly on `model_args`. Evaluating directly on `model_args` (rather than via
/// `cx.eval` on the whole expression) keeps forward lemmas sound when unexpanded extension calls
/// are nested inside one another. Returns whether at least one refining clause was added.
pub(crate) fn refine_ext_calls<'a, S: Backend + ?Sized>(
    calls: impl IntoIterator<Item = &'a ExtCall>,
    cnf: &Cnf,
    solver: &mut S,
    cx: &mut Context,
    model: &[bool],
) -> Result<bool, Error> {
    let Some(reg) = cx.registry.clone() else {
        return Ok(false);
    };
    let mut images = crate::ext::Images::default();
    let mut added = false;
    for call in calls {
        let Some(ext_op) = reg.op_at(call.aux) else {
            continue;
        };
        let model_args: Vec<BitVec> = call
            .args
            .iter()
            .zip(&call.arg_bits)
            .map(|(&aid, ab)| model_word(cnf, model, cx.width_of(aid), ab))
            .collect();
        let Some(true_out) =
            images.project(call.aux, &model_args, usize::from(call.output), || {
                crate::ext::run_eval(ext_op, &model_args)
            })
        else {
            continue;
        };
        let model_out = model_word(cnf, model, cx.width_of(call.node), &call.out_bits);
        if model_out == true_out {
            continue;
        }
        let mut clause_prefix: Vec<Lit> = Vec::new();
        let mut unmapped = false;
        for ab in &call.arg_bits {
            for &al in ab {
                if al <= aig::TRUE {
                    continue;
                }
                let Some(lit) = cnf.mapped_lit(al) else {
                    unmapped = true;
                    break;
                };
                let neg_val = if cnf.value(al, model) { !lit } else { lit };
                if !clause_prefix.contains(&neg_val) {
                    clause_prefix.push(neg_val);
                }
            }
            if unmapped {
                break;
            }
        }
        if !unmapped {
            for (j, &ol) in call.out_bits.iter().enumerate() {
                let want = true_out.bit(j as u16) == Some(true);
                if ol <= aig::TRUE {
                    if (ol == aig::TRUE) != want {
                        solver.add_clause(&clause_prefix);
                        added = true;
                    }
                    continue;
                }
                let Some(olit) = cnf.mapped_lit(ol) else {
                    continue;
                };
                let concl = if want { olit } else { !olit };
                let mut clause = clause_prefix.clone();
                if !clause.contains(&concl) {
                    clause.push(concl);
                    solver.add_clause(&clause);
                    added = true;
                }
            }
        }
        // Also emit backward inversion lemmas via `ExtOp::invert` when the op is injective or
        // bijective in argument `m`: `(out == model_out /\ other_args == model_other) => arg[m] == inv`.
        for m in 0..call.args.len() {
            let Some(pre) = ext_preimage(ext_op, call.output, m, &model_args, &model_out) else {
                continue;
            };
            // Build premise: `(out == model_out) /\ (other_args == model_other)`.
            let mut back_prefix: Vec<Lit> = Vec::new();
            let mut ok = true;
            for &ol in &call.out_bits {
                if ol <= aig::TRUE {
                    continue;
                }
                let Some(lit) = cnf.mapped_lit(ol) else {
                    ok = false;
                    break;
                };
                let neg_val = if cnf.value(ol, model) { !lit } else { lit };
                if !back_prefix.contains(&neg_val) {
                    back_prefix.push(neg_val);
                }
            }
            if ok {
                'outer: for (j, ab) in call.arg_bits.iter().enumerate() {
                    if j == m {
                        continue;
                    }
                    for &al in ab {
                        if al <= aig::TRUE {
                            continue;
                        }
                        let Some(lit) = cnf.mapped_lit(al) else {
                            ok = false;
                            break 'outer;
                        };
                        let neg_val = if cnf.value(al, model) { !lit } else { lit };
                        if !back_prefix.contains(&neg_val) {
                            back_prefix.push(neg_val);
                        }
                    }
                }
            }
            if !ok {
                continue;
            }
            for (j, &al) in call.arg_bits[m].iter().enumerate() {
                let want = pre.bit(j as u16) == Some(true);
                if al <= aig::TRUE {
                    if (al == aig::TRUE) != want {
                        solver.add_clause(&back_prefix);
                        added = true;
                    }
                    continue;
                }
                let Some(alit) = cnf.mapped_lit(al) else {
                    continue;
                };
                let concl = if want { alit } else { !alit };
                let mut clause = back_prefix.clone();
                if !clause.contains(&concl) {
                    clause.push(concl);
                    solver.add_clause(&clause);
                    added = true;
                }
            }
        }
    }
    Ok(added)
}

/// Simplification can omit original symbols: supply values consistent with their declarations
/// before replaying the original constrained predicate.
fn complete_model(cx: &mut Context, root: Expr, model: &mut Model) -> Result<(), Error> {
    complete_model_for_slice(cx, &[root], model)
}

pub(crate) fn complete_model_for_slice(
    cx: &mut Context,
    roots: &[Expr],
    model: &mut Model,
) -> Result<(), Error> {
    let mut given: std::collections::HashSet<SymbolKey> =
        model.iter().map(|(k, _)| k.clone()).collect();
    for id in cx.symbols_in(roots)? {
        let key = cx.symbol_key(id).unwrap().clone();
        if given.insert(key.clone()) {
            let symbol = cx.find_symbol(&key).unwrap();
            let value = cx.declared_known(symbol)?.map_or_else(
                || BitVec::zero(cx.symbol_width(id).unwrap()),
                |k| k.known_one(),
            );
            model.push((key, value));
        }
    }
    Ok(())
}

/// The 64 consecutive assignments `64*batch .. 64*batch+64`, transposed into input words.
fn small_sample(batch: u32, k: u32) -> u64 {
    const LOW: [u64; 6] = [
        0xaaaa_aaaa_aaaa_aaaa,
        0xcccc_cccc_cccc_cccc,
        0xf0f0_f0f0_f0f0_f0f0,
        0xff00_ff00_ff00_ff00,
        0xffff_0000_ffff_0000,
        0xffff_ffff_0000_0000,
    ];
    if k < 6 {
        LOW[k as usize]
    } else if k - 6 < 32 && (batch >> (k - 6)) & 1 == 1 {
        u64::MAX
    } else {
        0
    }
}

/// Input `k`'s word in sample batch `batch` (splitmix64 of the pair); batch 0's lanes 0 and 1
/// are all zeros and all ones.
fn sample(batch: u32, k: u32) -> u64 {
    let mut z = (u64::from(batch) << 32 | u64::from(k)).wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^= z >> 31;
    if batch == 0 { (z & !0b11) | 0b10 } else { z }
}

/// Whether the 1-bit `p` is true for every value of its symbols agreeing with their declared
/// known bits.
pub fn valid(cx: &mut Context, p: Expr, cfg: &Config) -> Result<Outcome, Error> {
    valid_under(cx, p, None, cfg)
}

/// Whether `p` is true wherever the constraints of `assumptions` and the symbols' declared
/// known bits hold.
pub fn valid_under(
    cx: &mut Context,
    p: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Outcome, Error> {
    Question::valid_under(cx, p, assumptions, cfg)?.solve_remaining(cx, cfg)
}

/// [`valid_under`], simplified by the caller's engines and not the process's
/// ([`Simplifiers`]): the same answer.
pub fn valid_under_with(
    cx: &mut Context,
    p: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    simplifiers: &Simplifiers,
) -> Result<Outcome, Error> {
    Question::valid_under_with(cx, p, assumptions, cfg, simplifiers)?.solve_remaining(cx, cfg)
}

/// Whether `a` and `b` (of one width) are equal for every value of their symbols agreeing with
/// their declared known bits.
pub fn equal(cx: &mut Context, a: Expr, b: Expr, cfg: &Config) -> Result<Outcome, Error> {
    Question::equal(cx, a, b, cfg)?.solve_remaining(cx, cfg)
}

/// Values of symbols, as a counterexample or a model gives them (defined in [`crate::sample::Model`]).
///
/// A value of the symbols that makes the 1-bit `p` true, if there is one: `Refuted` of `¬p`
/// read back as a model (`Ok(Some)`), `Ok(None)` when `p` is unsatisfiable, and `Err` with the
/// reason when not decided.
pub fn satisfy(
    cx: &mut Context,
    p: Expr,
    cfg: &Config,
) -> Result<Result<Option<Model>, Unknown>, Error> {
    let np = cx.un(crate::UnOp::Not, p)?;
    Ok(match valid(cx, np, cfg)? {
        Outcome::Proved(_) => Ok(None),
        Outcome::Refuted(m) => Ok(Some(m)),
        Outcome::Unknown(why) => Err(why),
    })
}

/// The prover the engine's passes are given ([`crate::engine::oracle`]): the circuit and the
/// search alone, without the simplifier (which is the engine that asks).
pub(crate) fn circuit_equality(
    cx: &mut Context,
    a: Expr,
    b: Expr,
    caps: &crate::engine::oracle::EqualityCaps,
) -> Result<crate::engine::oracle::EqualityAnswer, Error> {
    use crate::engine::oracle::{EqualityAnswer, EqualityVerdict};
    let cfg = Config::default()
        .with_simplify(false)
        .with_certificate(false)
        .with_samples(caps.samples)
        .with_max_nodes(caps.max_nodes)
        .with_max_conflicts(u64::MAX)
        .with_max_propagations(caps.max_propagations);
    let mut q = Question::equal(cx, a, b, &cfg)?;
    let out = q.solve_remaining(cx, &cfg)?;
    let stats = q.stats();
    let (verdict, nodes) = match out {
        Outcome::Proved(_) => (EqualityVerdict::Proved, stats.nodes),
        Outcome::Refuted(_) => (EqualityVerdict::Refuted, stats.nodes),
        Outcome::Unknown(u) => match u.reason() {
            Unknown::Budget { .. } => (EqualityVerdict::Budget, stats.nodes),
            Unknown::TooLarge { nodes } => (EqualityVerdict::Unknown, *nodes),
            _ => (EqualityVerdict::Unknown, stats.nodes),
        },
    };
    Ok(EqualityAnswer {
        verdict,
        nodes,
        propagations: stats.propagations,
    })
}

/// Decomposes a 1-bit `goal` into conjuncts `u1, ..., uk` of `!goal` (`!goal <=> /\ ui`) by
/// iteratively peeling `Or(a, b)` under negative polarity and `And(a, b)` under positive polarity
/// across `Not` inversions, up to `max_clauses`.
fn extract_counterexample_conjuncts(
    cx: &mut Context,
    goal: u32,
    max_clauses: usize,
) -> Result<Vec<u32>, Error> {
    let mut out = Vec::new();
    let mut stack = vec![(goal, false)];
    while let Some((cur, want_true)) = stack.pop() {
        let n = cx.node(cur);
        if n.op == OpCode::Not {
            stack.push((n.a, !want_true));
            continue;
        }
        if want_true && n.op == OpCode::And && out.len() + stack.len() + 2 <= max_clauses {
            stack.push((n.b, true));
            stack.push((n.a, true));
            continue;
        }
        if !want_true && n.op == OpCode::Or && out.len() + stack.len() + 2 <= max_clauses {
            stack.push((n.b, false));
            stack.push((n.a, false));
            continue;
        }
        let lit = if want_true {
            cur
        } else {
            cx.c_un(crate::UnOp::Not, cur)?
        };
        out.push(lit);
    }
    Ok(out)
}

/// Whether 1-bit conjunct `u` is a concise atomic guard suitable for seeding an internal
/// `Assumptions` overlay (`Sym`, 1-bit `Extract`, or small constant/mask/slice comparison).
/// Compound circuit checks (`tree > 16`) stay in `r_units` so they specialize under `eff`.
fn is_liftable_guard(cx: &Context, mut u: u32) -> bool {
    while cx.node(u).op == OpCode::Not {
        u = cx.node(u).a;
    }
    cx.meta[u as usize].tree <= 16
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum GuardedWord {
    OperandFirst,
    ScopedBit,
}

/// Exactly one non-liftable word-to-literal comparison (possibly shared) and at
/// least one liftable guard. The choice only orders simplification; the subsequent
/// scoped pass still retains every guard and checks models against the original goal.
fn lone_guarded_word(cx: &Context, units: &[u32]) -> Option<GuardedWord> {
    let mut word_test = None;
    let mut guarded = false;
    for &u in units {
        if is_liftable_guard(cx, u) {
            // A single bound (including a sign test) gives the comparison a
            // useful scope immediately. Don't normalize its word unconditionally
            // before the engine can use that premise.
            if units.len() == 2
                && matches!(
                    cx.node(u).op,
                    OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle
                )
            {
                return None;
            }
            guarded = true;
        } else {
            let n = cx.node(u);
            if !matches!(n.op, OpCode::Eq | OpCode::Ne)
                || cx.wid(n.a) == 1
                || !(cx.is_const(n.a) || cx.is_const(n.b))
                || word_test.is_some_and(|prev| prev != u)
            {
                return None;
            }
            word_test = Some(u);
        }
    }
    let test = word_test.filter(|_| guarded)?;
    // A one-bit projection needn't normalize its entire source word up front.
    // Prefer the scoped predicate when lifting gives the engine a concrete
    // interval on an input. Bounds between computed values need not do so.
    if crate::expr::field::bit_literal(cx, test).0 != test
        && units.iter().any(|&u| {
            let n = cx.node(u);
            let n = if n.op == OpCode::Not { cx.node(n.a) } else { n };
            if !matches!(n.op, OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle) {
                return false;
            }
            let input = if cx.is_const(n.b) {
                cx.node(n.a)
            } else if cx.is_const(n.a) {
                cx.node(n.b)
            } else {
                return false;
            };
            input.op == OpCode::Sym
                || input.op == OpCode::Extract && cx.node(input.a).op == OpCode::Sym
        })
    {
        Some(GuardedWord::ScopedBit)
    } else {
        Some(GuardedWord::OperandFirst)
    }
}

/// Evaluates a `1..=64`-bit expression exhaustively over its backward-demanded input bits
/// (under optional `assumptions`), returning `Ok(Some(SmallDomain))` when the demanded support
/// fits within `cfg` (`max_bits <= 16`, `max_nodes <= 65,536`, `max_evals`).
///
/// Returns `Ok(None)` when the expression exceeds `cfg` or cannot be lowered to a 64-bit word
/// program (or when `assumptions` contains disjoint constraints whose feasibility is unknown and
/// the connected component was not infeasible).
pub fn analyze_small_domain(
    cx: &mut Context,
    expr: Expr,
    assumptions: Option<&Assumptions>,
    cfg: &SmallDomainConfig,
) -> Result<Option<SmallDomain>, Error> {
    let id = cx.id(expr)?;
    let current = assumptions.map(|a| a.refreshed(cx)).transpose()?;
    let assumptions = current.as_deref();
    let cons: Vec<u32> = match assumptions {
        Some(a) => {
            if a.is_infeasible() {
                return Ok(Some(SmallDomain::Infeasible));
            }
            a.predicates(cx)?
                .into_iter()
                .map(|p| cx.id(p))
                .collect::<Result<Vec<_>, _>>()?
        }
        None => Vec::new(),
    };
    let Some((dom, has_disjoint)) =
        sample_words::analyze_small_domain_ids(cx, id, &cons, assumptions, cfg, None)
    else {
        return Ok(None);
    };
    if has_disjoint && !matches!(dom, SmallDomain::Infeasible) {
        return Ok(None);
    }
    Ok(Some(dom))
}

/// Rewrites `expr` by replacing BV comparisons and 1-bit guards that are unconditionally
/// equivalent (or complementary) to facts in `assumptions` or to simpler sibling guards inside
/// `expr`.
///
/// Works on expressions of any width (for example, a 64-bit `select(rcx <u F, K, fallback)`
/// whose guard matches an assumed `rcx <u F'` or `F' <=u rcx`, or a DAG with differently-sliced
/// encodings of the same `select` guard). IEEE-754 floating-point comparisons are never rewritten.
pub fn respell(
    cx: &mut Context,
    expr: Expr,
    assumptions: &Assumptions,
    cfg: &Config,
) -> Result<Expr, Error> {
    let id = cx.id(expr)?;
    let simplifiers = Simplifiers::default();
    let engine = simplifiers.engine_of(cfg.strict, cfg.proved_words, false);
    let mut allowance = crate::engine::Allowance::new(cfg.simplify_budget);
    let out = respelled::apply(
        cx,
        id,
        Some(assumptions),
        &[],
        cfg,
        engine,
        &mut allowance,
        None,
    )?;
    Ok(cx.handle(out))
}

/// Solves a 1-bit bit-table hash guard (`S(v) == K`, `(S(v) ^ K) | aux == 0`, etc.) where `S(v)`
/// is an exact bit-affine sum of 1–4-bit lookup tables over a causally invertible function `v` of
/// one symbol's low bits.
///
/// Returns `Ok(Some(GuardPreimages))` with the exact sorted preimages (or empty `values` when the
/// guard is identically equal to `elsewhere`), or `Ok(None)` if the guard is not a recognized
/// bit-table sum, exceeds `max_bits` active bits, or has more than 64 preimages.
pub fn solve_bit_table_guard(
    cx: &Context,
    guard: Expr,
    max_bits: u8,
    cache: Option<&mut AffineBitsCache>,
) -> Result<Option<GuardPreimages>, Error> {
    crate::invert::affine_bits::solve_guard(cx, guard, max_bits, cache, None)
}

/// Certifies whether `e` can only evaluate to values in `values` under `assumptions`: proves
/// validity of `(e == values[0]) | ... | (e == values[k-1])` (or `false` when `values` is empty).
///
/// Pairing [`crate::sample::collect`] (with [`crate::sample::Scope::Global`]) with
/// `complete_values` turns a sampled set of reachable values into an exact, sound value set with
/// a single validity query.
pub fn complete_values(
    cx: &mut Context,
    e: Expr,
    values: &[BitVec],
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Outcome, Error> {
    let w = cx.width(e)?;
    let goal = if values.is_empty() {
        cx.bool(false)?
    } else {
        let mut disj: Option<Expr> = None;
        for v in values {
            if v.width() != w {
                return Err(crate::WidthError::Mismatch {
                    left: w.bits(),
                    right: v.width().bits(),
                }
                .into());
            }
            let k = cx.constant(v)?;
            let eq = cx.eq(e, k)?;
            disj = Some(match disj {
                None => eq,
                Some(prev) => cx.bin(crate::BinOp::Or, prev, eq)?,
            });
        }
        disj.expect("non-empty values")
    };
    valid_under(cx, goal, assumptions, cfg)
}

/// Fast unconditional bit-position linear MBA check for `a == b` or `a != b` (`2..=64`-bit).
fn try_prove_linear_goal(
    cx: &mut Context,
    goal_node: u32,
    cfg: &Config,
    stats: &mut Simplification,
) -> Result<bool, Error> {
    let gn = cx.node(goal_node);
    if !matches!(gn.op, OpCode::Eq | OpCode::Ne) {
        return Ok(false);
    }
    let gw = cx.wid(gn.a);
    if gw <= 1 || gw > 64 {
        return Ok(false);
    }
    const fn bit(op: OpCode) -> u128 {
        1u128 << (op as u8)
    }
    const RING_OPS: u128 = bit(OpCode::Sym)
        | bit(OpCode::Const)
        | bit(OpCode::Add)
        | bit(OpCode::Sub)
        | bit(OpCode::Neg)
        | bit(OpCode::Mul)
        | bit(OpCode::Eq)
        | bit(OpCode::Ne);
    let ops = cx.meta[goal_node as usize].ops;
    if ops & !RING_OPS == 0 && ops & bit(OpCode::Mul) != 0 {
        return Ok(false);
    }
    let remaining = cfg
        .simplify_budget
        .pass_work
        .saturating_sub(stats.spent.pass_work);
    let node_limit = cfg
        .simplify_budget
        .node_visits
        .saturating_sub(stats.spent.node_visits);
    if remaining == 0 || node_limit == 0 {
        return Ok(false);
    }
    let base = crate::engine::pass::bitpos_mba::LinearConfig::default();
    let lcfg = base
        .with_max_nodes(node_limit.min(u64::from(base.max_nodes)) as u32)
        .with_max_work(remaining.min(1 << 14));
    let mut ws = crate::engine::pass::bitpos_mba::LinearWorkspace::new();
    let mut work = 0u64;
    let proved = if gn.op == OpCode::Eq {
        crate::engine::pass::bitpos_mba::decide_linear_equal_id(
            cx, gn.a, gn.b, None, &lcfg, &mut ws, &mut work,
        )
    } else {
        let cp = cx.checkpoint();
        let proved_ne = (|| -> Result<bool, Error> {
            let diff = cx.c_bin(crate::BinOp::Sub, gn.a, gn.b)?;
            Ok(crate::engine::pass::bitpos_mba::decide_linear_const_id(
                cx, diff, &lcfg, &mut ws, &mut work,
            )?
            .is_some_and(|v| !v.is_zero()))
        })();
        cx.rollback(cp)?;
        proved_ne
    }?;
    stats.ran = true;
    stats.spent.pass_work += work;
    if proved {
        stats.decided = true;
        stats.stopped = None;
    }
    Ok(proved)
}

/// Sufficient cancellation for `(k * a) == (k * b)` or `((k * a) ^ (k * b)) == 0`:
/// if `a == b` is proved within a small bounded sub-query, the product equality holds.
fn try_prove_common_mul_factor(
    cx: &mut Context,
    goal_node: u32,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
    env: Env<'_>,
    stats: &mut Simplification,
) -> Result<bool, Error> {
    let remaining = cfg.simplify_budget.saturating_sub(&stats.spent);
    if remaining.pass_work == 0 || remaining.node_visits == 0 {
        return Ok(false);
    }
    let gn = cx.node(goal_node);
    if gn.op != OpCode::Eq {
        return Ok(false);
    }
    let gw = cx.wid(gn.a);
    let (lhs, rhs) = if (2..=64).contains(&gw) && gn.a != gn.b {
        (gn.a, gn.b)
    } else {
        return Ok(false);
    };
    let (lhs, rhs) = match (cx.const_val(lhs), cx.const_val(rhs)) {
        (None, Some(z)) | (Some(z), None) if z.is_zero() => {
            let inner = if cx.const_val(lhs).is_some() {
                rhs
            } else {
                lhs
            };
            let n = cx.node(inner);
            if matches!(n.op, OpCode::Xor | OpCode::Sub) && n.a != n.b {
                (n.a, n.b)
            } else {
                return Ok(false);
            }
        }
        _ => (lhs, rhs),
    };
    let (ln, rn) = (cx.node(lhs), cx.node(rhs));
    if ln.op != OpCode::Mul || rn.op != OpCode::Mul {
        return Ok(false);
    }
    let non_const = |id: u32| cx.node(id).op != OpCode::Const;
    let common = if ln.a == rn.a && non_const(ln.a) {
        Some((ln.b, rn.b))
    } else if ln.a == rn.b && non_const(ln.a) {
        Some((ln.b, rn.a))
    } else if ln.b == rn.a && non_const(ln.b) {
        Some((ln.a, rn.b))
    } else if ln.b == rn.b && non_const(ln.b) {
        Some((ln.a, rn.a))
    } else {
        None
    };
    let Some((other_l, other_r)) = common else {
        return Ok(false);
    };
    if other_l == other_r {
        stats.ran = true;
        stats.decided = true;
        stats.stopped = None;
        return Ok(true);
    }
    let eq_inner = cx.c_cmp(crate::CmpOp::Eq, other_l, other_r)?;
    let eq_expr = cx.handle(eq_inner);
    let sub_limits = Limits {
        conflicts: cfg.max_conflicts.min(2_000),
        propagations: cfg.max_propagations.min(20_000),
    };
    let sub_cfg = Config {
        max_conflicts: sub_limits.conflicts,
        max_propagations: sub_limits.propagations,
        max_nodes: cfg.max_nodes.min(200_000),
        simplify_budget: remaining.min(&crate::engine::Budget::fuel(1 << 16)),
        case_splits: cfg.case_splits.min(1),
        escalation: false,
        opaque_checks: false,
        certificate: false,
        ..*cfg
    };
    let sub_env = Env {
        in_lane_proof: true,
        after: None,
        ..env
    };
    let mut sub_q = Question::build(cx, eq_expr, assumptions, &[], &sub_cfg, sub_env)?;
    let out = sub_q.solve_until(cx, sub_limits, env.deadline)?;
    let sub_stats = sub_q.stats();
    if sub_stats.simplification.ran {
        stats.ran = true;
        stats.spent = stats.spent.saturating_add(&sub_stats.simplification.spent);
    }
    if matches!(out, Outcome::Proved(_)) {
        if sub_stats.simplification.decided {
            stats.decided = true;
            stats.stopped = None;
        }
        return Ok(true);
    }
    Ok(false)
}

enum ProbeOutcome {
    Proved,
    Refuted(Model),
    /// Not within the probe's limits, but with the question's circuit built whole.
    Undecided(Box<Probed>),
}

/// The circuit of a question and its clauses, before anything is asserted or searched: what
/// [`Question::build`] would build again.
struct Probed {
    g: Aig,
    bits: IdMap<u32, Bits>,
    symbols: Vec<(u32, Bits)>,
    goal: L,
    extra: Vec<L>,
    encoded: (Cnf, Solver),
}

/// Returns true when `goal` or any constraint in `cons` contains a wide division/remainder
/// with a non-constant divisor or a wide non-constant multiplication.
fn has_heavy_div_or_mul(cx: &Context, goal: u32, cons: &[u32]) -> bool {
    let mut seen: IdSet<u32> = IdSet::default();
    let mut stack: Vec<u32> = Vec::with_capacity(1 + cons.len());
    stack.push(goal);
    stack.extend_from_slice(cons);
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let n = cx.node(id);
        let heavy_div = matches!(
            n.op,
            OpCode::UDiv | OpCode::URem | OpCode::SDiv | OpCode::SRem
        ) && n.width >= 16
            && !cx.is_const(n.b);
        let heavy_mul = matches!(n.op, OpCode::Mul | OpCode::UMulHi | OpCode::SMulHi)
            && n.width >= 32
            && !cx.is_const(n.a)
            && !cx.is_const(n.b);
        if heavy_div || heavy_mul {
            return true;
        }
        for c in n.children() {
            if !seen.contains(&c) {
                stack.push(c);
            }
        }
    }
    false
}

/// Bounded AIG bit-blast + CDCL SAT probe, optionally abstracting wide non-constant
/// divisions/multiplications as uninterpreted bit-vectors (sound for `Proved` on UNSAT;
/// returns `Refuted` only when no abstraction or extension calls fired). What it built goes to
/// the caller with `hand_over`, if that is all of the question.
#[allow(clippy::too_many_arguments)]
fn try_bounded_sat_probe(
    cx: &mut Context,
    goal_node: u32,
    cons: &[u32],
    cfg: &Config,
    deadline: Option<crate::engine::Deadline<'_>>,
    abstract_heavy: bool,
    max_nodes: usize,
    max_conflicts: u64,
    max_propagations: u64,
    allow_refute: bool,
    hand_over: bool,
) -> Result<Option<ProbeOutcome>, Error> {
    if max_nodes <= 1
        || max_conflicts == 0
        || max_propagations == 0
        || deadline.is_some_and(|d| d.clock.now_ticks() >= d.at)
    {
        return Ok(None);
    }
    let mut b = Blaster::new(cx, max_nodes);
    b.alarm = Alarm::new(deadline);
    if abstract_heavy {
        b.records = Some(lazy::Records::new(lazy::Floor::TRIAL));
    }
    b.compact_adders = true;
    b.g.limit_nodes(max_nodes);
    let Ok(goal_bits) = b.blast(goal_node) else {
        return Ok(None);
    };
    let goal = goal_bits[0];
    let mut extra = Vec::with_capacity(cons.len() + b.ext_axioms.len());
    for &c in cons {
        let Ok(cb) = b.blast(c) else {
            return Ok(None);
        };
        extra.push(cb[0]);
    }
    extra.extend_from_slice(&b.ext_axioms);
    if b.too_large || !b.arrays.is_empty() || b.g.len() > max_nodes {
        return Ok(None);
    }
    if goal == aig::TRUE {
        return Ok(Some(ProbeOutcome::Proved));
    }
    let mut solver = Solver::new();
    let mut roots = Vec::with_capacity(1 + extra.len());
    roots.push(goal);
    roots.extend_from_slice(&extra);
    let (xor3, mut alarm) = (cfg.xor3_encoding, b.alarm);
    let Some(mut cnf) = Cnf::encode_until(&b.g, &roots, &mut solver, false, xor3, &mut alarm)
    else {
        return Ok(None);
    };
    let whole = b.records.as_ref().is_none_or(|r| r.is_empty()) && b.ext_calls.is_empty();
    let encoded = (hand_over && whole).then(|| (cnf.clone(), solver.clone()));
    for &e in &extra {
        cnf.assert(e, &mut solver);
    }
    cnf.assert(goal ^ 1, &mut solver);
    let limits = Limits {
        conflicts: max_conflicts,
        propagations: max_propagations,
    };
    let Some(answer) = solve_by(&mut solver, limits, deadline) else {
        return Ok(None);
    };
    match answer {
        Answer::Unsat => Ok(Some(ProbeOutcome::Proved)),
        Answer::Sat(assign) if allow_refute && whole => {
            let mut syms = Vec::with_capacity(b.symbols.len());
            for (s, bits) in &b.symbols {
                let h = b.cx.handle(*s);
                let Some(id) = b.cx.symbol_id(h)? else {
                    return Ok(None);
                };
                let Some(key) = b.cx.symbol_key(id).cloned() else {
                    return Ok(None);
                };
                syms.push((key, b.cx.width_of(*s), bits.clone()));
            }
            let model = Question::counterexample(&syms, |l| cnf.value(l, &assign));
            Ok(Some(ProbeOutcome::Refuted(model)))
        }
        _ => Ok(encoded.map(|encoded| {
            b.g.release_limit();
            ProbeOutcome::Undecided(Box::new(Probed {
                g: b.g,
                bits: b.bits,
                symbols: b.symbols,
                goal,
                extra,
                encoded,
            }))
        })),
    }
}

/// [`Solver::solve_within`] `limits`, in slices of a few milliseconds where there is a deadline:
/// `None` once that passed. (A search goes on from where it stopped, so the slices together do
/// what one call does.)
fn solve_by(
    solver: &mut Solver,
    limits: Limits,
    deadline: Option<crate::engine::Deadline<'_>>,
) -> Option<Answer> {
    const PROPAGATIONS: u64 = 1 << 13;
    let (conflicts, propagations) = (solver.conflicts, solver.propagations);
    loop {
        let left = Limits {
            conflicts: (limits.conflicts).saturating_sub(solver.conflicts - conflicts),
            propagations: (limits.propagations).saturating_sub(solver.propagations - propagations),
        };
        let slice = Limits {
            propagations: match deadline {
                Some(_) => left.propagations.min(PROPAGATIONS),
                None => left.propagations,
            },
            ..left
        };
        let answer = solver.solve_within(slice);
        if !matches!(answer, Answer::Unknown) || slice == left {
            return Some(answer);
        }
        if deadline.is_some_and(|d| d.clock.now_ticks() >= d.at) {
            return None;
        }
    }
}
