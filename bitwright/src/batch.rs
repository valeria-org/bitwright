//! Many questions at once (feature `prove`): simplifications, constants and validity proofs,
//! answered in the order asked, on as many threads as the caller gives, with the work that
//! questions share done once. See `docs/proposals/parallel-proofs.md`.
//!
//! A [`Session`] owns what outlives a call: its engines, its solver and a store of answers.
//! [`Session::run`] takes questions about expressions of one context ([`Ask`]) and returns a
//! [`Reply`] for each. [`Session::run_contexts`] schedules several contexts together.
//! A question is copied into a context of its own and decided there, so
//! what it costs and what it answers depend on the question and the session's [`Config`]
//! alone: not on the other questions, their order, the number of threads, what the store
//! already holds, or what was cancelled.
//!
//! With [`Split`], a question is cut where its noise cancels or where two parts compute one
//! value. Every node is evaluated at a few assignments of the symbols; a node with one value
//! at all of them, over something that varies, is a *hub*, and is asked on its own: "is this
//! the constant it looks like?". Varying subexpressions of one width that agree (or are
//! bitwise complements) at every sample are likewise asked as equality questions of their
//! own ([`Split::equivalences`]), and each proved equal is replaced by the smaller
//! representative (or its complement). Hubs proved are replaced in the hubs above them first
//! and in the question last. Sampling only chooses where to cut: a constant or representative
//! is substituted when the engine folded the hub or the search proved the equality, never
//! because the samples agreed. A hub is one task however many questions contain it, and its
//! answer is kept in the store.
//!
//! A call works on the thread that makes it and on threads of its own, up to
//! [`Config::threads`]. Sessions that run side by side can share their helpers instead
//! ([`Session::with_helpers`]): a [`Pool`], or a host's executor behind [`Helpers`].
//!
//! A [`Portfolio`] can send just the unresolved questions to other sessions
//! with different simplifiers or larger budgets.
//!
//! A question asked [under assumptions](Ask::under) is sampled where they hold. Where no
//! point satisfies them (a symbol held below a bound, say) an assignment that does is
//! searched for, and the question's value read there; the search only chooses where to
//! look, as the samples do. A node with one value wherever the assumptions hold, which
//! moves where they do not, is a hub of those assumptions ([`Split::assumed`]): it is asked
//! under them, and replaced only in questions and hubs asked under the same.
//!
//! ```
//! use bitwright::batch::{Answer, Ask, Config, Session};
//! use bitwright::{BitVec, Context, ParseOptions, Width};
//!
//! let mut cx = Context::new();
//! let o = ParseOptions::width(Width::W64);
//! // An address with a block of noise that cancels, and an identity.
//! let address = cx.parse("0x1000 + ((x ^ y) + 2 * (x & y) - x - y) * z", &o)?;
//! let identity = cx.parse("(x | y) + (x & y) == x + y", &o)?;
//! let session = Session::new(Config::default().with_threads(2));
//! let replies = session.run(&mut cx, &[Ask::constant(address), Ask::valid(identity)])?;
//! assert_eq!(replies[0].answer, Answer::Constant(BitVec::from_u64(Width::W64, 0x1000).unwrap()));
//! assert_eq!(replies[1].answer, Answer::Proved);
//! // Asked again, both are answered from the store, at the cost they had.
//! let again = session.run(&mut cx, &[Ask::valid(identity)])?;
//! assert_eq!(again[0].cost, replies[1].cost);
//! # Ok::<(), bitwright::Error>(())
//! ```

use std::collections::{HashMap, HashSet, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};

use crate::engine::{Allowance, Budget, Clock, Deadline, End, Exhausted, Run};
use crate::error::Error;
use crate::expr::{Context, Expr, OpCode};
use crate::facts::{Assumptions, Facts};
use crate::hash::IdMap;
use crate::prove::{self, Env, Model, Outcome, Question, Simplifiers, Unknown};
use crate::threads::Threads;
use crate::{BinOp, BitVec, CmpOp, SymbolKey, UnOp, Width};

mod arms;
mod factor;
mod helpers;
mod normalize;
mod portfolio;
mod refine;
#[cfg(test)]
mod tests;
mod transfer;

pub use helpers::{Help, Helpers, Pool};
pub use portfolio::Portfolio;

use helpers::{Gate, Host, Stop};

/// Where questions are cut ([`Config::split`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub struct Split {
    /// Ask each hub (a node with one value at every sample, over something that varies) as a
    /// question of its own, and replace those proved constant.
    pub hubs: bool,
    /// Ask varying internal subexpressions of one width that agree — or are bitwise
    /// complements — at every sample point as equivalence questions of their own, and
    /// replace those proved equal by the smaller representative (or its complement) before
    /// deciding the question or hub above them. On by default.
    pub equivalences: bool,
    /// When a hub is not proved as written, ask the hubs below it and then the hub with
    /// those proved replaced, and so on down. Without it only the topmost hubs of a
    /// question are asked, each as written.
    pub nested: bool,
    /// Regroup a chain of `+` or of `^` by the symbols its terms read, where that brings
    /// terms together whose sum is constant at the samples: the group is then a hub.
    pub terms: bool,
    /// How many times a proof that stops at its limits (a question's, or a hub's) is split
    /// in two on a condition it tests: the one most of its selects test or, without
    /// selects, the smallest comparison of a claim built with `&`, `|`, `^` and `~`. Each
    /// half is a question of its own, asked under the condition (or its negation) as one
    /// more assumption, with the condition written as its value: what is constant in that
    /// case is found and proved as under any assumption. 2 (the default) means up to four
    /// cases; 0: never.
    pub cases: u8,
    /// Limit the remaining levels of case splitting for an intermediate hub
    /// and all its descendants. The question itself still gets [`cases`](Self::cases)
    /// levels. By default there is no additional cap. [`shared`](Self::shared)
    /// sets this to one. Zero disables case splitting for hubs.
    pub hub_cases: u8,
    /// Ask the lowest hubs first, and each hub above with those proved below it written as
    /// constants: every block of noise is then proved once, however many hubs and
    /// questions lie above it, and a hub above is small when it is asked. The hubs are then
    /// the nodes where a value that varies meets one that cancels it, not the topmost
    /// constant ones. Without it (the default) a hub is asked as written first, which is
    /// one proof where the engine folds it whole, and shares nothing below.
    pub bottom_up: bool,
    /// Ask a question whole first, and cut it only when that does not decide it (a
    /// simplification is its own answer, so an [`Ask::simplify`] is then never cut). A
    /// question the engine settles by itself costs what it costs today, and its hubs are
    /// neither asked nor stored: right for questions that share little, or that the
    /// engine folds whole. [`Split::eager`] asks the hubs first. On by default.
    pub whole_first: bool,
    /// Under a question's assumptions, also ask the nodes that have one value wherever the
    /// assumptions hold though they vary elsewhere, each under those assumptions, and
    /// replace those proved in the questions asked under the same assumptions: a
    /// comparison the assumptions decide, hidden in arithmetic, is then a small proof of
    /// its own and not part of every question above it. On by default.
    pub assumed: bool,
    /// Assignments of the symbols every node is evaluated at to find hubs (at least 2; the
    /// first two are all zeros and all ones).
    pub points: u32,
    /// A hub of fewer nodes than this (as a tree) is left to the question it is in.
    pub min_nodes: u32,
}

impl Default for Split {
    /// Proofs asked whole first; then constant and equivalence hubs, nested, with terms
    /// regrouped and two levels of case split, from 64 points.
    fn default() -> Self {
        Split {
            hubs: true,
            equivalences: true,
            nested: true,
            terms: true,
            cases: 2,
            hub_cases: u8::MAX,
            bottom_up: false,
            whole_first: true,
            assumed: true,
            points: 64,
            min_nodes: 4,
        }
    }
}

impl Split {
    /// The default, with every question's hubs asked before the question
    /// ([`whole_first`](Self::whole_first) off): for questions over shared structure that
    /// are not decided whole, where a hub proved once serves every question that contains
    /// it and no question pays for a first attempt that fails. Where the engine folds a
    /// question whole it costs more than asking whole: a hub the engine cannot fold on its
    /// own is asked, fails, and is asked again below.
    pub fn eager() -> Split {
        Split::default().with_whole_first(false)
    }

    /// For questions that share most of their structure (the words of one machine state,
    /// say): hubs first and from the bottom ([`eager`](Self::eager) with
    /// [`bottom_up`](Self::bottom_up)). A block of noise is proved once for every hub and
    /// question above it. On a deobfuscator's walk of 714 such questions, 97% of whose
    /// nodes an earlier question had, it took a third of the work of asking each hub as
    /// written. Each unresolved hub can split once to limit the cost of
    /// proving intermediate results. Use `.with_hub_cases(u8::MAX)` to allow
    /// the full [`cases`](Self::cases) depth for hubs as well.
    pub fn shared() -> Split {
        Split::eager().with_bottom_up(true).with_hub_cases(1)
    }

    /// No cut: every question is asked whole, as [`prove::valid_under`] or
    /// [`Engine::run`](crate::engine::Engine::run) would be in a context of its own.
    pub fn none() -> Split {
        Split {
            hubs: false,
            equivalences: false,
            nested: false,
            terms: false,
            cases: 0,
            hub_cases: u8::MAX,
            bottom_up: false,
            whole_first: false,
            assumed: false,
            points: 64,
            min_nodes: 4,
        }
    }
}

setters!(Split {
    with_hubs: hubs: bool,
    with_equivalences: equivalences: bool,
    with_nested: nested: bool,
    with_terms: terms: bool,
    with_cases: cases: u8,
    with_hub_cases: hub_cases: u8,
    with_bottom_up: bottom_up: bool,
    with_whole_first: whole_first: bool,
    with_assumed: assumed: bool,
    with_points: points: u32,
    with_min_nodes: min_nodes: u32,
});

/// A session's configuration, fixed when it is made: every answer and cost is a function of
/// the question and of this.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Config {
    /// Threads a call may use, the calling thread among them (0: as many as the machine
    /// runs at once), those that enumerate values for one proof included. The others live for
    /// the call only, unless the session [shares helpers](Session::with_helpers): it then has
    /// at most so many less one at a time, and each proof keeps to one thread. It changes how
    /// long a call takes and nothing else.
    pub threads: usize,
    /// How every task is decided: the search's limits, the simplifier's budget
    /// ([`prove::Config::simplify_budget`], also the budget of a [`Ask::simplify`]), and
    /// the rest. Certificates are not kept: a split question's proof is of its parts.
    ///
    /// The limits are each proof's, not the question's: a question cut in parts makes
    /// several proofs (its hubs', unless [`hub`](Self::hub) says otherwise, the search for
    /// an assignment its assumptions hold at, its own), each within
    /// [`max_conflicts`](prove::Config::max_conflicts) and
    /// [`max_propagations`](prove::Config::max_propagations), whichever is reached first,
    /// and each swept first within half of them again. An
    /// [`Unknown::Budget`] answer carries what the question's last
    /// proof did, sweep included; [`Reply::cost`] is the sum over all of them.
    pub prove: prove::Config,
    /// The MBA phase of the session's engines, when not the prover's own (the default with
    /// the opaque-constant sweep).
    #[cfg(feature = "mba")]
    pub mba: Option<crate::mba::MbaConfig>,
    /// How to prove an intermediate hub constant or two hubs equal. By default it uses
    /// [`prove`](Self::prove) without escalation: a missed optimization need not consume
    /// a second search on every intermediate node. Explicit hub settings take precedence.
    /// [`Split::hub_cases`] separately limits the batch's case splits for hubs.
    pub hub: Option<prove::Config>,
    /// Where questions are cut.
    pub split: Split,
    /// Extra simplification passes on successively smaller results, off by
    /// default. Each pass has its own simplification budget. Undecided validity
    /// questions may also retry on each reduced predicate, with the original
    /// assumptions and per-proof limits. All attempts contribute to [`Reply::cost`].
    pub refinement: u8,
    /// Try a validity proof on a remaining Boolean simplification and replace
    /// it with true only if proved. Off by default. This is a separate proof
    /// with the configured proof limits. A counterexample leaves the result
    /// unchanged. Both directions of reuse require identical constraints.
    pub proof_feedback: bool,
    /// Normalize shared Boolean and arithmetic subgraphs before simplification.
    /// Uses only unconditional identities, even for requests with assumptions.
    /// The extra, bounded walk is charged at the same cost on cache hits.
    pub shared_normalization: bool,
    /// Reserve retries and proof feedback for predicates with few independent
    /// inputs. Cap pass work for small DAGs and word-valued simplifications.
    /// This can trade simplification quality for throughput. Off by default.
    pub adaptive: bool,
    /// The most nodes the store's context may hold when a call begins; past it the store
    /// is emptied first (its context and every answer). It bounds memory between calls, and
    /// changes how long a call takes and nothing else.
    pub store_nodes: usize,
}

impl Default for Config {
    fn default() -> Self {
        Config {
            threads: 0,
            prove: prove::Config::default(),
            #[cfg(feature = "mba")]
            mba: None,
            hub: None,
            split: Split::default(),
            refinement: 0,
            proof_feedback: false,
            shared_normalization: false,
            adaptive: false,
            store_nodes: 1 << 20,
        }
    }
}

setters!(Config {
    with_threads: threads: usize,
    with_prove: prove: prove::Config,
    with_hub: hub ? prove::Config,
    with_split: split: Split,
    with_refinement: refinement: u8,
    with_proof_feedback: proof_feedback: bool,
    with_shared_normalization: shared_normalization: bool,
    with_adaptive: adaptive: bool,
    with_store_nodes: store_nodes: usize,
});

#[cfg(feature = "mba")]
impl Config {
    /// Sets [`mba`](Self::mba).
    #[must_use]
    pub fn with_mba(mut self, mba: crate::mba::MbaConfig) -> Self {
        self.mba = Some(mba);
        self
    }
}

/// Stops the questions it was given to ([`Ask::cancellable`]) once [`cancel`](Self::cancel)
/// is called, from any thread. Clones are one flag. A call all of whose questions are
/// cancelled does not wait for its turn at a session that is busy either.
#[derive(Clone, Debug, Default)]
pub struct Cancel(Arc<AtomicBool>);

impl Cancel {
    /// A flag not yet set.
    pub fn new() -> Cancel {
        Cancel::default()
    }

    /// Sets it: for good.
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Release);
    }

    /// Whether it is set.
    pub fn is_cancelled(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }
}

#[derive(Copy, Clone, Debug)]
enum Kind {
    Simplify(Expr),
    Constant(Expr),
    Valid(Expr),
    Equal(Expr, Expr),
}

/// A question about expressions of the supplied context in [`Session::run`] or
/// [`Session::run_contexts`].
#[derive(Clone, Debug)]
pub struct Ask<'a> {
    kind: Kind,
    assumptions: Option<&'a Assumptions>,
    cancel: Option<Cancel>,
}

impl<'a> Ask<'a> {
    fn of(kind: Kind) -> Self {
        Ask {
            kind,
            assumptions: None,
            cancel: None,
        }
    }

    /// `e` simplified ([`Answer::Simplified`]).
    pub fn simplify(e: Expr) -> Self {
        Ask::of(Kind::Simplify(e))
    }

    /// Whether `e` has one value for every value of its symbols, and which
    /// ([`Answer::Constant`], [`Answer::Varies`]).
    pub fn constant(e: Expr) -> Self {
        Ask::of(Kind::Constant(e))
    }

    /// Whether the 1-bit `p` is true for every value of its symbols ([`Answer::Proved`],
    /// [`Answer::Refuted`]).
    pub fn valid(p: Expr) -> Self {
        Ask::of(Kind::Valid(p))
    }

    /// Whether `a` and `b`, of one width, are equal for every value of their symbols.
    pub fn equal(a: Expr, b: Expr) -> Self {
        Ask::of(Kind::Equal(a, b))
    }

    /// The question wherever these constraints hold, and not everywhere.
    #[must_use]
    pub fn under(mut self, assumptions: &'a Assumptions) -> Self {
        self.assumptions = Some(assumptions);
        self
    }

    /// Stopped by `cancel`. A task several questions share stops when all of them are
    /// cancelled.
    #[must_use]
    pub fn cancellable(mut self, cancel: &Cancel) -> Self {
        self.cancel = Some(cancel.clone());
        self
    }
}

/// What a question was answered.
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Answer {
    /// Of [`Ask::simplify`]: an expression of the caller's context equal to the one asked
    /// about (wherever the assumptions hold), and how the engine ended.
    Simplified {
        /// The result.
        expr: Expr,
        /// Whether it is final.
        end: End,
    },
    /// Of [`Ask::constant`]: this value, at every value of the symbols (that the
    /// assumptions allow). Proved, not sampled.
    Constant(BitVec),
    /// Of [`Ask::constant`]: not a constant. At these two assignments, at which the
    /// assumptions hold, the expression has two values (checked by evaluation).
    Varies(Box<(Model, Model)>),
    /// Of [`Ask::valid`] and [`Ask::equal`]: it holds.
    Proved,
    /// Of [`Ask::valid`] and [`Ask::equal`]: it fails at these values of the symbols
    /// (checked by evaluation of the question as asked).
    Refuted(Model),
    /// Not decided: why.
    Unknown(Unknown),
    /// Stopped by its [`Cancel`] before it was decided.
    Cancelled,
}

/// The work a question took, in counts and never in time: the same for a question whenever
/// and however it is asked of a session with the same [`Config`]. With [`Split`] it is the
/// work of the question's own tasks and of every hub below it, each counted once.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Cost {
    /// What the engine spent, in the units of its budget.
    pub simplify: Budget,
    /// The search's conflicts.
    pub conflicts: u64,
    /// The search's propagations.
    pub propagations: u64,
    /// The search's decisions.
    pub decisions: u64,
    /// AIG nodes of the circuits built.
    pub circuit_nodes: u64,
    /// Assignments the prover evaluated before searching.
    pub samples: u64,
    /// Tasks solved for it: engine runs and proofs.
    pub tasks: u64,
}

impl Default for Cost {
    /// No work.
    fn default() -> Self {
        Cost {
            simplify: Budget::ZERO,
            conflicts: 0,
            propagations: 0,
            decisions: 0,
            circuit_nodes: 0,
            samples: 0,
            tasks: 0,
        }
    }
}

impl Cost {
    fn add(&mut self, o: &Cost) {
        let (a, b) = (&mut self.simplify, &o.simplify);
        a.node_visits = a.node_visits.saturating_add(b.node_visits);
        a.candidates = a.candidates.saturating_add(b.candidates);
        a.match_steps = a.match_steps.saturating_add(b.match_steps);
        a.rewrites = a.rewrites.saturating_add(b.rewrites);
        a.new_nodes = a.new_nodes.saturating_add(b.new_nodes);
        a.fact_work = a.fact_work.saturating_add(b.fact_work);
        a.pass_work = a.pass_work.saturating_add(b.pass_work);
        a.mba_calls = a.mba_calls.saturating_add(b.mba_calls);
        a.mba_steps = a.mba_steps.saturating_add(b.mba_steps);
        a.eqsat_nodes = a.eqsat_nodes.saturating_add(b.eqsat_nodes);
        a.eqsat_work = a.eqsat_work.saturating_add(b.eqsat_work);
        self.conflicts = self.conflicts.saturating_add(o.conflicts);
        self.propagations = self.propagations.saturating_add(o.propagations);
        self.decisions = self.decisions.saturating_add(o.decisions);
        self.circuit_nodes = self.circuit_nodes.saturating_add(o.circuit_nodes);
        self.samples = self.samples.saturating_add(o.samples);
        self.tasks = self.tasks.saturating_add(o.tasks);
    }
}

/// Where a reply came from. It says how the time was spent, not what the answer is.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Source {
    /// Decided in this call.
    Solved,
    /// The store had the question's answer.
    Stored,
}

/// The reply to an [`Ask`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct Reply {
    /// The answer.
    pub answer: Answer,
    /// What it took. Of an [`Answer::Cancelled`]: what was spent until it stopped, which
    /// depends on when that was.
    pub cost: Cost,
    /// Where it came from.
    pub source: Source,
}

/// What a session has done, for its caller's accounting (hit rates, memory). Counts of
/// events, which depend on the order of calls: no answer does.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct Stats {
    /// Questions asked.
    pub asks: u64,
    /// ...answered whole from the store...
    pub asks_stored: u64,
    /// ...or the same as an earlier question of their call.
    pub asks_repeated: u64,
    /// Nodes of the questions asked, each question's counted alone...
    pub nodes_asked: u64,
    /// ...and those the store's context did not hold yet.
    pub nodes_new: u64,
    /// Engine runs and proofs done.
    pub tasks_solved: u64,
    /// Tasks (hubs, remainders, cases) found in the store while a question was planned.
    pub tasks_stored: u64,
    /// Hubs asked...
    pub hubs: u64,
    /// ...and proved.
    pub hubs_proved: u64,
    /// Chains of `+` or `^` regrouped.
    pub regrouped: u64,
    /// Questions split in two on a condition.
    pub case_splits: u64,
    /// Tasks stopped by a [`Cancel`].
    pub cancelled: u64,
    /// Of `hubs`, those that are one only under their question's assumptions
    /// ([`Split::assumed`]).
    pub hubs_assumed: u64,
    /// Nodes of the store's context now.
    pub store_nodes: u64,
    /// Answers the store holds now.
    pub store_answers: u64,
    /// Times the store was emptied.
    pub flushes: u64,
}

/// What a task is, with its root and assumptions: its identity in the store.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
enum What {
    FactorValid,
    LightSimplify,
    Normalize,
    RefineSimplify,
    RefineValid,
    /// The engine on the root.
    LeafSimplify,
    /// A proof of the root.
    LeafValid,
    /// A proof of the root, `x == k`, by the engine on `x` first: within a hub's limits
    /// ([`Config::hub`])...
    LeafHub,
    /// ...or of an equality between two varying subexpressions, within a hub's limits...
    LeafEq,
    /// ...or a question's.
    LeafConstant,
    /// The root is a hub: is it its constant? With the case levels used or
    /// excluded by the hub cap.
    Hub(u8),
    /// The questions as asked: planned, split.
    AskSimplify,
    AskConstant,
    /// With the case splits already made above it.
    AskValid(u8),
}

/// A question's constraints, in the order given: their expressions in the store's context.
type Assumed = Arc<[(u32, Facts)]>;

impl What {
    /// The case levels already used or excluded above the task.
    fn depth(self) -> u8 {
        match self {
            What::Hub(d) | What::AskValid(d) => d,
            _ => 0,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct Key {
    what: What,
    /// A node of the store's context.
    root: u32,
    /// The constraints, in the order given: their expressions in the store's context.
    assume: Assumed,
    /// Of a proof that the root is a constant: which.
    k: Option<BitVec>,
}

/// A task's answer, as the store keeps it (expressions are nodes of its context).
#[derive(Clone, Debug)]
enum Res {
    Simplified { expr: u32, end: End },
    Constant(BitVec),
    Varies(Box<(Model, Model)>),
    Proved,
    Refuted(Model),
    Unknown(Unknown),
}

/// A guarded reason contains a predicate in the producing context. Move
/// each guard with the answer, both into the store and out to the caller.
fn import_unknown(dst: &mut Context, src: &Context, mut reason: Unknown) -> Result<Unknown, Error> {
    let mut at = &mut reason;
    while let Unknown::Guarded { unless, why, .. } = at {
        *unless = dst.import(src, &[*unless])?[0];
        at = why;
    }
    Ok(reason)
}

#[derive(Debug)]
struct Entry {
    /// Unique in its session: what a cost is counted once by.
    id: u64,
    res: Res,
    /// The task's own work.
    own: Cost,
    /// Of a question: its own work and that of everything below it, each once.
    total: Cost,
    /// The tasks it was made of.
    parts: Vec<Arc<Entry>>,
    /// Of a hub: the proved replacements (`from -> to` in the store's context) to write
    /// for it. Itself to its constant, when proved; otherwise those of the hubs below it.
    subst: Arc<[(u32, u32)]>,
}

/// The asks a task works for.
#[derive(Clone, Debug, Default)]
struct Wanted {
    /// By an ask that cannot be cancelled.
    always: bool,
    flags: Vec<Cancel>,
}

impl Wanted {
    fn stopped(&self) -> bool {
        !self.always && self.flags.iter().all(Cancel::is_cancelled)
    }

    /// Whether `o` added something.
    fn join(&mut self, o: &Wanted) -> bool {
        if self.always {
            return false;
        }
        if o.always {
            self.always = true;
            self.flags.clear();
            return true;
        }
        let mut grew = false;
        for f in &o.flags {
            if !self.flags.iter().any(|g| Arc::ptr_eq(&g.0, &f.0)) {
                self.flags.push(f.clone());
                grew = true;
            }
        }
        grew
    }
}

impl Clock for Wanted {
    fn now_ticks(&self) -> u64 {
        u64::from(self.stopped())
    }
}

#[derive(Debug)]
enum State {
    /// Waiting for `waiting` tasks.
    Pending,
    /// In the queue.
    Ready,
    Running,
    Done(Arc<Entry>),
    Cancelled,
}

/// An equivalence-hub proof attached to a hub or question: `job` proves `to == from`.
#[derive(Copy, Clone, Debug)]
struct EqEdge {
    job: usize,
    from: u32,
    to: u32,
}

#[derive(Debug)]
enum Plan {
    Leaf,
    Refine(refine::Stage),
    Hub {
        /// Its value at the samples.
        k: BitVec,
        /// The hubs nearest below it, once it was not proved as written.
        below: Vec<usize>,
        /// Equivalence hubs planned below it, once constant hubs below it are done.
        eq_planned: bool,
        eq_again: bool,
        eqs: Vec<EqEdge>,
        /// Its proofs: as written, and with the hubs below it replaced.
        proofs: [Option<usize>; 2],
        /// The hubs below it that were not proved were asked again under its assumptions.
        again: bool,
        /// What its last proof was of: itself, with the hubs below it replaced.
        asked: u32,
        /// The two cases it was split in, when that proof stopped at its limits.
        cases: Option<(usize, usize)>,
    },
    Ask {
        /// Of a constant question: the value at the samples and the point it was read at.
        /// `None` with `fallback`: no sample satisfied the assumptions.
        candidate: Option<(BitVec, u32)>,
        fallback: bool,
        /// No sample satisfied the assumptions: an assignment that does is searched for
        /// first (`found`, the task that does), and the candidate read there.
        search: bool,
        found: Option<usize>,
        read: bool,
        /// Its hubs that were not proved were asked again under its assumptions.
        again: bool,
        /// Equivalence hubs planned on what remains after constant hubs.
        eq_planned: bool,
        eq_again: bool,
        eqs: Vec<EqEdge>,
        /// The root with its chains regrouped.
        root: u32,
        /// The topmost hubs below it.
        hubs: Vec<usize>,
        /// The question asked whole ([`Split::whole_first`]).
        first: Option<usize>,
        /// What the remainder asked ([`advance`](Inner::advance) fills them in).
        pred: u32,
        rest: Option<usize>,
        cases: Option<(usize, usize)>,
    },
}

#[derive(Debug)]
struct Job {
    key: Key,
    plan: Plan,
    /// The tasks it needs; the first `base` are those it was planned with.
    deps: Vec<usize>,
    base: usize,
    waiting: usize,
    dependents: Vec<usize>,
    state: State,
    stage: u8,
    wanted: Wanted,
    /// What it had spent when it was cancelled.
    partial: Cost,
}

/// The tasks of one call.
#[derive(Debug, Default)]
struct Graph {
    jobs: Vec<Job>,
    by_key: HashMap<Key, usize>,
    ready: VecDeque<usize>,
    /// Asks not answered yet (distinct tasks).
    open: usize,
    tops: HashSet<usize>,
}

/// Independent namespaces for declarations that cannot coexist in a Context.
/// A single queue distributes their ready work across the session's threads.
#[derive(Default)]
struct Stores {
    slots: Vec<Store>,
    ready: VecDeque<usize>,
    /// Workers of this call, including the caller. Only those in `running` are
    /// outside the scheduler solving a leaf. The call's own threads stay until
    /// its end; a host's helpers come and go.
    workers: usize,
    running: usize,
    /// Helpers offered to the host that have neither come nor been refused.
    offers: usize,
    /// Where this call's helpers run, if not on threads of its own.
    host: Option<Host>,
    /// Set, every worker leaves.
    stop: Option<Stop>,
    prior: Stats,
}

impl Stores {
    fn stats(&self) -> Stats {
        let mut total = self.prior;
        for st in &self.slots {
            total.store_nodes += st.cx.len() as u64;
            total.store_answers += st.done.len() as u64;
            total.asks += st.stats.asks;
            total.asks_stored += st.stats.asks_stored;
            total.asks_repeated += st.stats.asks_repeated;
            total.nodes_asked += st.stats.nodes_asked;
            total.nodes_new += st.stats.nodes_new;
            total.tasks_solved += st.stats.tasks_solved;
            total.tasks_stored += st.stats.tasks_stored;
            total.hubs += st.stats.hubs;
            total.hubs_proved += st.stats.hubs_proved;
            total.regrouped += st.stats.regrouped;
            total.case_splits += st.stats.case_splits;
            total.cancelled += st.stats.cancelled;
            total.hubs_assumed += st.stats.hubs_assumed;
        }
        total
    }

    fn flush(&mut self) {
        self.prior = Stats {
            store_nodes: 0,
            store_answers: 0,
            flushes: self.prior.flushes + 1,
            ..self.stats()
        };
        self.slots.clear();
        self.ready.clear();
    }

    /// How many more helpers the ready tasks are worth, for at most `most` workers.
    fn offers_for(&self, most: usize) -> usize {
        let room = most.saturating_sub(self.workers + self.offers);
        // Workers and helpers already on their way to a task.
        let coming = self.workers - self.running + self.offers;
        let mut ready = 0;
        for &slot in &self.ready {
            if ready >= coming + room {
                break;
            }
            ready += self.slots[slot].graph.ready.len();
        }
        ready.saturating_sub(coming).min(room)
    }

    /// The call is over for its host: what it offered does nothing any more.
    fn close_to_helpers(&mut self) {
        if let Some(host) = self.host.take() {
            host.over.store(true, Ordering::Release);
        }
        self.offers = 0;
    }

    /// Leaves nothing of a call, however it ended, but answers.
    fn end_call(&mut self) {
        self.running = 0;
        self.stop = None;
        self.reset_graphs();
    }

    fn reset_graphs(&mut self) {
        self.ready.clear();
        // A stream of distinct registries could retain many host objects for
        // very few nodes. Keep only the namespaces used by this batch, while
        // preserving cumulative statistics. An empty batch leaves them alone.
        if self.slots.iter().any(|st| !st.graph.tops.is_empty())
            && self.slots.iter().any(|st| st.graph.tops.is_empty())
        {
            self.prior = Stats {
                store_nodes: 0,
                store_answers: 0,
                flushes: self.prior.flushes + 1,
                ..self.stats()
            };
            self.slots.retain(|st| !st.graph.tops.is_empty());
            for st in &mut self.slots {
                st.stats = Stats::default();
            }
        }
        for st in &mut self.slots {
            st.graph = Graph::default();
        }
    }

    fn enqueue(&mut self, slot: usize) {
        let graph = &self.slots[slot].graph;
        if graph.open > 0 && !graph.ready.is_empty() {
            self.ready.push_back(slot);
        }
    }
}

struct Store {
    cx: Context,
    /// A structural hash suggests an existing root. Always compare the DAG
    /// before reusing its index, including on hits across fresh contexts.
    roots: IdMap<u64, u32>,
    transfer: transfer::Transfer,
    sizes: IdMap<u32, usize>,
    fan_in: IdMap<u32, usize>,
    /// Unconditional rewrites only, keyed by exact interned node identity.
    normal: IdMap<u32, u32>,
    done: HashMap<Key, Arc<Entry>>,
    /// What the samples say of the context's nodes.
    sampled: Sampled,
    /// Polarity-canonicalized sample signatures of the context's nodes.
    eq_sampled: EqSampled,
    /// Per set of assumptions that does not hold at every point: where it holds.
    views: HashMap<Assumed, View>,
    next_id: u64,
    stats: Stats,
    graph: Graph,
}

impl Store {
    fn new(src: &Context) -> Self {
        let mut cx = Context::with_config(src.config().clone());
        cx.registry = src.registry.clone();
        Store {
            cx,
            roots: IdMap::default(),
            transfer: transfer::Transfer::default(),
            sizes: IdMap::default(),
            fan_in: IdMap::default(),
            normal: IdMap::default(),
            done: HashMap::new(),
            sampled: Sampled::default(),
            eq_sampled: EqSampled::default(),
            views: HashMap::new(),
            next_id: 0,
            stats: Stats::default(),
            graph: Graph::default(),
        }
    }

    fn compatible(&self, src: &Context, mut symbols: impl Iterator<Item = u32>) -> bool {
        if self.cx.config() != src.config()
            || !match (&self.cx.registry, &src.registry) {
                (None, None) => true,
                (Some(a), Some(b)) => Arc::ptr_eq(a, b),
                _ => false,
            }
        {
            return false;
        }
        symbols.all(|id| {
            let n = src.node(id);
            if n.op == OpCode::Sym {
                let key = &src.symbols.entries[n.a as usize].key;
                self.cx.find_symbol(key).is_none_or(|s| {
                    self.cx.wid(s.index()) == n.width
                        && self.cx.declared_at(s.index()) == src.declared_at(id)
                })
            } else {
                let e = &src.arr_symbols.entries[n.a as usize];
                self.cx.arr_symbols.index.get(&e.key).is_none_or(|&i| {
                    let have = &self.cx.arr_symbols.entries[i as usize];
                    (have.index_width, have.elem_width) == (e.index_width, e.elem_width)
                })
            }
        })
    }

    /// Match a whole question by walking the two DAGs together. The old
    /// node numbers are only hints. Checking the actual edges (including
    /// repeated uses), leaves and non-operand fields makes hash collisions
    /// harmless. Registry and symbol compatibility are checked before import.
    fn existing(&self, src: &Context, root: u32) -> Option<u32> {
        let &stored = self.roots.get(&src.meta[root as usize].shash)?;
        let &count = self.sizes.get(&stored)?;
        // Avoid a dense map when the caller uses a long-lived arena for a
        // small query. The normal import is sparse.
        if src.len() > count.saturating_mul(4).saturating_add(128) {
            return None;
        }
        let mut mapped = vec![u32::MAX; src.len()];
        let mut stack = vec![(root, stored)];
        while let Some((a, b)) = stack.pop() {
            let seen = &mut mapped[a as usize];
            if *seen == b {
                continue;
            }
            if *seen != u32::MAX {
                return None;
            }
            *seen = b;
            let mut x = src.node(a);
            let y = self.cx.node(b);
            if x.op != y.op || x.width != y.width || x.aux != y.aux {
                return None;
            }
            match x.op {
                OpCode::Const => {
                    if src.const_val(a) != self.cx.const_val(b) {
                        return None;
                    }
                }
                OpCode::Sym => {
                    let left = &src.symbols.entries[x.a as usize];
                    let right = &self.cx.symbols.entries[y.a as usize];
                    if left.key != right.key || left.known != right.known {
                        return None;
                    }
                }
                // Leave the special sorts and registry operations to import.
                op if op.is_arr() || op.is_fp() || op.as_ext().is_some() => return None,
                _ => {
                    stack.extend(x.children().zip(y.children()));
                    x.a = y.a;
                    if x.op.arity() >= 2 {
                        x.b = y.b;
                    }
                    if x.op.arity() == 3 {
                        x.c = y.c;
                    }
                    if x != y {
                        return None;
                    }
                }
            }
        }
        Some(stored)
    }

    fn input(&mut self, src: &Context, e: Expr) -> Result<u32, Error> {
        let root = src.id(e)?;
        if let Some(id) = self.existing(src, root) {
            return Ok(id);
        }
        let id = self.transfer.copy(&mut self.cx, src, root)?;
        self.roots.insert(src.meta[root as usize].shash, id);
        Ok(id)
    }

    fn size(cx: &mut Context, sizes: &mut IdMap<u32, usize>, root: u32) -> usize {
        *sizes
            .entry(root)
            .or_insert_with(|| cx.post_order_ids(&[root]).len())
    }

    fn entry(&mut self, res: Res, own: Cost, parts: Vec<Arc<Entry>>) -> Entry {
        self.next_id += 1;
        Entry {
            id: self.next_id,
            res,
            own,
            total: own,
            parts,
            subst: Arc::from([]),
        }
    }
}

/// Maximum equivalence-hub tasks scheduled per question or hub stage.
const MAX_EQ_HUBS: usize = 32;

/// Polarity-canonicalized sample signature of a node: `pol` is bit 0 of the first sample
/// (when true, every sample was bitwise-negated before hashing into `(h1, h2)`), and
/// `konst` records whether every sample had one value.
#[derive(Copy, Clone, Debug)]
struct EqSig {
    h1: u64,
    h2: u64,
    pol: bool,
    konst: bool,
}

type EqSampled = IdMap<u32, EqSig>;

#[derive(Copy, Clone, Debug)]
struct EqCand {
    cand: u32,
    target: u32,
    rep: u32,
    everywhere: bool,
}

/// What the samples say of a node: whether it had one value at every point, its value at
/// the first, and whether something below it (or itself) varies. A function of the node.
type Sampled = IdMap<u32, (bool, BitVec, bool)>;

/// The sample points at which a set of assumptions holds, and what they say of the nodes
/// there. A function of the assumptions.
#[derive(Debug, Default)]
struct View {
    /// Symbols held at one value at every point: an assignment found by search, when the
    /// assumptions hold at no point otherwise.
    fixed: Model,
    /// Per point, whether the assumptions hold there.
    holds: Vec<bool>,
    /// They hold at every point, with nothing fixed: the samples are the store's own.
    all: bool,
    /// `fixed` came from a search.
    searched: bool,
    /// Assignments at which the assumptions may turn ([`probes`]).
    probes: Vec<Model>,
    /// The nodes that move at a point where the assumptions do not hold, or at a probe.
    moves: HashSet<u32>,
    sampled: Sampled,
    /// Deterministic `(seed, overrides)` points where the assumptions hold, for equivalence
    /// hubs under assumptions (including narrow ranges such as `x <u 16`).
    eq_ready: bool,
    eq_points: Vec<(u32, Model)>,
    eq_sampled: EqSampled,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
enum Looked {
    /// At some point, as the view says.
    Holds,
    /// At no point: an assignment is to be searched for.
    Search,
    /// At no point, with the assignment a search found.
    Nowhere,
}

/// The nodes whose value at every point was asked for.
type Watched = IdMap<u32, Vec<BitVec>>;

/// The value of a symbol at sample point `p`: zeros, ones, then seeded by the key, always
/// with the bits its declaration fixes.
fn point_value(key: &SymbolKey, w: Width, known: Option<crate::KnownBits>, p: u32) -> BitVec {
    let v = match p {
        0 => BitVec::zero(w),
        1 => BitVec::ones(w),
        _ => {
            let h = crate::hash::mix64(
                key.structural_hash() ^ u64::from(p).wrapping_mul(0x9e37_79b9_7f4a_7c15),
            );
            let limbs = [
                h,
                h.rotate_left(17) ^ 0x5851_f42d_4c95_7f2d,
                !h.rotate_left(29),
                h.rotate_left(41) ^ 0x1405_7b7e_f767_814f,
                crate::hash::mix64(h),
                crate::hash::mix64(!h),
                crate::hash::mix64(h ^ 0xa5a5),
                crate::hash::mix64(h.rotate_left(7)),
            ];
            BitVec::wrapping_from_limbs(w, &limbs)
        }
    };
    declared(v, known)
}

/// `v` with the bits a declaration fixes.
fn declared(v: BitVec, known: Option<crate::KnownBits>) -> BitVec {
    match known {
        Some(k) => {
            let v = BitVec::bin_unchecked(BinOp::Or, &v, &k.known_one());
            let keep = BitVec::un_unchecked(UnOp::Not, &k.known_zero());
            BitVec::bin_unchecked(BinOp::And, &v, &keep)
        }
        None => v,
    }
}

/// The symbols below `roots`: key, width and what is declared of each.
fn symbols_below(
    cx: &mut Context,
    roots: &[u32],
) -> Result<Vec<(SymbolKey, Width, Option<crate::KnownBits>)>, Error> {
    let roots: Vec<Expr> = roots.iter().map(|&i| cx.handle(i)).collect();
    let mut symbols = Vec::new();
    for id in cx.symbols_in(&roots)? {
        if let (Some(key), Some(w)) = (cx.symbol_key(id).cloned(), cx.symbol_width(id)) {
            let known = cx.find_symbol(&key).and_then(|s| cx.declared_at(s.index()));
            symbols.push((key, w, known));
        }
    }
    Ok(symbols)
}

/// The symbols below `roots`, each with its value at point `p`.
fn point_model(cx: &mut Context, roots: &[u32], p: u32) -> Result<Model, Error> {
    Ok(symbols_below(cx, roots)?
        .into_iter()
        .map(|(key, w, known)| {
            let v = point_value(&key, w, known, p);
            (key, v)
        })
        .collect())
}

/// Samples the nodes below `roots` into `known`, where they are not there yet, and returns
/// the values of the nodes `watch` at every point.
fn sample(
    cx: &mut Context,
    known: &mut Sampled,
    roots: &[u32],
    watch: &[u32],
    points: u32,
) -> Result<Watched, Error> {
    sample_where(cx, known, roots, watch, points, None)
}

impl View {
    /// Whether the view can tell what is constant because of the assumptions from what
    /// varies: not when it is the store's own, when a search fixed the assumptions'
    /// symbols (nothing over them varies then), or when they hold at a few points only.
    fn tells(&self) -> bool {
        let held = self.holds.iter().filter(|&&h| h).count();
        !self.all && !self.searched && held * 8 >= self.holds.len()
    }
}

/// Where [`sample_where`] counts: the points at which a set of assumptions holds.
struct Where<'a> {
    fixed: &'a [(SymbolKey, BitVec)],
    /// Per point; every point when `None`.
    holds: Option<&'a [bool]>,
    probes: &'a [Model],
    /// The nodes with another value at a point that is not counted, or at a probe.
    moves: &'a mut HashSet<u32>,
}

/// [`sample`] where a set of assumptions holds: with the symbols `fixed` held at their
/// values and only the points `holds` counted (a node's first value is at the first of
/// them). The values of `watch` are at every point, then at every probe.
fn sample_where(
    cx: &mut Context,
    known: &mut Sampled,
    roots: &[u32],
    watch: &[u32],
    points: u32,
    at_view: Option<Where<'_>>,
) -> Result<Watched, Error> {
    let n = points.max(2) as usize;
    let (fixed, holds, probes, mut moves) = match at_view {
        Some(w) => (w.fixed, w.holds, w.probes, Some(w.moves)),
        None => (&[][..], None, &[][..], None),
    };
    let total = n + probes.len();
    let blank = BitVec::zero(Width::W1);
    let mut watched: Watched = watch.iter().map(|&i| (i, vec![blank; total])).collect();
    // A node is sampled with everything below it.
    let missing: Vec<u32> = (roots.iter().copied())
        .filter(|i| !known.contains_key(i))
        .chain(watch.iter().copied())
        .collect();
    if missing.is_empty() {
        return Ok(watched);
    }
    let order = cx.post_order_ids(&missing);
    let handles: Vec<Expr> = order.iter().map(|&i| cx.handle(i)).collect();
    let symbols = symbols_below(cx, &missing)?;
    let mut first: Vec<BitVec> = Vec::new();
    let mut konst = vec![true; order.len()];
    let mut moved = vec![false; order.len()];
    let at: IdMap<u32, usize> = order.iter().enumerate().map(|(k, &i)| (i, k)).collect();
    // The points that count first: the others are compared with them.
    let counts = |p: usize| p < n && holds.is_none_or(|h| h.get(p).copied().unwrap_or(false));
    let turn = (0..total)
        .filter(|&p| counts(p))
        .chain((0..total).filter(|&p| !counts(p)));
    for p in turn {
        let mut env: HashMap<SymbolKey, BitVec> = symbols
            .iter()
            .map(|(key, w, known)| (key.clone(), point_value(key, *w, *known, p as u32)))
            .collect();
        let probe = probes.get(p.wrapping_sub(n)).map_or(&[][..], |m| &m[..]);
        for (key, v) in fixed.iter().chain(probe) {
            if let Some(slot) = env.get_mut(key) {
                *slot = *v;
            }
        }
        let vals = cx.eval(&handles, &env)?;
        for (&w, kept) in &mut watched {
            if let Some(&k) = at.get(&w) {
                kept[p] = vals[k];
            }
        }
        if !counts(p) {
            for (k, v) in vals.iter().enumerate() {
                moved[k] |= first.get(k).is_some_and(|f| f != v);
            }
        } else if first.is_empty() {
            first = vals;
        } else {
            for (k, v) in vals.iter().enumerate() {
                konst[k] &= *v == first[k];
            }
        }
    }
    if first.is_empty() {
        return Ok(watched);
    }
    for (k, &i) in order.iter().enumerate() {
        // (Operands come first in the order.)
        let varies = !konst[k]
            || cx
                .node(i)
                .children()
                .any(|c| known.get(&c).is_some_and(|x| x.2));
        known.insert(i, (konst[k], first[k], varies));
        if let Some(m) = moves.as_deref_mut()
            && moved[k]
        {
            m.insert(i);
        }
    }
    Ok(watched)
}

/// Assignments at which a comparison of the assumptions `es` may turn: one of their
/// symbols (the first eight by key) at 0, 1, all ones, or next to a constant they mention,
/// the others as at a point of their own. A node that is constant wherever the assumptions
/// hold and moves at one of these is constant because of them.
fn probes(cx: &mut Context, es: &[u32]) -> Result<Vec<Model>, Error> {
    let mut consts: Vec<BitVec> = (cx.post_order_ids(es).into_iter())
        .filter_map(|i| cx.const_val(i))
        .collect();
    consts.sort_by(|a, b| (a.width(), a.limbs()).cmp(&(b.width(), b.limbs())));
    consts.dedup();
    let mut out = Vec::new();
    for (key, w, known) in symbols_below(cx, es)?.into_iter().take(8) {
        let one = BitVec::wrapping_from_limbs(w, &[1]);
        let mut values = vec![BitVec::zero(w), one, BitVec::ones(w)];
        for c in consts.iter().filter(|c| c.width() == w).take(6) {
            values.push(BitVec::bin_unchecked(BinOp::Sub, c, &one));
            values.push(*c);
            values.push(BitVec::bin_unchecked(BinOp::Add, c, &one));
        }
        for v in values {
            out.push(vec![(key.clone(), declared(v, known))]);
        }
    }
    Ok(out)
}

/// The hubs nearest below the nodes `from` (those themselves, when they are hubs, except
/// `skip` when cutting a question's own root). A hub is a node with one value at the
/// samples though something below it varies: where noise cancels. Of a chain of such nodes
/// that only add a literal constant to the one below (or negate it, or mask it), the lowest
/// is the hub: what many questions share is the noise, and each has its own constant on top.
/// A 1-bit predicate that evaluates to its default/sparse side (`Eq == 0`, `Ne == 1`,
/// `And == 0`, `Or == 1`) at all random samples is almost always satisfiable rather than
/// unconditionally constant; skipping it as a bottom-up unconditional hub avoids spawning
/// doomed per-comparison proof tasks while preserving all word-width MBA hubs, `Eq == 1` /
/// `Ne == 0` identities, and assumption-driven hubs.
fn is_sparse_unconditional_bool_hub(cx: &Context, h: u32, val: &BitVec) -> bool {
    let n = cx.node(h);
    if n.width != 1 {
        return false;
    }
    let is_zero = val.is_zero();
    matches!(
        (n.op, is_zero),
        (OpCode::Eq | OpCode::And, true) | (OpCode::Ne | OpCode::Or, false)
    )
}

/// The hubs nearest below `from` (not taking `skip`, which is a question's own root, unless it
/// cancels below itself): where noise cancels or where a subtree evaluates to a single value.
fn hubs_below(
    cx: &Context,
    s: &Sampled,
    uncond: Option<(&Sampled, &HashSet<u32>)>,
    from: &[u32],
    split: &Split,
    skip: Option<u32>,
) -> Vec<u32> {
    let cancels = |i: u32| s.get(&i).is_some_and(|x| x.0 && x.2);
    let is_unconditional = |i: u32| match uncond {
        None => true,
        Some((us, moves)) => us.get(&i).is_some_and(|x| x.0) && !moves.contains(&i),
    };
    let mut seen: HashSet<u32> = HashSet::new();
    let mut stack: Vec<u32> = from.to_vec();
    let mut hubs = Vec::new();
    while let Some(i) = stack.pop() {
        if !seen.insert(i) || !s.get(&i).is_some_and(|x| x.2) {
            continue;
        }
        let n = cx.node(i);
        if Some(i) == skip || !cancels(i) {
            stack.extend(n.children());
            continue;
        }
        if split.bottom_up {
            // Where something that varies is cancelled; above that, constants meet.
            let meets = n.children().any(|c| s.get(&c).is_some_and(|x| !x.0));
            if !meets
                || (is_unconditional(i)
                    && s.get(&i)
                        .is_some_and(|x| is_sparse_unconditional_bool_hub(cx, i, &x.1)))
            {
                stack.extend(n.children());
            } else if cx
                .tree_size(cx.handle(i))
                .is_ok_and(|t| t >= split.min_nodes)
            {
                hubs.push(i);
            }
            continue;
        }
        let mut inner = n.children().filter(|&c| cx.node(c).op != OpCode::Const);
        match (inner.next(), inner.next()) {
            (Some(only), None) if cancels(only) => stack.push(only),
            _ if cx
                .tree_size(cx.handle(i))
                .is_ok_and(|t| t >= split.min_nodes) =>
            {
                hubs.push(i)
            }
            _ => {}
        }
    }
    hubs
}

#[inline]
fn hash_bv(mut h: u64, v: &BitVec) -> u64 {
    if v.width().bits() <= 64 {
        crate::hash::combine(h, v.limbs()[0])
    } else {
        for &l in v.limbs() {
            h = crate::hash::combine(h, l);
        }
        h
    }
}

#[inline]
fn mask_low(v: &BitVec, bits: u16) -> BitVec {
    let w = v.width();
    if bits >= w.bits() {
        return *v;
    }
    let shift = BitVec::wrapping_from_u64(w, u64::from(w.bits() - bits));
    let mask = BitVec::bin_unchecked(BinOp::LShr, &BitVec::ones(w), &shift);
    BitVec::bin_unchecked(BinOp::And, v, &mask)
}

/// Samples polarity-canonicalized signatures of nodes below `roots` into `known` across the
/// unconditional points `0..points.max(2)`.
fn sample_eq_unconditional(
    cx: &mut Context,
    known: &mut EqSampled,
    roots: &[u32],
    points: u32,
) -> Result<(), Error> {
    let missing: Vec<u32> = roots
        .iter()
        .copied()
        .filter(|i| !known.contains_key(i))
        .collect();
    if missing.is_empty() {
        return Ok(());
    }
    let n = points.max(2) as usize;
    let order = cx.post_order_ids(&missing);
    let handles: Vec<Expr> = order.iter().map(|&i| cx.handle(i)).collect();
    let symbols = symbols_below(cx, &missing)?;
    let mut first: Vec<BitVec> = Vec::new();
    let mut pol = vec![false; order.len()];
    let mut konst = vec![true; order.len()];
    let mut h1 = vec![0x6571_5f68_7562_3121u64; order.len()];
    let mut h2 = vec![0x6571_5f68_7562_3221u64; order.len()];
    for p in 0..n {
        let env: HashMap<SymbolKey, BitVec> = symbols
            .iter()
            .map(|(key, w, decl)| (key.clone(), point_value(key, *w, *decl, p as u32)))
            .collect();
        let vals = cx.eval(&handles, &env)?;
        if p == 0 {
            for (k, v) in vals.iter().enumerate() {
                pol[k] = v.bit(0).unwrap_or(false);
                let canon = if pol[k] {
                    BitVec::un_unchecked(UnOp::Not, v)
                } else {
                    *v
                };
                h1[k] = hash_bv(h1[k], &canon);
                h2[k] = hash_bv(h2[k], &canon);
            }
            first = vals;
        } else {
            for (k, v) in vals.iter().enumerate() {
                konst[k] &= *v == first[k];
                let canon = if pol[k] {
                    BitVec::un_unchecked(UnOp::Not, v)
                } else {
                    *v
                };
                h1[k] = hash_bv(h1[k], &canon);
                h2[k] = hash_bv(h2[k], &canon);
            }
        }
    }
    for (k, &i) in order.iter().enumerate() {
        known.entry(i).or_insert(EqSig {
            h1: h1[k],
            h2: h2[k],
            pol: pol[k],
            konst: konst[k],
        });
    }
    Ok(())
}

/// Evaluates `nodes` across the unconditional points `0..points.max(2)`.
fn eval_eq_unconditional(
    cx: &mut Context,
    nodes: &[u32],
    points: u32,
) -> Result<IdMap<u32, Vec<BitVec>>, Error> {
    if nodes.is_empty() {
        return Ok(IdMap::default());
    }
    let n = points.max(2) as usize;
    let handles: Vec<Expr> = nodes.iter().map(|&i| cx.handle(i)).collect();
    let symbols = symbols_below(cx, nodes)?;
    let blank = BitVec::zero(Width::W1);
    let mut out: IdMap<u32, Vec<BitVec>> = nodes.iter().map(|&i| (i, vec![blank; n])).collect();
    for p in 0..n {
        let env: HashMap<SymbolKey, BitVec> = symbols
            .iter()
            .map(|(key, w, decl)| (key.clone(), point_value(key, *w, *decl, p as u32)))
            .collect();
        let vals = cx.eval(&handles, &env)?;
        for (&node, &val) in nodes.iter().zip(&vals) {
            if let Some(slot) = out.get_mut(&node) {
                slot[p] = val;
            }
        }
    }
    Ok(out)
}

/// Populates `view.eq_points` with deterministic `(seed, overrides)` assignments at which
/// `assume` holds, supplementing sparse random hits with boundary probes and bit-masked
/// assignments of the assumptions' symbols.
fn ensure_view_eq_points(
    cx: &mut Context,
    assume: &Assumed,
    view: &mut View,
    points: u32,
) -> Result<(), Error> {
    if view.eq_ready {
        return Ok(());
    }
    let mut eq_points: Vec<(u32, Model)> = Vec::new();
    for (p, &held) in view.holds.iter().enumerate() {
        if held {
            eq_points.push((p as u32, view.fixed.clone()));
        }
    }
    if eq_points.len() < 16 && !view.searched {
        let es: Vec<u32> = assume.iter().map(|x| x.0).collect();
        let es_handles: Vec<Expr> = es.iter().map(|&i| cx.handle(i)).collect();
        let es_syms = symbols_below(cx, &es)?;
        let n = points.max(2);
        for (idx, probe) in view.probes.iter().enumerate() {
            if eq_points.len() >= 32 {
                break;
            }
            let seed = n.saturating_add(idx as u32);
            let mut env: HashMap<SymbolKey, BitVec> = es_syms
                .iter()
                .map(|(key, w, decl)| (key.clone(), point_value(key, *w, *decl, seed)))
                .collect();
            for (k, v) in view.fixed.iter().chain(probe) {
                if let Some(slot) = env.get_mut(k) {
                    *slot = *v;
                }
            }
            let vals = cx.eval(&es_handles, &env)?;
            if assume.iter().zip(&vals).all(|((_, f), v)| f.contains(v)) {
                let mut merged = view.fixed.clone();
                for (k, v) in probe {
                    match merged.iter_mut().find(|x| x.0 == *k) {
                        Some(slot) => slot.1 = *v,
                        None => merged.push((k.clone(), *v)),
                    }
                }
                eq_points.push((seed, merged));
            }
        }
        if eq_points.len() < 16 && !es_syms.is_empty() {
            let mut consts: Vec<BitVec> = cx
                .post_order_ids(&es)
                .into_iter()
                .filter_map(|i| cx.const_val(i))
                .collect();
            consts.sort_by(|a, b| (a.width(), a.limbs()).cmp(&(b.width(), b.limbs())));
            consts.dedup();
            const WIDTHS: [u16; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 40, 48];
            for step in 0..128u32 {
                if eq_points.len() >= 32 {
                    break;
                }
                let seed = 10_000 + step;
                let cap = WIDTHS[(step as usize) % WIDTHS.len()];
                let mut model = Model::with_capacity(es_syms.len());
                for (sym_idx, (key, w, decl)) in es_syms.iter().enumerate() {
                    let raw = point_value(
                        key,
                        *w,
                        None,
                        seed.wrapping_add((sym_idx as u32).wrapping_mul(257)),
                    );
                    let b = cap.min(w.bits());
                    let cand_v = if step < 64 {
                        mask_low(&raw, b)
                    } else if step < 96 {
                        let same_w: Vec<&BitVec> =
                            consts.iter().filter(|c| c.width() == *w).collect();
                        if !same_w.is_empty() {
                            let c = same_w[((step - 64) as usize) % same_w.len()];
                            let delta = mask_low(&raw, 4);
                            if step.is_multiple_of(2) {
                                BitVec::bin_unchecked(BinOp::Add, c, &delta)
                            } else {
                                BitVec::bin_unchecked(BinOp::Sub, c, &delta)
                            }
                        } else {
                            BitVec::un_unchecked(UnOp::Not, &mask_low(&raw, b))
                        }
                    } else {
                        BitVec::un_unchecked(UnOp::Not, &mask_low(&raw, b))
                    };
                    model.push((key.clone(), declared(cand_v, *decl)));
                }
                let env: HashMap<SymbolKey, BitVec> = model.iter().cloned().collect();
                let vals = cx.eval(&es_handles, &env)?;
                if assume.iter().zip(&vals).all(|((_, f), v)| f.contains(v)) {
                    eq_points.push((seed, model));
                }
            }
        }
    }
    view.eq_points = eq_points;
    view.eq_ready = true;
    Ok(())
}

/// Samples polarity-canonicalized signatures of nodes below `roots` into `known` across
/// `eq_points`.
fn sample_eq_at_points(
    cx: &mut Context,
    known: &mut EqSampled,
    roots: &[u32],
    eq_points: &[(u32, Model)],
) -> Result<(), Error> {
    if eq_points.len() < 2 {
        return Ok(());
    }
    let missing: Vec<u32> = roots
        .iter()
        .copied()
        .filter(|i| !known.contains_key(i))
        .collect();
    if missing.is_empty() {
        return Ok(());
    }
    let order = cx.post_order_ids(&missing);
    let handles: Vec<Expr> = order.iter().map(|&i| cx.handle(i)).collect();
    let symbols = symbols_below(cx, &missing)?;
    let mut first: Vec<BitVec> = Vec::new();
    let mut pol = vec![false; order.len()];
    let mut konst = vec![true; order.len()];
    let mut h1 = vec![0x6571_5f68_7562_3121u64; order.len()];
    let mut h2 = vec![0x6571_5f68_7562_3221u64; order.len()];
    for (idx, (seed, fixed)) in eq_points.iter().enumerate() {
        let mut env: HashMap<SymbolKey, BitVec> = symbols
            .iter()
            .map(|(key, w, decl)| (key.clone(), point_value(key, *w, *decl, *seed)))
            .collect();
        for (k, v) in fixed {
            if let Some(slot) = env.get_mut(k) {
                *slot = *v;
            }
        }
        let vals = cx.eval(&handles, &env)?;
        if idx == 0 {
            for (k, v) in vals.iter().enumerate() {
                pol[k] = v.bit(0).unwrap_or(false);
                let canon = if pol[k] {
                    BitVec::un_unchecked(UnOp::Not, v)
                } else {
                    *v
                };
                h1[k] = hash_bv(h1[k], &canon);
                h2[k] = hash_bv(h2[k], &canon);
            }
            first = vals;
        } else {
            for (k, v) in vals.iter().enumerate() {
                konst[k] &= *v == first[k];
                let canon = if pol[k] {
                    BitVec::un_unchecked(UnOp::Not, v)
                } else {
                    *v
                };
                h1[k] = hash_bv(h1[k], &canon);
                h2[k] = hash_bv(h2[k], &canon);
            }
        }
    }
    for (k, &i) in order.iter().enumerate() {
        known.entry(i).or_insert(EqSig {
            h1: h1[k],
            h2: h2[k],
            pol: pol[k],
            konst: konst[k],
        });
    }
    Ok(())
}

/// Evaluates `nodes` across `eq_points`.
fn eval_eq_at_points(
    cx: &mut Context,
    nodes: &[u32],
    eq_points: &[(u32, Model)],
) -> Result<IdMap<u32, Vec<BitVec>>, Error> {
    if nodes.is_empty() || eq_points.is_empty() {
        return Ok(IdMap::default());
    }
    let handles: Vec<Expr> = nodes.iter().map(|&i| cx.handle(i)).collect();
    let symbols = symbols_below(cx, nodes)?;
    let blank = BitVec::zero(Width::W1);
    let m = eq_points.len();
    let mut out: IdMap<u32, Vec<BitVec>> = nodes.iter().map(|&i| (i, vec![blank; m])).collect();
    for (idx, (seed, fixed)) in eq_points.iter().enumerate() {
        let mut env: HashMap<SymbolKey, BitVec> = symbols
            .iter()
            .map(|(key, w, decl)| (key.clone(), point_value(key, *w, *decl, *seed)))
            .collect();
        for (k, v) in fixed {
            if let Some(slot) = env.get_mut(k) {
                *slot = *v;
            }
        }
        let vals = cx.eval(&handles, &env)?;
        for (&node, &val) in nodes.iter().zip(&vals) {
            if let Some(slot) = out.get_mut(&node) {
                slot[idx] = val;
            }
        }
    }
    Ok(out)
}

/// Whether `cand` and `other` rebuild to one node once lower equivalences in `canon` hold.
fn is_congruent(cx: &Context, cand: u32, other: u32, canon: &IdMap<u32, (u32, bool)>) -> bool {
    let (nc, no) = (cx.node(cand), cx.node(other));
    if nc.op != no.op || nc.width != no.width || nc.aux != no.aux {
        return false;
    }
    let arity = nc.op.arity();
    if arity == 0 || (arity == 1 && (nc.b != no.b || nc.c != no.c)) || (arity == 2 && nc.c != no.c)
    {
        return false;
    }
    match arity {
        1 => canon.get(&nc.a) == canon.get(&no.a),
        2 => {
            let (Some(&ca0), Some(&ca1)) = (canon.get(&nc.a), canon.get(&nc.b)) else {
                return false;
            };
            let (Some(&cb0), Some(&cb1)) = (canon.get(&no.a), canon.get(&no.b)) else {
                return false;
            };
            let comm = nc.op.as_bin().is_some_and(BinOp::is_commutative)
                || matches!(nc.op, OpCode::Eq | OpCode::Ne);
            (ca0 == cb0 && ca1 == cb1) || (comm && ca0 == cb1 && ca1 == cb0)
        }
        3 if nc.op == OpCode::Select => {
            let (Some(&cc), Some(&ct), Some(&ce)) =
                (canon.get(&nc.a), canon.get(&nc.b), canon.get(&nc.c))
            else {
                return false;
            };
            let (Some(&oc), Some(&ot), Some(&oe)) =
                (canon.get(&no.a), canon.get(&no.b), canon.get(&no.c))
            else {
                return false;
            };
            (cc == oc && ct == ot && ce == oe)
                || (cc.0 == oc.0 && cc.1 != oc.1 && ct == oe && ce == ot)
        }
        3 => {
            canon.get(&nc.a) == canon.get(&no.a)
                && canon.get(&nc.b) == canon.get(&no.b)
                && canon.get(&nc.c) == canon.get(&no.c)
        }
        _ => false,
    }
}

/// Exact sample-equivalent (or bitwise-complement) pairs `(cand, target, rep)` among the
/// varying nodes below `from`, verified across all active sample points via `eval_exact`.
fn find_eq_candidates(
    cx: &mut Context,
    from: &[u32],
    min_nodes: u32,
    sigs: &EqSampled,
    eval_exact: impl FnOnce(&mut Context, &[u32]) -> Result<IdMap<u32, Vec<BitVec>>, Error>,
) -> Result<Vec<(u32, u32, u32)>, Error> {
    let order = cx.post_order_ids(from);
    let mut pos_map: IdMap<u32, u32> = IdMap::default();
    let mut bucket_idx: HashMap<(u16, u64, u64), usize> = HashMap::new();
    let mut buckets: Vec<Vec<u32>> = Vec::new();
    for (pos, &u) in order.iter().enumerate() {
        pos_map.insert(u, pos as u32);
        let op = cx.node(u).op;
        if matches!(op, OpCode::Const | OpCode::Not) {
            continue;
        }
        let Some(sig) = sigs.get(&u) else {
            continue;
        };
        if sig.konst {
            continue;
        }
        let key = (cx.wid(u), sig.h1, sig.h2);
        match bucket_idx.get(&key).copied() {
            Some(b) => buckets[b].push(u),
            None => {
                bucket_idx.insert(key, buckets.len());
                buckets.push(vec![u]);
            }
        }
    }
    buckets.retain(|b| b.len() >= 2 && b.iter().any(|&u| cx.meta[u as usize].tree >= min_nodes));
    if buckets.is_empty() {
        return Ok(Vec::new());
    }
    let verify_nodes: Vec<u32> = buckets.iter().flatten().copied().collect();
    let exact = eval_exact(cx, &verify_nodes)?;
    let mut classes: Vec<Vec<(u32, bool)>> = Vec::new();
    for bucket in buckets {
        let mut sub: Vec<Vec<(u32, bool)>> = Vec::new();
        for u in bucket {
            let pol_u = sigs[&u].pol;
            let Some(vals_u) = exact.get(&u) else {
                continue;
            };
            let matched = sub.iter_mut().find(|cls| {
                let (v, pol_v) = cls[0];
                let vals_v = &exact[&v];
                if pol_u == pol_v {
                    vals_u == vals_v
                } else {
                    vals_u
                        .iter()
                        .zip(vals_v)
                        .all(|(a, b)| *a == BitVec::un_unchecked(UnOp::Not, b))
                }
            });
            match matched {
                Some(cls) => cls.push((u, pol_u)),
                None => sub.push(vec![(u, pol_u)]),
            }
        }
        for mut cls in sub {
            if cls.len() < 2
                || !cls
                    .iter()
                    .any(|&(u, _)| cx.meta[u as usize].tree >= min_nodes)
            {
                continue;
            }
            cls.sort_by_key(|&(u, _)| {
                let m = cx.meta[u as usize];
                (m.tree, m.height, m.shash, pos_map[&u])
            });
            let (rep, _) = cls[0];
            // Ensure `rep` never depends on any retained `cand`.
            let mut rep_cone: HashSet<u32> = HashSet::new();
            let mut stack = vec![rep];
            rep_cone.insert(rep);
            while let Some(x) = stack.pop() {
                for c in cx.node(x).children() {
                    if rep_cone.insert(c) {
                        stack.push(c);
                    }
                }
            }
            let mut valid = Vec::with_capacity(cls.len());
            valid.push(cls[0]);
            for &(cand, cand_pol) in &cls[1..] {
                if !rep_cone.contains(&cand) {
                    valid.push((cand, cand_pol));
                }
            }
            if valid.len() >= 2 {
                classes.push(valid);
            }
        }
    }
    if classes.is_empty() {
        return Ok(Vec::new());
    }
    let mut class_target: IdMap<u32, (u32, bool)> = IdMap::default();
    for cls in &classes {
        let (rep, rep_pol) = cls[0];
        for &(u, u_pol) in cls {
            class_target.insert(u, (rep, u_pol != rep_pol));
        }
    }
    let mut canon: IdMap<u32, (u32, bool)> = IdMap::default();
    for &u in &order {
        let n = cx.node(u);
        let mapped = if n.op == OpCode::Not {
            let &(b, p) = canon.get(&n.a).unwrap_or(&(n.a, false));
            (b, !p)
        } else if let Some(&t) = class_target.get(&u) {
            t
        } else {
            (u, false)
        };
        canon.insert(u, mapped);
    }
    let mut out = Vec::new();
    for cls in classes {
        let (rep, rep_pol) = cls[0];
        let mut kept: Vec<(u32, bool)> = vec![cls[0]];
        for &(cand, cand_pol) in &cls[1..] {
            if kept.iter().any(|&(other, other_pol)| {
                other_pol == cand_pol && is_congruent(cx, cand, other, &canon)
            }) {
                continue;
            }
            let inverted = cand_pol != rep_pol;
            let target = if inverted {
                cx.c_un(UnOp::Not, rep)?
            } else {
                rep
            };
            if target == cand {
                continue;
            }
            kept.push((cand, cand_pol));
            out.push((cand, target, rep));
        }
    }
    Ok(out)
}

/// The terms of the chain of `op` at `i`: its operands, and theirs while they are `op` too.
fn chain(cx: &Context, i: u32, op: OpCode, terms: &mut Vec<u32>) {
    let mut stack = vec![i];
    while let Some(j) = stack.pop() {
        let n = cx.node(j);
        if n.op == op && terms.len() + stack.len() < 4096 {
            stack.push(n.b);
            stack.push(n.a);
        } else {
            terms.push(j);
        }
    }
}

/// `roots` with their chains of `+` and of `^` regrouped: the terms that read a symbol in
/// common are summed together where that sum is constant at the samples (then a hub) and
/// the chain as written is not. Associativity and commutativity only, through the
/// constructors: each result equals its root at every value. Returns how many chains changed.
fn regroup(
    cx: &mut Context,
    known: &mut Sampled,
    roots: &mut [u32],
    points: u32,
    min_terms: usize,
) -> Result<u64, Error> {
    // The symbols each node reads, as a small set; a question over more symbols than fit
    // is left as it is.
    let order = cx.post_order_ids(roots);
    let mut slot: HashMap<u32, u32> = HashMap::new();
    let mut reads: IdMap<u32, u128> = IdMap::default();
    for &i in &order {
        let n = cx.node(i);
        let set = match n.op {
            OpCode::Sym => {
                let next = slot.len() as u32;
                let k = *slot.entry(i).or_insert(next);
                if k >= 128 {
                    return Ok(0);
                }
                1u128 << k
            }
            _ => n.children().fold(0, |acc, c| acc | reads[&c]),
        };
        reads.insert(i, set);
    }
    // The chains, from their tops: a node of the operator that no chain above it took.
    let mut inner: HashSet<u32> = HashSet::new();
    let mut candidates: Vec<(u32, OpCode, Vec<Vec<u32>>)> = Vec::new();
    for &i in order.iter().rev() {
        let n = cx.node(i);
        if !matches!(n.op, OpCode::Add | OpCode::Xor) || inner.contains(&i) {
            continue;
        }
        let mut terms = Vec::new();
        chain(cx, i, n.op, &mut terms);
        for &t in &[n.a, n.b] {
            let mut stack = vec![t];
            while let Some(j) = stack.pop() {
                let m = cx.node(j);
                if m.op == n.op && inner.insert(j) {
                    stack.push(m.a);
                    stack.push(m.b);
                }
            }
        }
        if terms.len() < min_terms {
            continue;
        }
        // Groups of terms joined by a symbol in common, in the order of their first term.
        let mut groups: Vec<(u128, Vec<u32>)> = Vec::new();
        for &t in &terms {
            let set = reads[&t];
            let mut joined: (u128, Vec<u32>) = (set, vec![t]);
            let mut k = 0;
            let mut place = None;
            while k < groups.len() {
                if set != 0 && groups[k].0 & joined.0 != 0 {
                    let g = groups.remove(k);
                    joined.0 |= g.0;
                    let mut all = g.1;
                    all.append(&mut joined.1);
                    joined.1 = all;
                    place.get_or_insert(k);
                    // A merged group may now touch earlier ones.
                    k = 0;
                    continue;
                }
                k += 1;
            }
            match place {
                Some(p) => groups.insert(p.min(groups.len()), joined),
                None => groups.push(joined),
            }
        }
        if groups.len() < 2 || groups.iter().all(|g| g.1.len() < 2) {
            continue;
        }
        candidates.push((i, n.op, groups.into_iter().map(|g| g.1).collect()));
    }
    if candidates.is_empty() {
        return Ok(0);
    }
    // Each group of several terms, summed; the samples say which are constant.
    let bin = |op: OpCode| {
        if op == OpCode::Add {
            BinOp::Add
        } else {
            BinOp::Xor
        }
    };
    let mut sums: Vec<Vec<Option<u32>>> = Vec::new();
    let mut probe: Vec<u32> = Vec::new();
    for (_, op, groups) in &candidates {
        let mut row = Vec::new();
        for g in groups {
            if g.len() < 2 {
                row.push(None);
                continue;
            }
            let mut acc = g[0];
            for &t in &g[1..] {
                acc = cx.c_bin(bin(*op), acc, t)?;
            }
            probe.push(acc);
            row.push(Some(acc));
        }
        sums.push(row);
    }
    let mut all: Vec<u32> = roots.to_vec();
    all.extend_from_slice(&probe);
    sample(cx, known, &all, &[], points)?;
    let konst = |i: u32| known.get(&i).is_some_and(|x| x.0);
    let mut map: Vec<(Expr, Expr)> = Vec::new();
    for ((i, op, groups), row) in candidates.iter().zip(&sums) {
        // Worth it when a group is constant though one of its terms is not, and the chain
        // is not constant as a whole (then it is a hub as written).
        let folds = |g: &Vec<u32>, sum: &Option<u32>| {
            sum.is_some_and(konst) && g.iter().any(|&t| !konst(t))
        };
        if konst(*i) || !groups.iter().zip(row).any(|(g, sum)| folds(g, sum)) {
            continue;
        }
        // The constant groups as their sums, the other terms as they were, in order.
        let mut acc: Option<u32> = None;
        for (g, sum) in groups.iter().zip(row) {
            let parts: Vec<u32> = match sum {
                Some(x) if folds(g, sum) => vec![*x],
                _ => g.clone(),
            };
            for t in parts {
                acc = Some(match acc {
                    None => t,
                    Some(a) => cx.c_bin(bin(*op), a, t)?,
                });
            }
        }
        if let Some(a) = acc
            && a != *i
        {
            map.push((cx.handle(*i), cx.handle(a)));
        }
    }
    if map.is_empty() {
        return Ok(0);
    }
    let handles: Vec<Expr> = roots.iter().map(|&i| cx.handle(i)).collect();
    let new = cx.substitute(&handles, &map)?;
    for (r, e) in roots.iter_mut().zip(new) {
        *r = cx.id(e)?;
    }
    Ok(map.len() as u64)
}

/// The condition to split the claim `root` on: the one the selects below it test most
/// or, when it has no select, the smallest comparison among the claims it is made of by
/// `&`, `|`, `^` and `~` (ties: by the nodes' own hashes, which no context changes).
fn condition(cx: &mut Context, root: u32) -> Option<u32> {
    let mut count: HashMap<u32, u32> = HashMap::new();
    for i in cx.post_order_ids(&[root]) {
        let n = cx.node(i);
        if n.op == OpCode::Select && cx.const_val(n.a).is_none() {
            *count.entry(n.a).or_default() += 1;
        }
    }
    let tested = count
        .into_iter()
        .max_by_key(|&(c, n)| {
            let h = cx.structural_hash(cx.handle(c)).unwrap_or(0);
            (n, h, cx.tree_size(cx.handle(c)).unwrap_or(0))
        })
        .map(|(c, _)| c);
    if tested.is_some() {
        return tested;
    }
    let mut atoms: Vec<u32> = Vec::new();
    let mut seen: HashSet<u32> = HashSet::new();
    let mut stack = vec![root];
    while let Some(i) = stack.pop() {
        if cx.wid(i) != 1 || !seen.insert(i) {
            continue;
        }
        let n = cx.node(i);
        match n.op {
            OpCode::And | OpCode::Or | OpCode::Xor | OpCode::Not => stack.extend(n.children()),
            OpCode::Const | OpCode::Sym => {}
            _ if i != root => atoms.push(i),
            _ => {}
        }
    }
    atoms.into_iter().min_by_key(|&c| {
        let h = cx.structural_hash(cx.handle(c)).unwrap_or(0);
        (cx.tree_size(cx.handle(c)).unwrap_or(0), h)
    })
}

/// A task for a worker: a context of its own holding the root and the constraints.
struct Spec {
    job: usize,
    simplify: bool,
    light: bool,
    factor: bool,
    hub: bool,
    /// Whether the root is this constant: the engine on the root first.
    constant: Option<BitVec>,
    cx: Context,
    root: Expr,
    assume: Vec<(Expr, Facts)>,
    wanted: Wanted,
}

/// What a worker made of a task.
struct Solved {
    job: usize,
    cx: Context,
    /// `None`: stopped by its cancel flags.
    res: Option<SolvedRes>,
    cost: Cost,
}

enum SolvedRes {
    Simplified(Expr, End),
    Outcome(Outcome),
}

enum Step {
    Solve(Box<Spec>),
    /// Waiting for tasks, finished, or cancelled.
    Settled,
}

/// The tasks a host's helper takes before its thread is others' again.
const TURN: usize = 16;

/// Where the other workers of a call are.
#[derive(Copy, Clone)]
enum Place<'s, 'e> {
    /// On threads started for the call and joined when it ends, as many as there are left.
    Own(&'s std::thread::Scope<'s, 'e>, &'s Threads),
    /// Wherever the host runs them; `guest` where this worker is one of them.
    Host { host: &'s Host, guest: bool },
}

/// Questions answered in batches, on the caller's threads, with a store of what was proved.
/// See the [module](self).
///
/// Calls of one session take turns, also from several threads: its store is their workspace.
/// Questions that have nothing in common are answered side by side by a session each. Asking
/// a session from inside one of its own tasks (from an MBA solver it uses, say) waits forever.
pub struct Session {
    inner: Arc<Inner>,
    helpers: Option<Arc<dyn Helpers>>,
}

/// What workers need of a session: nothing of its caller's stack.
struct Inner {
    config: Config,
    simplifiers: Simplifiers,
    store: Mutex<Stores>,
    wake: Condvar,
    /// One call at a time: the store's context is the calls' workspace.
    gate: Gate,
}

impl core::fmt::Debug for Session {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Session")
            .field("config", &self.inner.config)
            .finish_non_exhaustive()
    }
}

impl Session {
    /// A session with an empty store and engines of its own.
    pub fn new(config: Config) -> Session {
        #[cfg(feature = "mba")]
        let simplifiers = match config.mba {
            Some(m) => Simplifiers::new().with_mba(m),
            None => Simplifiers::new(),
        };
        #[cfg(not(feature = "mba"))]
        let simplifiers = Simplifiers::new();
        Session::with_simplifiers(config, simplifiers)
    }

    /// A session that simplifies with these engines (a solver shared with other sessions,
    /// say: its memo answers as solving again would, so sharing it changes no answer).
    /// [`Config::mba`] is then theirs to have set.
    pub fn with_simplifiers(mut config: Config, simplifiers: Simplifiers) -> Session {
        config.prove.certificate = false;
        config
            .hub
            .get_or_insert_with(|| config.prove.with_escalation(false))
            .certificate = false;
        Session {
            inner: Arc::new(Inner {
                config,
                simplifiers,
                store: Mutex::new(Stores::default()),
                wake: Condvar::new(),
                gate: Gate::default(),
            }),
            helpers: None,
        }
    }

    /// Gets its calls' helpers from `helpers`, which other sessions can share, and starts no
    /// threads of its own. The calling thread works in any case, and a call without a helper
    /// is done by it alone. Answers and costs are the same wherever helpers run.
    ///
    /// Sessions may be asked from inside the tasks of others that share the helpers: no call
    /// waits for a helper to come.
    ///
    /// ```
    /// use std::sync::Arc;
    /// use bitwright::batch::{Answer, Ask, Config, Pool, Session};
    /// use bitwright::{Context, ParseOptions};
    ///
    /// // Four callers, and four helpers between them.
    /// let pool = Arc::new(Pool::new(4));
    /// std::thread::scope(|s| {
    ///     for _ in 0..4 {
    ///         let session = Session::new(Config::default()).with_helpers(pool.clone());
    ///         s.spawn(move || {
    ///             let mut cx = Context::new();
    ///             let p = cx.parse("(x:32 ^ y:32) + 2 * (x & y) == x + y", &ParseOptions::default())?;
    ///             assert_eq!(session.run(&mut cx, &[Ask::valid(p)])?[0].answer, Answer::Proved);
    ///             Ok::<(), bitwright::Error>(())
    ///         });
    ///     }
    /// });
    /// ```
    #[must_use]
    pub fn with_helpers(mut self, helpers: Arc<dyn Helpers>) -> Session {
        self.helpers = Some(helpers);
        self
    }

    /// Its configuration.
    pub fn config(&self) -> &Config {
        &self.inner.config
    }

    /// What it has done so far.
    pub fn stats(&self) -> Stats {
        self.inner.lock().stats()
    }

    /// Empties the store. The next answers are the same, and take the time they first did.
    pub fn forget(&self) {
        let _turn = self.inner.gate.enter();
        self.inner.lock().flush();
    }

    /// Answers `asks`, questions about expressions of `cx`: `replies[i]` answers `asks[i]`.
    /// The calling thread and up to [`Config::threads`]` - 1` others decide them: threads
    /// started here and gone when this returns, or [shared helpers](Self::with_helpers).
    /// Independent hubs of a single question can also use those threads. Results that are
    /// expressions are built in `cx`.
    ///
    /// While another thread's call is under way this one waits. It gives up waiting once
    /// every one of its questions is [cancelled](Ask::cancellable).
    ///
    /// An error is of the questions as posed (an expression of another context, widths
    /// that do not fit) or a broken invariant; a question not decided is an
    /// [`Answer::Unknown`], not an error.
    pub fn run(&self, cx: &mut Context, asks: &[Ask<'_>]) -> Result<Vec<Reply>, Error> {
        Ok(self.run_contexts(&mut [(cx, asks)])?.remove(0))
    }

    /// Answers several independent contexts in one call. `replies[i][j]` answers
    /// question `j` of group `i`. Each expression and assumption set must belong to
    /// its own group's context. Simplifications are returned to that context.
    ///
    /// All groups use one worker pool. A group joins the first store with matching
    /// configuration and registry instance where every referenced symbol agrees in
    /// width, sort and declared bits. In that store, identical questions share work
    /// when their ordered constraints match. Incompatible groups use separate stores,
    /// still scheduled together. Each store has its source context's arena limit.
    /// Only stores used in the latest nonempty call are retained, subject to
    /// [`Config::store_nodes`] on their combined size. As with
    /// [`Self::run`], a malformed question fails the entire call and a cancelled
    /// question can still receive a shared result. It does not where all of the
    /// call's questions were cancelled while it waited for another call to end.
    pub fn run_contexts(
        &self,
        groups: &mut [(&mut Context, &[Ask<'_>])],
    ) -> Result<Vec<Vec<Reply>>, Error> {
        let inner = &self.inner;
        let turn = inner.gate.try_enter().or_else(|| {
            let asks = groups.iter().flat_map(|(_, asks)| asks.iter());
            let cancels: Option<Vec<&Cancel>> = asks.map(|a| a.cancel.as_ref()).collect();
            match cancels {
                Some(all) if !all.is_empty() => {
                    (inner.gate).enter_unless(|| all.iter().all(|c| c.is_cancelled()))
                }
                _ => Some(inner.gate.enter()),
            }
        });
        let Some(_turn) = turn else {
            return inner.give_up(groups);
        };
        let called = catch_unwind(AssertUnwindSafe(|| {
            inner.call(self.helpers.as_ref(), groups)
        }));
        let mut stores = inner.lock();
        if called.is_err() {
            // What the panic left half done is not known: answers are found again.
            stores.flush();
        }
        stores.end_call();
        drop(stores);
        called.unwrap_or_else(|panic| resume_unwind(panic))
    }
}

impl Inner {
    fn lock(&self) -> MutexGuard<'_, Stores> {
        self.store.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The replies to questions cancelled before their call began. A malformed one is an
    /// error even so.
    fn give_up(&self, groups: &[(&mut Context, &[Ask<'_>])]) -> Result<Vec<Vec<Reply>>, Error> {
        let given_up = Reply {
            answer: Answer::Cancelled,
            cost: Cost::default(),
            source: Source::Solved,
        };
        (groups.iter())
            .map(|(cx, asks)| {
                Self::declarations(cx, asks)?;
                self.import(&mut Store::new(cx), cx, asks)?;
                Ok(vec![given_up.clone(); asks.len()])
            })
            .collect()
    }

    fn call(
        self: &Arc<Self>,
        helpers: Option<&Arc<dyn Helpers>>,
        groups: &mut [(&mut Context, &[Ask<'_>])],
    ) -> Result<Vec<Vec<Reply>>, Error> {
        let mut stores = self.lock();
        if stores.slots.iter().map(|st| st.cx.len()).sum::<usize>() > self.config.store_nodes {
            stores.flush();
        }
        let mut fresh = vec![Vec::new(); stores.slots.len()];
        let mut planned = Vec::with_capacity(groups.len());
        for (cx, asks) in groups.iter() {
            if asks.is_empty() {
                planned.push(None);
                continue;
            }
            // In short-lived contexts it is cheaper to check every
            // declaration than to walk the DAG just to find its inputs.
            // A conflict may be unrelated to these roots, so in that
            // case fall back to the exact reachable set.
            let first = stores.slots.first().is_some_and(|st| {
                cx.symbols.entries.len() <= 64
                    && cx.arr_symbols.entries.is_empty()
                    && st.compatible(cx, cx.symbols.entries.iter().map(|s| s.node))
            });
            let symbols = if first {
                for a in *asks {
                    if let Some(asm) = a.assumptions {
                        asm.check_context(cx)?;
                    }
                }
                Vec::new()
            } else {
                Self::declarations(cx, asks)?
            };
            let slot = stores
                .slots
                .iter()
                .position(|st| st.compatible(cx, symbols.iter().copied()))
                .unwrap_or_else(|| {
                    // As in run, replace a single incompatible workspace between calls.
                    if groups.len() == 1 && !stores.slots.is_empty() {
                        stores.flush();
                        fresh.clear();
                    }
                    let i = stores.slots.len();
                    stores.slots.push(Store::new(cx));
                    fresh.push(Vec::new());
                    i
                });
            let tops = self.plan(&mut stores.slots[slot], cx, asks, &mut fresh[slot])?;
            planned.push(Some((slot, tops)));
        }
        let mut pending = 0;
        for (slot, jobs) in fresh.iter().enumerate() {
            let st = &mut stores.slots[slot];
            // All groups have been validated and duplicate asks have joined
            // their cancel flags. Only live asks should enter the worker
            // queue or be sampled and cut. Stored replies are not in `fresh`.
            for &j in jobs {
                let job = &st.graph.jobs[j];
                if job.wanted.stopped() {
                    self.cancel(st, j, Cost::default());
                } else if matches!(job.plan, Plan::Leaf | Plan::Refine(_)) {
                    self.ready_if(st, j);
                }
            }
            self.plan_asks(st, jobs)?;
            pending += st.graph.open;
            stores.enqueue(slot);
        }
        stores.workers = usize::from(pending > 0);
        if pending > 0 {
            let most = match self.config.threads {
                0 => crate::threads::machine(),
                n => n,
            };
            match helpers {
                None => {
                    drop(stores);
                    let threads = Threads::with_others(most - 1);
                    std::thread::scope(|scope| self.work(Place::Own(scope, &threads)));
                }
                Some(helpers) => {
                    let host = Host {
                        helpers: helpers.clone(),
                        over: Arc::default(),
                        most,
                    };
                    stores.host = Some(host.clone());
                    drop(stores);
                    self.work(Place::Host {
                        host: &host,
                        guest: false,
                    });
                }
            }
            stores = self.lock();
        }
        match stores.stop.take() {
            Some(Stop::Error(e)) => return Err(e),
            Some(Stop::Panic(panic)) => resume_unwind(panic),
            None => {}
        }
        groups
            .iter_mut()
            .zip(planned)
            .map(|((cx, _), plan)| match plan {
                Some((slot, tops)) => Self::replies(&stores.slots[slot], cx, &tops),
                None => Ok(Vec::new()),
            })
            .collect()
    }

    fn replies(st: &Store, cx: &mut Context, tops: &[(usize, bool)]) -> Result<Vec<Reply>, Error> {
        let graph = &st.graph;
        let mut replies = Vec::with_capacity(tops.len());
        for &(j, was_stored) in tops {
            let job = &graph.jobs[j];
            replies.push(match &job.state {
                State::Done(entry) => {
                    let answer = match &entry.res {
                        Res::Simplified { expr, end } => {
                            let e = st.cx.handle(*expr);
                            Answer::Simplified {
                                expr: cx.import(&st.cx, &[e])?[0],
                                end: *end,
                            }
                        }
                        Res::Constant(v) => Answer::Constant(*v),
                        Res::Varies(m) => Answer::Varies(m.clone()),
                        Res::Proved => Answer::Proved,
                        Res::Refuted(m) => Answer::Refuted(m.clone()),
                        Res::Unknown(why) => {
                            Answer::Unknown(import_unknown(cx, &st.cx, why.clone())?)
                        }
                    };
                    Reply {
                        answer,
                        cost: entry.total,
                        source: match was_stored {
                            true => Source::Stored,
                            false => Source::Solved,
                        },
                    }
                }
                _ => Reply {
                    answer: Answer::Cancelled,
                    cost: spent_below(graph, j),
                    source: Source::Solved,
                },
            });
        }
        Ok(replies)
    }

    /// Copies questions into the store, collecting all new jobs before planning hubs.
    fn plan(
        &self,
        st: &mut Store,
        src: &Context,
        asks: &[Ask<'_>],
        fresh: &mut Vec<usize>,
    ) -> Result<Vec<(usize, bool)>, Error> {
        let keys = self.import(st, src, asks)?;
        st.stats.asks += asks.len() as u64;
        let mut tops = Vec::with_capacity(asks.len());
        for (key, ask) in keys.into_iter().zip(asks) {
            let wanted = match &ask.cancel {
                Some(c) => Wanted {
                    always: false,
                    flags: vec![c.clone()],
                },
                None => Wanted {
                    always: true,
                    flags: Vec::new(),
                },
            };
            let had = st.done.contains_key(&key);
            let known = st.graph.by_key.contains_key(&key);
            if had {
                st.stats.asks_stored += 1;
            } else if known {
                st.stats.asks_repeated += 1;
            }
            let j = self.job(st, key, &wanted);
            if !had && !known {
                fresh.push(j);
            }
            if st.graph.tops.insert(j) && !matches!(st.graph.jobs[j].state, State::Done(_)) {
                st.graph.open += 1;
            }
            tops.push((j, had));
        }
        Ok(tops)
    }

    /// The asks' keys: their expressions copied into the store's context.
    fn import(&self, st: &mut Store, src: &Context, asks: &[Ask<'_>]) -> Result<Vec<Key>, Error> {
        let mut keys = Vec::with_capacity(asks.len());
        for a in asks {
            let before = st.cx.len();
            let (what, id) = match a.kind {
                Kind::Simplify(e) => {
                    // A whole simplification always returns an expression, even at
                    // a limit. Its wrapper would only duplicate the key, answer,
                    // constraints and dependency edge in the persistent store.
                    let split = self.config.split;
                    let what = if split.whole_first || !(split.hubs || split.equivalences) {
                        self.simplification()
                    } else {
                        What::AskSimplify
                    };
                    (what, st.input(src, e)?)
                }
                Kind::Constant(e) => (What::AskConstant, st.input(src, e)?),
                Kind::Valid(p) => {
                    let w = src.wid(src.id(p)?);
                    if w != 1 {
                        return Err(crate::WidthError::Mismatch { left: 1, right: w }.into());
                    }
                    (What::AskValid(0), st.input(src, p)?)
                }
                Kind::Equal(x, y) => {
                    let both = st.cx.import(src, &[x, y])?;
                    (
                        What::AskValid(0),
                        st.cx.cmp(CmpOp::Eq, both[0], both[1])?.index(),
                    )
                }
            };
            let mut assume = Vec::new();
            if let Some(asm) = a.assumptions {
                for (_, e, facts) in asm.constraints() {
                    let e = st.cx.import(src, &[e])?[0];
                    assume.push((st.cx.id(e)?, facts));
                }
            }
            let n = if assume.is_empty() {
                if self.config.adaptive {
                    st.shape(id).0
                } else {
                    Store::size(&mut st.cx, &mut st.sizes, id)
                }
            } else {
                let mut all = vec![id];
                all.extend(assume.iter().map(|x| x.0));
                st.cx.post_order_ids(&all).len()
            };
            st.stats.nodes_asked += n as u64;
            st.stats.nodes_new += (st.cx.len() - before) as u64;
            keys.push(Key {
                what,
                root: id,
                assume: assume.into(),
                k: None,
            });
        }
        Ok(keys)
    }

    /// Only symbols reachable from the questions and constraints can affect them.
    fn declarations(src: &Context, asks: &[Ask<'_>]) -> Result<Vec<u32>, Error> {
        let mut roots: Vec<Expr> = Vec::new();
        for a in asks {
            match a.kind {
                Kind::Simplify(e) | Kind::Constant(e) | Kind::Valid(e) => roots.push(e),
                Kind::Equal(x, y) => roots.extend([x, y]),
            }
            if let Some(asm) = a.assumptions {
                asm.check_context(src)?;
                roots.extend(asm.constraints().map(|c| c.1));
            }
        }
        let ids = src.ids(&roots)?;
        let mut seen = IdMap::default();
        let mut symbols = Vec::new();
        let mut stack = ids;
        while let Some(i) = stack.pop() {
            if seen.insert(i, ()).is_some() {
                continue;
            }
            let n = src.node(i);
            if matches!(n.op, OpCode::Sym | OpCode::ArrSym) {
                symbols.push(i);
            }
            stack.extend(n.children());
        }
        Ok(symbols)
    }

    /// The task of `key`, made if this call has none: done when the store has its answer.
    /// A new one that is not a leaf waits to be planned.
    fn job(&self, st: &mut Store, key: Key, wanted: &Wanted) -> usize {
        if let Some(&j) = st.graph.by_key.get(&key) {
            self.want(st, j, wanted);
            return j;
        }
        let state = match st.done.get(&key) {
            Some(e) => State::Done(e.clone()),
            None => State::Pending,
        };
        let plan = match key.what {
            What::RefineSimplify | What::RefineValid => Plan::Refine(refine::Stage::Start),
            What::FactorValid
            | What::LightSimplify
            | What::Normalize
            | What::LeafSimplify
            | What::LeafValid
            | What::LeafHub
            | What::LeafEq
            | What::LeafConstant => Plan::Leaf,
            What::Hub(_) => Plan::Hub {
                k: BitVec::zero(Width::W1),
                below: Vec::new(),
                eq_planned: false,
                eq_again: false,
                eqs: Vec::new(),
                proofs: [None, None],
                again: false,
                asked: key.root,
                cases: None,
            },
            _ => Plan::Ask {
                candidate: None,
                fallback: false,
                search: false,
                found: None,
                read: false,
                again: false,
                eq_planned: false,
                eq_again: false,
                eqs: Vec::new(),
                root: key.root,
                hubs: Vec::new(),
                first: None,
                pred: key.root,
                rest: None,
                cases: None,
            },
        };
        let j = st.graph.jobs.len();
        st.graph.by_key.insert(key.clone(), j);
        st.graph.jobs.push(Job {
            key,
            plan,
            deps: Vec::new(),
            base: 0,
            waiting: 0,
            dependents: Vec::new(),
            state,
            stage: 0,
            wanted: wanted.clone(),
            partial: Cost::default(),
        });
        j
    }

    /// `j` and the tasks it needs also work for `wanted`; one that was cancelled starts
    /// again.
    fn want(&self, st: &mut Store, j: usize, wanted: &Wanted) {
        let mut stack = vec![j];
        while let Some(j) = stack.pop() {
            let job = &mut st.graph.jobs[j];
            let grew = job.wanted.join(wanted);
            if matches!(job.state, State::Cancelled) && !job.wanted.stopped() {
                self.revive(st, j);
            } else if !grew {
                continue;
            }
            stack.extend(st.graph.jobs[j].deps.iter().copied());
        }
    }

    /// A cancelled task that is wanted again: from its beginning.
    fn revive(&self, st: &mut Store, j: usize) {
        let job = &mut st.graph.jobs[j];
        job.deps.truncate(job.base);
        if let Plan::Refine(stage) = &mut job.plan {
            *stage = refine::Stage::Start;
        }
        job.stage = 0;
        job.partial = Cost::default();
        job.dependents.clear();
        job.waiting = 0;
        job.state = State::Pending;
        let base = job.base;
        if let Plan::Hub {
            below,
            eq_planned,
            eq_again,
            eqs,
            proofs,
            again,
            cases,
            ..
        } = &mut job.plan
        {
            below.truncate(job.base);
            *eq_planned = false;
            *eq_again = false;
            eqs.clear();
            *proofs = [None, None];
            *again = false;
            *cases = None;
        }
        if let Plan::Ask {
            rest,
            cases,
            first,
            hubs,
            found,
            read,
            again,
            eq_planned,
            eq_again,
            eqs,
            ..
        } = &mut job.plan
        {
            (*rest, *cases, *first) = (None, None, None);
            (*found, *read, *again) = (None, false, false);
            (*eq_planned, *eq_again) = (false, false);
            eqs.clear();
            hubs.truncate(base);
        }
        if st.graph.tops.contains(&j) {
            st.graph.open += 1;
        }
        let wanted = job.wanted.clone();
        for d in st.graph.jobs[j].deps.clone() {
            st.graph.jobs[d].wanted.join(&wanted);
            if matches!(st.graph.jobs[d].state, State::Cancelled) {
                self.revive(st, d);
            }
            if !matches!(st.graph.jobs[d].state, State::Done(_)) {
                st.graph.jobs[d].dependents.push(j);
                st.graph.jobs[j].waiting += 1;
            }
        }
        self.ready_if(st, j);
    }

    fn ready_if(&self, st: &mut Store, j: usize) {
        let job = &mut st.graph.jobs[j];
        if job.waiting == 0 && matches!(job.state, State::Pending) {
            job.state = State::Ready;
            st.graph.ready.push_back(j);
        }
    }

    /// `j` needs `d`.
    fn depend(&self, st: &mut Store, j: usize, d: usize) {
        st.graph.jobs[j].deps.push(d);
        if !matches!(st.graph.jobs[d].state, State::Done(_)) {
            st.graph.jobs[d].dependents.push(j);
            st.graph.jobs[j].waiting += 1;
        }
    }

    /// Plans the new questions `asks` (tasks of this call): samples them together,
    /// regroups their chains, and makes the tasks of their hubs.
    fn plan_asks(&self, st: &mut Store, asks: &[usize]) -> Result<(), Error> {
        let split = self.config.split;
        let asks: Vec<usize> = asks
            .iter()
            .copied()
            .filter(|&j| matches!(st.graph.jobs[j].state, State::Pending))
            .collect();
        if asks.is_empty() {
            return Ok(());
        }
        let cuts = split.hubs || split.equivalences;
        if !cuts
            && asks
                .iter()
                .all(|&j| st.graph.jobs[j].key.what != What::AskConstant)
        {
            for &j in &asks {
                st.graph.jobs[j].base = 0;
                self.ready_if(st, j);
            }
            return Ok(());
        }
        let mut roots: Vec<u32> = asks.iter().map(|&j| st.graph.jobs[j].key.root).collect();
        if split.hubs && split.terms {
            // Chain boundaries and the 128-symbol limit belong to a single
            // question. Another root may contain this chain as an inner
            // sum, or bring in unrelated symbols. Share the samples and
            // reuse the result for identical roots under different paths.
            let mut regrouped = IdMap::default();
            for (k, &j) in asks.iter().enumerate() {
                if let Some(&known) = regrouped.get(&roots[k]) {
                    roots[k] = known;
                } else {
                    let original = roots[k];
                    st.stats.regrouped += regroup(
                        &mut st.cx,
                        &mut st.sampled,
                        std::slice::from_mut(&mut roots[k]),
                        split.points,
                        3,
                    )?;
                    regrouped.insert(original, roots[k]);
                }
                if let Plan::Ask { root, .. } = &mut st.graph.jobs[j].plan {
                    *root = roots[k];
                }
            }
        }
        sample(&mut st.cx, &mut st.sampled, &roots, &[], split.points)?;
        // Where each set of assumptions holds: a constant question's value is read there,
        // and a hub may be one there only. Keep the order of first use while indexing
        // distinct paths so a batch of independent constraints stays linear.
        let mut groups: Vec<(Assumed, Vec<usize>)> = Vec::new();
        let mut by_assumptions = HashMap::new();
        for (k, &j) in asks.iter().enumerate() {
            let key = &st.graph.jobs[j].key;
            let constant = key.what == What::AskConstant;
            if !constant && (key.assume.is_empty() || !cuts || !split.assumed) {
                continue;
            }
            let i = *by_assumptions.entry(&key.assume).or_insert_with(|| {
                groups.push((key.assume.clone(), Vec::new()));
                groups.len() - 1
            });
            groups[i].1.push(k);
        }
        for (assume, members) in groups {
            if self.look(st, &assume, None)? == Looked::Search {
                for &k in &members {
                    if let Plan::Ask { search, .. } = &mut st.graph.jobs[asks[k]].plan {
                        *search = true;
                    }
                }
                continue;
            }
            let constant: Vec<usize> = (members.iter().copied())
                .filter(|&k| st.graph.jobs[asks[k]].key.what == What::AskConstant)
                .collect();
            if constant.is_empty() {
                continue;
            }
            let watch: Vec<u32> = constant.iter().map(|&k| roots[k]).collect();
            let watched = self.sample_under(st, &assume, &watch, &watch)?;
            for &k in &constant {
                self.read(st, asks[k], &watched[&roots[k]])?;
            }
        }
        if split.hubs {
            // A proof asked whole first makes its hubs' tasks only if it must; one whose
            // assumptions are searched for, once that is done.
            for (&j, &root) in asks.iter().zip(&roots) {
                let searching = matches!(st.graph.jobs[j].plan, Plan::Ask { search: true, .. });
                if !searching && !self.whole_first(st, j) {
                    self.plan_hubs(st, j, &[root], Some(root))?;
                    st.graph.jobs[j].base = st.graph.jobs[j].deps.len();
                }
            }
        }
        let n = st.graph.jobs.len();
        for j in 0..n {
            self.ready_if(st, j);
        }
        Ok(())
    }

    /// Where the assumptions `assume` hold among the sample points, kept as their view:
    /// with the symbols of `found` (an assignment a search returned) held at its values,
    /// when given.
    fn look(
        &self,
        st: &mut Store,
        assume: &Assumed,
        found: Option<&Model>,
    ) -> Result<Looked, Error> {
        if assume.is_empty() {
            return Ok(Looked::Holds);
        }
        if let Some(v) = st.views.get(assume) {
            // (A view that was searched for is reached through its search, whose cost is
            // then every such question's.)
            return Ok(match v.searched && found.is_none() {
                true => Looked::Search,
                false => Looked::Holds,
            });
        }
        let es: Vec<u32> = assume.iter().map(|x| x.0).collect();
        let points = self.config.split.points;
        let n = points.max(2) as usize;
        let store = &mut *st;
        let probes = probes(&mut store.cx, &es)?;
        let mut scratch = (Sampled::default(), HashSet::new());
        let at_view = Where {
            fixed: found.map_or(&[][..], |m| &m[..]),
            holds: None,
            probes: &probes,
            moves: &mut scratch.1,
        };
        let cx = &mut store.cx;
        let watched = sample_where(cx, &mut scratch.0, &es, &es, points, Some(at_view))?;
        let at = |p: usize| assume.iter().all(|(e, f)| f.contains(&watched[e][p]));
        let holds: Vec<bool> = (0..n).map(at).collect();
        if !holds.iter().any(|&h| h) {
            return Ok(match found {
                None => Looked::Search,
                Some(_) => Looked::Nowhere,
            });
        }
        let view = View {
            fixed: found.cloned().unwrap_or_default(),
            all: found.is_none() && (0..n + probes.len()).all(at),
            searched: found.is_some(),
            holds,
            probes,
            moves: HashSet::new(),
            sampled: Sampled::default(),
            eq_ready: false,
            eq_points: Vec::new(),
            eq_sampled: EqSampled::default(),
        };
        st.views.insert(assume.clone(), view);
        Ok(Looked::Holds)
    }

    /// Samples the nodes below `roots`, at every point and where `assume` holds: the
    /// values of `watch` at every point of the assumptions' view.
    fn sample_under(
        &self,
        st: &mut Store,
        assume: &Assumed,
        roots: &[u32],
        watch: &[u32],
    ) -> Result<Watched, Error> {
        let points = self.config.split.points;
        let store = &mut *st;
        let everywhere = sample(&mut store.cx, &mut store.sampled, roots, watch, points)?;
        match store.views.get_mut(assume) {
            Some(v) if !v.all => {
                let at_view = Where {
                    fixed: &v.fixed,
                    holds: Some(&v.holds),
                    probes: &v.probes,
                    moves: &mut v.moves,
                };
                sample_where(
                    &mut store.cx,
                    &mut v.sampled,
                    roots,
                    watch,
                    points,
                    Some(at_view),
                )
            }
            _ => Ok(everywhere),
        }
    }

    /// The assignment at point `p` for the question `key`: its symbols' values there, with
    /// what the view of its assumptions holds fixed.
    fn point(&self, st: &mut Store, key: &Key, p: u32) -> Result<Model, Error> {
        let mut near = vec![key.root];
        near.extend(key.assume.iter().map(|x| x.0));
        let mut model = point_model(&mut st.cx, &near, p)?;
        if let Some(v) = st.views.get(&key.assume) {
            for (k, value) in &v.fixed {
                if let Some(slot) = model.iter_mut().find(|x| x.0 == *k) {
                    slot.1 = *value;
                }
            }
        }
        Ok(model)
    }

    /// A constant question's candidate from the values of its root at every point of its
    /// assumptions' view: its value where they hold, or its answer when it has two there.
    fn read(&self, st: &mut Store, j: usize, values: &[BitVec]) -> Result<(), Error> {
        let key = st.graph.jobs[j].key.clone();
        let held: Vec<usize> = match st.views.get(&key.assume) {
            Some(v) => (0..v.holds.len()).filter(|&p| v.holds[p]).collect(),
            None => (0..values.len()).collect(),
        };
        let at = held.first().copied();
        let other = held
            .iter()
            .copied()
            .find(|&p| Some(values[p]) != at.map(|q| values[q]));
        if let (Some(p), Some(q)) = (at, other) {
            // Two values where the assumptions hold: evaluated, so decided.
            let a = self.point(st, &key, p as u32)?;
            let b = self.point(st, &key, q as u32)?;
            let parts = self.parts(st, j);
            let entry = st.entry(Res::Varies(Box::new((a, b))), Cost::default(), parts);
            self.finish(st, j, entry);
            return Ok(());
        }
        if let Plan::Ask {
            candidate,
            fallback,
            ..
        } = &mut st.graph.jobs[j].plan
        {
            match at {
                Some(p) => *candidate = Some((values[p], p as u32)),
                None => *fallback = true,
            }
        }
        Ok(())
    }

    /// Whether the question `j` is asked whole before it is cut.
    fn whole_first(&self, st: &Store, j: usize) -> bool {
        let job = &st.graph.jobs[j];
        let fallback = matches!(job.plan, Plan::Ask { fallback: true, .. });
        self.config.split.whole_first && !fallback
    }

    /// Makes the tasks of the hubs nearest below the nodes `from` and has `parent` (a
    /// question, or a hub that was not proved as written) wait for them, from the samples
    /// `s` of those nodes.
    fn plan_hubs(
        &self,
        st: &mut Store,
        parent: usize,
        from: &[u32],
        skip: Option<u32>,
    ) -> Result<(), Error> {
        if matches!(st.graph.jobs[parent].state, State::Done(_)) {
            return Ok(());
        }
        let split = self.config.split;
        let wanted = st.graph.jobs[parent].wanted.clone();
        let mut made: Vec<usize> = Vec::new();
        let mut work: Vec<(usize, Vec<u32>, Option<u32>)> = vec![(parent, from.to_vec(), skip)];
        while let Some((parent, from, skip)) = work.pop() {
            // Under the parent's assumptions, where they do not hold everywhere: a hub
            // there is asked under them, unless it is one everywhere.
            let assume = st.graph.jobs[parent].key.assume.clone();
            // Charge the levels excluded by the hub cap up front. Descendants
            // inherit the remaining depth through the usual task key, so a
            // case shared with a primary proof cannot reuse a shallower search.
            let depth = st.graph.jobs[parent]
                .key
                .what
                .depth()
                .max(split.cases.saturating_sub(split.hub_cases));
            self.sample_under(st, &assume, &from, &[])?;
            let under = split.assumed && st.views.get(&assume).is_some_and(View::tells);
            let found = match under {
                true => hubs_below(
                    &st.cx,
                    &st.views[&assume].sampled,
                    Some((&st.sampled, &st.views[&assume].moves)),
                    &from,
                    &split,
                    skip,
                ),
                false => hubs_below(&st.cx, &st.sampled, None, &from, &split, skip),
            };
            for h in found {
                let everywhere = !under
                    || (st.sampled.get(&h).is_some_and(|x| x.0)
                        && !st.views[&assume].moves.contains(&h));
                let (assumed, value) = match everywhere {
                    true => (Arc::from([]), st.sampled[&h].1),
                    false => (assume.clone(), st.views[&assume].sampled[&h].1),
                };
                let key = Key {
                    what: What::Hub(depth),
                    root: h,
                    assume: assumed,
                    k: None,
                };
                let new = !st.graph.by_key.contains_key(&key);
                let stored = st.done.contains_key(&key);
                let j = self.job(st, key, &wanted);
                if new && stored {
                    st.stats.tasks_stored += 1;
                } else if new {
                    st.stats.hubs += 1;
                    st.stats.hubs_assumed += u64::from(!everywhere);
                    if let Plan::Hub { k, .. } = &mut st.graph.jobs[j].plan {
                        *k = value;
                    }
                    made.push(j);
                    if split.bottom_up {
                        // The hubs below it are part of its plan.
                        work.push((j, st.cx.node(h).children().collect(), None));
                    }
                }
                self.depend(st, parent, j);
                match &mut st.graph.jobs[parent].plan {
                    Plan::Ask { hubs, .. } => hubs.push(j),
                    Plan::Hub { below, .. } => below.push(j),
                    Plan::Leaf | Plan::Refine(_) => {}
                }
            }
        }
        // Ready once everything below each is attached.
        for j in made {
            if split.bottom_up {
                st.graph.jobs[j].base = st.graph.jobs[j].deps.len();
            }
            self.ready_if(st, j);
        }
        Ok(())
    }

    /// Plans equivalence (and bitwise-complement) hubs among varying nodes below `from`,
    /// attaching at most [`MAX_EQ_HUBS`] leaf equality tasks ranked by node savings.
    fn plan_equivalences(&self, st: &mut Store, parent: usize, from: &[u32]) -> Result<(), Error> {
        if matches!(st.graph.jobs[parent].state, State::Done(_)) || from.is_empty() {
            return Ok(());
        }
        let split = self.config.split;
        let points = split.points;
        let assume = st.graph.jobs[parent].key.assume.clone();
        let wanted = st.graph.jobs[parent].wanted.clone();
        let store = &mut *st;
        sample_eq_unconditional(&mut store.cx, &mut store.eq_sampled, from, points)?;
        let uncond = find_eq_candidates(
            &mut store.cx,
            from,
            split.min_nodes,
            &store.eq_sampled,
            |cx, nodes| eval_eq_unconditional(cx, nodes, points),
        )?;
        let mut cands: Vec<EqCand> = Vec::new();
        let mut seen_cand: HashSet<u32> = HashSet::new();
        match store.views.get_mut(&assume) {
            Some(view) if !assume.is_empty() && !view.all => {
                ensure_view_eq_points(&mut store.cx, &assume, view, points)?;
                if !uncond.is_empty() {
                    let mut check_nodes = Vec::with_capacity(uncond.len() * 2);
                    for &(cand, target, _) in &uncond {
                        check_nodes.push(cand);
                        check_nodes.push(target);
                    }
                    let at_eq = eval_eq_at_points(&mut store.cx, &check_nodes, &view.eq_points)?;
                    let probe_pts: Vec<(u32, Model)> = view
                        .probes
                        .iter()
                        .enumerate()
                        .map(|(idx, m)| (points.max(2).saturating_add(idx as u32), m.clone()))
                        .collect();
                    let at_probes = eval_eq_at_points(&mut store.cx, &check_nodes, &probe_pts)?;
                    for &(cand, target, rep) in &uncond {
                        let holds_under = view.eq_points.is_empty()
                            || at_eq
                                .get(&cand)
                                .zip(at_eq.get(&target))
                                .is_some_and(|(a, b)| a == b);
                        if !holds_under {
                            continue;
                        }
                        let holds_probes = probe_pts.is_empty()
                            || at_probes
                                .get(&cand)
                                .zip(at_probes.get(&target))
                                .is_some_and(|(a, b)| a == b);
                        if holds_probes {
                            seen_cand.insert(cand);
                            cands.push(EqCand {
                                cand,
                                target,
                                rep,
                                everywhere: true,
                            });
                        } else if split.assumed {
                            seen_cand.insert(cand);
                            cands.push(EqCand {
                                cand,
                                target,
                                rep,
                                everywhere: false,
                            });
                        }
                    }
                }
                if split.assumed && view.eq_points.len() >= 2 {
                    sample_eq_at_points(
                        &mut store.cx,
                        &mut view.eq_sampled,
                        from,
                        &view.eq_points,
                    )?;
                    let eq_pts = &view.eq_points;
                    let under_only = find_eq_candidates(
                        &mut store.cx,
                        from,
                        split.min_nodes,
                        &view.eq_sampled,
                        |cx, nodes| eval_eq_at_points(cx, nodes, eq_pts),
                    )?;
                    for (cand, target, rep) in under_only {
                        if seen_cand.insert(cand) {
                            cands.push(EqCand {
                                cand,
                                target,
                                rep,
                                everywhere: false,
                            });
                        }
                    }
                }
            }
            _ => {
                for (cand, target, rep) in uncond {
                    if seen_cand.insert(cand) {
                        cands.push(EqCand {
                            cand,
                            target,
                            rep,
                            everywhere: true,
                        });
                    }
                }
            }
        }
        if cands.is_empty() {
            return Ok(());
        }
        let order = st.cx.post_order_ids(from);
        let pos_map: IdMap<u32, u32> = order
            .into_iter()
            .enumerate()
            .map(|(k, u)| (u, k as u32))
            .collect();
        cands.sort_by_key(|c| {
            let tc = st.cx.meta[c.cand as usize].tree;
            let tr = st.cx.meta[c.rep as usize].tree;
            (
                core::cmp::Reverse(tc.saturating_sub(tr)),
                core::cmp::Reverse(tc),
                st.cx.meta[c.cand as usize].shash,
                st.cx.meta[c.rep as usize].shash,
                pos_map.get(&c.cand).copied().unwrap_or(u32::MAX),
                pos_map.get(&c.rep).copied().unwrap_or(u32::MAX),
            )
        });
        cands.truncate(MAX_EQ_HUBS);
        for c in cands {
            let eq_root = st.cx.c_cmp(CmpOp::Eq, c.target, c.cand)?;
            let task_assume: Assumed = match c.everywhere {
                true => Arc::from([]),
                false => assume.clone(),
            };
            let key = Key {
                what: What::LeafEq,
                root: eq_root,
                assume: task_assume,
                k: None,
            };
            let new = !st.graph.by_key.contains_key(&key);
            let stored = st.done.contains_key(&key);
            let l = self.job(st, key, &wanted);
            if new && stored {
                st.stats.tasks_stored += 1;
            } else if new {
                st.stats.hubs += 1;
                st.stats.hubs_assumed += u64::from(!c.everywhere);
            }
            self.depend(st, parent, l);
            self.ready_if(st, l);
            let edge = EqEdge {
                job: l,
                from: c.cand,
                to: c.target,
            };
            match &mut st.graph.jobs[parent].plan {
                Plan::Ask { eqs, .. } | Plan::Hub { eqs, .. } => eqs.push(edge),
                Plan::Leaf | Plan::Refine(_) => {}
            }
        }
        Ok(())
    }

    /// Re-asks under `j`'s assumptions any unconditional equivalence hub of `j` that failed
    /// (for instance, refuted at a corner outside `j`'s assumptions) when it reads a symbol
    /// the assumptions constrain and still agrees where they hold.
    fn ask_again_eq(&self, st: &mut Store, j: usize) -> Result<(), Error> {
        let split = self.config.split;
        let assume = st.graph.jobs[j].key.assume.clone();
        let eqs = match &mut st.graph.jobs[j].plan {
            Plan::Hub { eqs, eq_again, .. } | Plan::Ask { eqs, eq_again, .. } => {
                *eq_again = true;
                eqs.clone()
            }
            Plan::Leaf | Plan::Refine(_) => Vec::new(),
        };
        if assume.is_empty() || !split.assumed || !st.views.contains_key(&assume) {
            return Ok(());
        }
        let es: Vec<u32> = assume.iter().map(|x| x.0).collect();
        let theirs: HashSet<SymbolKey> = symbols_below(&mut st.cx, &es)?
            .into_iter()
            .map(|x| x.0)
            .collect();
        let wanted = st.graph.jobs[j].wanted.clone();
        for edge in eqs {
            let leaf = &st.graph.jobs[edge.job];
            let open = match &leaf.state {
                State::Done(e) => !matches!(e.res, Res::Proved),
                _ => false,
            };
            if leaf.key.what != What::LeafEq || !leaf.key.assume.is_empty() || !open {
                continue;
            }
            let eq_root = leaf.key.root;
            if !symbols_below(&mut st.cx, &[edge.from, edge.to])?
                .iter()
                .any(|x| theirs.contains(&x.0))
            {
                continue;
            }
            let agrees = {
                let store = &mut *st;
                match store.views.get_mut(&assume) {
                    Some(view) if !view.all => {
                        ensure_view_eq_points(&mut store.cx, &assume, view, split.points)?;
                        if view.eq_points.len() < 2 {
                            false
                        } else {
                            let vals = eval_eq_at_points(
                                &mut store.cx,
                                &[edge.from, edge.to],
                                &view.eq_points,
                            )?;
                            match (vals.get(&edge.from), vals.get(&edge.to)) {
                                (Some(a), Some(b)) => a == b && a.iter().any(|v| *v != a[0]),
                                _ => false,
                            }
                        }
                    }
                    _ => true,
                }
            };
            if !agrees {
                continue;
            }
            let key = Key {
                what: What::LeafEq,
                root: eq_root,
                assume: assume.clone(),
                k: None,
            };
            let new = !st.graph.by_key.contains_key(&key);
            let stored = st.done.contains_key(&key);
            let again = self.job(st, key, &wanted);
            if new && stored {
                st.stats.tasks_stored += 1;
            } else if new {
                st.stats.hubs += 1;
                st.stats.hubs_assumed += 1;
            }
            self.depend(st, j, again);
            self.ready_if(st, again);
            let new_edge = EqEdge {
                job: again,
                from: edge.from,
                to: edge.to,
            };
            match &mut st.graph.jobs[j].plan {
                Plan::Ask { eqs, .. } | Plan::Hub { eqs, .. } => eqs.push(new_edge),
                Plan::Leaf | Plan::Refine(_) => {}
            }
        }
        Ok(())
    }

    /// Two questions for the claim `pred` of the task `j`, which its proof left undecided:
    /// where a condition it tests holds, and where it does not. The condition is an
    /// assumption of each (so what is constant because of it is found and proved as under
    /// any other), and is written as its value in the claim. `None` when `pred` tests none.
    fn split_cases(
        &self,
        st: &mut Store,
        j: usize,
        pred: u32,
        depth: u8,
    ) -> Result<Option<(usize, usize)>, Error> {
        let Some(c) = condition(&mut st.cx, pred) else {
            return Ok(None);
        };
        let assume = st.graph.jobs[j].key.assume.clone();
        let mut halves = [0usize; 2];
        for (h, value) in halves.iter_mut().zip([true, false]) {
            let b = st.cx.bool(value)?;
            let fixed = st
                .cx
                .substitute(&[st.cx.handle(pred)], &[(st.cx.handle(c), b)])?[0];
            let bit = BitVec::wrapping_from_limbs(Width::W1, &[u64::from(value)]);
            let mut under = assume.to_vec();
            under.push((c, Facts::constant(&bit)));
            let key = Key {
                what: What::AskValid(depth + 1),
                root: st.cx.id(fixed)?,
                assume: under.into(),
                k: None,
            };
            let new = !st.graph.by_key.contains_key(&key);
            if new && st.done.contains_key(&key) {
                st.stats.tasks_stored += 1;
            }
            let wanted = st.graph.jobs[j].wanted.clone();
            let child = self.job(st, key, &wanted);
            if new {
                self.plan_asks(st, &[child])?;
            }
            self.depend(st, j, child);
            *h = child;
        }
        st.stats.case_splits += 1;
        Ok(Some((halves[0], halves[1])))
    }

    /// The hubs below `j` (a question or a hub, asked under assumptions) that were asked
    /// without assumptions and not proved, asked under `j`'s: a node that is constant
    /// because of the assumptions can look constant everywhere, when what moves it is a
    /// corner no sample or probe is in. Only those that read a symbol the assumptions read.
    fn ask_again(&self, st: &mut Store, j: usize) -> Result<(), Error> {
        let split = self.config.split;
        let assume = st.graph.jobs[j].key.assume.clone();
        let hubs = match &mut st.graph.jobs[j].plan {
            Plan::Hub { below, again, .. } => {
                *again = true;
                below.clone()
            }
            Plan::Ask { hubs, again, .. } => {
                *again = true;
                hubs.clone()
            }
            Plan::Leaf | Plan::Refine(_) => Vec::new(),
        };
        if assume.is_empty() || !split.assumed || !st.views.contains_key(&assume) {
            return Ok(());
        }
        let es: Vec<u32> = assume.iter().map(|x| x.0).collect();
        let theirs: HashSet<SymbolKey> = (symbols_below(&mut st.cx, &es)?.into_iter())
            .map(|x| x.0)
            .collect();
        let wanted = st.graph.jobs[j].wanted.clone();
        for d in hubs {
            let hub = &st.graph.jobs[d];
            let open = match &hub.state {
                State::Done(e) => !matches!(e.res, Res::Constant(_)),
                _ => false,
            };
            let What::Hub(depth) = hub.key.what else {
                continue;
            };
            if !hub.key.assume.is_empty() || !open {
                continue;
            }
            let h = hub.key.root;
            if !(symbols_below(&mut st.cx, &[h])?.iter()).any(|x| theirs.contains(&x.0)) {
                continue;
            }
            // Its value where the assumptions hold.
            self.sample_under(st, &assume, &[h], &[])?;
            let seen = match st.views.get(&assume) {
                Some(v) if !v.all => v.sampled.get(&h),
                _ => st.sampled.get(&h),
            };
            let Some(&(true, value, _)) = seen else {
                continue;
            };
            let key = Key {
                what: What::Hub(depth),
                root: h,
                assume: assume.clone(),
                k: None,
            };
            let new = !st.graph.by_key.contains_key(&key);
            let stored = st.done.contains_key(&key);
            let again = self.job(st, key, &wanted);
            if new && stored {
                st.stats.tasks_stored += 1;
            } else if new {
                st.stats.hubs += 1;
                st.stats.hubs_assumed += 1;
                if let Plan::Hub { k, .. } = &mut st.graph.jobs[again].plan {
                    *k = value;
                }
                if split.bottom_up {
                    let kids: Vec<u32> = st.cx.node(h).children().collect();
                    self.plan_hubs(st, again, &kids, None)?;
                    st.graph.jobs[again].base = st.graph.jobs[again].deps.len();
                }
                self.ready_if(st, again);
            }
            self.depend(st, j, again);
            match &mut st.graph.jobs[j].plan {
                Plan::Ask { hubs, .. } => hubs.push(again),
                Plan::Hub { below, .. } => below.push(again),
                Plan::Leaf | Plan::Refine(_) => {}
            }
        }
        Ok(())
    }

    /// The proved replacements (`from -> to`) to write for the hub tasks `deps`.
    fn substitution(&self, st: &Store, deps: &[usize]) -> Vec<(u32, u32)> {
        let mut seen: HashSet<u32> = HashSet::new();
        let mut pairs = Vec::new();
        for &d in deps {
            if let State::Done(e) = &st.graph.jobs[d].state {
                for &(from, to) in e.subst.iter() {
                    if seen.insert(from) {
                        pairs.push((from, to));
                    }
                }
            }
        }
        pairs
    }

    /// The proved replacements (`from -> to`) of the equivalence edges `eqs`.
    fn eq_substitution(&self, st: &Store, eqs: &[EqEdge]) -> Vec<(u32, u32)> {
        let mut seen: HashSet<u32> = HashSet::new();
        let mut pairs = Vec::new();
        for edge in eqs {
            if let State::Done(e) = &st.graph.jobs[edge.job].state
                && matches!(e.res, Res::Proved)
                && seen.insert(edge.from)
            {
                pairs.push((edge.from, edge.to));
            }
        }
        pairs
    }

    fn substituted(
        &self,
        st: &mut Store,
        mut root: u32,
        pairs: &[(u32, u32)],
    ) -> Result<u32, Error> {
        if pairs.is_empty() {
            return Ok(root);
        }
        let mut repl: IdMap<u32, u32> = IdMap::default();
        for &(from, to) in pairs {
            if from != to && st.cx.wid(from) == st.cx.wid(to) {
                repl.entry(from).or_insert(to);
            }
        }
        if repl.is_empty() {
            return Ok(root);
        }
        let rounds = if repl.len() == 1 { 1 } else { 4 };
        for _ in 0..rounds {
            let next = st.cx.substitute_ids(&[root], &repl)?[0];
            if next == root {
                break;
            }
            root = next;
        }
        Ok(root)
    }

    fn parts(&self, st: &Store, j: usize) -> Vec<Arc<Entry>> {
        let mut parts = Vec::new();
        for &d in &st.graph.jobs[j].deps {
            if let State::Done(e) = &st.graph.jobs[d].state {
                parts.push(e.clone());
            }
        }
        parts
    }

    /// A leaf task, as a dependency of `j`.
    fn leaf(
        &self,
        st: &mut Store,
        j: usize,
        what: What,
        root: u32,
        assume: Assumed,
        k: Option<BitVec>,
    ) -> usize {
        let what = match (st.graph.jobs[j].key.what, what) {
            (What::AskValid(0), What::LeafValid)
                if self.config.refinement > 0 && self.config.prove.simplify =>
            {
                What::RefineValid
            }
            (What::AskSimplify, What::LeafSimplify) => self.simplification(),
            _ => what,
        };
        let key = Key {
            what,
            root,
            assume,
            k,
        };
        if !st.graph.by_key.contains_key(&key) && st.done.contains_key(&key) {
            st.stats.tasks_stored += 1;
        }
        let wanted = st.graph.jobs[j].wanted.clone();
        let l = self.job(st, key, &wanted);
        self.depend(st, j, l);
        self.ready_if(st, l);
        l
    }

    /// Takes the ready task `j` as far as it goes without a worker's own work: to a leaf
    /// to solve, to waiting for tasks it has just made, or to its end.
    fn advance(&self, st: &mut Store, j: usize) -> Result<Step, Error> {
        loop {
            let job = &st.graph.jobs[j];
            if job
                .deps
                .iter()
                .any(|&d| matches!(st.graph.jobs[d].state, State::Cancelled))
            {
                // Its tasks work for all it works for, so they were cancelled with it.
                if !job.wanted.stopped() {
                    return Err(Error::Contract("a wanted task's part was cancelled".into()));
                }
                self.cancel(st, j, Cost::default());
                return Ok(Step::Settled);
            }
            if job.waiting > 0 {
                st.graph.jobs[j].state = State::Pending;
                return Ok(Step::Settled);
            }
            let (key, stage) = (job.key.clone(), job.stage);
            match &job.plan {
                Plan::Refine(_) => {
                    if let Some(res) = self.refine(st, j, &key)? {
                        let parts = self.parts(st, j);
                        let Plan::Refine(stage) = st.graph.jobs[j].plan else {
                            unreachable!()
                        };
                        let entry = st.entry(res, stage.cost(st, key.root), parts);
                        self.finish(st, j, entry);
                        return Ok(Step::Settled);
                    }
                    continue;
                }
                Plan::Leaf if key.what == What::Normalize => {
                    let (res, cost) = st.normalize(key.root, self.config.prove.simplify_budget)?;
                    let entry = st.entry(res, cost, Vec::new());
                    self.finish(st, j, entry);
                    return Ok(Step::Settled);
                }
                Plan::Leaf => {
                    let mut cx = Context::with_config(st.cx.config().clone());
                    cx.registry = st.cx.registry.clone();
                    let root = st.transfer.copy(&mut cx, &st.cx, key.root)?;
                    let root = cx.handle(root);
                    let mut assume = Vec::with_capacity(key.assume.len());
                    for (e, f) in key.assume.iter() {
                        assume.push((cx.import(&st.cx, &[st.cx.handle(*e)])?[0], *f));
                    }
                    return Ok(Step::Solve(Box::new(Spec {
                        job: j,
                        simplify: matches!(key.what, What::LeafSimplify | What::LightSimplify),
                        light: key.what == What::LightSimplify,
                        factor: key.what == What::FactorValid,
                        hub: matches!(key.what, What::LeafHub | What::LeafEq),
                        constant: key.k,
                        cx,
                        root,
                        assume,
                        wanted: st.graph.jobs[j].wanted.clone(),
                    })));
                }
                Plan::Hub {
                    k,
                    below,
                    eq_planned,
                    eq_again,
                    eqs,
                    proofs,
                    again,
                    asked,
                    cases,
                } => {
                    let (k, below, proofs, again) = (*k, below.clone(), *proofs, *again);
                    let (eq_planned, eq_again, eqs) = (*eq_planned, *eq_again, eqs.clone());
                    let (asked, cases) = (*asked, *cases);
                    let proved_by = |st: &Store, l: Option<usize>| {
                        l.is_some_and(|l| match &st.graph.jobs[l].state {
                            State::Done(e) => matches!(e.res, Res::Proved),
                            _ => false,
                        })
                    };
                    let bottom_up = self.config.split.bottom_up;
                    if stage == 0 && bottom_up {
                        // Its hubs below are done: asked once, with them replaced.
                        st.graph.jobs[j].stage = 2;
                        continue;
                    }
                    if stage == 0 {
                        // As written: where the engine folds the noise by itself, one
                        // proof serves for all that is below.
                        let l =
                            self.leaf(st, j, What::LeafHub, key.root, key.assume.clone(), Some(k));
                        if let Plan::Hub { proofs, .. } = &mut st.graph.jobs[j].plan {
                            proofs[0] = Some(l);
                        }
                        st.graph.jobs[j].stage = 1;
                        continue;
                    }
                    let mut proved = proved_by(st, proofs[0]);
                    if stage == 1 && !proved && self.config.split.nested {
                        // The hubs below it first, then.
                        if self.config.split.hubs {
                            let kids: Vec<u32> = st.cx.node(key.root).children().collect();
                            self.plan_hubs(st, j, &kids, None)?;
                        }
                        st.graph.jobs[j].stage = 2;
                        continue;
                    }
                    if stage == 2 && !again {
                        self.ask_again(st, j)?;
                        continue;
                    }
                    let mut pairs = self.substitution(st, &below);
                    let hub_after_consts = if stage == 2 {
                        let h = self.substituted(st, key.root, &pairs)?;
                        if st.cx.const_val(h) == Some(k) {
                            proved = true;
                        }
                        h
                    } else {
                        key.root
                    };
                    if !proved && stage == 2 && !eq_planned {
                        if let Plan::Hub { eq_planned, .. } = &mut st.graph.jobs[j].plan {
                            *eq_planned = true;
                        }
                        if self.config.split.equivalences {
                            let kids: Vec<u32> = st.cx.node(hub_after_consts).children().collect();
                            self.plan_equivalences(st, j, &kids)?;
                        }
                        continue;
                    }
                    if !proved && stage == 2 && !eq_again {
                        self.ask_again_eq(st, j)?;
                        continue;
                    }
                    let eq_pairs = self.eq_substitution(st, &eqs);
                    if !proved
                        && stage == 2
                        && (bottom_up || !pairs.is_empty() || !eq_pairs.is_empty())
                    {
                        let hub = self.substituted(st, hub_after_consts, &eq_pairs)?;
                        if st.cx.const_val(hub) == Some(k) {
                            // Folded by the constants and equivalences below it.
                            proved = true;
                        } else {
                            let l =
                                self.leaf(st, j, What::LeafHub, hub, key.assume.clone(), Some(k));
                            if let Plan::Hub { proofs, asked, .. } = &mut st.graph.jobs[j].plan {
                                proofs[1] = Some(l);
                                *asked = hub;
                            }
                            st.graph.jobs[j].stage = 3;
                            continue;
                        }
                    }
                    for (from, to) in eq_pairs {
                        if !pairs.iter().any(|&(f, _)| f == from) {
                            pairs.push((from, to));
                        }
                    }
                    proved |= proved_by(st, proofs[1]);
                    let depth = key.what.depth();
                    let stopped = (proofs[1].or(proofs[0])).is_some_and(|l| {
                        matches!(
                            &st.graph.jobs[l].state,
                            State::Done(e) if matches!(
                                &e.res,
                                Res::Unknown(u)
                                    if matches!(u.reason(), Unknown::Budget { .. } | Unknown::TooLarge { .. })
                            )
                        )
                    });
                    if !proved && stage < 4 && stopped && depth < self.config.split.cases {
                        // "It is its constant", in two cases.
                        let pred = match st.cx.wid(asked) {
                            1 if k.is_zero() => st.cx.c_un(UnOp::Not, asked)?,
                            1 => asked,
                            _ => {
                                let konst = st.cx.mk_const(&k)?;
                                st.cx.c_cmp(CmpOp::Eq, asked, konst)?
                            }
                        };
                        if let Some(halves) = self.split_cases(st, j, pred, depth)? {
                            if let Plan::Hub { cases, .. } = &mut st.graph.jobs[j].plan {
                                *cases = Some(halves);
                            }
                            st.graph.jobs[j].stage = 4;
                            continue;
                        }
                    }
                    if let Some((a, b)) = cases {
                        let done = |d: usize| matches!(&st.graph.jobs[d].state, State::Done(e) if matches!(e.res, Res::Proved));
                        proved |= done(a) && done(b);
                    }
                    let parts = self.parts(st, j);
                    let res = match proved {
                        true => Res::Constant(k),
                        false => Res::Unknown(Unknown::Unsupported("not proved constant".into())),
                    };
                    let k_subst = if proved {
                        Some(st.cx.mk_const(&k)?)
                    } else {
                        None
                    };
                    let mut entry = st.entry(res, Cost::default(), parts);
                    entry.subst = match k_subst {
                        Some(c) => Arc::from([(key.root, c)]),
                        None => pairs.into(),
                    };
                    st.stats.hubs_proved += u64::from(proved);
                    self.finish(st, j, entry);
                    return Ok(Step::Settled);
                }
                Plan::Ask {
                    candidate,
                    fallback,
                    root,
                    hubs,
                    first,
                    pred,
                    rest,
                    cases,
                    search,
                    found,
                    read,
                    again,
                    eq_planned,
                    eq_again,
                    eqs,
                } => {
                    let (candidate, fallback, root, pred) = (*candidate, *fallback, *root, *pred);
                    let (rest, cases, first) = (*rest, *cases, *first);
                    let (search, found, read, again) = (*search, *found, *read, *again);
                    let (eq_planned, eq_again, eqs) = (*eq_planned, *eq_again, eqs.clone());
                    let hubs = hubs.clone();
                    let cuts = self.config.split.hubs || self.config.split.equivalences;
                    let done = |st: &Store, d: usize| match &st.graph.jobs[d].state {
                        State::Done(e) => Ok(e.clone()),
                        _ => Err(Error::Contract("a task ready before its parts".into())),
                    };
                    if stage == 0 && search && !read {
                        let Some(l) = found else {
                            // An assignment that satisfies the assumptions: what refutes
                            // "false" under them.
                            let no = st.cx.bool(false)?;
                            let no = st.cx.id(no)?;
                            let l = self.leaf(st, j, What::LeafValid, no, key.assume.clone(), None);
                            if let Plan::Ask { found, .. } = &mut st.graph.jobs[j].plan {
                                *found = Some(l);
                            }
                            continue;
                        };
                        let constant = key.what == What::AskConstant;
                        let held = match &done(st, l)?.res {
                            Res::Refuted(m) => {
                                self.look(st, &key.assume, Some(m))? == Looked::Holds
                            }
                            Res::Proved if constant => {
                                let why = "the assumptions cannot hold together".into();
                                let parts = self.parts(st, j);
                                let res = Res::Unknown(Unknown::Unsupported(why));
                                let entry = st.entry(res, Cost::default(), parts);
                                self.finish(st, j, entry);
                                return Ok(Step::Settled);
                            }
                            _ => false,
                        };
                        if constant && held {
                            let watched = self.sample_under(st, &key.assume, &[root], &[root])?;
                            self.read(st, j, &watched[&root])?;
                            if matches!(st.graph.jobs[j].state, State::Done(_)) {
                                return Ok(Step::Settled);
                            }
                        }
                        if let Plan::Ask { read, fallback, .. } = &mut st.graph.jobs[j].plan {
                            *read = true;
                            *fallback |= constant && !held;
                        }
                        if self.config.split.hubs && !self.whole_first(st, j) {
                            self.plan_hubs(st, j, &[root], Some(root))?;
                        }
                        continue;
                    }
                    if stage == 0 {
                        if self.whole_first(st, j) {
                            // The question as asked, before any cut.
                            let whole = match candidate {
                                Some((k, _)) if key.what == What::AskConstant => {
                                    let konst = st.cx.mk_const(&k)?;
                                    st.cx.c_cmp(CmpOp::Eq, key.root, konst)?
                                }
                                _ => key.root,
                            };
                            let l = match (key.what, candidate) {
                                (What::AskSimplify, _) => {
                                    let what = What::LeafSimplify;
                                    self.leaf(st, j, what, key.root, key.assume.clone(), None)
                                }
                                (What::AskConstant, Some((k, _))) => {
                                    let what = What::LeafConstant;
                                    self.leaf(st, j, what, key.root, key.assume.clone(), Some(k))
                                }
                                _ => self.leaf(
                                    st,
                                    j,
                                    What::LeafValid,
                                    whole,
                                    key.assume.clone(),
                                    None,
                                ),
                            };
                            if let Plan::Ask { first, pred, .. } = &mut st.graph.jobs[j].plan {
                                (*first, *pred) = (Some(l), whole);
                            }
                            st.graph.jobs[j].stage = 1;
                        } else {
                            st.graph.jobs[j].stage = 2;
                        }
                        continue;
                    }
                    if stage == 1 {
                        let l = first.ok_or_else(|| Error::Contract("no first attempt".into()))?;
                        let whole = done(st, l)?;
                        // (A simplification is an answer as it is.)
                        if matches!(
                            whole.res,
                            Res::Proved | Res::Refuted(_) | Res::Simplified { .. }
                        ) {
                            let res =
                                self.answer(st, &key, candidate, fallback, whole.res.clone())?;
                            let parts = self.parts(st, j);
                            let entry = st.entry(res, Cost::default(), parts);
                            self.finish(st, j, entry);
                            return Ok(Step::Settled);
                        }
                        if cuts {
                            if self.config.split.hubs {
                                self.plan_hubs(st, j, &[root], Some(root))?;
                            }
                            st.graph.jobs[j].stage = 2;
                        } else {
                            if let Plan::Ask { rest, .. } = &mut st.graph.jobs[j].plan {
                                *rest = Some(l);
                            }
                            st.graph.jobs[j].stage = 3;
                        }
                        continue;
                    }
                    if stage == 2 && !again {
                        self.ask_again(st, j)?;
                        continue;
                    }
                    let const_pairs = self.substitution(st, &hubs);
                    let left_after_consts = if stage == 2 {
                        self.substituted(st, root, &const_pairs)?
                    } else {
                        root
                    };
                    if stage == 2 && !eq_planned {
                        if let Plan::Ask { eq_planned, .. } = &mut st.graph.jobs[j].plan {
                            *eq_planned = true;
                        }
                        if self.config.split.equivalences && !st.cx.is_const(left_after_consts) {
                            self.plan_equivalences(st, j, &[left_after_consts])?;
                        }
                        continue;
                    }
                    if stage == 2 && !eq_again {
                        self.ask_again_eq(st, j)?;
                        continue;
                    }
                    if stage == 2 {
                        let eq_pairs = self.eq_substitution(st, &eqs);
                        let left = self.substituted(st, left_after_consts, &eq_pairs)?;
                        let mut is = None;
                        let (what, asked) = match (key.what, candidate) {
                            (What::AskSimplify, _) => (What::LeafSimplify, left),
                            (What::AskConstant, _) if fallback => (What::LeafSimplify, left),
                            (What::AskConstant, Some((k, _))) => {
                                if let Some(v) = st.cx.const_val(left) {
                                    // What is left is a constant: of every value.
                                    let parts = self.parts(st, j);
                                    let entry = st.entry(Res::Constant(v), Cost::default(), parts);
                                    self.finish(st, j, entry);
                                    return Ok(Step::Settled);
                                }
                                let konst = st.cx.mk_const(&k)?;
                                is = Some(k);
                                (What::LeafConstant, st.cx.c_cmp(CmpOp::Eq, left, konst)?)
                            }
                            _ => (What::LeafValid, left),
                        };
                        // A constant is asked of the expression; the equality is what a
                        // case split would be of.
                        let of = if is.is_some() { left } else { asked };
                        let l = self.leaf(st, j, what, of, key.assume.clone(), is);
                        if let Plan::Ask { pred, rest, .. } = &mut st.graph.jobs[j].plan {
                            (*pred, *rest) = (asked, Some(l));
                        }
                        st.graph.jobs[j].stage = 3;
                        continue;
                    }
                    let rest = rest.ok_or_else(|| Error::Contract("no remainder".into()))?;
                    let answer = done(st, rest)?;
                    let depth = match key.what {
                        What::AskValid(d) => d,
                        _ => 0,
                    };
                    let mut res = answer.res.clone();
                    if stage == 3
                        && matches!(key.what, What::AskValid(_) | What::AskConstant)
                        && !fallback
                        && depth < self.config.split.cases
                        && matches!(
                            &res,
                            Res::Unknown(u)
                                if matches!(u.reason(), Unknown::Budget { .. } | Unknown::TooLarge { .. })
                        )
                        && let Some(halves) = self.split_cases(st, j, pred, depth)?
                    {
                        if let Plan::Ask { cases, .. } = &mut st.graph.jobs[j].plan {
                            *cases = Some(halves);
                        }
                        st.graph.jobs[j].stage = 4;
                        continue;
                    }
                    if let Some((a, b)) = cases {
                        let (a, b) = (done(st, a)?, done(st, b)?);
                        res = match (&a.res, &b.res) {
                            (Res::Proved, Res::Proved) => Res::Proved,
                            (Res::Refuted(m), _) | (_, Res::Refuted(m)) => Res::Refuted(m.clone()),
                            _ => res,
                        };
                    }
                    let res = self.answer(st, &key, candidate, fallback, res)?;
                    let parts = self.parts(st, j);
                    let entry = st.entry(res, Cost::default(), parts);
                    self.finish(st, j, entry);
                    return Ok(Step::Settled);
                }
            }
        }
    }

    /// The answer of the question `key` from that of its remainder, a counterexample
    /// replayed on the question as asked.
    fn answer(
        &self,
        st: &mut Store,
        key: &Key,
        candidate: Option<(BitVec, u32)>,
        fallback: bool,
        res: Res,
    ) -> Result<Res, Error> {
        let mut near = vec![key.root];
        near.extend(key.assume.iter().map(|x| x.0));
        // The values of the question and its constraints at a counterexample.
        let replay = |st: &mut Store, model: &mut Model| -> Result<(BitVec, bool), Error> {
            let given: HashSet<SymbolKey> = model.iter().map(|x| x.0.clone()).collect();
            for (k, v) in point_model(&mut st.cx, &near, 0)? {
                if !given.contains(&k) {
                    model.push((k, v));
                }
            }
            let env: HashMap<SymbolKey, BitVec> = model.iter().cloned().collect();
            let handles: Vec<Expr> = near.iter().map(|&i| st.cx.handle(i)).collect();
            let vals = st.cx.eval(&handles, &env)?;
            let holds = (key.assume.iter().zip(&vals[1..])).all(|((_, f), v)| f.contains(v));
            Ok((vals[0], holds))
        };
        let unsound = || Error::Contract("a counterexample does not refute its question".into());
        Ok(match (key.what, res) {
            (What::AskConstant, Res::Simplified { expr, .. }) if fallback => {
                match st.cx.const_val(expr) {
                    Some(v) => Res::Constant(v),
                    None => Res::Unknown(Unknown::Unsupported(
                        "no assignment that satisfies the assumptions was found".into(),
                    )),
                }
            }
            (What::AskConstant, Res::Proved) => match candidate {
                Some((k, _)) => Res::Constant(k),
                None => return Err(Error::Contract("a constant without a candidate".into())),
            },
            (What::AskConstant, Res::Refuted(mut m)) => {
                let Some((k, p)) = candidate else {
                    return Err(unsound());
                };
                let (v, holds) = replay(st, &mut m)?;
                if v == k || !holds {
                    return Err(unsound());
                }
                let other = self.point(st, key, p)?;
                Res::Varies(Box::new((other, m)))
            }
            (What::AskValid(_), Res::Refuted(mut m)) => {
                let (v, holds) = replay(st, &mut m)?;
                if !v.is_zero() || !holds {
                    return Err(unsound());
                }
                Res::Refuted(m)
            }
            (_, res) => res,
        })
    }

    /// `j` is done: kept in the store, and the tasks waiting for it are told.
    fn finish(&self, st: &mut Store, j: usize, mut entry: Entry) {
        if st.graph.tops.contains(&j)
            || matches!(st.graph.jobs[j].plan, Plan::Ask { .. } | Plan::Refine(_))
        {
            // A question's cost: every task below it, once.
            let mut total = entry.own;
            let mut seen: HashSet<u64> = HashSet::new();
            let mut stack: Vec<&Arc<Entry>> = entry.parts.iter().collect();
            while let Some(e) = stack.pop() {
                if seen.insert(e.id) {
                    total.add(&e.own);
                    stack.extend(e.parts.iter());
                }
            }
            entry.total = total;
        }
        let entry = Arc::new(entry);
        let key = st.graph.jobs[j].key.clone();
        st.done.insert(key, entry.clone());
        st.graph.jobs[j].state = State::Done(entry);
        self.settled(st, j);
    }

    /// `j` stopped for its cancel flags, having spent `partial`.
    fn cancel(&self, st: &mut Store, j: usize, partial: Cost) {
        st.stats.cancelled += 1;
        st.graph.jobs[j].partial = partial;
        st.graph.jobs[j].state = State::Cancelled;
        self.settled(st, j);
    }

    fn settled(&self, st: &mut Store, j: usize) {
        if st.graph.tops.contains(&j) {
            st.graph.open -= 1;
        }
        for d in core::mem::take(&mut st.graph.jobs[j].dependents) {
            let job = &mut st.graph.jobs[d];
            job.waiting = job.waiting.saturating_sub(1);
            self.ready_if(st, d);
        }
        self.wake.notify_all();
    }

    /// A worker, and for the caller the end of the call: no other is at work on it then.
    fn work<'s>(self: &'s Arc<Self>, place: Place<'s, '_>) {
        // A worker processes one task at a time. Reuse the runner storage,
        // never proofs, fact values or node ids from a previous arena.
        // (Declared first, so that it is freed after the queue is unlocked.)
        let mut scratch = crate::engine::Scratch::new();
        let worked = catch_unwind(AssertUnwindSafe(|| self.take_tasks(place, &mut scratch)));
        let mut stores = match worked {
            Ok(stores) => stores,
            Err(panic) => {
                let mut stores = self.lock();
                if !matches!(stores.stop, Some(Stop::Panic(_))) {
                    stores.stop = Some(Stop::Panic(panic));
                }
                stores
            }
        };
        if let Place::Host { guest, .. } = place {
            if guest {
                stores.workers -= 1;
            } else {
                while stores.workers > 1 {
                    stores = self.wake.wait(stores).unwrap_or_else(|e| e.into_inner());
                }
                // Before the store is unlocked: a helper that comes from now on is too late.
                stores.close_to_helpers();
            }
        }
        // (A caller that waits looks again at what is ready, and at who is left.)
        self.wake.notify_all();
    }

    /// Takes ready tasks until every ask is answered. A host's helper leaves as soon as none
    /// is ready, and when it has had its turn.
    fn take_tasks<'s>(
        self: &'s Arc<Self>,
        place: Place<'s, '_>,
        scratch: &mut crate::engine::Scratch,
    ) -> MutexGuard<'s, Stores> {
        let (threads, guest) = match place {
            Place::Own(_, threads) => (threads, None),
            Place::Host { host, guest } => (&Threads::One, guest.then_some(host)),
        };
        let mut turn = TURN;
        let mut stores = self.lock();
        loop {
            if stores.stop.is_some() {
                return stores;
            }
            if let Some(host) = guest
                && turn == 0
                && !stores.ready.is_empty()
            {
                stores.offers += 1;
                drop(stores);
                host.helpers.offer(Help::new(self, host));
                return self.lock();
            }
            turn = turn.saturating_sub(1);
            let Some(slot) = stores.ready.pop_front() else {
                if stores.running == 0 {
                    if stores.slots.iter().any(|st| st.graph.open > 0) {
                        let e = Error::Contract("tasks left with none ready".into());
                        stores.stop = Some(Stop::Error(e));
                    }
                    return stores;
                }
                if guest.is_some() {
                    return stores;
                }
                stores = self.wake.wait(stores).unwrap_or_else(|e| e.into_inner());
                continue;
            };
            let st = &mut stores.slots[slot];
            let j = st
                .graph
                .ready
                .pop_front()
                .expect("queued store has a ready job");
            let step = if !matches!(st.graph.jobs[j].state, State::Ready) {
                Ok(Step::Settled)
            } else if st.graph.jobs[j].wanted.stopped() {
                self.cancel(st, j, Cost::default());
                Ok(Step::Settled)
            } else {
                self.advance(st, j)
            };
            stores.enqueue(slot);
            let spec = match step {
                Ok(Step::Settled) => continue,
                Ok(Step::Solve(spec)) => spec,
                Err(e) => {
                    stores.stop = Some(Stop::Error(e));
                    continue;
                }
            };
            stores.slots[slot].graph.jobs[j].state = State::Running;
            stores.running += 1;
            // A single root can expose independent proofs even late in a
            // call (e.g. equivalences after constant hubs). Hand the queue
            // to another worker whenever this one leaves to solve a leaf.
            if !stores.ready.is_empty() {
                if stores.running < stores.workers {
                    self.wake.notify_one();
                } else if let Place::Own(scope, threads) = place {
                    let taken = threads.take(1);
                    if taken.others == 1
                        && crate::threads::builder()
                            .spawn_scoped(scope, move || {
                                let _taken = taken;
                                self.work(place);
                            })
                            .is_ok()
                    {
                        stores.workers += 1;
                    }
                }
            }
            // A host is told at once of all that is ready: its threads may sleep, and
            // wake together sooner than one after the other.
            if let Place::Host { host, .. } = place {
                let offers = stores.offers_for(host.most);
                stores.offers += offers;
                drop(stores);
                for _ in 0..offers {
                    host.helpers.offer(Help::new(self, host));
                }
            } else {
                drop(stores);
            }
            let solved = catch_unwind(AssertUnwindSafe(|| self.solve(*spec, scratch, threads)));
            stores = self.lock();
            stores.running -= 1;
            let st = &mut stores.slots[slot];
            let queued = !st.graph.ready.is_empty();
            let merged = match solved {
                Ok(Ok(s)) => self.merge(st, s),
                Ok(Err(e)) => Err(e),
                Err(_) => Err(Error::Contract("a task panicked".into())),
            };
            if let Err(e) = merged {
                stores.stop = Some(Stop::Error(e));
            } else if !queued {
                stores.enqueue(slot);
            }
        }
    }

    /// A worker's result, into the store.
    fn merge(&self, st: &mut Store, s: Solved) -> Result<(), Error> {
        let j = s.job;
        let Some(res) = s.res else {
            if st.graph.jobs[j].wanted.stopped() {
                self.cancel(st, j, s.cost);
            } else {
                // Wanted again since it started: from its beginning.
                st.graph.jobs[j].state = State::Ready;
                st.graph.ready.push_back(j);
                self.wake.notify_all();
            }
            return Ok(());
        };
        let res = match res {
            SolvedRes::Simplified(e, end) => {
                let expr = st.transfer.copy(&mut st.cx, &s.cx, s.cx.id(e)?)?;
                Res::Simplified { expr, end }
            }
            SolvedRes::Outcome(Outcome::Proved(_)) => Res::Proved,
            SolvedRes::Outcome(Outcome::Refuted(m)) => Res::Refuted(m),
            SolvedRes::Outcome(Outcome::Unknown(why)) => {
                Res::Unknown(import_unknown(&mut st.cx, &s.cx, why)?)
            }
        };
        if st.graph.jobs[j].key.what == What::LeafEq && matches!(res, Res::Proved) {
            st.stats.hubs_proved += 1;
        }
        st.stats.tasks_solved += 1;
        let entry = st.entry(res, s.cost, Vec::new());
        self.finish(st, j, entry);
        Ok(())
    }

    /// Decides a leaf in its own context: the engine on its root, or a proof of it.
    fn solve(
        &self,
        spec: Spec,
        scratch: &mut crate::engine::Scratch,
        threads: &Threads,
    ) -> Result<Solved, Error> {
        let Spec {
            job,
            simplify,
            light,
            factor,
            hub,
            constant,
            mut cx,
            mut root,
            assume,
            wanted,
        } = spec;
        let cfg = match (hub, &self.config.hub) {
            (true, Some(h)) => h,
            _ => &self.config.prove,
        };
        let direct;
        let cfg = if factor {
            direct = (*cfg)
                .with_simplify(false)
                .with_samples(0)
                .with_max_nodes(cfg.max_nodes.min(15_000))
                .with_max_propagations(cfg.max_propagations.min(60_000))
                .with_max_conflicts(cfg.max_conflicts.min(2_000))
                .with_escalation(false);
            &direct
        } else {
            cfg
        };
        let mut assumptions = Assumptions::new();
        for (e, facts) in &assume {
            assumptions.assume(&mut cx, *e, *facts)?;
        }
        let assumptions = (!assume.is_empty()).then_some(&assumptions);
        let deadline = (!wanted.always).then(|| Deadline::new(&wanted, 1));
        let mut cost = Cost {
            tasks: 1,
            ..Cost::default()
        };
        if simplify {
            let mut budget = cfg.simplify_budget;
            if light {
                let cap = if cx.wid(root.index()) == 1 {
                    1 << 16
                } else {
                    1 << 14
                };
                budget.pass_work = budget.pass_work.min(cap);
            }
            let mut spent = Allowance::new(Budget::UNLIMITED);
            let mut run = Run::default()
                .with_per_call(budget)
                .with_allowance(&mut spent);
            if let Some(a) = assumptions {
                run = run.with_assumptions(a);
            }
            if let Some(d) = deadline {
                run = run.with_deadline(d);
            }
            let engine = self.simplifiers.engine(cfg.strict, cfg.proved_words);
            let out = engine
                .run_with_scratch(&mut cx, &[root], run, scratch)?
                .roots[0];
            cost.simplify = spent.spent();
            let stopped = out.end == End::BudgetTerminated(Exhausted::Deadline);
            return Ok(Solved {
                job,
                res: (!stopped).then_some(SolvedRes::Simplified(out.expr, out.end)),
                cx,
                cost,
            });
        }
        if let Some(k) = constant {
            // The engine on the expression. Asked of the equality with `k` it moves terms
            // across it, and what cancels on one side no longer meets.
            let konst = cx.constant(&k)?;
            if cfg.simplify {
                let mut spent = Allowance::new(Budget::UNLIMITED);
                let mut run = Run::default()
                    .with_per_call(cfg.simplify_budget)
                    .with_allowance(&mut spent);
                if let Some(a) = assumptions {
                    run = run.with_assumptions(a);
                }
                if let Some(d) = deadline {
                    run = run.with_deadline(d);
                }
                let engine = self.simplifiers.engine(cfg.strict, cfg.proved_words);
                let out = engine
                    .run_with_scratch(&mut cx, &[root], run, scratch)?
                    .roots[0];
                cost.simplify = spent.spent();
                if out.end == End::BudgetTerminated(Exhausted::Deadline) {
                    return Ok(Solved {
                        job,
                        res: None,
                        cx,
                        cost,
                    });
                }
                if out.expr == konst {
                    return Ok(Solved {
                        job,
                        res: Some(SolvedRes::Outcome(Outcome::Proved(None))),
                        cx,
                        cost,
                    });
                }
                root = out.expr;
            }
            root = cx.cmp(CmpOp::Eq, root, konst)?;
        }
        let env = Env {
            simplifiers: &self.simplifiers,
            deadline,
            threads,
            ..Env::process()
        };
        let before_build = cost.simplify;
        let mut second_cfg;
        let q_cfg = if hub && constant.is_some() && cfg.simplify {
            // `engine.run_with_scratch` already simplified the expression with the full
            // `cfg.simplify_budget`; bound the equality check's pre-simplification so an
            // unresolved intermediate hub does not pay for a second full MBA/words sweep.
            second_cfg = *cfg;
            let cap = Budget::fuel(1 << 11);
            second_cfg.simplify_budget = second_cfg.simplify_budget.min(&cap);
            &second_cfg
        } else {
            cfg
        };
        let mut q = Question::build(&mut cx, root, assumptions, &[], q_cfg, env)?;
        let outcome = match q.solve_in_slices(&mut cx, q_cfg.limits(), deadline)? {
            Outcome::Unknown(why) if matches!(why.reason(), Unknown::Deadline) => None,
            o => Some(o),
        };
        let stats = q.stats();
        cost.simplify = stats.simplification.spent;
        cost.add(&Cost {
            simplify: before_build,
            ..Cost::default()
        });
        cost.conflicts = stats.conflicts;
        cost.propagations = stats.propagations;
        cost.decisions = stats.decisions;
        cost.circuit_nodes = stats.nodes as u64;
        cost.samples = stats.samples;
        Ok(Solved {
            job,
            res: outcome.map(SolvedRes::Outcome),
            cx,
            cost,
        })
    }
}

/// What the tasks below `j` spent, finished or stopped, each once.
fn spent_below(graph: &Graph, j: usize) -> Cost {
    let mut total = Cost::default();
    let mut jobs: HashSet<usize> = HashSet::new();
    let mut entries: HashSet<u64> = HashSet::new();
    let mut stack = vec![j];
    while let Some(j) = stack.pop() {
        if !jobs.insert(j) {
            continue;
        }
        let job = &graph.jobs[j];
        match &job.state {
            State::Done(e) => {
                let mut es = vec![e];
                while let Some(e) = es.pop() {
                    if entries.insert(e.id) {
                        total.add(&e.own);
                        es.extend(e.parts.iter());
                    }
                }
            }
            _ => {
                total.add(&job.partial);
                stack.extend(job.deps.iter().copied());
            }
        }
    }
    total
}
