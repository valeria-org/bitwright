//! Limb arithmetic read as arithmetic on the words.
//!
//! Code that computes on a wide value digit by digit (an obfuscator's virtual machine, a
//! multi-precision routine) writes each digit of a result as a sum of digits of the operands,
//! with the carries and borrows between digits as comparisons of the digits below: for `a + b`
//! split at bit `k`,
//!
//! ```text
//! (a >>u k) + (b >>u k) + zext((a + b & 2^k − 1) <u (a & 2^k − 1))
//! ```
//!
//! is the high digit of `a + b`. The passes that read sums, masks and comparisons one at a
//! time see no sum of `a` and `b` there. This pass reads every node as an integer:
//!
//! - A node's unsigned value is written as a *form* `c + Σ kᵢ·tᵢ` over the integers, the `tᵢ`
//!   being values of the expression, `floor(F / 2^k)` of a form, the AND of two forms modulo
//!   `2^p`, the XOR of any number of forms, and a choice between two forms ([`form`]).
//! - Every operator has such a form ([`lift`]). A slice is two floors; a sum that may wrap at
//!   `w` bits is `S − 2^w·floor(S / 2^w)`, the floor dropped where the bounds of `S` say it is
//!   0; `x <u y` is `−floor((x − y) / 2^k)`; a carry or a borrow written with the one below
//!   coming in (`[y = all ones] & c | [s <u x]`) is the sum of the two; and a choice between
//!   two values a constant apart is the one plus the constant where the condition holds.
//! - Floors are kept in one shape: `floor((E + 2^k·Q) / 2^k) = floor(E / 2^k) + Q` moves every
//!   multiple of `2^k` out, `floor((floor(E / 2^a) + R) / 2^k) = floor((E + 2^a·R) / 2^(a + k))`
//!   joins a floor inside a floor, and `floor((−E − 1) / 2^k) = −floor(E / 2^k) − 1` fixes the
//!   sign.
//!
//! In that shape the digit sum above is `floor((a + b) / 2^k)`: the carry is `floor((a + b) /
//! 2^k) − floor(a / 2^k) − floor(b / 2^k)`, and the digits of `a` and `b` cancel. Nothing is
//! matched and nothing is proved: each step is an identity of the integers, and what cancels
//! does so by collecting terms. A chain of operations done in digits (several XORs each
//! written `x + y − 2·(x & y)`, a product by a constant, a constant added limb by limb)
//! collapses the same way, one operation after the other, into a slice of the word.
//!
//! An XOR has two forms, and a root is asked with each (see `ask`). As an *atom* of its
//! operands (any number of them, each once and in one order, two of one gone) it is one
//! value however it was grouped, and a slice of it is the XOR of the slices: bitwise code is
//! read by that, of 3 values as of 100, in whatever order each place XORs them. An AND then
//! has the relation `2·(x & y) = x + y − (x ^ y)` with the atom, and a form is kept at the
//! member of its class with the fewest terms, so the XOR spelled `x + y − 2·(x & y)` is the
//! same atom. As the *sum* `x + y − 2·(x & y)` it is what arithmetic done on an XOR is read
//! by: its carries are the sum's. The operands of an atom that are truncations of wider words
//! are in turn taken as the words (which the sums around them are of) and as the values. A
//! chain of ANDs or of ORs is read with its operands in one order as well, and a sum is one
//! form whatever its order: an operation of many operands is one value. With the atoms a
//! choice against a constant is also taken apart, `c ? K : b` being `K·c + (c ? 0 : b)`: the
//! slices of the other arm are then slices of the one choice, whatever digits of the constant
//! each limb is chosen against.
//!
//! Of a root's answers the smallest is taken, the sums' of two as small. An answer is asked
//! in turn, and the sums find in several steps what they find, so where the atoms' answer
//! is the smaller both are followed to where nothing more is found (the sums' with the sums
//! alone, as before there were atoms) and the smaller end is taken: what the atoms read
//! better at a root's first question is not taken for what the sums read better in the
//! end.
//!
//! What is written back is decided on the whole expression ([`write`]). From the root down,
//! each node's form is written out as nodes again (floors of one form as slices of that one
//! word, `x + y − 2·(x & y)` as `x ^ y`, any part that a node below already is as that node),
//! at the node's width and at the low bits of it that its users read, and the node is
//! replaced where that leaves the root's DAG smaller. The limbs of a word share their carries,
//! so no limb alone frees them; the search replaces a node for all its users at once, and
//! the root's size decides. The result replaces the root by the passes' commit rule: only if
//! the DAG gets strictly smaller. It is compared with the root at the engine's verification
//! points first, as the application of a rule linked without a proof is: the derivation does
//! not rest on that, but a defect of the pass would be seen there and the pass set aside for
//! the call.
//!
//! The pass asks in a round over a root the other phases left as it was (the engine's
//! `rounds`), and what it writes goes back to them: its reading is of the whole root, and a
//! root they are still folding is not yet the one to read.
//!
//! Words of up to 128 bits are read. The integers the pass computes in have 256 bits
//! ([`int`]): a word, a coefficient and a shift on top of it need more than 128. A question
//! with no node above 64 bits is read within the bounds the pass was made with for 64-bit
//! words, so that it finds what it found; a wider one within bounds that hold its words.
//!
//! The reading uses the facts (bounds and known bits) of the nodes, so a result relies on
//! what they relied on. Coefficients, shifts, the terms of a form, the nodes under a root and
//! the work of one question are bounded ([`form`] and [`write`]): past a bound a node is the
//! value it is, or the question is not asked, which no budget changes.

mod form;
mod int;
mod lift;
#[cfg(test)]
mod tests;
mod write;

use super::{Marks, PassKind, finish};
use crate::engine::budget::Counter;
use crate::engine::{Fin, Runner, Step, Stop};
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use std::sync::{Arc, Mutex};

/// The most nodes under a root that is asked.
const MAX_CONE: usize = 1024;
/// The most roots whose nodes are counted and found too many in a phase run, before none is
/// asked any more: the counting is then at most this many times [`MAX_CONE`] node visits.
/// (A root taller than `MAX_CONE` is too large without a count.)
const MAX_LARGE: u32 = 4096;
/// The most work of the pass's questions in a call (see `write`): past it none is asked, so
/// the pass alone does not use up a call's budget.
const MAX_WORK: u64 = 1 << 26;
/// What a root's later questions may each take beyond twice the work of its first (see
/// `answers`).
const SECOND_SLACK: u64 = 1 << 14;
/// The most work of later questions whose answers were not taken, in a call: past it none
/// is asked (the plain forms are not what reads the call's XORs).
const MAX_LOST: u64 = 1 << 23;

/// Per-call scratch-work cap for `Words`: at most 25% of the caller's `pass_work` budget
/// (converted to scratch-work units via [`write::PER_UNIT`]), clamped to [`MAX_WORK`].
fn call_work_cap(r: &Runner<'_, '_>) -> u64 {
    (r.meter.limit.pass_work / 4)
        .saturating_mul(write::PER_UNIT)
        .min(MAX_WORK)
}

/// Per-question scratch-work cap for `Words`: at most 12.5% of the caller's `pass_work`
/// budget, clamped to [`write::MAX_WORK`].
fn leg_work_cap(r: &Runner<'_, '_>) -> u64 {
    (r.meter.limit.pass_work / 8)
        .saturating_mul(write::PER_UNIT)
        .min(write::MAX_WORK)
}

/// Per-call scratch-work cap on discarded secondary legs: at most 6.25% of the caller's
/// `pass_work` budget, clamped to [`MAX_LOST`].
fn lost_work_cap(r: &Runner<'_, '_>) -> u64 {
    (r.meter.limit.pass_work / 16)
        .saturating_mul(write::PER_UNIT)
        .min(MAX_LOST)
}
/// Alternations between word arithmetic (`+`/`-`/`*`) and bitwise mixing (`^`/`rotl`/`rotr`)
/// at which a cone is lifted over a shallow frontier rather than all at once.
const ARX_FRONTIER_TRIGGER: u16 = 6;
/// Minimum ARX transitions along a path from the window root before cutting at a word-level ARX
/// boundary (`>= 3` keeps a full quarter-round `add -> nibble-xor/rot -> add` inside one window).
const FRONTIER_ARX_DROP: u16 = 3;
/// Hard depth cap for a shallow frontier window.
const FRONTIER_HARD_DEPTH: u16 = 16;
/// Maximum nodes in a single shallow frontier window.
const FRONTIER_MAX_CONE: usize = 192;
/// Work allowance per leg of a shallow frontier window.
const FRONTIER_WORK: u64 = 1 << 14;
/// Work allowance per lift inside the speculative [`prove_equal`] equality lens.
pub(super) const LENS_WORK: u64 = 1 << 15;

/// The pass's state for a call.
#[derive(Default)]
pub(crate) struct State {
    build: write::Build,
    /// Nodes not asked (again) in this phase run: asked, or under a node that was.
    covered: Marks,
    /// What the ask at a node contributes to its finality, for the phase run.
    asked: IdMap<u32, Fin>,
    /// The roots the search found nothing for in this call, with what the facts it read
    /// relied on: the nodes under a node never change, so neither does the answer.
    quiet: IdMap<u32, Fin>,
    large: u32,
    work: u64,
    /// The work of later questions whose answers were not taken (see `answers`).
    lost: u64,
    /// The root the sums' answer was taken for last: the sums are asked there whatever the
    /// atoms read (see `ask`).
    sums_at: Option<u32>,
    /// Whether the pass asks in this round: only in one over a root the other phases left as
    /// it was (see the engine's `rounds`). What it writes is a reading of the whole root, and
    /// written while the other phases were still at work it took the forms their questions
    /// read: in 140 measured calls over obfuscated code (no limb arithmetic in them) seven of
    /// 47 constants and four of 16 proofs the opaque-constant sweep finds in a later round
    /// were lost, at half again the time.
    pub(crate) turn: bool,
    /// Memoized verdicts of [`prove_equal`] across rounds for `(lo_id, hi_id, bits)`.
    proved: IdMap<(u32, u32, u16), Option<Fin>>,
}

impl State {
    /// A phase run starts.
    pub(crate) fn begin(&mut self, len: usize) {
        self.covered.begin(len);
        self.asked.clear();
        self.large = 0;
        self.sums_at = None;
    }
}

/// Non-destructive integer-floor (`Z`-floor) equality lens across widths `1..=128`: checks whether
/// `a` and `b` lift to congruent integer forms modulo `2^bits` without synthesizing or shrinking a
/// replacement DAG. Soundly propagates any fact reliance accumulated during lifting.
pub(in crate::engine::pass) fn prove_equal(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    bits: u16,
) -> Result<Option<Fin>, Stop> {
    prove_equal_inner(r, cx, a, b, bits, LENS_WORK, false)
}

/// [`prove_equal`] capped at `max_work` algebra units per lift without overrunning the
/// caller's remaining `pass_work` budget.
#[cfg(feature = "prove")]
pub(in crate::engine::pass) fn prove_equal_within(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    bits: u16,
    max_work: u64,
) -> Result<Option<Fin>, Stop> {
    if max_work == 0 {
        return Ok(None);
    }
    prove_equal_inner(r, cx, a, b, bits, max_work.min(LENS_WORK), true)
}

fn prove_equal_inner(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    a: u32,
    b: u32,
    bits: u16,
    max_work: u64,
    respect_caller: bool,
) -> Result<Option<Fin>, Stop> {
    let max_lens_nodes: usize = if r.words.turn { 192 } else { 64 };
    let wa = cx.wid(a);
    if bits == 0 || wa != cx.wid(b) || bits > wa || u32::from(wa) > lift::WORD {
        return Ok(None);
    }
    if a == b {
        return Ok(Some(Fin::FINAL));
    }
    let key = (a.min(b), a.max(b), bits);
    if let Some(&cached) = r.words.proved.get(&key) {
        return Ok(cached);
    }
    let floor_ops = crate::engine::dispatch::bit(OpCode::Extract)
        | crate::engine::dispatch::bit(OpCode::Zext)
        | crate::engine::dispatch::bit(OpCode::Sext)
        | crate::engine::dispatch::bit(OpCode::Concat)
        | crate::engine::dispatch::bit(OpCode::LShr)
        | crate::engine::dispatch::bit(OpCode::AShr)
        | crate::engine::dispatch::bit(OpCode::UMulHi)
        | crate::engine::dispatch::bit(OpCode::Ult)
        | crate::engine::dispatch::bit(OpCode::Ule)
        | crate::engine::dispatch::bit(OpCode::Slt)
        | crate::engine::dispatch::bit(OpCode::Sle)
        | crate::engine::dispatch::bit(OpCode::Eq)
        | crate::engine::dispatch::bit(OpCode::Ne)
        | crate::engine::dispatch::bit(OpCode::Select);
    if ((cx.meta[a as usize].ops | cx.meta[b as usize].ops) & floor_ops) == 0 {
        return Ok(None);
    }
    if r.meter.left_in(|m| m.pass_work) < 1024 {
        return Ok(None);
    }
    let mut nodes: Vec<u32> = Vec::with_capacity(64);
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack: Vec<(u32, bool)> = vec![(b, false), (a, false)];
    while let Some((i, expanded)) = stack.pop() {
        if expanded {
            nodes.push(i);
            continue;
        }
        if seen.contains_key(&i) {
            continue;
        }
        if seen.len() >= max_lens_nodes {
            return Ok(None);
        }
        seen.insert(i, ());
        let n = cx.node(i);
        if u32::from(n.width) > lift::WORD {
            nodes.push(i);
            continue;
        }
        stack.push((i, true));
        for c in n.children() {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }
    r.meter.charge(Counter::PassWork, nodes.len() as u64)?;
    // Fast concrete counterexample filter when no external assumptions restrict inputs
    // (`8` points for 1-bit words to suppress random collisions before lifting; `2` otherwise).
    if r.assumptions.is_none()
        && ((cx.meta[a as usize].ops | cx.meta[b as usize].ops)
            < crate::engine::dispatch::bit(OpCode::Ext1o0))
    {
        let w_ty = cx.width_of(a);
        let low = crate::facts::known::low_mask(w_ty, u32::from(bits));
        let disproved = if w_ty.bits() == 1 {
            fast_filter_disproves::<8>(cx, &nodes, a, b, &low)
        } else {
            fast_filter_disproves::<2>(cx, &nodes, a, b, &low)
        };
        if disproved {
            r.words.proved.insert(key, None);
            return Ok(None);
        }
    }
    let _wide = form::Wide::set(
        nodes
            .iter()
            .any(|&i| cx.wid(i) > 64 || matches!(cx.node(i).op, OpCode::UMulHi | OpCode::SMulHi)),
    );

    let mut limited = false;
    let mut run_lift = |r: &mut Runner<'_, '_>,
                        cx: &mut Context,
                        mut lift: lift::Lift|
     -> Result<(Option<Fin>, bool, bool), Stop> {
        let local = max_work.min(MAX_WORK.saturating_sub(r.words.work));
        if local == 0 {
            limited = true;
            return Ok((None, false, false));
        }
        for &i in &nodes {
            lift.learn(r, cx, i)?;
        }
        // This lens charges one pass unit per algebra unit, including its final comparison.
        let caller = r.meter.left_in(|m| m.pass_work);
        let cap = if respect_caller {
            local.min(caller)
        } else {
            local.min(caller.saturating_add(1))
        };
        if cap == 0 {
            limited = true;
            return Ok((None, false, false));
        }
        lift.alg.allow_work(cap);
        for &i in &nodes {
            lift.read(cx, i);
            if lift.alg.limited {
                break;
            }
        }
        let proof = if !lift.alg.limited
            && let (Ok(fa), Ok(fb)) = (lift.value(cx, a), lift.value(cx, b))
            && let Ok(d) = lift.alg.add(&fa, &fb, int::Int::from(-1))
            && let Ok(rem) = lift.alg.reduce(&d, u32::from(bits))
            && rem.is_const()
            && rem.c == 0
        {
            Some(lift.fin.unwrap_or(Fin::FINAL))
        } else {
            None
        };
        r.words.work += lift.alg.work;
        r.meter.charge(Counter::PassWork, lift.alg.work)?;
        limited |= lift.alg.limited;
        Ok((proof, lift.alg.forked(), lift.alg.wordy()))
    };

    let (ans, forked, wordy) = run_lift(r, cx, lift::Lift::default())?;
    if ans.is_some() {
        r.words.proved.insert(key, ans);
        return Ok(ans);
    }
    if wordy && r.meter.left_in(|m| m.pass_work) >= 1024 {
        let (ans_v, _, _) = run_lift(r, cx, lift::Lift::values())?;
        if ans_v.is_some() {
            r.words.proved.insert(key, ans_v);
            return Ok(ans_v);
        }
    }
    if forked && r.meter.left_in(|m| m.pass_work) >= 1024 {
        let (ans_p, _, _) = run_lift(r, cx, lift::Lift::plain())?;
        if ans_p.is_some() {
            r.words.proved.insert(key, ans_p);
            return Ok(ans_p);
        }
    }
    if !limited {
        r.words.proved.insert(key, None);
    }
    Ok(None)
}

/// Evaluates `nodes` at `K` deterministic points to reject unequal `a == b` pairs in the low
/// bits before lifting into [`lift::Lift`].
fn fast_filter_disproves<const K: usize>(
    cx: &Context,
    nodes: &[u32],
    a: u32,
    b: u32,
    low: &crate::BitVec,
) -> bool {
    let mut vals: IdMap<u32, [crate::BitVec; K]> = IdMap::default();
    let splitmix = |mut z: u64| -> u64 {
        z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    for &i in nodes {
        if cx.node(i).op.is_arr() {
            return false;
        }
        let w_i = cx.width_of(i);
        let seed = cx.meta[i as usize].shash;
        let declared = cx.declared_at(i);
        let mut out = [crate::BitVec::zero(w_i); K];
        for (k, slot) in out.iter_mut().enumerate() {
            let at = |j: u32| {
                vals.get(&j)
                    .map_or_else(|| crate::BitVec::zero(cx.width_of(j)), |arr| arr[k])
            };
            let sym = |_: &crate::SymbolKey, sw: crate::Width| {
                let s0 = splitmix(seed ^ (k as u64).wrapping_mul(0x517c_c1b7_2722_0a95));
                let s1 = splitmix(s0);
                let mut limbs = [0u64; 8];
                limbs[0] = s0;
                limbs[1] = s1;
                let v = crate::BitVec::wrapping_from_limbs(sw, &limbs);
                Some(declared.map_or(v, |d| d.fit(&v)))
            };
            match cx.eval_node(i, at, sym) {
                Ok(v) => *slot = v,
                Err(_) => return false,
            }
        }
        vals.insert(i, out);
    }
    let (Some(va), Some(vb)) = (vals.get(&a), vals.get(&b)) else {
        return false;
    };
    (0..K).any(|k| {
        let diff = crate::BitVec::bin_unchecked(crate::BinOp::Xor, &va[k], &vb[k]);
        !crate::facts::known::bv_and(&diff, low).is_zero()
    })
}

/// What the questions at a root found (see `answers`).
struct Answers {
    first: Leg,
    values: Option<Leg>,
    sums: Option<Leg>,
    /// The atoms' answer is the values'.
    second: bool,
    fin: Fin,
}

impl Answers {
    /// The atoms' answer: the smaller of the two, the values' of two as small. The
    /// question, the root and the size of its DAG.
    fn atoms(&self) -> Option<(&Leg, u32, u32)> {
        let l = match &self.values {
            Some(v) if self.second => v,
            _ => &self.first,
        };
        l.found.map(|f| (l, f.0, f.1))
    }

    /// The sums' answer.
    fn sums(&self) -> Option<(&Leg, u32, u32)> {
        let l = self.sums.as_ref()?;
        l.found.map(|f| (l, f.0, f.1))
    }

    /// The smallest answer, the sums' of two as small.
    fn least(&self) -> Option<(&Leg, u32, u32)> {
        match (self.atoms(), self.sums()) {
            (Some(a), Some(s)) => Some(if s.2 <= a.2 { s } else { a }),
            (a, s) => s.or(a),
        }
    }

    /// Whether `l` is the sums' question.
    fn of_sums(&self, l: &Leg) -> bool {
        self.sums.as_ref().is_some_and(|s| core::ptr::eq(s, l))
    }
}

/// What a question found: the root in its scratch DAG and the size of its DAG, when it is
/// another than the root asked.
struct Leg {
    build: write::Build,
    found: Option<(u32, u32)>,
    kept_ref: Option<Arc<Kept>>,
    work: u64,
    fin: Fin,
    forked: bool,
    wordy: bool,
}

/// The questions kept by an engine across its calls (see `leg`): an expression asked in many
/// calls (the parts of a split question, a session's rounds, a word asked at every arrival)
/// has the same cones asked again. A question is a function of its cone (its nodes, operands
/// by place, constants by value, symbols by key), the facts read of each node, its kind of
/// forms and its limit; and what it does to the call is the pass work it charges, the
/// constants it builds, in order, and the answer it finds: scratch nodes over the cone's
/// nodes and those constants ([`write::KeptBuild`]). A question kept is answered by doing
/// just that, so the call goes on as it would have: the same answers, budgets and context.
#[derive(Default)]
pub(crate) struct Quiet {
    kept: Mutex<IdMap<Box<[u64]>, Arc<Kept>>>,
    /// Just the last whole cone that used its entire scaled allowance without
    /// finding an answer. Replaying that work still leaves the leg provisional.
    exhausted: Mutex<Option<ExhaustedLeg>>,
    /// The scratch nodes of the answers in `kept` ([`QUIET_NODES`]).
    nodes: std::sync::atomic::AtomicUsize,
    /// The questions answered by replay (tests).
    #[cfg(test)]
    hits: std::sync::atomic::AtomicU64,
    /// ... of them, those answered with what they found (tests).
    #[cfg(test)]
    found_hits: std::sync::atomic::AtomicU64,
}

struct ExhaustedLeg {
    key: Box<[u64]>,
    replay: Arc<Kept>,
}

impl Quiet {
    fn get(&self, key: &[u64], scaled: bool) -> Option<Arc<Kept>> {
        let kept = self
            .kept
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get(key)
            .cloned();
        if kept.is_some() || !scaled {
            return kept;
        }
        self.exhausted
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_ref()
            .filter(|leg| leg.key.as_ref() == key)
            .map(|leg| leg.replay.clone())
    }

    fn insert(&self, key: Box<[u64]>, replay: Arc<Kept>, exhausted: bool) {
        if exhausted {
            debug_assert!(replay.found.is_none());
            *self
                .exhausted
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) =
                Some(ExhaustedLeg { key, replay });
            return;
        }
        use std::sync::atomic::Ordering::Relaxed;
        let mut g = self
            .kept
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let size = replay.found.as_ref().map_or(0, |(kb, _)| kb.len());
        if g.len() >= QUIET_KEPT || self.nodes.load(Relaxed) + size > QUIET_NODES {
            g.clear();
            self.nodes.store(0, Relaxed);
        }
        self.nodes.fetch_add(size, Relaxed);
        g.insert(key, replay);
    }
}

impl core::fmt::Debug for Quiet {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Quiet").finish_non_exhaustive()
    }
}

/// What a question did (see [`Quiet`]).
struct Kept {
    paid: u64,
    consts: Box<[(u16, u128)]>,
    work: u64,
    forked: bool,
    wordy: bool,
    /// Keep the verdict and the full cost together. The available pass work
    /// can differ between calls, even for the same search leg.
    #[cfg(feature = "prove")]
    proof: std::sync::OnceLock<crate::engine::oracle::EqualityAnswer>,
    /// The answer and the size of its DAG. The facts' finality and the IDs
    /// of constraints they rely on belong to the current call.
    found: Option<(write::KeptBuild, u32)>,
}

/// The questions an engine keeps; past it the store starts afresh.
const QUIET_KEPT: usize = 1 << 15;

/// The scratch nodes of the answers an engine keeps (about 28 bytes each); past it the store
/// starts afresh.
const QUIET_NODES: usize = 1 << 21;

/// The key of a question over `nodes` with `lift`'s forms and facts (see [`Quiet`]), or
/// `None` where a node is not read whole by it.
fn quiet_key(
    cx: &Context,
    lift: &lift::Lift,
    nodes: &[u32],
    requested: u64,
    limit: u64,
) -> Option<Box<[u64]>> {
    let mut out: Vec<u64> = Vec::with_capacity(nodes.len() * 6 + 4);
    out.push(u64::from(lift.alg.plain) | u64::from(lift.alg.values) << 1);
    out.push(requested);
    out.push(limit);
    out.push(nodes.len() as u64);
    let place: IdMap<u32, u32> = nodes
        .iter()
        .enumerate()
        .map(|(i, &n)| (n, i as u32))
        .collect();
    for &n in nodes {
        let node = cx.node(n);
        out.push(u64::from(node.op as u8) | u64::from(node.width) << 16);
        match node.op {
            OpCode::Const => {
                let v = cx.const_val(n)?;
                out.push(v.limbs().len() as u64);
                out.extend_from_slice(v.limbs());
            }
            OpCode::Sym => match cx.symbol_key(crate::expr::SymbolId(node.a))? {
                crate::SymbolKey::U64(k) => out.extend([1, *k]),
                crate::SymbolKey::Fresh(k) => out.extend([2, *k]),
                crate::SymbolKey::Str(s) => {
                    out.extend([3, s.len() as u64]);
                    for c in s.as_bytes().chunks(8) {
                        let mut w = [0u8; 8];
                        w[..c.len()].copy_from_slice(c);
                        out.push(u64::from_le_bytes(w));
                    }
                }
            },
            _ => {
                out.push(u64::from(node.aux));
                let arity = node.op.arity();
                for (j, x) in [node.a, node.b, node.c].into_iter().enumerate() {
                    out.push(match j < arity {
                        true => u64::from(*place.get(&x)?),
                        false => u64::from(x) | 1 << 40,
                    });
                }
            }
        }
        lift.learned(n, &mut out);
    }
    Some(out.into_boxed_slice())
}

/// One question under unscaled caps (for direct unit tests of `leg`).
#[cfg(test)]
fn leg(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    lift: lift::Lift,
    build: write::Build,
    nodes: Vec<u32>,
    frontier: &[u32],
    limit: Option<u64>,
) -> Result<Leg, Stop> {
    leg_capped(
        r,
        cx,
        lift,
        build,
        nodes,
        frontier,
        limit,
        MAX_WORK,
        write::MAX_WORK,
    )
}

/// One question: the search over `nodes` with the forms of `lift`, in `build`, within
/// `limit` of work when one is given, further bounded by `call_cap` and `leg_cap`. Nodes in
/// `frontier` are treated as opaque leaves.
#[allow(clippy::too_many_arguments)]
fn leg_capped(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    mut lift: lift::Lift,
    mut build: write::Build,
    nodes: Vec<u32>,
    frontier: &[u32],
    limit: Option<u64>,
    call_cap: u64,
    leg_cap: u64,
) -> Result<Leg, Stop> {
    let requested = limit.unwrap_or(write::MAX_WORK).min(write::MAX_WORK);
    let limit = requested
        .min(leg_cap)
        .min(call_cap.saturating_sub(r.words.work));
    if limit == 0 {
        return Ok(Leg {
            build,
            found: None,
            kept_ref: None,
            work: 0,
            fin: if requested > 0 {
                Fin::PROVISIONAL
            } else {
                Fin::FINAL
            },
            forked: false,
            wordy: false,
        });
    }
    // The facts first, as the search reads them first: they are part of the question.
    for &n in &nodes {
        lift.learn(r, cx, n)?;
    }
    // Both limits matter. Spending the requested amount can finish a leg,
    // while spending the same amount under a smaller fuel cap cannot.
    // Skip one-off call remainders, frontier windows and deadline runs
    // where combining charges would change when the clock is read.
    let scaled = limit < requested;
    let key = if frontier.is_empty() && (!scaled || limit == leg_cap) && r.meter.bulk_pass_work(0) {
        quiet_key(cx, &lift, &nodes, requested, limit)
    } else {
        None
    };
    let kept = key
        .as_ref()
        .and_then(|k| r.inner.words_quiet.get(k, scaled));
    let mut fin = lift.fin.unwrap_or(Fin::FINAL);
    // (Where the call's budget could not cover what the question did, the question is asked,
    // and stops where it would have.)
    if let Some(q) = kept
        && r.meter.left_in(|b| b.pass_work) >= q.paid
        && r.meter.left_in(|b| b.new_nodes) >= q.consts.len() as u64
    {
        for &(w, v) in q.consts.iter() {
            let width = crate::Width::new(w).map_err(|e| Stop::Error(e.into()))?;
            r.build(cx, |cx| {
                cx.mk_const(&crate::BitVec::wrapping_from_u128(width, v))
            })?;
        }
        r.meter.charge(Counter::PassWork, q.paid)?;
        r.words.work += q.work;
        #[cfg(test)]
        r.inner
            .words_quiet
            .hits
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        #[cfg(test)]
        if q.found.is_some() {
            r.inner
                .words_quiet
                .found_hits
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        let (found, kept_ref) = match &q.found {
            Some((kept, size)) => {
                let root = build.restore(cx, &nodes, kept).map_err(Stop::Error)?;
                (Some((root, *size)), Some(q.clone()))
            }
            None => (None, None),
        };
        if scaled && q.work >= limit {
            fin = fin.and(Fin::PROVISIONAL);
        }
        return Ok(Leg {
            build,
            found,
            kept_ref,
            work: q.work,
            fin,
            forked: q.forked,
            wordy: q.wordy,
        });
    }
    // (The cone, for an answer kept: the search takes it.)
    let cone = key.as_ref().map(|_| nodes.clone());
    let mut search = write::Search::new(&mut lift, &mut build, nodes);
    if !frontier.is_empty() {
        search.set_frontier(frontier);
    }
    search.limit(limit);
    let found = search.run(r, cx);
    let work = search.work();
    let (paid, consts) = search.charged();
    r.words.work += work;
    let found = found?;
    let truncated = scaled && (work >= limit || lift.alg.limited);
    if truncated {
        fin = fin.and(Fin::PROVISIONAL);
    }
    // What a found answer is over: nothing where it names a node it cannot be built again
    // from (not kept).
    let kept_found = match (found, &cone) {
        (None, _) => Some(None),
        (Some((root, size)), Some(cone)) => build
            .keep(cx, cone, root, &consts)
            .map(|kb| Some((kb, size))),
        (Some(_), None) => None,
    };
    let mut kept_ref = None;
    if let Some(kept_found) = kept_found
        && let Some(key) = key
        && (!truncated || (work >= limit && found.is_none()))
    {
        let arc_kept = Arc::new(Kept {
            paid,
            consts: consts.into_boxed_slice(),
            work,
            forked: lift.alg.forked(),
            wordy: lift.alg.wordy(),
            #[cfg(feature = "prove")]
            proof: std::sync::OnceLock::new(),
            found: kept_found,
        });
        if arc_kept.found.is_some() {
            kept_ref = Some(arc_kept.clone());
        }
        r.inner.words_quiet.insert(key, arc_kept, truncated);
    }
    Ok(Leg {
        build,
        found,
        kept_ref,
        work,
        fin,
        forked: lift.alg.forked(),
        wordy: lift.alg.wordy(),
    })
}

/// Whether the walk asks `n` before it walks `n`'s operands (see [`first`]).
pub(crate) fn asks_first(r: &Runner<'_, '_>, cx: &Context, n: u32) -> bool {
    r.words.turn
        && !r.words.covered.contains(n)
        && r.words.large < MAX_LARGE
        && r.words.work < call_work_cap(r)
        && !matches!(cx.node(n).op, OpCode::Const | OpCode::Sym)
        && !r.quarantined_passes.contains(&PassKind::Words)
}

/// ARX mixing kind of node `u`: `1` = word arithmetic, `2` = bitwise mixing (`^`/`rot`), `0` = transparent.
fn arx_kind(cx: &Context, u: u32) -> u8 {
    let nd = cx.node(u);
    match nd.op {
        OpCode::Add | OpCode::Sub | OpCode::Mul
            if nd.width >= 16 && !cx.is_const(nd.a) && !cx.is_const(nd.b) =>
        {
            1
        }
        OpCode::Xor if nd.width >= 4 && !cx.is_const(nd.a) && !cx.is_const(nd.b) => 2,
        OpCode::RotL | OpCode::RotR if nd.width >= 16 => 2,
        _ => 0,
    }
}

/// Whether `u` is a clean word-width ARX boundary where a shallow frontier window may stop.
fn is_word_arx_boundary(cx: &Context, u: u32) -> bool {
    let nd = cx.node(u);
    nd.width >= 16
        && matches!(
            nd.op,
            OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::RotL | OpCode::RotR
        )
}

/// Bottom-up ARX alternation depth across a topologically sorted slice of nodes.
fn compute_arx_depth(cx: &Context, nodes: &[u32]) -> IdMap<u32, u16> {
    let mut depth: IdMap<u32, (u16, u8)> = IdMap::default();
    for &u in nodes {
        let k = arx_kind(cx, u);
        let mut best: (u16, u8) = (0, 0);
        for c in cx.node(u).children() {
            let &(cd, ck) = depth.get(&c).unwrap_or(&(0, 0));
            let cand = if k == 0 {
                (cd, ck)
            } else if cd == 0 {
                (1, k)
            } else {
                (cd + u16::from(ck != 0 && ck != k), k)
            };
            if cand.0 > best.0 || (cand.0 == best.0 && cand.1 != 0 && best.1 == 0) {
                best = cand;
            }
        }
        if best.0 == 0 && k != 0 {
            best = (1, k);
        }
        depth.insert(u, best);
    }
    depth.into_iter().map(|(u, (d, _))| (u, d)).collect()
}

/// A cone to lift: either the full DAG under `n`, or a shallow ARX window bounded by `leaves`.
enum Scope {
    Full(Vec<u32>),
    Frontier {
        nodes: Vec<u32>,
        leaves: Vec<u32>,
        hard_cut: bool,
    },
}

/// Extracts a shallow frontier window rooted at `n`, stopping at clean word-level ARX boundaries
/// (or at the hard depth / node cap). Returns `(nodes, leaves, hard_cut, min_hard_dist)`. Every
/// child of every interior node is guaranteed to lie in `nodes`.
fn frontier_cone(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
) -> Result<(Vec<u32>, Vec<u32>, bool, u16), Stop> {
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut queue: std::collections::VecDeque<(u32, u16, u16, u8)> =
        std::collections::VecDeque::new();
    let mut nodes: Vec<u32> = Vec::new();
    let mut leaves: Vec<u32> = Vec::new();
    let mut hard_cut = false;
    let mut min_hard_dist = u16::MAX;
    seen.insert(n, ());
    queue.push_back((n, 0, 0, arx_kind(cx, n)));
    while let Some((u, dist, trans, last_k)) = queue.pop_front() {
        nodes.push(u);
        let nd = cx.node(u);
        if matches!(nd.op, OpCode::Const | OpCode::Sym) {
            continue;
        }
        let is_leaf = if u == n {
            false
        } else if is_word_arx_boundary(cx, u)
            && dist >= 4
            && (trans >= FRONTIER_ARX_DROP || dist >= 8)
        {
            true
        } else if dist >= FRONTIER_HARD_DEPTH || nodes.len() + queue.len() >= FRONTIER_MAX_CONE {
            hard_cut = true;
            min_hard_dist = min_hard_dist.min(dist);
            true
        } else {
            false
        };
        if is_leaf {
            leaves.push(u);
            continue;
        }
        for c in nd.children() {
            if seen.insert(c, ()).is_some() {
                continue;
            }
            let ck = arx_kind(cx, c);
            let next_trans = trans + u16::from(ck != 0 && last_k != 0 && ck != last_k);
            let next_k = if ck != 0 { ck } else { last_k };
            queue.push_back((c, dist + 1, next_trans, next_k));
        }
    }
    r.meter.charge(Counter::PassWork, 2 * nodes.len() as u64)?;
    let height = |i: u32| cx.meta[i as usize].height;
    nodes.sort_by(|&a, &b| height(a).cmp(&height(b)).then_with(|| cx.order(a, b)));
    leaves.sort_unstable();
    leaves.dedup();
    Ok((nodes, leaves, hard_cut, min_hard_dist))
}

/// The nodes under `n` when there are at most [`MAX_CONE`], operands before what uses them, in
/// an order that does not depend on how the expression was built: by height, then in the
/// context's canonical order. Otherwise whether they were counted to find that out.
fn cone(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Result<Result<Vec<u32>, bool>, Stop> {
    // (A chain longer than the bound is more nodes than it.)
    if cx.meta[n as usize].height as usize >= MAX_CONE {
        return Ok(Err(false));
    }
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![n];
    let mut out = Vec::new();
    while let Some(i) = stack.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        out.push(i);
        if out.len() > MAX_CONE {
            r.meter.charge(Counter::PassWork, out.len() as u64)?;
            return Ok(Err(true));
        }
        stack.extend(cx.node(i).children());
    }
    r.meter.charge(Counter::PassWork, 2 * out.len() as u64)?;
    let height = |i: u32| cx.meta[i as usize].height;
    out.sort_by(|&a, &b| height(a).cmp(&height(b)).then_with(|| cx.order(a, b)));
    Ok(Ok(out))
}

/// Decides whether to lift `n` over its full cone or over a bounded ARX frontier window.
fn scope(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Result<Result<Scope, bool>, Stop> {
    match cone(r, cx, n)? {
        Ok(nodes) => {
            let arx = compute_arx_depth(cx, &nodes);
            let root_arx = arx.get(&n).copied().unwrap_or(0);
            if root_arx >= ARX_FRONTIER_TRIGGER || (nodes.len() >= 256 && root_arx >= 3) {
                let (wnodes, leaves, hard_cut, min_hard_dist) = frontier_cone(r, cx, n)?;
                if hard_cut && min_hard_dist <= 6 {
                    // Fan-out root whose children exceed the window cap before reaching clean
                    // boundaries: descend to its children instead of lifting a truncated stub.
                    return Ok(Err(false));
                }
                if !leaves.is_empty() && wnodes.len() < nodes.len() {
                    return Ok(Ok(Scope::Frontier {
                        nodes: wnodes,
                        leaves,
                        hard_cut,
                    }));
                }
            }
            Ok(Ok(Scope::Full(nodes)))
        }
        Err(counted) => {
            if counted {
                let (wnodes, leaves, hard_cut, min_hard_dist) = frontier_cone(r, cx, n)?;
                let arx = compute_arx_depth(cx, &wnodes);
                if !(hard_cut && min_hard_dist <= 6)
                    && !leaves.is_empty()
                    && arx.get(&n).copied().unwrap_or(0) >= 3
                {
                    return Ok(Ok(Scope::Frontier {
                        nodes: wnodes,
                        leaves,
                        hard_cut,
                    }));
                }
            }
            Ok(Err(counted))
        }
    }
}

/// The pass at a root, before the walk has come to its operands: `Some` rewrite when one is
/// taken, and the walk asks what the root became in turn, until nothing is found. The nodes
/// under a root that was asked are not asked in the phase run.
pub(crate) fn first(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
) -> Result<Option<(u32, Fin)>, Stop> {
    r.words.covered.insert(n);
    let (nodes, frontier, hard_cut) = match scope(r, cx, n)? {
        Ok(Scope::Full(nodes)) => (nodes, Vec::new(), false),
        Ok(Scope::Frontier {
            nodes,
            leaves,
            hard_cut,
        }) => (nodes, leaves, hard_cut),
        Err(counted) => {
            // (Too large to ask, which no budget changes; its operands are asked in turn.)
            r.words.large += u32::from(counted);
            r.words.asked.insert(n, Fin::FINAL);
            return Ok(None);
        }
    };
    let _ = hard_cut;
    if frontier.is_empty() {
        for &i in &nodes {
            r.words.covered.insert(i);
        }
    } else {
        // Cover interior nodes of the window while leaving frontier leaves uncovered so the
        // walk visits each lower round once in O(N) total work.
        for &i in &nodes {
            if frontier.binary_search(&i).is_err() {
                r.words.covered.insert(i);
            }
        }
    }
    if let Some(&fin) = r.words.quiet.get(&n) {
        r.words.asked.insert(n, fin);
        return Ok(None);
    }
    r.stats
        .passes
        .entry(PassKind::Words.name())
        .or_default()
        .calls += 1;
    let mut build = core::mem::take(&mut r.words.build);
    let out = ask(r, cx, &mut build, n, nodes, &frontier);
    r.words.build = build;
    let (step, found) = out?;
    Ok(match step {
        Step::To(e, fin) => {
            // (Asked in turn, also where it is a node that was under the root.)
            r.words.covered.remove(e);
            Some((e, fin))
        }
        Step::Normal(fin) => {
            if !found {
                r.words.quiet.insert(n, fin);
            }
            r.words.asked.insert(n, fin);
            None
        }
    })
}

/// The questions at a root over `nodes`, the first in `build`. A root is asked up to three
/// times, each with its own kind of forms (see `form`): with XORs as atoms over the words
/// truncations are of; where that took an operand for what is not its value, with them over
/// the values; and where arithmetic was done on XORs (or `with_sums`: the root is the sums'
/// own answer), with XORs as sums without twice the AND, as before there were atoms.
/// Bitwise code is read by the atoms, arithmetic on an XOR by the sums, and which operands
/// read better depends on what is done with the truncations. (A later question may take
/// about twice the work of the first: where it would take more, its forms are the ones
/// that grow, though the sums' question is cut short at times where they do not. And once
/// the questions not taken have cost a call [`MAX_LOST`], only the first is asked.)
fn answers(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    build: write::Build,
    nodes: Vec<u32>,
    frontier: &[u32],
    with_sums: bool,
) -> Result<Answers, Stop> {
    let call_cap = call_work_cap(r);
    let leg_cap = leg_work_cap(r);
    let lost_cap = lost_work_cap(r);
    let cap = (!frontier.is_empty()).then_some(FRONTIER_WORK);
    let first = leg_capped(
        r,
        cx,
        lift::Lift::default(),
        build,
        nodes.clone(),
        frontier,
        cap,
        call_cap,
        leg_cap,
    )?;
    let mut fin = first.fin;
    let allow = match cap {
        Some(c) => (2 * first.work + SECOND_SLACK).min(c),
        None => 2 * first.work + SECOND_SLACK,
    };
    // On a frontier window or budget-capped question whose first leg already hit its cap
    // (or exhausted the per-call cap), skip the secondary legs.
    let budget_saturated =
        (leg_cap < write::MAX_WORK && first.work >= leg_cap) || r.words.work >= call_cap;
    let saturated = cap.is_some_and(|c| first.work >= c) || budget_saturated;
    if budget_saturated && (first.wordy || first.forked || with_sums) {
        fin = fin.and(Fin::PROVISIONAL);
    }
    let mut forked = !saturated && (first.forked || with_sums);
    let mut values = None;
    if !saturated && first.wordy {
        if r.words.lost < lost_cap {
            let l = leg_capped(
                r,
                cx,
                lift::Lift::values(),
                write::Build::default(),
                nodes.clone(),
                frontier,
                Some(allow),
                call_cap,
                leg_cap,
            )?;
            fin = fin.and(l.fin);
            forked |= l.forked;
            values = Some(l);
        } else if lost_cap < MAX_LOST && r.words.lost < MAX_LOST {
            fin = fin.and(Fin::PROVISIONAL);
        }
    }
    let mut sums = None;
    if forked {
        if r.words.lost < lost_cap {
            let l = leg_capped(
                r,
                cx,
                lift::Lift::plain(),
                write::Build::default(),
                nodes,
                frontier,
                // (At their own answer the sums are asked as before there were atoms.)
                if !frontier.is_empty() || !with_sums {
                    Some(allow)
                } else {
                    None
                },
                call_cap,
                leg_cap,
            )?;
            fin = fin.and(l.fin);
            if l.found.is_none() {
                r.words.lost += l.work;
            }
            sums = Some(l);
        } else if lost_cap < MAX_LOST && r.words.lost < MAX_LOST {
            fin = fin.and(Fin::PROVISIONAL);
        }
    }
    let size = |l: &Leg| l.found.map(|f| f.1);
    let second = match (size(&first), values.as_ref().and_then(size)) {
        (_, None) => false,
        (None, Some(_)) => true,
        (Some(a), Some(v)) => v <= a,
    };
    if let Some(v) = &values
        && !second
    {
        r.words.lost += v.work;
    }
    Ok(Answers {
        first,
        values,
        sums,
        second,
        fin,
    })
}

/// The root the answers come to from `e`, a node made for the question that is no one's
/// yet: asked until nothing is found, with the sums alone (`alone`) or with every kind of
/// forms, the smallest answer taken (and the sums asked on at a root that is their own
/// answer, as `ask` does). The roots on the way are made in the context and are no one's
/// either. Each has a smaller DAG than the one before, as the commit rule has it of the
/// roots that are taken: an answer that is not smaller once the context has built it is
/// not followed, so the answers end.
fn chase(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    mut e: u32,
    alone: bool,
    fin: &mut Fin,
) -> Result<u32, Stop> {
    let mut with_sums = false;
    // The root `e` is the answer at, and the size of its DAG.
    let mut from: Option<(u32, usize)> = None;
    while !matches!(cx.node(e).op, OpCode::Const | OpCode::Sym) {
        let nodes = match cone(r, cx, e)? {
            Ok(nodes) if from.is_none_or(|(_, size)| nodes.len() < size) => nodes,
            _ => {
                if let Some((before, _)) = from {
                    e = before;
                }
                break;
            }
        };
        let call_cap = call_work_cap(r);
        if r.words.work >= call_cap {
            if call_cap < MAX_WORK {
                *fin = fin.and(Fin::PROVISIONAL);
            }
            break;
        }
        from = Some((e, nodes.len()));
        if alone {
            let l = leg_capped(
                r,
                cx,
                lift::Lift::plain(),
                write::Build::default(),
                nodes,
                &[],
                None,
                call_cap,
                leg_work_cap(r),
            )?;
            *fin = fin.and(l.fin);
            let Some((root, _)) = l.found else {
                break;
            };
            e = l.build.write(r, cx, root)?;
        } else {
            let a = answers(r, cx, write::Build::default(), nodes, &[], with_sums)?;
            *fin = fin.and(a.fin);
            let Some((l, root, _)) = a.least() else {
                // (Nothing is found at `e`, which no later question changes.)
                r.words.quiet.insert(e, a.fin);
                break;
            };
            with_sums = a.of_sums(l);
            e = l.build.write(r, cx, root)?;
        }
    }
    Ok(e)
}

/// The size of the DAG of `e`, a root an answer was written as; `or` where it is too large
/// to be asked.
fn dag(r: &mut Runner<'_, '_>, cx: &Context, e: u32, or: u32) -> Result<u32, Stop> {
    Ok(match cone(r, cx, e)? {
        Ok(nodes) => nodes.len() as u32,
        Err(_) => or,
    })
}

/// The nodes made since there were `before` that `e` does not reach are no one's: they do
/// not count as uses of their operands (as a refused candidate's do not; see `discard`).
fn unused(r: &mut Runner<'_, '_>, cx: &Context, before: u32, e: u32) -> Result<(), Stop> {
    let len = cx.len() as u32;
    r.meter
        .charge(Counter::PassWork, u64::from(len.saturating_sub(before)))?;
    let mut reached: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![e];
    while let Some(i) = stack.pop() {
        if i >= before && reached.insert(i, ()).is_none() {
            stack.extend(cx.node(i).children());
        }
    }
    for i in before..len {
        if !reached.contains_key(&i) {
            r.retire(cx, i);
        }
    }
    Ok(())
}

/// The answer `e` for `n` under the commit rule, and whether it stands as found: with
/// [`Strategy::words_proved`](crate::engine::Strategy::words_proved), an answer no circuit
/// and search prove is not one.
#[allow(clippy::too_many_arguments)]
fn committed(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    n: u32,
    e: u32,
    before: u32,
    atoms: &[u32],
    fin: Fin,
    kept_ref: Option<&Kept>,
) -> Result<(Step, bool), Stop> {
    if r.inner.strategy.words_proved && e != n {
        if let Err(more) = super::shrinks(r, cx, n, e, atoms)? {
            r.explain = None;
            r.stats
                .passes
                .entry(PassKind::Words.name())
                .or_default()
                .rejected_cost += 1;
            super::discard(r, cx, before);
            return Ok((Step::Normal(fin.and(more)), true));
        }
        if !proved(r, cx, n, e, kept_ref)? {
            r.stats
                .passes
                .entry(PassKind::Words.name())
                .or_default()
                .noop += 1;
            super::discard(r, cx, before);
            return Ok((Step::Normal(fin), false));
        }
    }
    Ok((
        finish(r, cx, PassKind::Words, n, e, before, atoms, fin)?,
        true,
    ))
}

/// The search at root `n` over `nodes`, and whether it found anything (which the commit rule
/// may still refuse).
fn ask(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    build: &mut write::Build,
    n: u32,
    nodes: Vec<u32>,
    frontier: &[u32],
) -> Result<(Step, bool), Stop> {
    let before = cx.len() as u32;
    // A question with a node of more than 64 bits is read within the wider bounds.
    let wide = nodes.iter().any(|&i| {
        let n = cx.node(i);
        n.width > 64 || matches!(n.op, OpCode::UMulHi | OpCode::SMulHi)
    });
    let _bounds = form::Wide::set(wide);
    // The forms are read anew for each root: what is found depends on the nodes under it
    // and nothing else. The smallest answer is taken, the sums' of two as small, and the
    // root the sums' answer is, is asked with the sums as well whatever the atoms read
    // there: a root nothing but sums read is read as before there were atoms, each step of
    // it.
    //
    // Where the atoms' answer is the smaller one, the smallest is not known yet: an answer
    // is asked in turn, and the sums find in several steps what they find, each from the
    // root the one before left, where the atoms' smaller root may be one nothing more is
    // found from. So both are followed to where nothing is found, the sums' answer with the
    // sums alone (what was done before there were atoms) and the atoms' with every kind,
    // and the end with the smaller DAG is taken, the atoms' of two as small. What was made
    // on the way to the other is no one's.
    let with_sums = frontier.is_empty() && r.words.sums_at.take() == Some(n);
    let a = answers(r, cx, core::mem::take(build), nodes, frontier, with_sums)?;
    let mut fin = a.fin;
    let out = match (a.atoms(), a.sums()) {
        (Some((la, ra, sa)), Some((ls, rs, ss))) if frontier.is_empty() && sa < ss => {
            // (The questions on the way to the end that is not taken are questions whose
            // answers were not taken.)
            let es = ls.build.write(r, cx, rs)?;
            let asked = r.words.work;
            let es = chase(r, cx, es, true, &mut fin)?;
            let of_sums = r.words.work - asked;
            let (asked, lost) = (r.words.work, r.words.lost);
            let ea = la.build.write(r, cx, ra)?;
            let ea = chase(r, cx, ea, false, &mut fin)?;
            let e = if dag(r, cx, es, ss)? < dag(r, cx, ea, sa)? {
                r.words.lost = lost + (r.words.work - asked);
                es
            } else {
                r.words.lost += ls.work + of_sums;
                ea
            };
            unused(r, cx, before, e)?;
            committed(r, cx, n, e, before, frontier, fin, None)?
        }
        _ => match a.least() {
            Some((l, root, _)) => {
                let e = l.build.write(r, cx, root)?;
                let (step, found) =
                    committed(r, cx, n, e, before, frontier, fin, l.kept_ref.as_deref())?;
                if let Step::To(e, _) = step
                    && a.of_sums(l)
                {
                    r.words.sums_at = Some(e);
                }
                (step, found)
            }
            None => {
                r.stats
                    .passes
                    .entry(PassKind::Words.name())
                    .or_default()
                    .noop += 1;
                (Step::Normal(fin), false)
            }
        },
    };
    *build = a.first.build;
    Ok(out)
}

/// The gates of a proof's circuit and the propagations of its search, at most
/// ([`Strategy::words_proved`](crate::engine::Strategy::words_proved)).
#[cfg(feature = "prove")]
const PROOF_NODES: usize = 1 << 18;
/// See [`PROOF_NODES`].
#[cfg(feature = "prove")]
const PROOF_PROPAGATIONS: u64 = 1 << 18;

/// Whether what the pass made of `n` is proved equal to it, by a prover that knows nothing
/// of the pass: a circuit of both and a search, over a scratch copy.
#[cfg(feature = "prove")]
fn proved(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
    e: u32,
    kept: Option<&Kept>,
) -> Result<bool, Stop> {
    use crate::engine::oracle::{EqualityCaps, EqualityVerdict};
    let out = if let Some(&answer) = kept.and_then(|k| k.proof.get()) {
        answer
    } else {
        let mut scx = Context::new();
        let both = match scx.import(cx, &[cx.handle(n), cx.handle(e)]) {
            Ok(both) => both,
            // (An extension operation: a scratch context has no registry.)
            Err(crate::Error::Unsupported(_)) => return Ok(false),
            Err(e) => return Err(Stop::Error(e)),
        };
        let caps = EqualityCaps {
            samples: 64,
            max_nodes: PROOF_NODES,
            max_propagations: PROOF_PROPAGATIONS,
        };
        let answer =
            (crate::circuit_equality())(&mut scx, both[0], both[1], &caps).map_err(Stop::Error)?;
        if let Some(k) = kept {
            let _ = k.proof.set(answer);
        }
        answer
    };
    let left = r.meter.left_in(|b| b.pass_work);
    let cost = (out.nodes as u64).saturating_add(out.propagations / 4);
    r.meter.charge(Counter::PassWork, cost.min(left))?;
    Ok(out.verdict == EqualityVerdict::Proved)
}

/// Without a prover nothing is proved.
#[cfg(not(feature = "prove"))]
fn proved(
    _: &mut Runner<'_, '_>,
    _: &Context,
    _: u32,
    _: u32,
    _: Option<&Kept>,
) -> Result<bool, Stop> {
    Ok(false)
}

/// The pass at `n` once its operands are walked: what [`first`] found for it. A node that was
/// not asked (it is under one that was) has no answer of its own: asked as a root, it may
/// have one.
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &Context, n: u32) -> Result<Step, Stop> {
    let fin = match r.words.asked.get(&n) {
        Some(&fin) => fin,
        None if matches!(cx.node(n).op, OpCode::Const | OpCode::Sym) => Fin::FINAL,
        None => Fin::PROVISIONAL,
    };
    Ok(Step::Normal(fin))
}

#[cfg(test)]
mod budget_tests {
    use super::*;
    use crate::engine::{Budget, End, Engine, Exhausted, Phase, Run, Strategy, budget::Meter};
    use crate::{ParseOptions, Width};

    #[test]
    fn scaled_work_caps_match_budget_and_never_overflow() {
        let eng = Engine::builder()
            .builtin()
            .strategy(Strategy::new("words", vec![Phase::Words]))
            .build()
            .unwrap();
        let make =
            |budget| Runner::new(&eng.inner, Meter::new(budget, None), None, None, None, &[]);

        let r_unlim = make(Budget::UNLIMITED);
        assert_eq!(call_work_cap(&r_unlim), MAX_WORK);
        assert_eq!(leg_work_cap(&r_unlim), write::MAX_WORK);
        assert_eq!(lost_work_cap(&r_unlim), MAX_LOST);

        let r_zero = make(Budget::ZERO);
        assert_eq!(call_work_cap(&r_zero), 0);
        assert_eq!(leg_work_cap(&r_zero), 0);
        assert_eq!(lost_work_cap(&r_zero), 0);

        let r_default = make(Budget::default());
        assert_eq!(call_work_cap(&r_default), 1 << 25);
        assert_eq!(leg_work_cap(&r_default), write::MAX_WORK);
        assert_eq!(lost_work_cap(&r_default), MAX_LOST);

        let r_vulture = make(Budget::fuel(200_000));
        assert_eq!(call_work_cap(&r_vulture), 1_600_000);
        assert_eq!(leg_work_cap(&r_vulture), 800_000);
        assert_eq!(lost_work_cap(&r_vulture), 400_000);
    }

    #[test]
    fn words_stops_before_exhausting_fuel_200k_pass_work() {
        let eng = Engine::builder()
            .builtin()
            .strategy(Strategy::new("words", vec![Phase::Words]))
            .build()
            .unwrap();
        let mut cx = Context::new();
        // Build a heavy weighted MBA with ~200 nodes that does not collapse in Words,
        // forcing Words to run into its work cap under fuel = 200_000 (pass_work = 3_200_000).
        let opts = ParseOptions::width(Width::W64);
        let mut terms = Vec::new();
        for i in 0..24u64 {
            let c = (i * 2 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let a = format!("v{}", i % 6);
            let b = format!("v{}", (i + 1) % 6);
            let d = format!("v{}", (i + 2) % 6);
            let term = match i % 4 {
                0 => format!("{c:#x} * (({a} ^ {b}) + 2 * ({a} & {b}))"),
                1 => format!("{c:#x} * (({a} | {b}) - ({a} & ~{d}))"),
                2 => format!("{c:#x} * (({a} & {b}) ^ ({b} | {d}))"),
                _ => format!("{c:#x} * (({a} + {b}) ^ ({a} & {d}))"),
            };
            terms.push(term);
        }
        let e = cx.parse(&terms.join(" + "), &opts).unwrap();

        let out = eng
            .run(
                &mut cx,
                &[e],
                Run::default().with_per_call(Budget::fuel(200_000)),
            )
            .unwrap();
        assert_ne!(
            out.roots[0].end,
            End::BudgetTerminated(Exhausted::PassWork),
            "Words must not exhaust pass_work under fuel(200_000): spent {}",
            out.stats.pass_work
        );
        // 25% of 3_200_000 is 800_000; allow small per-iteration / cone-walk slack.
        assert!(
            out.stats.pass_work <= 1_000_000,
            "Words spent too much pass_work under fuel(200_000): {}",
            out.stats.pass_work
        );
    }

    #[test]
    fn exhausted_leg_replays_only_at_the_same_caps_and_stays_provisional() {
        use std::sync::atomic::Ordering::Relaxed;

        let eng = Engine::builder()
            .builtin()
            .strategy(Strategy::new("words", vec![Phase::Words]))
            .build()
            .unwrap();
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W16);
        let terms: Vec<_> = (0..28).map(|i| format!("(v{i}:16 >>u 2)")).collect();
        let a = cx.parse(&terms.join(" + "), &opts).unwrap().index();

        let budget = Budget {
            pass_work: 8_000,
            ..Budget::UNLIMITED
        };
        let mut r = Runner::new(&eng.inner, Meter::new(budget, None), None, None, None, &[a]);
        let nodes = cone(&mut r, &cx, a).ok().unwrap().unwrap();
        let call_cap = call_work_cap(&r);
        let leg_cap = leg_work_cap(&r);
        let quiet = &eng.inner.words_quiet;
        let mut ask = |pass_work, request, cap| {
            let meter = Meter::new(
                Budget {
                    pass_work,
                    ..budget
                },
                None,
            );
            let mut r = Runner::new(&eng.inner, meter, None, None, None, &[a]);
            let l = leg_capped(
                &mut r,
                &mut cx,
                lift::Lift::default(),
                write::Build::default(),
                nodes.clone(),
                &[],
                request,
                call_cap,
                cap,
            )?;
            assert!(l.found.is_none());
            assert_eq!(r.words.work, l.work);
            Ok::<_, Stop>((l.fin, l.work, r.meter.spent.pass_work, l.forked, l.wordy))
        };
        let cold = ask(budget.pass_work, None, leg_cap).ok().unwrap();
        assert_eq!(cold.0, Fin::PROVISIONAL);
        assert!(cold.1 >= leg_cap);
        assert!(quiet.kept.lock().unwrap().is_empty());
        assert_eq!(ask(cold.2, None, leg_cap).ok().unwrap(), cold);
        assert_eq!(quiet.hits.load(Relaxed), 1);
        assert!(matches!(
            ask(cold.2 - 1, None, leg_cap),
            Err(Stop::Exhausted(Exhausted::PassWork))
        ));
        let requested = ask(budget.pass_work, Some(leg_cap), leg_cap).ok().unwrap();
        assert_eq!(requested.0, Fin::FINAL);
        let more = ask(budget.pass_work, None, leg_cap + 1).ok().unwrap();
        assert!(more.1 > leg_cap);
        assert_eq!(quiet.hits.load(Relaxed), 1);
    }

    #[test]
    fn kept_answer_relies_on_the_current_constraints() {
        use crate::facts::{Assumptions, Facts, Reliance};
        use std::sync::atomic::Ordering::Relaxed;

        let eng = Engine::builder().builtin().build().unwrap();
        let mut cx = Context::new();
        let a = cx
            .parse("x >>u 1", &ParseOptions::width(Width::W16))
            .unwrap()
            .index();
        let x = cx.symbol("x", Width::W16).unwrap();
        let other = cx.symbol("other", Width::W16).unwrap();
        let zero = Facts::constant(&crate::BitVec::zero(Width::W16));
        for shifted in [false, true] {
            let mut facts = Assumptions::new();
            if shifted {
                facts.assume(&mut cx, other, zero).unwrap();
            }
            let id = facts.assume(&mut cx, x, zero).unwrap();
            let meter = Meter::new(Budget::UNLIMITED, None);
            let mut r = Runner::new(&eng.inner, meter, None, None, Some(&facts), &[a]);
            let nodes = cone(&mut r, &cx, a).ok().unwrap().unwrap();
            let l = leg(
                &mut r,
                &mut cx,
                lift::Lift::default(),
                write::Build::default(),
                nodes,
                &[],
                None,
            )
            .ok()
            .unwrap();
            assert!(l.found.is_some());
            assert_eq!(l.fin, Fin::relying(Reliance::of(id)));
        }
        assert_eq!(eng.inner.words_quiet.found_hits.load(Relaxed), 1);
    }
}
