//! Synthesis: the smallest expression equal to a given one, over its variables and constants,
//! whatever its shape (MBA or not). Bottom-up enumeration by size, one representative per
//! behavior on a set of sample points (observational equivalence: Udupa et al., PLDI 2013;
//! Alur et al., TACAS 2017), and counterexample-guided inductive synthesis (Solar-Lezama et
//! al., ASPLOS 2006): a candidate that behaves like the target on every sample is proved equal
//! by the native prover, and a counterexample becomes a sample and the enumeration starts over.
//! Every answer is proved, each proof within [`Config::conflicts`] and
//! [`Config::propagations`]; [`synthesize_report`] also names the candidates whose proofs those
//! budgets left undecided. Feature `prove`.
//!
//! ```
//! use bitwright::{Context, ParseOptions, Width};
//! use bitwright::synth::{Config, synthesize};
//!
//! let mut cx = Context::new();
//! let e = cx.parse("(x | y) + (x & y) - x", &ParseOptions::width(Width::W32))?;
//! let s = synthesize(&mut cx, e, &Config::default())?.expect("a smaller expression");
//! assert_eq!(cx.display(s).to_string(), "y");
//! # Ok::<(), bitwright::Error>(())
//! ```

use std::sync::Arc;

use crate::hash::IdMap;
use crate::prove::{self, Outcome, Question};
use crate::{
    Assumptions, BinOp, BitVec, CmpOp, Context, Error, Expr, FnEnv, SymbolKey, UnOp, View, Width,
};

/// An operator shape scored by a [`Config::cost_fn`] objective.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum SynthOp {
    /// A bit-vector constant.
    Const,
    /// An input symbol.
    Var,
    /// A unary operator.
    Un(UnOp),
    /// A binary operator.
    Bin(BinOp),
    /// A 1-bit comparison.
    Cmp(CmpOp),
    /// Conditional `select`.
    Select,
    /// A width cast (`zext`, `sext`, `extract`, `concat`).
    Cast,
}

/// Host-supplied per-node cost callback for strength-reduction synthesis (minimizing target-ISA
/// cost rather than raw node count).
pub struct CostFn(std::panic::AssertUnwindSafe<Arc<dyn Fn(SynthOp, Width) -> u64 + Send + Sync>>);

impl Clone for CostFn {
    fn clone(&self) -> Self {
        Self(std::panic::AssertUnwindSafe(Arc::clone(&self.0.0)))
    }
}

impl CostFn {
    /// Wraps a cost callback.
    pub fn new(f: impl Fn(SynthOp, Width) -> u64 + Send + Sync + 'static) -> Self {
        Self(std::panic::AssertUnwindSafe(Arc::new(f)))
    }

    /// Evaluates the cost of operator `op` at result width `width`.
    pub fn eval(&self, op: SynthOp, width: Width) -> u64 {
        (self.0.0)(op, width)
    }
}

impl core::fmt::Debug for CostFn {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("CostFn(..)")
    }
}

/// How far to search.
#[derive(Clone)]
#[non_exhaustive]
pub struct Config {
    /// The largest candidate, in nodes (a tree: leaves and operators).
    pub max_size: u8,
    /// The most distinct behaviors kept (memory: each costs a word per sample).
    pub max_terms: usize,
    /// Random sample points (besides boundary values).
    pub samples: usize,
    /// The SAT solver's conflict budget for each proof; a candidate whose proof needs more is
    /// left unproved ([`Report::unproved`]).
    pub conflicts: u64,
    /// The SAT solver's propagation budget for each proof (`u64::MAX`, the default: no limit),
    /// likewise. A conflict costs more propagation on a larger circuit, so this bounds the time
    /// a proof takes more closely than [`conflicts`](Self::conflicts) does, and as
    /// deterministically.
    pub propagations: u64,
    /// How many counterexamples may restart the search.
    pub restarts: usize,
    /// At most this many variables.
    pub max_vars: usize,
    /// Maximum number of constants in the synthesis leaf pool (default `16`).
    pub max_consts: usize,
    /// Whether candidates may hold comparisons (`== != <u <s`, each the value 0 or 1 at the
    /// target's width; a comparison counts one node, its extension none). On by default:
    /// `(x | -x) >>u 63` is `x != 0`, and a sum with a correction where a value is zero has
    /// no smaller writing without one. The enumeration is about a third larger with them.
    pub comparisons: bool,
    /// Whether candidates may hold `select(c, a, b)`, `c` a candidate that is 0 or 1 at
    /// every sample (a comparison, or what has a comparison's values: `1 >>u x` is `x == 0`),
    /// read as `c != 0`. On by default: the smaller of two values is `select(x <u y, x, y)`.
    pub selects: bool,
    /// Whether candidates may hold rotations (`rotl`, `rotr`). Off by default so the default
    /// enumeration stays compact.
    pub rotations: bool,
    /// Whether candidates may hold bit-count and reversal operators (`popcnt`, `clz`, `ctz`,
    /// `bitrev`, and `bswap` at byte-multiple widths). Off by default.
    pub bitops: bool,
    /// Optional target-ISA cost objective: when set, synthesis accepts any proved equivalent
    /// whose total DAG cost under `cost_fn` is strictly lower than the input's, even if it has
    /// more nodes (enabling strength reduction such as `x * 3 => (x << 1) + x`).
    pub cost_fn: Option<CostFn>,
    /// Optional restriction/override of unary operators in the grammar.
    pub allowed_un: Option<Vec<UnOp>>,
    /// Optional restriction/override of binary operators in the grammar.
    pub allowed_bin: Option<Vec<BinOp>>,
}

impl core::fmt::Debug for Config {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Config")
            .field("max_size", &self.max_size)
            .field("max_terms", &self.max_terms)
            .field("samples", &self.samples)
            .field("conflicts", &self.conflicts)
            .field("propagations", &self.propagations)
            .field("restarts", &self.restarts)
            .field("max_vars", &self.max_vars)
            .field("max_consts", &self.max_consts)
            .field("comparisons", &self.comparisons)
            .field("selects", &self.selects)
            .field("rotations", &self.rotations)
            .field("bitops", &self.bitops)
            .field("cost_fn", &self.cost_fn.is_some())
            .field("allowed_un", &self.allowed_un)
            .field("allowed_bin", &self.allowed_bin)
            .finish()
    }
}

impl Default for Config {
    fn default() -> Self {
        Config {
            max_size: 7,
            max_terms: 400_000,
            samples: 24,
            conflicts: 200_000,
            propagations: u64::MAX,
            restarts: 8,
            max_vars: 4,
            max_consts: 16,
            comparisons: true,
            selects: true,
            rotations: false,
            bitops: false,
            cost_fn: None,
            allowed_un: None,
            allowed_bin: None,
        }
    }
}

impl Config {
    /// [`Config::default`] with rotations (`rotl`, `rotr`) and bit operations (`popcnt`, `clz`,
    /// `ctz`, `bitrev`, and `bswap` at byte-multiple widths) enabled.
    pub fn extended() -> Self {
        Config {
            rotations: true,
            bitops: true,
            ..Config::default()
        }
    }

    /// Sets [`cost_fn`](Self::cost_fn) for target-ISA strength-reduction synthesis.
    #[must_use]
    pub fn with_cost_fn(
        mut self,
        f: impl Fn(SynthOp, Width) -> u64 + Send + Sync + 'static,
    ) -> Self {
        self.cost_fn = Some(CostFn::new(f));
        self
    }
}

setters!(Config {
    with_max_size: max_size: u8,
    with_max_terms: max_terms: usize,
    with_samples: samples: usize,
    with_conflicts: conflicts: u64,
    with_propagations: propagations: u64,
    with_restarts: restarts: usize,
    with_max_vars: max_vars: usize,
    with_max_consts: max_consts: usize,
    with_comparisons: comparisons: bool,
    with_selects: selects: bool,
    with_rotations: rotations: bool,
    with_bitops: bitops: bool,
    with_allowed_un: allowed_un ? Vec<UnOp>,
    with_allowed_bin: allowed_bin ? Vec<BinOp>,
});

const UNARY_BASE: [UnOp; 2] = [UnOp::Not, UnOp::Neg];
const BINARY_BASE: [BinOp; 11] = [
    BinOp::Add,
    BinOp::Sub,
    BinOp::Mul,
    BinOp::And,
    BinOp::Or,
    BinOp::Xor,
    BinOp::Shl,
    BinOp::LShr,
    BinOp::AShr,
    BinOp::UDiv,
    BinOp::URem,
];
const BINARY_ROT: [BinOp; 2] = [BinOp::RotL, BinOp::RotR];

#[derive(Clone)]
struct Grammar {
    comparisons: bool,
    all_comparisons: bool,
    selects: bool,
    rotations: bool,
    bitops: bool,
    allowed_un: Option<Vec<UnOp>>,
    allowed_bin: Option<Vec<BinOp>>,
}

impl Grammar {
    fn from_cfg(cfg: &Config, predicate_mode: bool) -> Self {
        Grammar {
            comparisons: cfg.comparisons || predicate_mode,
            all_comparisons: predicate_mode,
            selects: cfg.selects,
            rotations: cfg.rotations,
            bitops: cfg.bitops,
            allowed_un: cfg.allowed_un.clone(),
            allowed_bin: cfg.allowed_bin.clone(),
        }
    }

    fn unary_ops(&self, bits: u16) -> Vec<UnOp> {
        if let Some(ref custom) = self.allowed_un {
            return custom
                .iter()
                .copied()
                .filter(|&op| op != UnOp::Bswap || bits.is_multiple_of(8))
                .collect();
        }
        let mut ops = UNARY_BASE.to_vec();
        if self.bitops {
            ops.push(UnOp::Popcnt);
            ops.push(UnOp::Clz);
            ops.push(UnOp::Ctz);
            if bits.is_multiple_of(8) {
                ops.push(UnOp::Bswap);
            }
            ops.push(UnOp::BitRev);
        }
        ops
    }

    fn binary_ops(&self) -> Vec<BinOp> {
        if let Some(ref custom) = self.allowed_bin {
            return custom.clone();
        }
        let mut ops = BINARY_BASE.to_vec();
        if self.rotations {
            ops.extend_from_slice(&BINARY_ROT);
        }
        ops
    }

    fn compare_ops(&self) -> &'static [CmpOp] {
        if self.all_comparisons {
            &COMPARE_ALL
        } else {
            &COMPARE
        }
    }
}

/// The comparisons of candidates: the others are these with the operands exchanged, or one
/// more node (`a <=u b` is `1 ^ (b <u a)`).
const COMPARE: [CmpOp; 4] = [CmpOp::Eq, CmpOp::Ne, CmpOp::Ult, CmpOp::Slt];

/// Full comparison set used in 1-bit predicate synthesis so `a <=u b` and `a <=s b` are direct.
const COMPARE_ALL: [CmpOp; 6] = [
    CmpOp::Eq,
    CmpOp::Ne,
    CmpOp::Ult,
    CmpOp::Ule,
    CmpOp::Slt,
    CmpOp::Sle,
];

/// The most pairs of terms tried as a candidate in one round (see `Search::pairs`).
const MAX_PAIRS: usize = 64;

fn commutative(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Mul
            | BinOp::UMulHi
            | BinOp::SMulHi
            | BinOp::And
            | BinOp::Or
            | BinOp::Xor
    )
}

#[derive(Copy, Clone, Debug)]
enum Term {
    Var(usize),
    /// Zero-extended narrower symbol (`var_width < work_width`).
    ZextVar(usize),
    /// Sign-extended narrower symbol (`var_width < work_width`).
    SextVar(usize),
    /// Extracted slice `[lo, lo + work_width)` of a wider symbol (`var_width > work_width`).
    ExtractVar(usize, u16),
    Const(u64),
    Un(UnOp, u32),
    Bin(BinOp, u32, u32),
    /// A comparison, zero-extended to the working width.
    Cmp(CmpOp, u32, u32),
    /// `select(c != 0, a, b)`.
    Sel(u32, u32, u32),
}

/// Values of width `w` in the low bits of a `u64`, and the operators on them, as bitwright
/// defines them (a division by zero is all ones, a remainder by zero the dividend, a shift by
/// the width or more is 0 or the sign).
struct Lanes {
    w: u32,
    mask: u64,
}

impl Lanes {
    fn sx(&self, a: u64) -> i64 {
        let s = 64 - self.w;
        ((a << s) as i64) >> s
    }

    fn un(&self, op: UnOp, a: u64) -> u64 {
        match op {
            UnOp::Not => !a & self.mask,
            UnOp::Neg => a.wrapping_neg() & self.mask,
            UnOp::Popcnt => u64::from(a.count_ones()) & self.mask,
            UnOp::Clz => u64::from(a.leading_zeros() - (64 - self.w)) & self.mask,
            UnOp::Ctz => {
                (if a == 0 {
                    u64::from(self.w)
                } else {
                    u64::from(a.trailing_zeros())
                }) & self.mask
            }
            UnOp::Bswap => a.swap_bytes() >> (64 - self.w),
            UnOp::BitRev => a.reverse_bits() >> (64 - self.w),
        }
    }

    fn cmp(&self, op: CmpOp, a: u64, b: u64) -> u64 {
        u64::from(match op {
            CmpOp::Eq => a == b,
            CmpOp::Ne => a != b,
            CmpOp::Ult => a < b,
            CmpOp::Ule => a <= b,
            CmpOp::Slt => self.sx(a) < self.sx(b),
            CmpOp::Sle => self.sx(a) <= self.sx(b),
        })
    }

    fn bin(&self, op: BinOp, a: u64, b: u64) -> u64 {
        let w = u64::from(self.w);
        let m = self.mask;
        match op {
            BinOp::Add => a.wrapping_add(b) & m,
            BinOp::Sub => a.wrapping_sub(b) & m,
            BinOp::Mul => a.wrapping_mul(b) & m,
            BinOp::And => a & b,
            BinOp::Or => a | b,
            BinOp::Xor => a ^ b,
            BinOp::Shl => {
                if b >= w {
                    0
                } else {
                    (a << b) & m
                }
            }
            BinOp::LShr => {
                if b >= w {
                    0
                } else {
                    a >> b
                }
            }
            BinOp::AShr => {
                let s = self.sx(a);
                (if b >= w { s >> 63 } else { s >> b }) as u64 & m
            }
            BinOp::UDiv => a.checked_div(b).unwrap_or(m),
            BinOp::URem => a.checked_rem(b).unwrap_or(a),
            BinOp::RotL => {
                let r = (b % w) as u32;
                if r == 0 {
                    a
                } else {
                    ((a << r) | (a >> (self.w - r))) & m
                }
            }
            BinOp::RotR => {
                let r = (b % w) as u32;
                let l = (self.w - r) % self.w;
                if l == 0 {
                    a
                } else {
                    ((a << l) | (a >> (self.w - l))) & m
                }
            }
            BinOp::SDiv => {
                let (sa, sb) = (self.sx(a), self.sx(b));
                let r = if sb == 0 {
                    if sa < 0 { 1 } else { -1 }
                } else {
                    sa.wrapping_div(sb)
                };
                (r as u64) & m
            }
            BinOp::SRem => {
                let (sa, sb) = (self.sx(a), self.sx(b));
                let r = if sb == 0 { sa } else { sa.wrapping_rem(sb) };
                (r as u64) & m
            }
            BinOp::UMulHi => ((u128::from(a) * u128::from(b)) >> self.w) as u64 & m,
            BinOp::SMulHi => {
                ((i128::from(self.sx(a)) * i128::from(self.sx(b))) >> self.w) as u64 & m
            }
            _ => unreachable!("an operator of the grammar"),
        }
    }
}

/// The enumeration at one set of sample points.
struct Search<'a> {
    lanes: Lanes,
    points: &'a [Vec<u64>],
    var_widths: &'a [Width],
    terms: Vec<Term>,
    sizes: Vec<u8>,
    /// Each term's values at the points, `points.len()` words per term.
    values: Vec<u64>,
    seen: IdMap<u64, Vec<u32>>,
    by_size: Vec<Vec<u32>>,
    scratch: Vec<u64>,
}

enum Step {
    /// A candidate with the target's behavior was proved, or refuted (then the points
    /// change).
    Candidate,
    /// Not found within the limits.
    Exhausted,
}

fn hash(v: &[u64]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &x in v {
        h ^= x;
        h = h.wrapping_mul(0x0000_0100_0000_01b3).rotate_left(17);
    }
    h
}

impl Search<'_> {
    fn n(&self) -> usize {
        self.points.len()
    }

    fn row(&self, t: u32) -> &[u64] {
        let n = self.n();
        &self.values[t as usize * n..(t as usize + 1) * n]
    }

    /// Adds a term with the values currently in `self.scratch` unless one with them exists.
    fn add_scratch(&mut self, t: Term, size: u8) -> Option<u32> {
        let h = hash(&self.scratch);
        if let Some(list) = self.seen.get(&h)
            && let Some(&k) = list
                .iter()
                .find(|&&k| self.row(k) == self.scratch.as_slice())
        {
            // A comparison takes the place of a term of its size with its values that is
            // none (`x == 0` of `1 >>u x`): it reads as what it is, and as a select's
            // condition it is the condition. (Nothing is built over a term of this size yet.)
            if matches!(t, Term::Cmp(..))
                && self.sizes[k as usize] == size
                && matches!(self.terms[k as usize], Term::Un(..) | Term::Bin(..))
            {
                self.terms[k as usize] = t;
            }
            return None;
        }
        let k = self.terms.len() as u32;
        self.terms.push(t);
        self.sizes.push(size);
        self.values.extend_from_slice(&self.scratch);
        self.seen.entry(h).or_default().push(k);
        self.by_size[size as usize].push(k);
        Some(k)
    }

    /// Enumerates by size until a term behaves like `target` (skipping the ones in `refuted`);
    /// then, where none does, looks for two of the terms whose sum, difference, exclusive or, or
    /// STUN conditional `select` does ([`pairs`](Self::pairs)).
    fn run(
        &mut self,
        leaves: &[Term],
        target: &[u64],
        max_size: u8,
        max_terms: usize,
        grammar: &Grammar,
        refuted: &mut dyn FnMut(u32, &Search<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        match self.enumerate(leaves, target, max_size, max_terms, grammar, refuted)? {
            Step::Candidate => Ok(Step::Candidate),
            Step::Exhausted => self.pairs(target, grammar, refuted),
        }
    }

    /// Two enumerated terms that make the target together: `t + c`, `t − c`, `c − t`, `t ^ c`, or
    /// (STUN) `select(cond, a, b)` where `a` agrees with `target` on `cond != 0` and `b` agrees on
    /// `cond == 0`. The smallest pairs are tried first, at most [`MAX_PAIRS`] of them.
    fn pairs(
        &mut self,
        target: &[u64],
        grammar: &Grammar,
        refuted: &mut dyn FnMut(u32, &Search<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        let n = self.n();
        let count = self.terms.len() as u32;
        let mut found: Vec<(u8, u8, Term)> = Vec::new();
        let mut row = vec![0u64; n];
        for t in 0..count {
            for op in [BinOp::Add, BinOp::Sub, BinOp::Xor] {
                if let Some(ref allowed) = grammar.allowed_bin
                    && !allowed.contains(&op)
                {
                    continue;
                }
                // `c` with `t op c` the target; and for a difference, with `c − t` it too.
                for flip in [false, true] {
                    if flip && op != BinOp::Sub {
                        continue;
                    }
                    for (p, slot) in row.iter_mut().enumerate() {
                        let (tv, want) = (self.row(t)[p], target[p]);
                        *slot = match (op, flip) {
                            (BinOp::Add, _) => self.lanes.bin(BinOp::Sub, want, tv),
                            (BinOp::Sub, false) => self.lanes.bin(BinOp::Sub, tv, want),
                            (BinOp::Sub, true) => self.lanes.bin(BinOp::Add, want, tv),
                            _ => want ^ tv,
                        };
                    }
                    let Some(list) = self.seen.get(&hash(&row)) else {
                        continue;
                    };
                    let Some(&c) = list.iter().find(|&&k| self.row(k) == &row[..]) else {
                        continue;
                    };
                    // (A commutative pair once.)
                    if op != BinOp::Sub && c < t {
                        continue;
                    }
                    let st = self.sizes[t as usize];
                    let sc = self.sizes[c as usize];
                    let size = st.saturating_add(sc).saturating_add(1);
                    let term = if flip {
                        Term::Bin(op, c, t)
                    } else {
                        Term::Bin(op, t, c)
                    };
                    found.push((size, st.max(sc), term));
                }
            }
        }
        // STUN conditional `select(cond, a, b)` unification over the smallest boolean conditions.
        if grammar.selects {
            let scan_limit = (count as usize).min(4096) as u32;
            let mut conds: Vec<u32> = Vec::new();
            for c in 0..scan_limit {
                let rc = self.row(c);
                if rc.iter().all(|&v| v <= 1) && rc.iter().any(|&v| v != rc[0]) {
                    conds.push(c);
                    if conds.len() >= 48 {
                        break;
                    }
                }
            }
            for c in conds {
                let rc = self.row(c);
                let mut best_t: Option<u32> = None;
                let mut best_f: Option<u32> = None;
                for t in 0..scan_limit {
                    let rt = self.row(t);
                    if best_t.is_none() && (0..n).all(|p| rc[p] == 0 || rt[p] == target[p]) {
                        best_t = Some(t);
                    }
                    if best_f.is_none() && (0..n).all(|p| rc[p] != 0 || rt[p] == target[p]) {
                        best_f = Some(t);
                    }
                    if best_t.is_some() && best_f.is_some() {
                        break;
                    }
                }
                if let (Some(a), Some(b)) = (best_t, best_f)
                    && a != b
                {
                    let sc = self.sizes[c as usize];
                    let sa = self.sizes[a as usize];
                    let sb = self.sizes[b as usize];
                    let size = sc.saturating_add(sa).saturating_add(sb).saturating_add(1);
                    found.push((size, sa.max(sb), Term::Sel(c, a, b)));
                }
            }
        }
        found.sort_by_key(|f| (f.0, f.1));
        for (size, _, term) in found.into_iter().take(MAX_PAIRS) {
            // (Not among the terms of the enumeration: nothing is built over it.)
            let k = self.terms.len() as u32;
            self.terms.push(term);
            self.sizes.push(size);
            self.values.extend_from_slice(target);
            if !refuted(k, self)? {
                return Ok(Step::Candidate);
            }
        }
        Ok(Step::Exhausted)
    }

    fn enumerate(
        &mut self,
        leaves: &[Term],
        target: &[u64],
        max_size: u8,
        max_terms: usize,
        grammar: &Grammar,
        refuted: &mut dyn FnMut(u32, &Search<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        let n = self.n();
        let unary_ops = grammar.unary_ops(self.lanes.w as u16);
        let binary_ops = grammar.binary_ops();
        let compare_ops = grammar.compare_ops();
        self.by_size = vec![Vec::new(); max_size as usize + 1];
        self.scratch.resize(n, 0);
        for &l in leaves {
            for p in 0..n {
                self.scratch[p] = match l {
                    Term::Var(v) | Term::ZextVar(v) => self.points[p][v] & self.lanes.mask,
                    Term::SextVar(v) => {
                        let sw = u32::from(self.var_widths[v].bits());
                        let s = 64 - sw;
                        (((self.points[p][v] << s) as i64) >> s) as u64 & self.lanes.mask
                    }
                    Term::ExtractVar(v, lo) => (self.points[p][v] >> lo) & self.lanes.mask,
                    Term::Const(c) => c,
                    _ => unreachable!("a leaf"),
                };
            }
            let is_target = self.scratch.as_slice() == target;
            if let Some(k) = self.add_scratch(l, 1)
                && is_target
                && !refuted(k, self)?
            {
                return Ok(Step::Candidate);
            }
        }
        for size in 2..=max_size {
            // Unary: one operand of size − 1.
            let prev: Vec<u32> = self.by_size[size as usize - 1].clone();
            for &op in &unary_ops {
                for &a in &prev {
                    let base = a as usize * n;
                    for p in 0..n {
                        self.scratch[p] = self.lanes.un(op, self.values[base + p]);
                    }
                    let is_target = self.scratch.as_slice() == target;
                    if let Some(k) = self.add_scratch(Term::Un(op, a), size)
                        && is_target
                        && !refuted(k, self)?
                    {
                        return Ok(Step::Candidate);
                    }
                    if self.terms.len() >= max_terms {
                        return Ok(Step::Exhausted);
                    }
                }
            }
            // Binary: operands of sizes i and size − 1 − i.
            for i in 1..size - 1 {
                let j = size - 1 - i;
                let left: Vec<u32> = self.by_size[i as usize].clone();
                let right: Vec<u32> = self.by_size[j as usize].clone();
                for &op in &binary_ops {
                    if commutative(op) && i > j {
                        continue;
                    }
                    for &a in &left {
                        let ba = a as usize * n;
                        for &b in &right {
                            if commutative(op) && i == j && b < a {
                                continue;
                            }
                            let bb = b as usize * n;
                            for p in 0..n {
                                self.scratch[p] =
                                    self.lanes.bin(op, self.values[ba + p], self.values[bb + p]);
                            }
                            let is_target = self.scratch.as_slice() == target;
                            if let Some(k) = self.add_scratch(Term::Bin(op, a, b), size)
                                && is_target
                                && !refuted(k, self)?
                            {
                                return Ok(Step::Candidate);
                            }
                            if self.terms.len() >= max_terms {
                                return Ok(Step::Exhausted);
                            }
                        }
                    }
                }
                if !grammar.comparisons {
                    continue;
                }
                for &op in compare_ops {
                    let symmetric = matches!(op, CmpOp::Eq | CmpOp::Ne);
                    if symmetric && i > j {
                        continue;
                    }
                    for &a in &left {
                        let ba = a as usize * n;
                        for &b in &right {
                            if symmetric && i == j && b < a {
                                continue;
                            }
                            let bb = b as usize * n;
                            for p in 0..n {
                                self.scratch[p] =
                                    self.lanes.cmp(op, self.values[ba + p], self.values[bb + p]);
                            }
                            let is_target = self.scratch.as_slice() == target;
                            if let Some(k) = self.add_scratch(Term::Cmp(op, a, b), size)
                                && is_target
                                && !refuted(k, self)?
                            {
                                return Ok(Step::Candidate);
                            }
                            if self.terms.len() >= max_terms {
                                return Ok(Step::Exhausted);
                            }
                        }
                    }
                }
            }
            if !grammar.selects {
                continue;
            }
            // Selects: a condition of size `ci` (including 1-bit `ZextVar` leaves!), arms of
            // sizes `j` and `size − 1 − ci − j`.
            for ci in 1..size.saturating_sub(2) {
                let conds: Vec<u32> = self.by_size[ci as usize]
                    .iter()
                    .copied()
                    .filter(|&c| {
                        if ci == 1
                            && !matches!(
                                self.terms[c as usize],
                                Term::ZextVar(v) if self.var_widths[v] == Width::W1
                            )
                        {
                            return false;
                        }
                        let row = self.row(c);
                        row.iter().all(|&v| v <= 1) && row.iter().any(|&v| v != row[0])
                    })
                    .collect();
                if conds.is_empty() {
                    continue;
                }
                let rest = size - 1 - ci;
                for j in 1..rest {
                    let left: Vec<u32> = self.by_size[j as usize].clone();
                    let right: Vec<u32> = self.by_size[(rest - j) as usize].clone();
                    for &c in &conds {
                        let bc = c as usize * n;
                        for &a in &left {
                            let ba = a as usize * n;
                            for &b in &right {
                                if a == b {
                                    continue;
                                }
                                let bb = b as usize * n;
                                for p in 0..n {
                                    self.scratch[p] = if self.values[bc + p] != 0 {
                                        self.values[ba + p]
                                    } else {
                                        self.values[bb + p]
                                    };
                                }
                                let is_target = self.scratch.as_slice() == target;
                                if let Some(k) = self.add_scratch(Term::Sel(c, a, b), size)
                                    && is_target
                                    && !refuted(k, self)?
                                {
                                    return Ok(Step::Candidate);
                                }
                                if self.terms.len() >= max_terms {
                                    return Ok(Step::Exhausted);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(Step::Exhausted)
    }

    /// Term `k` as an expression of `width`.
    fn build(&self, cx: &mut Context, vars: &[Expr], width: Width, k: u32) -> Result<Expr, Error> {
        Ok(match self.terms[k as usize] {
            Term::Var(v) => vars[v],
            Term::ZextVar(v) => cx.zext(vars[v], width)?,
            Term::SextVar(v) => cx.sext(vars[v], width)?,
            Term::ExtractVar(v, lo) => cx.extract(vars[v], lo, width)?,
            Term::Const(c) => cx.constant(&BitVec::wrapping_from_u64(width, c))?,
            Term::Un(op, a) => {
                let a = self.build(cx, vars, width, a)?;
                cx.un(op, a)?
            }
            Term::Bin(op, a, b) => {
                let (a, b) = (
                    self.build(cx, vars, width, a)?,
                    self.build(cx, vars, width, b)?,
                );
                cx.bin(op, a, b)?
            }
            Term::Cmp(op, a, b) => {
                let (a, b) = (
                    self.build(cx, vars, width, a)?,
                    self.build(cx, vars, width, b)?,
                );
                let c = cx.cmp(op, a, b)?;
                if width == Width::W1 {
                    c
                } else {
                    cx.zext(c, width)?
                }
            }
            Term::Sel(c, a, b) => {
                let cond = self.build_cond(cx, vars, width, c)?;
                let (a, b) = (
                    self.build(cx, vars, width, a)?,
                    self.build(cx, vars, width, b)?,
                );
                cx.select(cond, a, b)?
            }
        })
    }

    fn is_bool_row(&self, k: u32) -> bool {
        self.row(k).iter().all(|&v| v <= 1)
    }

    /// Builds a `{0, 1}`-valued term directly as a 1-bit expression (for `Select` conditions and
    /// 1-bit predicate synthesis over wider inputs).
    fn build_cond(
        &self,
        cx: &mut Context,
        vars: &[Expr],
        width: Width,
        k: u32,
    ) -> Result<Expr, Error> {
        match self.terms[k as usize] {
            Term::Var(v) if self.var_widths[v] == Width::W1 => Ok(vars[v]),
            Term::ZextVar(v) if self.var_widths[v] == Width::W1 => Ok(vars[v]),
            Term::Const(0) => cx.zero(Width::W1),
            Term::Const(1) => cx.one(Width::W1),
            Term::Cmp(op, x, y) => {
                let (x, y) = (
                    self.build(cx, vars, width, x)?,
                    self.build(cx, vars, width, y)?,
                );
                cx.cmp(op, x, y)
            }
            Term::Bin(op @ (BinOp::And | BinOp::Or | BinOp::Xor), x, y)
                if self.is_bool_row(x) && self.is_bool_row(y) =>
            {
                if op == BinOp::Xor && matches!(self.terms[x as usize], Term::Const(1)) {
                    let cy = self.build_cond(cx, vars, width, y)?;
                    return cx.not(cy);
                }
                if op == BinOp::Xor && matches!(self.terms[y as usize], Term::Const(1)) {
                    let cx_b = self.build_cond(cx, vars, width, x)?;
                    return cx.not(cx_b);
                }
                let bx = self.build_cond(cx, vars, width, x)?;
                let by = self.build_cond(cx, vars, width, y)?;
                cx.bin(op, bx, by)
            }
            _ => {
                let t = self.build(cx, vars, width, k)?;
                if width == Width::W1 {
                    Ok(t)
                } else {
                    cx.extract(t, 0, Width::W1)
                }
            }
        }
    }
}

/// The constants `e` mentions (at its width), besides 0, 1 and all ones; then the ones its
/// slices and extensions imply: bits `[lo, lo + n)` of a value of the target's width are
/// `(x >>u lo) & (2^n − 1)`, and `x & mask` in place, so the count and both masks are
/// candidates' constants (`zext<64>(trunc<8>(x))` is `x & 255`, which mentions no 255).
fn constants(cx: &mut Context, e: Expr, w: Width) -> Result<Vec<u64>, Error> {
    let mut out = Vec::new();
    let mut implied = Vec::new();
    let bits = w.bits();
    for x in cx.post_order(&[e])? {
        let xw = cx.width(x)?;
        match cx.view(x)? {
            View::Const(c) if xw == w => {
                if let Some(v) = c.to_u64()
                    && !out.contains(&v)
                {
                    out.push(v);
                }
            }
            View::Extract { lo, src } if cx.width(src)? == w && xw.bits() < 64 => {
                let low = (1u64 << xw.bits()) - 1;
                implied.extend([low, low << lo, u64::from(lo)]);
            }
            View::Zext(a) | View::Sext(a) if xw == w => {
                let n = cx.width(a)?.bits();
                if n > 1 && n < bits {
                    implied.push((1u64 << n) - 1);
                }
            }
            _ => {}
        }
    }
    for v in implied {
        if v != 0 && !out.contains(&v) {
            out.push(v);
        }
    }
    Ok(out)
}

/// What a search found, and what it could not settle.
#[derive(Clone, Debug, Default)]
#[non_exhaustive]
pub struct Report {
    /// A smaller expression equal to the target (proved), if one was found.
    pub found: Option<Expr>,
    /// The candidate that behaves like the target at every sample point but whose proof was
    /// not decided, with why: one left by [`prove::Unknown::Budget`] may be proved with a
    /// larger [`Config::conflicts`] or [`Config::propagations`]. (At most one: no other term
    /// behaves like it at the points, so the search ends there.)
    pub unproved: Option<(Expr, prove::Unknown)>,
}

fn expr_dag_cost(cx: &mut Context, root: Expr, cost_fn: &CostFn) -> Result<u64, Error> {
    let mut total = 0u64;
    for node in cx.post_order(&[root])? {
        let w = cx.width(node)?;
        let op = match cx.view(node)? {
            View::Const(_) => SynthOp::Const,
            View::Sym(_) => SynthOp::Var,
            View::Un(u, _) => SynthOp::Un(u),
            View::Bin(b, _, _) => SynthOp::Bin(b),
            View::Cmp(c, _, _) => SynthOp::Cmp(c),
            View::Select { .. } => SynthOp::Select,
            _ => SynthOp::Cast,
        };
        total = total.saturating_add(cost_fn.eval(op, w));
    }
    Ok(total)
}

fn prove_equal_under(
    cx: &mut Context,
    a: Expr,
    b: Expr,
    assumptions: Option<&Assumptions>,
    pcfg: &prove::Config,
) -> Result<Outcome, Error> {
    if assumptions.is_none() {
        return prove::equal(cx, a, b, pcfg);
    }
    let eq = cx.eq(a, b)?;
    let mut q = Question::valid_under(cx, eq, assumptions, pcfg)?;
    q.solve(cx, pcfg.limits())
}

/// A smaller (or lower-cost under [`Config::cost_fn`]) expression equal to `e` (proved), over
/// `e`'s variables, constants, and configured operators; `None` when none is found within the
/// limits. Supports widths `1..=512`, mixed-width inputs (`<= 64` bits), and 1-bit predicate
/// synthesis over wider inputs. [`synthesize_report`] also names any candidate left unproved.
pub fn synthesize(cx: &mut Context, e: Expr, cfg: &Config) -> Result<Option<Expr>, Error> {
    Ok(synthesize_report(cx, e, cfg)?.found)
}

/// [`synthesize`], valid wherever `assumptions` hold.
pub fn synthesize_with(
    cx: &mut Context,
    e: Expr,
    cfg: &Config,
    assumptions: &Assumptions,
) -> Result<Option<Expr>, Error> {
    Ok(synthesize_report_with(cx, e, cfg, assumptions)?.found)
}

/// [`synthesize`], with the candidate whose proof was not decided ([`Report::unproved`]).
pub fn synthesize_report(cx: &mut Context, e: Expr, cfg: &Config) -> Result<Report, Error> {
    synthesize_report_impl(cx, e, cfg, None)
}

/// [`synthesize_report`], valid wherever `assumptions` hold.
pub fn synthesize_report_with(
    cx: &mut Context,
    e: Expr,
    cfg: &Config,
    assumptions: &Assumptions,
) -> Result<Report, Error> {
    if assumptions.is_infeasible() {
        return Ok(Report::default());
    }
    synthesize_report_impl(cx, e, cfg, Some(assumptions))
}

fn synthesize_report_impl(
    cx: &mut Context,
    e: Expr,
    cfg: &Config,
    assumptions: Option<&Assumptions>,
) -> Result<Report, Error> {
    let nothing = Ok(Report::default());
    let width = cx.width(e)?;
    let w = u32::from(width.bits());
    let ids = cx.symbols_in(&[e])?;
    let mut vars = Vec::with_capacity(ids.len());
    let mut var_widths = Vec::with_capacity(ids.len());
    let mut keys: Vec<SymbolKey> = Vec::new();
    let mut var_known: Vec<Option<crate::KnownBits>> = Vec::new();
    for id in ids {
        let (Some(k), Some(sw)) = (cx.symbol_key(id).cloned(), cx.symbol_width(id)) else {
            continue;
        };
        let sym = cx.symbol(k.clone(), sw)?;
        let mut known = cx.declared_known(sym).ok().flatten();
        if let Some(a) = assumptions
            && let Ok(Some(af)) = cx.facts_with(sym, a)
        {
            let ak = af.known();
            known = Some(match known {
                Some(dk) => dk.meet(&ak).unwrap_or(dk),
                None => ak,
            });
        }
        vars.push(sym);
        var_widths.push(sw);
        keys.push(k);
        var_known.push(known);
    }
    if vars.len() > cfg.max_vars {
        return nothing;
    }
    let all_same_width = var_widths.iter().all(|&sw| sw == width);
    let max_var_w = var_widths.iter().map(|sw| sw.bits()).max().unwrap_or(0);
    // Candidates are enumerated by tree size: up to `tree_size(e) - 1` under size minimization, or
    // `cfg.max_size` when a custom target-ISA `cost_fn` allows strength reduction.
    let limit = if cfg.cost_fn.is_some() {
        cfg.max_size
    } else {
        (cx.tree_size(e)?.saturating_sub(1)).min(u32::from(cfg.max_size)) as u8
    };
    let dag = match cx.dag_size(&[e], u32::MAX)? {
        crate::Bounded::Exact(n) | crate::Bounded::AtLeast(n) => n,
    };
    let input_cost = match &cfg.cost_fn {
        Some(f) => Some(expr_dag_cost(cx, e, f)?),
        None => None,
    };
    if limit == 0 {
        return nothing;
    }
    if w > 64 {
        if !all_same_width {
            return nothing;
        }
        return synthesize_wide(
            cx,
            e,
            width,
            &vars,
            &keys,
            &var_known,
            limit,
            dag,
            input_cost,
            assumptions,
            cfg,
        );
    }
    if max_var_w > 64 {
        return nothing;
    }
    // 1-bit predicate mode: synthesize a 1-bit comparison/boolean expression over wider inputs!
    let predicate_mode = width == Width::W1 && max_var_w > 1;
    let work_width = if predicate_mode {
        Width::new(max_var_w).unwrap_or(width)
    } else {
        width
    };
    let work_w = u32::from(work_width.bits());
    let mask = if work_w == 64 {
        u64::MAX
    } else {
        (1u64 << work_w) - 1
    };
    let mut leaves: Vec<Term> = Vec::new();
    // Collect any explicit extract offsets from wider symbols in `e`.
    let mut extra_extracts: Vec<(usize, u16)> = Vec::new();
    if !all_same_width {
        for x in cx.post_order(&[e])? {
            if let View::Extract { lo, src } = cx.view(x)?
                && cx.width(x)? == work_width
                && let Some(vi) = vars.iter().position(|&v| v == src)
                && lo > 0
                && !extra_extracts.contains(&(vi, lo))
            {
                extra_extracts.push((vi, lo));
            }
        }
    }
    for (vi, &sw) in var_widths.iter().enumerate() {
        if sw == work_width {
            leaves.push(Term::Var(vi));
        } else if sw.bits() < work_width.bits() {
            leaves.push(Term::ZextVar(vi));
            if !predicate_mode && sw.bits() > 1 {
                leaves.push(Term::SextVar(vi));
            }
        } else {
            leaves.push(Term::ExtractVar(vi, 0));
            for &(evi, lo) in &extra_extracts {
                if evi == vi {
                    leaves.push(Term::ExtractVar(vi, lo));
                }
            }
        }
    }
    let mut consts = vec![
        0,
        1 & mask,
        mask,
        u64::from(work_w - 1) & mask,
        (1u64 << (work_w - 1)) & mask,
    ];
    let scraped = constants(cx, e, work_width)?;
    for &c in &scraped {
        if !consts.contains(&c) {
            consts.push(c);
        }
    }
    // Derived constants (`log2(c)`, `c - 1`, `c + 1`, `~c`) for strength reduction & masks.
    let max_consts = cfg.max_consts.max(5);
    for &c in &scraped {
        if consts.len() >= max_consts {
            break;
        }
        let mut derived = [
            c.wrapping_sub(1) & mask,
            c.wrapping_add(1) & mask,
            !c & mask,
        ];
        if c.is_power_of_two() {
            let tz = u64::from(c.trailing_zeros()) & mask;
            if !consts.contains(&tz) && consts.len() < max_consts {
                consts.push(tz);
            }
        }
        for d in &mut derived {
            if !consts.contains(d) && consts.len() < max_consts {
                consts.push(*d);
            }
        }
    }
    consts.dedup();
    consts.truncate(max_consts);
    leaves.extend(consts.iter().map(|&c| Term::Const(c)));
    // Sample points: boundary values (respecting each symbol's width, `declared_known`, and
    // `assumptions`), then pseudo-random ones.
    let nv = vars.len();
    let fit_var = |v: usize, raw: u64| -> u64 {
        let sw = var_widths[v];
        let vm = if sw.bits() == 64 {
            u64::MAX
        } else {
            (1u64 << sw.bits()) - 1
        };
        let mut x = raw & vm;
        if let Some(kb) = var_known[v] {
            let bv = BitVec::wrapping_from_u64(sw, x);
            x = kb.fit(&bv).to_u64().unwrap_or(x) & vm;
        }
        x
    };
    let mut points: Vec<Vec<u64>> = Vec::new();
    let mut push_if_valid = |cand: Vec<u64>, pts: &mut Vec<Vec<u64>>| -> Result<(), Error> {
        if pts.contains(&cand) {
            return Ok(());
        }
        if let Some(a) = assumptions
            && !point_satisfies_assumptions(cx, &keys, &var_widths, &cand, a)?
        {
            return Ok(());
        }
        pts.push(cand);
        Ok(())
    };
    let specials_for = |sw: Width| -> [u64; 6] {
        let sb = u32::from(sw.bits());
        let vm = if sb == 64 { u64::MAX } else { (1u64 << sb) - 1 };
        [0, 1 & vm, vm, (1u64 << (sb - 1)) & vm, vm >> 1, 2 & vm]
    };
    for s in 0..6 {
        let pt: Vec<u64> = (0..nv)
            .map(|v| {
                let sp = specials_for(var_widths[v]);
                fit_var(v, sp[(s + v) % sp.len()])
            })
            .collect();
        push_if_valid(pt, &mut points)?;
    }
    let mut state = 0x2545_f491_4f6c_dd1du64 ^ u64::from(work_w);
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let want_points = 6 + cfg.samples;
    let max_draws = if assumptions.is_some() {
        want_points * 16 + 64
    } else {
        cfg.samples + 8
    };
    for _ in 0..max_draws {
        if points.len() >= want_points {
            break;
        }
        let pt: Vec<u64> = (0..nv).map(|v| fit_var(v, next())).collect();
        push_if_valid(pt, &mut points)?;
    }
    if points.is_empty() {
        return nothing;
    }
    let pcfg = prove::Config::default()
        .with_max_conflicts(cfg.conflicts)
        .with_max_propagations(cfg.propagations);
    let grammar = Grammar::from_cfg(cfg, predicate_mode);
    for _restart in 0..=cfg.restarts {
        // The target's behavior at the points.
        let mut target = Vec::with_capacity(points.len());
        for p in &points {
            target.push(value_at(cx, e, &keys, &var_widths, p)?);
        }
        let mut s = Search {
            lanes: Lanes { w: work_w, mask },
            points: &points,
            var_widths: &var_widths,
            terms: Vec::new(),
            sizes: Vec::new(),
            values: Vec::new(),
            seen: IdMap::default(),
            by_size: Vec::new(),
            scratch: Vec::new(),
        };
        let mut counterexample: Option<Vec<u64>> = None;
        let mut found: Option<Expr> = None;
        let mut unproved: Option<(Expr, prove::Unknown)> = None;
        let step = {
            let mut check = |k: u32, s: &Search<'_>| -> Result<bool, Error> {
                // `true`: refuted (keep searching).
                let cand = if predicate_mode {
                    s.build_cond(cx, &vars, work_width, k)?
                } else {
                    s.build(cx, &vars, work_width, k)?
                };
                if cand == e {
                    return Ok(true);
                }
                let better = match (&cfg.cost_fn, input_cost) {
                    (Some(f), Some(ic)) => expr_dag_cost(cx, cand, f)? < ic,
                    _ => match cx.dag_size(&[cand], dag)? {
                        crate::Bounded::Exact(n) => n < dag,
                        crate::Bounded::AtLeast(_) => false,
                    },
                };
                if !better {
                    return Ok(true);
                }
                match prove_equal_under(cx, e, cand, assumptions, &pcfg)? {
                    Outcome::Proved(_) => {
                        found = Some(cand);
                        Ok(false)
                    }
                    Outcome::Refuted(model) => {
                        let p: Vec<u64> = keys
                            .iter()
                            .map(|k| {
                                model
                                    .iter()
                                    .find(|(kk, _)| kk == k)
                                    .and_then(|(_, v)| v.to_u64())
                                    .unwrap_or(0)
                            })
                            .collect();
                        counterexample = Some(p);
                        // Stop: the points change and the search starts over.
                        Ok(false)
                    }
                    Outcome::Unknown(why) => {
                        // (The first is the smallest.)
                        unproved.get_or_insert((cand, why));
                        Ok(true)
                    }
                }
            };
            s.run(&leaves, &target, limit, cfg.max_terms, &grammar, &mut check)?
        };
        if let Some(f) = found {
            return Ok(Report {
                found: Some(f),
                unproved: None,
            });
        }
        match (step, counterexample) {
            (_, Some(p)) => points.push(p),
            (Step::Exhausted | Step::Candidate, None) => {
                return Ok(Report {
                    found: None,
                    unproved,
                });
            }
        }
    }
    // Out of restarts: every round ended with a counterexample.
    nothing
}

#[derive(Copy, Clone, Debug)]
enum WideTerm {
    Var(usize),
    Const(usize),
    Un(UnOp, u32),
    Bin(BinOp, u32, u32),
    Cmp(CmpOp, u32, u32),
    Sel(u32, u32, u32),
}

fn hash_wide(row: &[BitVec]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for bv in row {
        for &limb in bv.limbs() {
            h ^= limb;
            h = h.wrapping_mul(0x0000_0100_0000_01b3).rotate_left(17);
        }
    }
    h
}

struct WideSearch<'a> {
    width: Width,
    points: &'a [Vec<BitVec>],
    consts: &'a [BitVec],
    terms: Vec<WideTerm>,
    sizes: Vec<u8>,
    values: Vec<BitVec>,
    seen: IdMap<u64, Vec<u32>>,
    by_size: Vec<Vec<u32>>,
}

impl WideSearch<'_> {
    fn n(&self) -> usize {
        self.points.len()
    }

    fn row(&self, t: u32) -> &[BitVec] {
        let n = self.n();
        &self.values[t as usize * n..(t as usize + 1) * n]
    }

    fn add(&mut self, t: WideTerm, size: u8, row: Vec<BitVec>) -> Option<u32> {
        let h = hash_wide(&row);
        if let Some(list) = self.seen.get(&h)
            && let Some(&k) = list.iter().find(|&&k| self.row(k) == &row[..])
        {
            if matches!(t, WideTerm::Cmp(..))
                && self.sizes[k as usize] == size
                && matches!(self.terms[k as usize], WideTerm::Un(..) | WideTerm::Bin(..))
            {
                self.terms[k as usize] = t;
            }
            return None;
        }
        let k = self.terms.len() as u32;
        self.terms.push(t);
        self.sizes.push(size);
        self.values.extend_from_slice(&row);
        self.seen.entry(h).or_default().push(k);
        self.by_size[size as usize].push(k);
        Some(k)
    }

    fn run(
        &mut self,
        leaves: &[WideTerm],
        target: &[BitVec],
        max_size: u8,
        max_terms: usize,
        grammar: &Grammar,
        refuted: &mut dyn FnMut(u32, &WideSearch<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        match self.enumerate(leaves, target, max_size, max_terms, grammar, refuted)? {
            Step::Candidate => Ok(Step::Candidate),
            Step::Exhausted => self.pairs(target, refuted),
        }
    }

    fn pairs(
        &mut self,
        target: &[BitVec],
        refuted: &mut dyn FnMut(u32, &WideSearch<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        let n = self.n();
        let count = self.terms.len() as u32;
        let mut found: Vec<(u8, u8, WideTerm)> = Vec::new();
        let mut row = vec![BitVec::zero(self.width); n];
        for t in 0..count {
            for op in [BinOp::Add, BinOp::Sub, BinOp::Xor] {
                for flip in [false, true] {
                    if flip && op != BinOp::Sub {
                        continue;
                    }
                    for (p, slot) in row.iter_mut().enumerate() {
                        let (tv, want) = (&self.row(t)[p], &target[p]);
                        *slot = match (op, flip) {
                            (BinOp::Add, _) => BitVec::bin_unchecked(BinOp::Sub, want, tv),
                            (BinOp::Sub, false) => BitVec::bin_unchecked(BinOp::Sub, tv, want),
                            (BinOp::Sub, true) => BitVec::bin_unchecked(BinOp::Add, want, tv),
                            _ => BitVec::bin_unchecked(BinOp::Xor, want, tv),
                        };
                    }
                    let Some(list) = self.seen.get(&hash_wide(&row)) else {
                        continue;
                    };
                    let Some(&c) = list.iter().find(|&&k| self.row(k) == &row[..]) else {
                        continue;
                    };
                    if op != BinOp::Sub && c < t {
                        continue;
                    }
                    let st = self.sizes[t as usize];
                    let sc = self.sizes[c as usize];
                    let size = st.saturating_add(sc).saturating_add(1);
                    let term = if flip {
                        WideTerm::Bin(op, c, t)
                    } else {
                        WideTerm::Bin(op, t, c)
                    };
                    found.push((size, st.max(sc), term));
                }
            }
        }
        found.sort_by_key(|f| (f.0, f.1));
        for (size, _, term) in found.into_iter().take(MAX_PAIRS) {
            let k = self.terms.len() as u32;
            self.terms.push(term);
            self.sizes.push(size);
            self.values.extend_from_slice(target);
            if !refuted(k, self)? {
                return Ok(Step::Candidate);
            }
        }
        Ok(Step::Exhausted)
    }

    fn enumerate(
        &mut self,
        leaves: &[WideTerm],
        target: &[BitVec],
        max_size: u8,
        max_terms: usize,
        grammar: &Grammar,
        refuted: &mut dyn FnMut(u32, &WideSearch<'_>) -> Result<bool, Error>,
    ) -> Result<Step, Error> {
        let n = self.n();
        let w = self.width;
        let zero = BitVec::zero(w);
        let one = BitVec::one(w);
        let unary_ops = grammar.unary_ops(w.bits());
        let binary_ops = grammar.binary_ops();
        self.by_size = vec![Vec::new(); max_size as usize + 1];
        for &l in leaves {
            let row: Vec<BitVec> = (0..n)
                .map(|p| match l {
                    WideTerm::Var(v) => self.points[p][v],
                    WideTerm::Const(ci) => self.consts[ci],
                    _ => unreachable!("a leaf"),
                })
                .collect();
            let is_target = row[..] == target[..];
            if let Some(k) = self.add(l, 1, row)
                && is_target
                && !refuted(k, self)?
            {
                return Ok(Step::Candidate);
            }
        }
        for size in 2..=max_size {
            let prev: Vec<u32> = self.by_size[size as usize - 1].clone();
            for &op in &unary_ops {
                for &a in &prev {
                    let row: Vec<BitVec> = self
                        .row(a)
                        .iter()
                        .map(|x| BitVec::un_unchecked(op, x))
                        .collect();
                    let is_target = row[..] == target[..];
                    if let Some(k) = self.add(WideTerm::Un(op, a), size, row)
                        && is_target
                        && !refuted(k, self)?
                    {
                        return Ok(Step::Candidate);
                    }
                    if self.terms.len() >= max_terms {
                        return Ok(Step::Exhausted);
                    }
                }
            }
            for i in 1..size - 1 {
                let j = size - 1 - i;
                let left: Vec<u32> = self.by_size[i as usize].clone();
                let right: Vec<u32> = self.by_size[j as usize].clone();
                for &op in &binary_ops {
                    if commutative(op) && i > j {
                        continue;
                    }
                    for &a in &left {
                        for &b in &right {
                            if commutative(op) && i == j && b < a {
                                continue;
                            }
                            let ra = self.row(a);
                            let rb = self.row(b);
                            let row: Vec<BitVec> = ra
                                .iter()
                                .zip(rb)
                                .map(|(x, y)| BitVec::bin_unchecked(op, x, y))
                                .collect();
                            let is_target = row[..] == target[..];
                            if let Some(k) = self.add(WideTerm::Bin(op, a, b), size, row)
                                && is_target
                                && !refuted(k, self)?
                            {
                                return Ok(Step::Candidate);
                            }
                            if self.terms.len() >= max_terms {
                                return Ok(Step::Exhausted);
                            }
                        }
                    }
                }
                if !grammar.comparisons {
                    continue;
                }
                for op in COMPARE {
                    let symmetric = matches!(op, CmpOp::Eq | CmpOp::Ne);
                    if symmetric && i > j {
                        continue;
                    }
                    for &a in &left {
                        for &b in &right {
                            if symmetric && i == j && b < a {
                                continue;
                            }
                            let ra = self.row(a);
                            let rb = self.row(b);
                            let row: Vec<BitVec> = ra
                                .iter()
                                .zip(rb)
                                .map(|(x, y)| {
                                    if BitVec::cmp_unchecked(op, x, y) {
                                        one
                                    } else {
                                        zero
                                    }
                                })
                                .collect();
                            let is_target = row[..] == target[..];
                            if let Some(k) = self.add(WideTerm::Cmp(op, a, b), size, row)
                                && is_target
                                && !refuted(k, self)?
                            {
                                return Ok(Step::Candidate);
                            }
                            if self.terms.len() >= max_terms {
                                return Ok(Step::Exhausted);
                            }
                        }
                    }
                }
            }
            if !grammar.selects {
                continue;
            }
            for ci in 2..size.saturating_sub(2) {
                let conds: Vec<u32> = self.by_size[ci as usize]
                    .iter()
                    .copied()
                    .filter(|&c| {
                        let row = self.row(c);
                        row.iter().all(|v| v.is_zero() || *v == one)
                            && row.iter().any(|v| *v != row[0])
                    })
                    .collect();
                if conds.is_empty() {
                    continue;
                }
                let rest = size - 1 - ci;
                for j in 1..rest {
                    let left: Vec<u32> = self.by_size[j as usize].clone();
                    let right: Vec<u32> = self.by_size[(rest - j) as usize].clone();
                    for &c in &conds {
                        for &a in &left {
                            for &b in &right {
                                if a == b {
                                    continue;
                                }
                                let (rc, ra, rb) = (self.row(c), self.row(a), self.row(b));
                                let row: Vec<BitVec> = (0..n)
                                    .map(|p| if !rc[p].is_zero() { ra[p] } else { rb[p] })
                                    .collect();
                                let is_target = row[..] == target[..];
                                if let Some(k) = self.add(WideTerm::Sel(c, a, b), size, row)
                                    && is_target
                                    && !refuted(k, self)?
                                {
                                    return Ok(Step::Candidate);
                                }
                                if self.terms.len() >= max_terms {
                                    return Ok(Step::Exhausted);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(Step::Exhausted)
    }

    fn build(&self, cx: &mut Context, vars: &[Expr], k: u32) -> Result<Expr, Error> {
        let width = self.width;
        Ok(match self.terms[k as usize] {
            WideTerm::Var(v) => vars[v],
            WideTerm::Const(ci) => cx.constant(&self.consts[ci])?,
            WideTerm::Un(op, a) => {
                let a = self.build(cx, vars, a)?;
                cx.un(op, a)?
            }
            WideTerm::Bin(op, a, b) => {
                let (a, b) = (self.build(cx, vars, a)?, self.build(cx, vars, b)?);
                cx.bin(op, a, b)?
            }
            WideTerm::Cmp(op, a, b) => {
                let (a, b) = (self.build(cx, vars, a)?, self.build(cx, vars, b)?);
                let c = cx.cmp(op, a, b)?;
                cx.zext(c, width)?
            }
            WideTerm::Sel(c, a, b) => {
                let cond = match self.terms[c as usize] {
                    WideTerm::Cmp(op, x, y) => {
                        let (x, y) = (self.build(cx, vars, x)?, self.build(cx, vars, y)?);
                        cx.cmp(op, x, y)?
                    }
                    _ => {
                        let t = self.build(cx, vars, c)?;
                        let zero = cx.zero(width)?;
                        cx.cmp(CmpOp::Ne, t, zero)?
                    }
                };
                let (a, b) = (self.build(cx, vars, a)?, self.build(cx, vars, b)?);
                cx.select(cond, a, b)?
            }
        })
    }
}

fn constants_wide(cx: &mut Context, e: Expr, w: Width) -> Result<Vec<BitVec>, Error> {
    let mut out = Vec::new();
    let mut implied = Vec::new();
    let bits = w.bits();
    for x in cx.post_order(&[e])? {
        let xw = cx.width(x)?;
        match cx.view(x)? {
            View::Const(c) if xw == w => {
                if !out.contains(&c) {
                    out.push(c);
                }
            }
            View::Extract { lo, src } if cx.width(src)? == w && xw.bits() < bits => {
                let low = crate::facts::known::low_mask(w, u32::from(xw.bits()));
                let lo_bv = BitVec::wrapping_from_u64(w, u64::from(lo));
                let shifted = BitVec::bin_unchecked(BinOp::Shl, &low, &lo_bv);
                implied.extend([low, shifted, lo_bv]);
            }
            View::Zext(a) | View::Sext(a) if xw == w => {
                let n = cx.width(a)?.bits();
                if n > 1 && n < bits {
                    implied.push(crate::facts::known::low_mask(w, u32::from(n)));
                }
            }
            _ => {}
        }
    }
    for v in implied {
        if !v.is_zero() && !out.contains(&v) {
            out.push(v);
        }
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn synthesize_wide(
    cx: &mut Context,
    e: Expr,
    width: Width,
    vars: &[Expr],
    keys: &[SymbolKey],
    var_known: &[Option<crate::KnownBits>],
    limit: u8,
    dag: u32,
    input_cost: Option<u64>,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Report, Error> {
    let w = u32::from(width.bits());
    let mut consts = vec![
        BitVec::zero(width),
        BitVec::one(width),
        BitVec::ones(width),
        BitVec::wrapping_from_u64(width, u64::from(w - 1)),
        BitVec::smin(width),
    ];
    for c in constants_wide(cx, e, width)? {
        if !consts.contains(&c) {
            consts.push(c);
        }
    }
    consts.dedup();
    consts.truncate(cfg.max_consts.max(5));
    let mut leaves: Vec<WideTerm> = (0..vars.len()).map(WideTerm::Var).collect();
    leaves.extend((0..consts.len()).map(WideTerm::Const));

    let nv = vars.len();
    let fit_wide = |v: usize, raw: BitVec| -> BitVec {
        match var_known[v] {
            Some(kb) => kb.fit(&raw),
            None => raw,
        }
    };
    let mut points: Vec<Vec<BitVec>> = Vec::new();
    let mut push_wide_if_valid =
        |cand: Vec<BitVec>, pts: &mut Vec<Vec<BitVec>>| -> Result<(), Error> {
            if pts.contains(&cand) {
                return Ok(());
            }
            if let Some(a) = assumptions
                && !point_satisfies_assumptions_wide(cx, keys, &cand, a)?
            {
                return Ok(());
            }
            pts.push(cand);
            Ok(())
        };
    let specials = [
        BitVec::zero(width),
        BitVec::one(width),
        BitVec::ones(width),
        BitVec::smin(width),
        BitVec::smax(width),
        BitVec::wrapping_from_u64(width, 2),
    ];
    for s in 0..specials.len() {
        let pt: Vec<BitVec> = (0..nv)
            .map(|v| fit_wide(v, specials[(s + v) % specials.len()]))
            .collect();
        push_wide_if_valid(pt, &mut points)?;
    }
    let nlimbs = usize::from(width.bits()).div_ceil(64);
    let mut state = 0x2545_f491_4f6c_dd1du64 ^ u64::from(w);
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let want_points = specials.len() + cfg.samples;
    let max_draws = if assumptions.is_some() {
        want_points * 16 + 64
    } else {
        cfg.samples + 8
    };
    for _ in 0..max_draws {
        if points.len() >= want_points {
            break;
        }
        let pt: Vec<BitVec> = (0..nv)
            .map(|v| {
                let limbs: Vec<u64> = (0..nlimbs).map(|_| next()).collect();
                fit_wide(v, BitVec::wrapping_from_limbs(width, &limbs))
            })
            .collect();
        push_wide_if_valid(pt, &mut points)?;
    }
    if points.is_empty() {
        return Ok(Report::default());
    }
    let pcfg = prove::Config::default()
        .with_max_conflicts(cfg.conflicts)
        .with_max_propagations(cfg.propagations);
    let grammar = Grammar::from_cfg(cfg, false);
    for _restart in 0..=cfg.restarts {
        let mut target = Vec::with_capacity(points.len());
        for p in &points {
            target.push(value_at_wide(cx, e, keys, p)?);
        }
        let mut s = WideSearch {
            width,
            points: &points,
            consts: &consts,
            terms: Vec::new(),
            sizes: Vec::new(),
            values: Vec::new(),
            seen: IdMap::default(),
            by_size: Vec::new(),
        };
        let mut counterexample: Option<Vec<BitVec>> = None;
        let mut found: Option<Expr> = None;
        let mut unproved: Option<(Expr, prove::Unknown)> = None;
        let step = {
            let mut check = |k: u32, s: &WideSearch<'_>| -> Result<bool, Error> {
                let cand = s.build(cx, vars, k)?;
                if cand == e {
                    return Ok(true);
                }
                let better = match (&cfg.cost_fn, input_cost) {
                    (Some(f), Some(ic)) => expr_dag_cost(cx, cand, f)? < ic,
                    _ => match cx.dag_size(&[cand], dag)? {
                        crate::Bounded::Exact(n) => n < dag,
                        crate::Bounded::AtLeast(_) => false,
                    },
                };
                if !better {
                    return Ok(true);
                }
                match prove_equal_under(cx, e, cand, assumptions, &pcfg)? {
                    Outcome::Proved(_) => {
                        found = Some(cand);
                        Ok(false)
                    }
                    Outcome::Refuted(model) => {
                        let p: Vec<BitVec> = keys
                            .iter()
                            .map(|k| {
                                model
                                    .iter()
                                    .find(|(kk, _)| kk == k)
                                    .map(|(_, v)| *v)
                                    .unwrap_or_else(|| BitVec::zero(width))
                            })
                            .collect();
                        counterexample = Some(p);
                        Ok(false)
                    }
                    Outcome::Unknown(why) => {
                        unproved.get_or_insert((cand, why));
                        Ok(true)
                    }
                }
            };
            s.run(&leaves, &target, limit, cfg.max_terms, &grammar, &mut check)?
        };
        if let Some(f) = found {
            return Ok(Report {
                found: Some(f),
                unproved: None,
            });
        }
        match (step, counterexample) {
            (_, Some(p)) => points.push(p),
            (Step::Exhausted | Step::Candidate, None) => {
                return Ok(Report {
                    found: None,
                    unproved,
                });
            }
        }
    }
    Ok(Report::default())
}

fn point_satisfies_assumptions(
    cx: &mut Context,
    keys: &[SymbolKey],
    var_widths: &[Width],
    p: &[u64],
    assumptions: &Assumptions,
) -> Result<bool, Error> {
    if assumptions.store.seeds.is_empty() {
        return Ok(true);
    }
    let vals: Vec<(SymbolKey, BitVec)> = keys
        .iter()
        .zip(var_widths)
        .zip(p)
        .map(|((k, &w), &v)| (k.clone(), BitVec::wrapping_from_u64(w, v)))
        .collect();
    let env = FnEnv(|key: &SymbolKey, _| vals.iter().find(|(k2, _)| k2 == key).map(|(_, v)| *v));
    let roots: Vec<Expr> = assumptions.store.seeds.iter().map(|&(e, _)| e).collect();
    let Ok(res) = cx.eval(&roots, &env) else {
        return Ok(true);
    };
    Ok(assumptions
        .store
        .seeds
        .iter()
        .zip(&res)
        .all(|((_, f), v)| f.contains(v)))
}

fn point_satisfies_assumptions_wide(
    cx: &mut Context,
    keys: &[SymbolKey],
    p: &[BitVec],
    assumptions: &Assumptions,
) -> Result<bool, Error> {
    if assumptions.store.seeds.is_empty() {
        return Ok(true);
    }
    let vals: Vec<(SymbolKey, BitVec)> = keys.iter().cloned().zip(p.iter().copied()).collect();
    let env = FnEnv(|key: &SymbolKey, _| vals.iter().find(|(k2, _)| k2 == key).map(|(_, v)| *v));
    let roots: Vec<Expr> = assumptions.store.seeds.iter().map(|&(e, _)| e).collect();
    let Ok(res) = cx.eval(&roots, &env) else {
        return Ok(true);
    };
    Ok(assumptions
        .store
        .seeds
        .iter()
        .zip(&res)
        .all(|((_, f), v)| f.contains(v)))
}

fn value_at_wide(
    cx: &mut Context,
    x: Expr,
    keys: &[SymbolKey],
    p: &[BitVec],
) -> Result<BitVec, Error> {
    let env: Vec<(SymbolKey, BitVec)> = keys.iter().cloned().zip(p.iter().copied()).collect();
    Ok(cx.eval(&[x], &env[..])?[0])
}

/// `x`'s value at `p`, a value for each symbol of `keys` at its own width in `var_widths`.
fn value_at(
    cx: &mut Context,
    x: Expr,
    keys: &[SymbolKey],
    var_widths: &[Width],
    p: &[u64],
) -> Result<u64, Error> {
    let env: Vec<(SymbolKey, BitVec)> = keys
        .iter()
        .zip(var_widths)
        .zip(p)
        .map(|((k, &w), &v)| (k.clone(), BitVec::wrapping_from_u64(w, v)))
        .collect();
    Ok(cx.eval(&[x], &env[..])?[0].to_u64().unwrap_or(0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ParseOptions;

    fn synth(text: &str, w: Width) -> Option<String> {
        let mut cx = Context::new();
        let e = cx.parse(text, &ParseOptions::width(w)).unwrap();
        synthesize(&mut cx, e, &Config::default())
            .unwrap()
            .map(|s| cx.display(s).to_string())
    }

    #[test]
    fn smaller_equivalents() {
        assert_eq!(
            synth("(x ^ y) + 2 * (x & y)", Width::W32).as_deref(),
            Some("x + y")
        );
        assert_eq!(
            synth("(x | y) + (x & y) - x", Width::W64).as_deref(),
            Some("y")
        );
        // Not an MBA: shifts and a division.
        assert_eq!(
            synth("((x >>u 3) << 3) | (x & 7)", Width::W16).as_deref(),
            Some("x")
        );
        assert_eq!(
            synth("udiv(x << 2, 4) << 2", Width::W8).as_deref(),
            Some("x * 4")
        );
        // Already minimal.
        assert_eq!(synth("x + y", Width::W32), None);
    }

    /// Comparisons are candidates: a value's being zero spelled in arithmetic is the
    /// comparison, and a correction where two values meet is written with one.
    #[test]
    fn comparisons_are_candidates() {
        for (src, want) in [
            ("(x | -x) >>u 63", "zext<64>(x != 0)"),
            ("((x ^ y) | -(x ^ y)) >>u 63", "zext<64>(x != y)"),
            (
                "((~x & y) | ((~x | y) & (x - y))) >>u 63",
                "zext<64>(x <u y)",
            ),
            (
                "((x - y) ^ ((x ^ y) & ((x - y) ^ x))) >>u 63",
                "zext<64>(x <s y)",
            ),
        ] {
            assert_eq!(synth(src, Width::W64).as_deref(), Some(want), "{src}");
        }
        // Without them, no comparison.
        let mut cx = Context::new();
        let e = cx
            .parse("(x | -x) >>u 63", &ParseOptions::width(Width::W64))
            .unwrap();
        let cfg = Config::default().with_comparisons(false);
        let out = synthesize(&mut cx, e, &cfg).unwrap();
        let text = out.map(|o| cx.display(o).to_string()).unwrap_or_default();
        assert!(!text.contains("!=") && !text.contains("=="), "{text}");
    }

    /// Selects are candidates: the smaller of two values written without a branch is the
    /// select, and so is a value replaced where another is zero.
    #[test]
    fn selects_are_candidates() {
        for (src, want) in [
            ("y ^ ((x ^ y) & -zext<64>(x <u y))", "select(x <u y, x, y)"),
            ("y ^ ((x ^ y) & -zext<64>(x <s y))", "select(x <s y, x, y)"),
            (
                "(x & -zext<64>(z != 0)) | (y & (zext<64>(z != 0) - 1))",
                "select(z == 0, y, x)",
            ),
        ] {
            assert_eq!(synth(src, Width::W64).as_deref(), Some(want), "{src}");
        }
        // Without them, no select.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W64);
        let e = cx.parse("y ^ ((x ^ y) & -zext<64>(x <u y))", &o).unwrap();
        let out = synthesize(&mut cx, e, &Config::default().with_selects(false)).unwrap();
        let text = out.map(|o| cx.display(o).to_string()).unwrap_or_default();
        assert!(!text.contains("select"), "{text}");
    }

    /// A sum with a correction where a value is zero, and a value with a flag in bits it has
    /// clear, under noise the engine leaves: each is two terms of the enumeration joined, of
    /// more nodes together than the enumeration reaches.
    #[test]
    fn two_terms_make_an_answer_beyond_the_enumeration() {
        for (src, want) in [
            (
                "x1 - 2 - zext<64>((x0 == 0) | (x1 == 0))",
                "x1 - 2 - zext<64>(x0 << x1 == x0)",
            ),
            (
                "(x & 0xffffff00) | zext<64>((x & ~1) == 2)",
                "(x & 0xffffff00) + zext<64>(x >>u 1 == 1)",
            ),
        ] {
            let noisy = format!("(({src}) ^ (y & ~y)) + (y - y)");
            assert_eq!(synth(&noisy, Width::W64).as_deref(), Some(want), "{src}");
        }
    }

    /// A slice extended back is a mask, whose constant the target does not mention.
    #[test]
    fn a_slice_is_its_mask() {
        for (src, want) in [
            ("zext<64>(trunc<8>(x:64 ^ y) ^ trunc<8>(y))", "x & 255"),
            (
                "zext<64>(trunc<8>(x:64)) + zext<64>(trunc<8>(~x))",
                "255:64",
            ),
            (
                "zext<64>(extract<8, 8>(x:64 ^ y) ^ extract<8, 8>(y)) << 8",
                "x & 65280",
            ),
        ] {
            assert_eq!(synth(src, Width::W64).as_deref(), Some(want), "{src}");
        }
    }

    #[test]
    fn a_rare_difference_is_found_and_nothing_wrong_is_returned() {
        // Equal to x except at one input, which sampling misses: the prover's counterexample
        // restarts the search, and nothing smaller is equal; no proof was left undecided.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W32);
        let e = cx.parse("select(x == 0x12345678, 1, x)", &o).unwrap();
        let r = synthesize_report(&mut cx, e, &Config::default()).unwrap();
        assert!(r.found.is_none() && r.unproved.is_none(), "{r:?}");
    }

    #[test]
    fn a_proof_past_the_budget_leaves_its_candidate_unproved() {
        // 0, by a product's factor shifted either way: the proof takes SAT work.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W8);
        let e = cx.parse("((x << z) * y) ^ ((x * y) << z)", &o).unwrap();
        let zero = cx.zero(Width::W8).unwrap();
        let r = synthesize_report(&mut cx, e, &Config::default()).unwrap();
        assert_eq!(r.found, Some(zero));
        for cfg in [
            Config::default().with_conflicts(1),
            Config::default().with_propagations(100),
        ] {
            let r = synthesize_report(&mut cx, e, &cfg).unwrap();
            assert_eq!(r.found, None);
            let Some((c, why)) = r.unproved else {
                panic!("{r:?}")
            };
            assert!(c == zero && why.is_budget(), "{why}");
        }
    }

    #[test]
    fn extended_rotations_and_bitops_synthesize() {
        let ext = Config::extended();
        // `(x << 5) | (x >>u 27)` -> `rotl(x, 5)` at 32 bits.
        let mut cx = Context::new();
        let e = cx
            .parse("(x << 5) | (x >>u 27)", &ParseOptions::width(Width::W32))
            .unwrap();
        assert_eq!(synthesize(&mut cx, e, &Config::default()).unwrap(), None);
        let s = synthesize(&mut cx, e, &ext).unwrap().unwrap();
        assert_eq!(cx.display(s).to_string(), "rotl(x, 5)");

        // Byte-swap masks -> `bswap(x)` at 16 and 32 bits.
        let mut cx = Context::new();
        let e16 = cx
            .parse("(x << 8) | (x >>u 8)", &ParseOptions::width(Width::W16))
            .unwrap();
        let s16 = synthesize(&mut cx, e16, &ext).unwrap().unwrap();
        assert_eq!(cx.display(s16).to_string(), "bswap(x)");

        let mut cx = Context::new();
        let e32 = cx
            .parse(
                "((x & 0xff) << 24) | ((x & 0xff00) << 8) | ((x >>u 8) & 0xff00) | (x >>u 24)",
                &ParseOptions::width(Width::W32),
            )
            .unwrap();
        let s32 = synthesize(&mut cx, e32, &ext).unwrap().unwrap();
        assert_eq!(cx.display(s32).to_string(), "bswap(x)");

        // Non-byte-multiple width (e.g. W7) skips `bswap` cleanly without error and synthesizes
        // `bitrev` / rotations.
        let mut cx = Context::new();
        let w7 = Width::new(7).unwrap();
        let e7 = cx
            .parse("(x << 3) | (x >>u 4)", &ParseOptions::width(w7))
            .unwrap();
        let s7 = synthesize(&mut cx, e7, &ext).unwrap().unwrap();
        assert_eq!(cx.display(s7).to_string(), "rotl(x, 3)");

        // SWAR 8-bit popcount -> `popcnt(x)`.
        let mut cx = Context::new();
        let swar8 = cx
            .parse(
                "((((x - ((x >>u 1) & 0x55)) & 0x33) + (((x - ((x >>u 1) & 0x55)) >>u 2) & 0x33)) \
                 + ((((x - ((x >>u 1) & 0x55)) & 0x33) + (((x - ((x >>u 1) & 0x55)) >>u 2) & 0x33)) >>u 4)) & 0x0f",
                &ParseOptions::width(Width::W8),
            )
            .unwrap();
        let sp = synthesize(&mut cx, swar8, &ext).unwrap().unwrap();
        assert_eq!(cx.display(sp).to_string(), "popcnt(x)");

        // `select(x == 0, 32, 31 - clz(x & -x))` -> `ctz(x)` at 32 bits.
        let mut cx = Context::new();
        let ectz = cx
            .parse(
                "select(x == 0, 32, 31 - clz(x & -x))",
                &ParseOptions::width(Width::W32),
            )
            .unwrap();
        let sctz = synthesize(&mut cx, ectz, &ext).unwrap().unwrap();
        assert_eq!(cx.display(sctz).to_string(), "ctz(x)");
    }

    #[test]
    fn wide_128_and_256_bit_expressions_synthesize() {
        for w in [Width::W128, Width::W256] {
            let o = ParseOptions::width(w);
            let mut cx = Context::new();
            let e = cx.parse("(x ^ y) + 2 * (x & y)", &o).unwrap();
            let s = synthesize(&mut cx, e, &Config::default()).unwrap().unwrap();
            assert_eq!(cx.display(s).to_string(), "x + y", "{w:?}");

            let e2 = cx.parse("(x | y) + (x & y) - x", &o).unwrap();
            let s2 = synthesize(&mut cx, e2, &Config::default())
                .unwrap()
                .unwrap();
            assert_eq!(cx.display(s2).to_string(), "y", "{w:?}");
        }

        // Wide rotation at 128 bits with `Config::extended()`.
        let mut cx = Context::new();
        let e128 = cx
            .parse("(x << 19) | (x >>u 109)", &ParseOptions::width(Width::W128))
            .unwrap();
        let s128 = synthesize(&mut cx, e128, &Config::extended())
            .unwrap()
            .unwrap();
        assert_eq!(cx.display(s128).to_string(), "rotl(x, 19)");

        // Counterexample-guided refinement above 64 bits: an expression that differs only when the
        // upper limb is a specific constant is refuted by the prover's full-width model and never
        // mis-synthesized.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W128);
        let rare = cx
            .parse("select(x == (0x123456789abcdef0 << 64), 1, x)", &o)
            .unwrap();
        let r = synthesize_report(&mut cx, rare, &Config::default()).unwrap();
        assert!(r.found.is_none() && r.unproved.is_none(), "{r:?}");
    }
}
