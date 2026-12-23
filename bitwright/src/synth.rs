//! Synthesis: search for a cheaper expression equal to a given one, over its variables and constants,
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

use crate::prove::{self, Outcome, Question};
use crate::{
    Assumptions, BinOp, BitVec, CmpOp, Context, Error, Expr, FnEnv, SymbolKey, UnOp, View, Width,
};
use hashbrown::HashTable;

mod typed;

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
    /// Estimates bit-level work. Binary arithmetic and logic scale with width, shifts with
    /// barrel-shifter size, products and divisions quadratically. Other nodes cost one.
    /// This is a relative heuristic, independent of any particular processor.
    pub fn bit_work() -> Self {
        Self::new(|op, width| {
            let bin = match op {
                SynthOp::Bin(b) => Some(b),
                _ => None,
            };
            crate::cost::bit_work(bin, width)
        })
    }

    /// Sums the cost once per distinct node, saturating at `u64::MAX`.
    pub fn dag_cost(&self, cx: &mut Context, root: Expr) -> Result<u64, Error> {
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
            total = total.saturating_add(self.eval(op, w));
        }
        Ok(total)
    }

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
    /// Largest enumerated tree, in nodes. The single-width search also tries pairs of trees.
    pub max_size: u8,
    /// Most distinct behaviors kept. Each sample takes one word per 64 bits of a term.
    /// Wide and mixed searches also limit retained sample values to 128 MiB and try
    /// at most `32 * max_terms` term constructions per round before pair lookup.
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
    /// Maximum number of constants in the synthesis leaf pool (default `16`, minimum `5`).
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
    /// Enumerate casts and concatenations inside candidates at widths drawn from the
    /// expression. Also used automatically for mixed inputs spanning more than 64 bits.
    /// In this mode a comparison produces one bit and an explicit cast costs one tree node.
    /// Besides input and output widths, consider up to 12 other widths (including full
    /// products and carry bits) and 32 explicit nonzero slice offsets from the input.
    pub mixed_widths: bool,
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
            .field("mixed_widths", &self.mixed_widths)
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
            mixed_widths: false,
            cost_fn: None,
            allowed_un: None,
            allowed_bin: None,
        }
    }
}

impl Config {
    /// Search across intermediate widths and require strictly lower [bit work](CostFn::bit_work)
    /// on the result DAG. A narrower multiply can save work even when it needs extra casts.
    ///
    /// ```
    /// use bitwright::{Context, ParseOptions, Width};
    /// use bitwright::synth::{Config, CostFn, synthesize};
    /// let mut cx = Context::new();
    /// let opts = ParseOptions::width(Width::W64);
    /// let e = cx.parse("sext<64>(x:8) * sext<64>(y:8)", &opts)?;
    /// let out = synthesize(&mut cx, e, &Config::default().with_bit_work())?.unwrap();
    /// assert_eq!(CostFn::bit_work().dag_cost(&mut cx, out)?, 261);
    /// # Ok::<(), bitwright::Error>(())
    /// ```
    #[must_use]
    pub fn with_bit_work(mut self) -> Self {
        self.mixed_widths = true;
        self.cost_fn = Some(CostFn::bit_work());
        self
    }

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
    with_mixed_widths: mixed_widths: bool,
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
            comparisons: cfg.comparisons,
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
    fn new(width: Width) -> Self {
        let w = u32::from(width.bits());
        debug_assert!(w <= 64);
        Self {
            w,
            mask: u64::MAX >> (64 - w),
        }
    }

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
            BinOp::Pdep | BinOp::Pext => {
                crate::value::narrow::bin(op, self.w as u16, u128::from(a), u128::from(b)) as u64
            }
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
    seen: HashTable<(u64, u32)>,
    by_size: Vec<Vec<u32>>,
    scratch: Vec<u64>,
    /// Additional root matches to check under a custom objective.
    retries: usize,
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
        if let Some(&(_, k)) = self
            .seen
            .find(h, |&(key, k)| key == h && self.row(k) == self.scratch)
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
        self.seen.insert_unique(h, (h, k), |&(key, _)| key);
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
                    let h = hash(&row);
                    let Some(&(_, c)) = self
                        .seen
                        .find(h, |&(key, k)| key == h && self.row(k) == row)
                    else {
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
        let mut offer = |s: &mut Search<'_>, term, size| -> Result<bool, Error> {
            let k = s.add_scratch(term, size);
            if s.scratch != target {
                return Ok(false);
            }
            if let Some(k) = k {
                return Ok(!refuted(k, s)?);
            }
            // A costlier operator may already represent this row. Check the
            // alternative as a root, without changing any existing subtrees.
            if s.retries == 0 {
                return Ok(false);
            }
            s.retries -= 1;
            let k = s.terms.len() as u32;
            s.terms.push(term);
            let stop = !refuted(k, s)?;
            s.terms.pop();
            Ok(stop)
        };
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
            if offer(self, l, 1)? {
                return Ok(Step::Candidate);
            }
            if self.terms.len() >= max_terms {
                return Ok(Step::Exhausted);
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
                    if offer(self, Term::Un(op, a), size)? {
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
                    if op.is_commutative() && i > j {
                        continue;
                    }
                    for &a in &left {
                        let ba = a as usize * n;
                        for &b in &right {
                            if op.is_commutative() && i == j && b < a {
                                continue;
                            }
                            let bb = b as usize * n;
                            for p in 0..n {
                                self.scratch[p] =
                                    self.lanes.bin(op, self.values[ba + p], self.values[bb + p]);
                            }
                            if offer(self, Term::Bin(op, a, b), size)? {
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
                            if offer(self, Term::Cmp(op, a, b), size)? {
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
                                if offer(self, Term::Sel(c, a, b), size)? {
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
    /// A proved equivalent with lower DAG cost, if one was found.
    pub found: Option<Expr>,
    /// The candidate that behaves like the target at every sample point but whose proof was
    /// not decided, with why: one left by [`prove::Unknown::Budget`] may be proved with a
    /// larger [`Config::conflicts`] or [`Config::propagations`].
    pub unproved: Option<(Expr, prove::Unknown)>,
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
/// limits. Supports widths `1..=512`, including mixed-width inputs and 1-bit predicates.
/// [`Config::mixed_widths`] enables intermediate casts. [`synthesize_report`] also names any
/// candidate left unproved.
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
    if cfg.max_terms == 0 || cfg.max_size == 0 {
        return nothing;
    }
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
        Some(f) => Some(f.dag_cost(cx, e)?),
        None => None,
    };
    if limit == 0 {
        return nothing;
    }
    let predicate_mode = width == Width::W1 && max_var_w > 1;
    let work_width = if predicate_mode {
        Width::new(max_var_w).unwrap_or(width)
    } else {
        width
    };
    let mixed = cfg.mixed_widths
        || ((w > 64 || max_var_w > 64) && var_widths.iter().any(|&sw| sw != width));
    let grammar = Grammar::from_cfg(cfg, predicate_mode);
    let mut leaves = Vec::new();
    let plan = if mixed || w > 64 {
        Some(typed::Plan::new(
            cx,
            e,
            width,
            &var_widths,
            mixed,
            cfg,
            &grammar,
        )?)
    } else {
        leaves = narrow_leaves(cx, e, &vars, &var_widths, work_width, predicate_mode, cfg)?;
        None
    };

    // Both enumerators use the same typed points, acceptance test and proof loop.
    let mut points = sample_points(
        cx,
        &keys,
        &var_widths,
        &var_known,
        work_width,
        assumptions,
        cfg,
    )?;
    if points.is_empty() {
        return nothing;
    }
    let mut pcfg = prove::Config::default()
        .with_max_conflicts(cfg.conflicts)
        .with_max_propagations(cfg.propagations);
    if mixed {
        // A wide result can still depend on just two bytes. Try the prover's
        // bounded word evaluator before asking SAT to rediscover product bounds.
        pcfg = pcfg.with_early_enumeration_bits(16);
    }
    for _ in 0..=cfg.restarts {
        let target = points
            .iter()
            .map(|p| value_at(cx, e, &keys, p))
            .collect::<Result<Vec<_>, _>>()?;
        let mut counterexample = None;
        let mut report = Report::default();
        // Return false to stop this round. A sample match alone is never sufficient.
        let mut check = |cx: &mut Context, cand: Expr| -> Result<bool, Error> {
            if cand == e {
                return Ok(true);
            }
            let better = match (&cfg.cost_fn, input_cost) {
                (Some(f), Some(ic)) => f.dag_cost(cx, cand)? < ic,
                _ => matches!(cx.dag_size(&[cand], dag)?, crate::Bounded::Exact(n) if n < dag),
            };
            if !better {
                return Ok(true);
            }
            match prove_equal_under(cx, e, cand, assumptions, &pcfg)? {
                Outcome::Proved(_) => report.found = Some(cand),
                Outcome::Refuted(model) => {
                    let p: Vec<_> = keys
                        .iter()
                        .zip(&var_widths)
                        .enumerate()
                        .map(|(i, (k, &sw))| {
                            model
                                .iter()
                                .find(|(kk, _)| kk == k)
                                .map(|(_, v)| *v)
                                .unwrap_or_else(|| fit(var_known[i], BitVec::zero(sw)))
                        })
                        .collect();
                    counterexample = Some(p);
                }
                Outcome::Unknown(why) => {
                    report.unproved = Some((cand, why));
                }
            }
            Ok(false)
        };
        if let Some(plan) = &plan {
            plan.run(&points, &target, limit, cfg, &grammar, &mut |s, term| {
                let cand = s.build(cx, &vars, term)?;
                check(cx, cand)
            })?;
        } else {
            // The common case uses a single native word for every sample operation.
            let words: Vec<Vec<u64>> = points
                .iter()
                .map(|p| p.iter().map(|v| v.limbs()[0]).collect())
                .collect();
            let wanted: Vec<_> = target.iter().map(|v| v.limbs()[0]).collect();
            let mut s = Search {
                lanes: Lanes::new(work_width),
                points: &words,
                var_widths: &var_widths,
                terms: Vec::new(),
                sizes: Vec::new(),
                values: Vec::new(),
                seen: HashTable::new(),
                by_size: Vec::new(),
                scratch: Vec::new(),
                retries: if cfg.cost_fn.is_some() { MAX_PAIRS } else { 0 },
            };
            s.run(
                &leaves,
                &wanted,
                limit,
                cfg.max_terms,
                &grammar,
                &mut |k, s| {
                    let cand = if predicate_mode {
                        s.build_cond(cx, &vars, work_width, k)?
                    } else {
                        s.build(cx, &vars, work_width, k)?
                    };
                    check(cx, cand)
                },
            )?;
        }
        let Some(p) = counterexample else {
            return Ok(report);
        };
        if points.contains(&p) {
            break;
        }
        points.push(p);
    }
    nothing
}

fn narrow_leaves(
    cx: &mut Context,
    e: Expr,
    vars: &[Expr],
    var_widths: &[Width],
    work_width: Width,
    predicate_mode: bool,
    cfg: &Config,
) -> Result<Vec<Term>, Error> {
    let Lanes { w: work_w, mask } = Lanes::new(work_width);
    let mut leaves: Vec<Term> = Vec::new();
    // Collect any explicit extract offsets from wider symbols in `e`.
    let mut extra_extracts: Vec<(usize, u16)> = Vec::new();
    if var_widths.iter().any(|&w| w != work_width) {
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
    Ok(leaves)
}

fn fit(known: Option<crate::KnownBits>, raw: BitVec) -> BitVec {
    known.map_or(raw, |kb| kb.fit(&raw))
}

fn sample_points(
    cx: &mut Context,
    keys: &[SymbolKey],
    widths: &[Width],
    known: &[Option<crate::KnownBits>],
    work_width: Width,
    assumptions: Option<&Assumptions>,
    cfg: &Config,
) -> Result<Vec<Vec<BitVec>>, Error> {
    let mut points = Vec::new();
    let mut state = 0x2545_f491_4f6c_dd1du64 ^ u64::from(work_width.bits());
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let want = cfg.samples.saturating_add(6);
    let draws = if assumptions.is_some() {
        want.saturating_mul(16).saturating_add(64)
    } else {
        cfg.samples.saturating_add(8)
    };
    for s in 0..draws.saturating_add(6) {
        let p: Vec<_> = widths
            .iter()
            .enumerate()
            .map(|(i, &w)| {
                let raw = if s < 6 {
                    match (s + i) % 6 {
                        0 => BitVec::zero(w),
                        1 => BitVec::one(w),
                        2 => BitVec::ones(w),
                        3 => BitVec::smin(w),
                        4 => BitVec::smax(w),
                        _ => BitVec::wrapping_from_u64(w, 2),
                    }
                } else {
                    let mut limbs = [0; crate::value::wide::MAX_LIMBS];
                    for limb in &mut limbs[..usize::from(w.bits()).div_ceil(64)] {
                        *limb = next();
                    }
                    BitVec::wrapping_from_limbs(w, &limbs)
                };
                fit(known[i], raw)
            })
            .collect();
        if points.contains(&p) {
            continue;
        }
        if let Some(a) = assumptions
            && !point_satisfies_assumptions(cx, keys, &p, a)?
        {
            continue;
        }
        points.push(p);
        if points.len() >= want {
            break;
        }
    }
    Ok(points)
}

fn point_satisfies_assumptions(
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

fn value_at(cx: &mut Context, x: Expr, keys: &[SymbolKey], p: &[BitVec]) -> Result<BitVec, Error> {
    let env: Vec<(SymbolKey, BitVec)> = keys.iter().cloned().zip(p.iter().copied()).collect();
    Ok(cx.eval(&[x], &env[..])?[0])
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
    fn shifted_products_are_proved_with_a_small_search_budget() {
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W8);
        let e = cx.parse("((x << z) * y) ^ ((x * y) << z)", &o).unwrap();
        let zero = cx.zero(Width::W8).unwrap();
        for mixed in [false, true] {
            let config = Config::default()
                .with_mixed_widths(mixed)
                .with_conflicts(1)
                .with_propagations(100);
            let r = synthesize_report(&mut cx, e, &config).unwrap();
            assert_eq!(r.found, Some(zero));
            assert!(r.unproved.is_none());
        }
    }

    #[test]
    fn a_proof_past_the_budget_leaves_its_candidate_unproved() {
        // The right count differs only when both shifts already give zero.
        // Proving this extra condition still takes SAT work.
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::W8);
        let e = cx
            .parse("((x << z) * y) ^ ((x * y) << (z | (z >>u 3)))", &o)
            .unwrap();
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
