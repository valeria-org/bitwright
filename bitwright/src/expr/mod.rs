//! The hash-consed expression arena.
//!
//! A [`Context`] owns every node it creates. Nodes are immutable and appended in creation
//! order, and every child index is lower than its parent's, so ascending index order is a
//! topological order. Structurally equal expressions are the same node ("equal handle implies
//! equal value"; the converse does not hold). Every node is in canonical form (see
//! `build.rs` and `docs/design.md` §4.3).

mod build;
pub(crate) use build::count_mod;
pub use build::traps;
mod eval;
pub(crate) mod field;
mod fp;
mod node;
mod symbols;
#[cfg(test)]
mod tests;

use core::cmp::Ordering;
use core::fmt;
use core::num::NonZeroU32;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering as AtomicOrdering};

use hashbrown::HashTable;

use crate::error::Error;
use crate::hash::{IdMap, combine};
use crate::ops::{BinOp, CmpOp, UnOp};
use crate::value::wide::nlimbs;
use crate::{BitVec, Width};

pub use eval::{ArrayModel, ConcreteArray, Env, FnEnv, Model, Substitution};
pub(crate) use node::{AUX_POOLED, ExtCallKey, Node, OpCode};
pub(crate) use symbols::{ArrSymEntry, ArrSymbolTable, SymEntry, SymbolTable};
pub use symbols::{ArraySymbolId, SymbolId, SymbolKey};

/// Whether 1-bit conditions `x` and `y` are exact logical complements (`~`, `==`/`!=`, `<`/`>=`).
pub(crate) fn complementary_conds(cx: &Context, x: u32, y: u32) -> bool {
    let (nx, ny) = (cx.node(x), cx.node(y));
    if (nx.op == OpCode::Not && nx.a == y) || (ny.op == OpCode::Not && ny.a == x) {
        return true;
    }
    match (nx.op, ny.op) {
        (OpCode::Eq, OpCode::Ne) | (OpCode::Ne, OpCode::Eq) => {
            (nx.a == ny.a && nx.b == ny.b) || (nx.a == ny.b && nx.b == ny.a)
        }
        (OpCode::Ult, OpCode::Ule)
        | (OpCode::Ule, OpCode::Ult)
        | (OpCode::Slt, OpCode::Sle)
        | (OpCode::Sle, OpCode::Slt) => nx.a == ny.b && nx.b == ny.a,
        _ => false,
    }
}

/// A state of a context to come back to ([`Context::checkpoint`], [`Context::rollback`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Checkpoint {
    tag: NonZeroU32,
    nodes: u32,
    wide: usize,
    symbols: u32,
    arr_symbols: u32,
}

impl Checkpoint {
    /// The number of nodes the context held: a handle with a lower
    /// [`index`](Expr::index) is from before the checkpoint.
    pub fn nodes(&self) -> u32 {
        self.nodes
    }
}

/// A handle to an expression node.
///
/// A handle is valid only in the context, and the context generation, that created it. Using it
/// anywhere else is detected (best effort) and reported as [`Error::ForeignExpr`] or
/// [`Error::StaleExpr`]; it never silently refers to another node.
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct Expr {
    index: u32,
    tag: NonZeroU32,
}

impl Expr {
    /// The node's index. Indices are dense from 0 in creation order, and children always have
    /// lower indices than their parents. Useful as a key for caller-side dense tables.
    #[inline]
    pub fn index(self) -> u32 {
        self.index
    }

    /// The handle as one integer, never 0, for hosts that keep handles outside Rust (the C and
    /// Python bindings). [`Expr::from_bits`] reads it back.
    #[inline]
    pub fn to_bits(self) -> u64 {
        u64::from(self.tag.get()) << 32 | u64::from(self.index)
    }

    /// The handle [`Expr::to_bits`] gave, or `None` for 0. Any other integer reads as a handle:
    /// a context rejects one it did not create ([`Error::ForeignExpr`] or
    /// [`Error::StaleExpr`]), like any other foreign handle.
    #[inline]
    pub fn from_bits(bits: u64) -> Option<Expr> {
        Some(Expr {
            index: bits as u32,
            tag: NonZeroU32::new((bits >> 32) as u32)?,
        })
    }
}

impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "e{}", self.index)
    }
}

/// A handle to an array-sorted expression node (`(Array (_ BitVec I) (_ BitVec E))`).
///
/// Distinct from [`Expr`] so bit-vector operations cannot be accidentally applied to arrays.
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct ArrayExpr {
    index: u32,
    tag: NonZeroU32,
}

impl ArrayExpr {
    /// The node's arena index.
    #[inline]
    pub fn index(self) -> u32 {
        self.index
    }

    /// The handle as one integer, never 0. [`ArrayExpr::from_bits`] reads it back.
    #[inline]
    pub fn to_bits(self) -> u64 {
        u64::from(self.tag.get()) << 32 | u64::from(self.index)
    }

    /// The handle [`ArrayExpr::to_bits`] gave, or `None` for 0.
    #[inline]
    pub fn from_bits(bits: u64) -> Option<ArrayExpr> {
        Some(ArrayExpr {
            index: bits as u32,
            tag: NonZeroU32::new((bits >> 32) as u32)?,
        })
    }
}

impl fmt::Debug for ArrayExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "a{}", self.index)
    }
}

/// Configuration of a [`Context`].
#[derive(Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub struct ContextConfig {
    /// The maximum number of nodes. Building past it fails with [`Error::ArenaFull`].
    pub max_nodes: u32,
    /// Seed for the interning table's layout. It never changes any result.
    pub hash_seed: u64,
    /// Per-query fact work. Each unit allows one transfer and up to 128 DAG
    /// traversal steps. Public base queries treat zero as a one-unit limit so retries advance.
    pub fact_work: u32,
}

impl Default for ContextConfig {
    fn default() -> Self {
        ContextConfig {
            max_nodes: 1 << 24,
            hash_seed: 0,
            fact_work: 1 << 20,
        }
    }
}

impl ContextConfig {
    /// Sets [`max_nodes`](Self::max_nodes).
    pub fn with_max_nodes(mut self, n: u32) -> Self {
        self.max_nodes = n;
        self
    }

    /// Sets [`fact_work`](Self::fact_work).
    pub fn with_fact_work(mut self, n: u32) -> Self {
        self.fact_work = n;
        self
    }

    /// Sets [`hash_seed`](Self::hash_seed).
    pub fn with_hash_seed(mut self, seed: u64) -> Self {
        self.hash_seed = seed;
        self
    }
}

/// Nodes created by the caller's own builder calls versus nodes created by bitwright itself
/// (simplification, search). Lets a host retry maintenance only after enough *input* growth.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
#[non_exhaustive]
pub struct ArenaCounters {
    /// New nodes created through the public builder.
    pub caller_nodes: u64,
    /// New nodes created by the library's own transformations.
    pub engine_nodes: u64,
}

/// A position in the caller-growth counter; see [`Context::caller_growth_since`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Mark {
    tag: NonZeroU32,
    caller_nodes: u64,
}

/// A size that may have been cut off at a bound.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Bounded {
    /// The exact value.
    Exact(u32),
    /// The walk stopped at the bound; the value is at least this.
    AtLeast(u32),
}

/// A read-only view of one node.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[non_exhaustive]
pub enum View {
    /// A constant.
    Const(BitVec),
    /// A symbol.
    Sym(SymbolId),
    /// A unary operator.
    Un(UnOp, Expr),
    /// A binary operator.
    Bin(BinOp, Expr, Expr),
    /// A comparison (1-bit result).
    Cmp(CmpOp, Expr, Expr),
    /// Zero extension to the node's width.
    Zext(Expr),
    /// Sign extension to the node's width.
    Sext(Expr),
    /// Bits `[lo, lo + W)` of `src`, where `W` is the node's width.
    Extract {
        /// First extracted bit.
        lo: u16,
        /// The operand.
        src: Expr,
    },
    /// `hi` in the high bits and `lo` in the low bits.
    Concat {
        /// The high part.
        hi: Expr,
        /// The low part.
        lo: Expr,
    },
    /// `cond ? then : els` with a 1-bit condition.
    Select {
        /// The condition.
        cond: Expr,
        /// The value when the condition is 1.
        then: Expr,
        /// The value when the condition is 0.
        els: Expr,
    },
    /// A floating-point operation (see [`fp`](crate::fp)).
    Fp {
        /// The operation.
        op: crate::fp::FpOp,
        /// The format of its floating-point operands (for a conversion from an integer, of
        /// its result).
        format: crate::fp::FpFormat,
        /// The operands.
        args: crate::fp::FpArgs,
    },
    /// Output `output` of an extension call (see [`ext`](crate::ext)).
    Ext {
        /// The operation, in the context's registry.
        op: crate::ext::ExtId,
        /// Which output.
        output: u8,
        /// The arguments.
        args: crate::ext::ExtArgs,
    },
    /// An array symbol.
    ArraySym(ArraySymbolId),
    /// A constant array returning `value` at every index of width `index_width`.
    ArrayConst {
        /// Index bit-vector width.
        index_width: Width,
        /// The constant element value.
        value: Expr,
    },
    /// Functional array update `store(base, index, value)`.
    ArrayStore {
        /// The base array.
        base: ArrayExpr,
        /// The written index.
        index: Expr,
        /// The written element value.
        value: Expr,
    },
    /// Conditional array selection `cond ? then : els`.
    ArrayIte {
        /// 1-bit condition.
        cond: Expr,
        /// Array when `cond` is 1.
        then: ArrayExpr,
        /// Array when `cond` is 0.
        els: ArrayExpr,
    },
    /// Array read `select(array, index)` (bit-vector result).
    ArraySelect {
        /// The array being read.
        array: ArrayExpr,
        /// The index.
        index: Expr,
    },
    /// Extensional array equality `a == b` (1-bit result).
    ArrayEq(ArrayExpr, ArrayExpr),
}

#[derive(Copy, Clone, Debug)]
pub(crate) struct Meta {
    pub(crate) shash: u64,
    pub(crate) height: u32,
    pub(crate) tree: u32,
    pub(crate) ops: u128,
}

/// Generation-stamped marks, reused across traversals without clearing.
#[derive(Clone, Debug, Default)]
pub(crate) struct Marks {
    stamp: Vec<u32>,
    cur: u32,
}

impl Marks {
    pub(crate) fn begin(&mut self, len: usize) {
        if self.stamp.len() < len {
            self.stamp.resize(len, 0);
        }
        self.cur = self.cur.wrapping_add(1);
        if self.cur == 0 {
            self.stamp.fill(0);
            self.cur = 1;
        }
    }

    /// Marks `i`; returns whether it was already marked.
    #[inline]
    pub(crate) fn test_and_set(&mut self, i: u32) -> bool {
        let s = &mut self.stamp[i as usize];
        let was = *s == self.cur;
        *s = self.cur;
        was
    }
}

/// Supplies handle tags to new and cleared contexts, and distinct cache identities to forks.
/// A tag can repeat after the 32-bit counter wraps.
static TAGS: AtomicU32 = AtomicU32::new(0);

// Forks initially share their declarations. Every subsequent change identifies a distinct
// declaration state even when sibling contexts make the same number of changes.
static NEXT_DECLARATION_REVISION: AtomicU64 = AtomicU64::new(1);

fn fresh_tag() -> NonZeroU32 {
    loop {
        let t = TAGS.fetch_add(1, AtomicOrdering::Relaxed).wrapping_add(1);
        if let Some(nz) = NonZeroU32::new(t) {
            return nz;
        }
    }
}

/// How many earlier tags of a context are remembered to report `StaleExpr` (older ones are
/// reported as `ForeignExpr`; both are rejected).
const RETIRED: usize = 8;

/// A hash-consed expression arena.
///
/// A context owns every node it creates. Nodes are immutable and appended in creation order,
/// and every child index is lower than its parent's, so ascending index order is a topological
/// order. Structurally equal expressions are the same node ("equal handle implies equal
/// value"; the converse does not hold). Every node is in canonical form: constants are folded,
/// commutative operands are ordered (constants last) independently of construction order, and
/// a fixed set of O(1) identities and cast collapses is applied (see `docs/design.md` §4.3).
///
/// ```
/// use bitwright::{Context, Width};
/// let mut cx = Context::new();
/// let x = cx.symbol("x", Width::W32)?;
/// let one = cx.one(Width::W32)?;
/// let a = cx.add(one, x)?;
/// let b = cx.add(x, one)?;
/// assert_eq!(a, b);
/// let z = cx.xor(a, b)?;
/// assert_eq!(cx.as_const(z)?.map(|v| v.is_zero()), Some(true));
/// # Ok::<(), bitwright::Error>(())
/// ```
pub struct Context {
    pub(crate) nodes: Vec<Node>,
    pub(crate) meta: Vec<Meta>,
    interner: HashTable<u32>,
    pub(crate) wide_consts: Vec<u64>,
    pub(crate) symbols: SymbolTable,
    pub(crate) arr_symbols: ArrSymbolTable,
    // An array conditional has three children and no inline index width.
    array_ite_widths: IdMap<u32, Width>,
    config: ContextConfig,
    generation: u32,
    // Forks share expression handles but have independent node storage.
    arena_revision: (NonZeroU32, u64),
    pub(crate) declaration_revision: u64,
    tag: NonZeroU32,
    retired: [u32; RETIRED],
    counters: ArenaCounters,
    engine_mode: bool,
    /// Nodes the engine may still create in engine mode (its call's remaining `new_nodes`
    /// budget), if limited; see [`Context::as_engine_limited`].
    engine_allowance: Option<u64>,
    /// Set when the engine allowance refused a node.
    engine_refused: bool,
    pub(crate) marks: Marks,
    dag_cache: IdMap<u32, u32>,
    /// The last evaluation's immutable schedule and reusable reachable-node registers.
    eval_plan: Option<Box<eval::Plan>>,
    pub(crate) facts: crate::facts::FactCache,
    pub(crate) memo: crate::engine::Memo,
    /// What a store of results tells the engine's run in progress, and what the run reports
    /// back to it (see `engine::Remembered`).
    pub(crate) sweep: crate::engine::SweepNotes,
    #[cfg(feature = "eqsat")]
    pub(crate) eqsat_memo: crate::eqsat::Memo,
    /// The extension operations this context can build.
    pub(crate) registry: Option<std::sync::Arc<crate::ext::Registry>>,
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("nodes", &self.nodes.len())
            .field("symbols", &self.symbols.entries.len())
            .field("generation", &self.generation)
            .finish_non_exhaustive()
    }
}

impl Default for Context {
    fn default() -> Self {
        Self::new()
    }
}

impl Context {
    // fork a pre-lowered context for independent proofs.
    /// An independent copy that accepts every expression already built in
    /// this context.
    ///
    /// The immutable evaluation schedule is a cache and is rebuilt on
    /// demand. Expressions built after the fork belong only to the context
    /// that built them and must not cross between the two.
    pub fn fork(&self) -> Self {
        Context {
            nodes: self.nodes.clone(),
            meta: self.meta.clone(),
            interner: self.interner.clone(),
            wide_consts: self.wide_consts.clone(),
            symbols: self.symbols.clone(),
            arr_symbols: self.arr_symbols.clone(),
            array_ite_widths: self.array_ite_widths.clone(),
            config: self.config.clone(),
            generation: self.generation,
            arena_revision: (fresh_tag(), 0),
            declaration_revision: self.declaration_revision,
            tag: self.tag,
            retired: self.retired,
            counters: self.counters,
            engine_mode: self.engine_mode,
            engine_allowance: self.engine_allowance,
            engine_refused: self.engine_refused,
            marks: self.marks.clone(),
            dag_cache: self.dag_cache.clone(),
            eval_plan: None,
            facts: self.facts.clone(),
            memo: self.memo.clone(),
            sweep: Default::default(),
            #[cfg(feature = "eqsat")]
            eqsat_memo: self.eqsat_memo.clone(),
            registry: self.registry.clone(),
        }
    }

    /// An empty context with the default configuration. Allocates nothing until the first node.
    pub fn new() -> Self {
        Self::with_config(ContextConfig::default())
    }

    /// An empty context.
    pub fn with_config(config: ContextConfig) -> Self {
        let tag = fresh_tag();
        Context {
            nodes: Vec::new(),
            meta: Vec::new(),
            interner: HashTable::new(),
            wide_consts: Vec::new(),
            symbols: SymbolTable::default(),
            arr_symbols: ArrSymbolTable::default(),
            array_ite_widths: IdMap::default(),
            config,
            generation: 0,
            declaration_revision: 0,
            tag,
            arena_revision: (tag, 0),
            retired: [0; RETIRED],
            counters: ArenaCounters::default(),
            engine_mode: false,
            engine_allowance: None,
            engine_refused: false,
            marks: Marks::default(),
            dag_cache: IdMap::default(),
            eval_plan: None,
            facts: crate::facts::FactCache::default(),
            memo: crate::engine::Memo::default(),
            sweep: Default::default(),
            #[cfg(feature = "eqsat")]
            eqsat_memo: crate::eqsat::Memo::default(),
            registry: None,
        }
    }

    /// An empty context that can build the extension operations of `registry`.
    pub fn with_registry(
        config: ContextConfig,
        registry: std::sync::Arc<crate::ext::Registry>,
    ) -> Self {
        let mut cx = Self::with_config(config);
        cx.registry = Some(registry);
        cx
    }

    /// The extension operations this context can build.
    pub fn registry(&self) -> Option<&crate::ext::Registry> {
        self.registry.as_deref()
    }

    /// Replaces the registry by one that extends it: every operation of the current registry is
    /// at the same position in `registry` (same name, revision and traits), so every existing
    /// node keeps its meaning and canonical form. Otherwise an error, and nothing changes.
    pub fn extend_registry(
        &mut self,
        registry: std::sync::Arc<crate::ext::Registry>,
    ) -> Result<(), Error> {
        if let Some(old) = self.registry.as_deref() {
            // Same operation (name, revision) with the same traits: the traits decide canonical
            // forms (argument order) that existing nodes were built in.
            let kept = old.ids().all(|id| {
                registry.op(id).is_some_and(|o| {
                    old.op(id).is_some_and(|p| {
                        p.name() == o.name()
                            && p.revision() == o.revision()
                            && p.traits() == o.traits()
                    })
                })
            });
            if !kept {
                return Err(Error::Unsupported(
                    "the new registry does not extend the current one".into(),
                ));
            }
        }
        self.registry = Some(registry);
        Ok(())
    }

    /// The configuration.
    pub fn config(&self) -> &ContextConfig {
        &self.config
    }

    /// Changes the node limit ([`ContextConfig::max_nodes`]). Existing nodes stay; a limit
    /// below the current size only stops new nodes from being created (lookups of existing
    /// structure still succeed).
    pub fn set_max_nodes(&mut self, n: u32) {
        self.config.max_nodes = n;
    }

    /// The number of nodes.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Whether the context has no nodes.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// Removes every node and symbol, keeping allocations. Handles created before the call
    /// become stale and are rejected with [`Error::StaleExpr`].
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.meta.clear();
        self.interner.clear();
        self.wide_consts.clear();
        self.symbols.clear();
        self.arr_symbols.clear();
        self.array_ite_widths.clear();
        self.declaration_revision = 0;
        self.dag_cache.clear();
        if let Some(plan) = &mut self.eval_plan {
            plan.clear();
        }
        self.facts.clear();
        self.memo.clear();
        #[cfg(feature = "eqsat")]
        self.eqsat_memo.clear();
        self.counters = ArenaCounters::default();
        self.generation = self.generation.wrapping_add(1);
        self.retired.rotate_right(1);
        self.retired[0] = self.tag.get();
        self.tag = fresh_tag();
        self.arena_revision = (self.tag, 0);
    }

    /// Identifies a sequence of append-only node indices for external workspace caches.
    #[inline]
    pub(crate) fn arena_revision(&self) -> (NonZeroU32, u64) {
        self.arena_revision
    }

    /// The state to come back to with [`rollback`](Self::rollback): what the context holds
    /// now.
    pub fn checkpoint(&self) -> Checkpoint {
        Checkpoint {
            tag: self.tag,
            nodes: self.nodes.len() as u32,
            wide: self.wide_consts.len(),
            symbols: self.symbols.entries.len() as u32,
            arr_symbols: self.arr_symbols.entries.len() as u32,
        }
    }

    /// Removes every node and symbol created since `at` and gives their memory back to the
    /// context: the expressions of a query against a state that stays (a path condition and
    /// what it is built from), without the context growing with each query.
    ///
    /// Handles created before the checkpoint stay valid and mean what they meant. **Handles
    /// created after it must not be used again**: one is refused ([`Error::ForeignExpr`])
    /// until the context has grown past its index, and names another node after that, which
    /// no check can tell. Drop everything that holds such handles first (a
    /// [`Solver`](crate::solve::Solver) does with
    /// [`forget_since`](crate::solve::Solver::forget_since)).
    ///
    /// What the library remembers of the removed nodes goes with them; of the others, the
    /// facts stay, and the simplifier's remembered results are dropped (they may name
    /// removed nodes). An error, and nothing changes, when the checkpoint is of another
    /// context, of before a [`clear`](Self::clear), or of a state this context has already
    /// been rolled back past.
    pub fn rollback(&mut self, at: Checkpoint) -> Result<(), Error> {
        let (nodes, symbols, arr_symbols) = (
            at.nodes as usize,
            at.symbols as usize,
            at.arr_symbols as usize,
        );
        if at.tag != self.tag
            || nodes > self.nodes.len()
            || at.wide > self.wide_consts.len()
            || symbols > self.symbols.entries.len()
            || arr_symbols > self.arr_symbols.entries.len()
        {
            return Err(Error::Contract(
                "a checkpoint of another context or of a state already rolled back past".into(),
            ));
        }
        if nodes == self.nodes.len()
            && symbols == self.symbols.entries.len()
            && arr_symbols == self.arr_symbols.entries.len()
        {
            return Ok(());
        }
        let seed = self.config.hash_seed;
        for i in nodes..self.nodes.len() {
            if self.nodes[i].op == OpCode::ArrIte {
                self.array_ite_widths.remove(&(i as u32));
            }
            let hash = combine(seed, self.meta[i].shash);
            if let Ok(entry) = self.interner.find_entry(hash, |&j| j as usize == i) {
                entry.remove();
            }
        }
        self.arena_revision.1 = self.arena_revision.1.wrapping_add(1);
        self.nodes.truncate(nodes);
        self.meta.truncate(nodes);
        self.wide_consts.truncate(at.wide);
        for e in self.symbols.entries.drain(symbols..) {
            self.symbols.index.remove(&e.key);
        }
        for e in self.arr_symbols.entries.drain(arr_symbols..) {
            self.arr_symbols.index.remove(&e.key);
        }
        self.dag_cache.clear();
        if let Some(plan) = &mut self.eval_plan {
            plan.clear();
        }
        let widths = &self.nodes;
        (self.facts).truncate(nodes, |i| {
            Width::new(widths[i as usize].width).unwrap_or(Width::W1)
        });
        self.memo.clear();
        #[cfg(feature = "eqsat")]
        self.eqsat_memo.clear();
        Ok(())
    }

    /// Forgets the results the engine keeps for the expressions of this context (what it made
    /// of each node the last times it ran), and nothing else: the next run simplifies as in a
    /// context that had only been built.
    ///
    /// A result is kept for a node, whatever the root it was found under, and the passes that
    /// read a node's surroundings (how often it is used, which of its bits are read) may make
    /// something else of it under another root. So in a context that lives long, what the
    /// engine makes of an expression can depend on the expressions it was given before that
    /// share parts with it: always an equal expression, not always the same one. A host that
    /// wants results that depend less on what came before calls this between its questions,
    /// and pays for the results it would have had.
    ///
    /// Less, not never. The passes count a node's uses over the nodes of the expression and
    /// the nodes the run creates, and a node an earlier run left in the context is not created
    /// again, so the count of what it uses can differ. For the same result as in a context of
    /// its own, a question is asked between a [`checkpoint`](Self::checkpoint) and a
    /// [`rollback`](Self::rollback), which removes what it built (the result is taken out
    /// first, as text or by [`import`](Self::import) into another context).
    pub fn forget_results(&mut self) {
        self.memo.clear();
        #[cfg(feature = "eqsat")]
        self.eqsat_memo.clear();
    }

    /// Makes room for at least `additional` more nodes without reallocating (a host that knows
    /// the size of the function it is about to build). Nodes are still created only on demand,
    /// and [`ContextConfig::max_nodes`] still bounds them.
    pub fn reserve(&mut self, additional: usize) {
        self.nodes.reserve(additional);
        self.meta.reserve(additional);
        let seed = self.config.hash_seed;
        let meta = &self.meta;
        self.interner
            .reserve(additional, |&i| combine(seed, meta[i as usize].shash));
    }

    /// Node creation counters.
    pub fn counters(&self) -> ArenaCounters {
        self.counters
    }

    /// The current position of the caller-growth counter.
    pub fn mark(&self) -> Mark {
        Mark {
            tag: self.tag,
            caller_nodes: self.counters.caller_nodes,
        }
    }

    /// New nodes created by the caller since `mark` (all of them, if the mark is from another
    /// context or from before a `clear()`). Nodes created by the library itself are not counted.
    pub fn caller_growth_since(&self, mark: Mark) -> u64 {
        if mark.tag != self.tag {
            return self.counters.caller_nodes;
        }
        self.counters.caller_nodes.saturating_sub(mark.caller_nodes)
    }

    // ----- handles --------------------------------------------------------------------------

    /// Validates a handle and returns its node index.
    #[inline]
    pub(crate) fn id(&self, e: Expr) -> Result<u32, Error> {
        if e.tag == self.tag && (e.index as usize) < self.nodes.len() {
            return Ok(e.index);
        }
        if self.retired.contains(&e.tag.get()) {
            Err(Error::StaleExpr)
        } else {
            Err(Error::ForeignExpr)
        }
    }

    #[inline]
    pub(crate) fn handle(&self, index: u32) -> Expr {
        Expr {
            index,
            tag: self.tag,
        }
    }

    #[inline]
    pub(crate) fn array_id(&self, a: ArrayExpr) -> Result<u32, Error> {
        if a.tag == self.tag
            && (a.index as usize) < self.nodes.len()
            && self.nodes[a.index as usize].op.is_array_sort()
        {
            return Ok(a.index);
        }
        if self.retired.contains(&a.tag.get()) {
            Err(Error::StaleExpr)
        } else {
            Err(Error::ForeignExpr)
        }
    }

    #[inline]
    pub(crate) fn array_handle(&self, index: u32) -> ArrayExpr {
        ArrayExpr {
            index,
            tag: self.tag,
        }
    }

    /// Returns `(index_width, elem_width)` of any array-sorted node `i`.
    pub(crate) fn array_sort_of(&self, i: u32) -> Option<(Width, Width)> {
        let n = self.node(i);
        let index = match n.op {
            OpCode::ArrSym | OpCode::ArrConst => Width::new(n.b as u16).ok()?,
            OpCode::ArrStore => self.width_of(n.b),
            OpCode::ArrIte => *self.array_ite_widths.get(&i)?,
            _ => return None,
        };
        Some((index, self.width_of(i)))
    }

    /// Whether the DAG below node `i` contains any array operation.
    #[inline]
    pub(crate) fn has_arrays(&self, i: u32) -> bool {
        (self.meta[i as usize].ops & OpCode::ARR_OPS_MASK) != 0
    }

    pub(crate) fn ids(&self, es: &[Expr]) -> Result<Vec<u32>, Error> {
        es.iter().map(|&e| self.id(e)).collect()
    }

    // ----- raw node access ------------------------------------------------------------------

    #[inline]
    pub(crate) fn node(&self, i: u32) -> Node {
        self.nodes[i as usize]
    }

    #[inline]
    pub(crate) fn wid(&self, i: u32) -> u16 {
        self.nodes[i as usize].width
    }

    #[inline]
    pub(crate) fn width_of(&self, i: u32) -> Width {
        // Every stored width was validated at construction.
        Width::new(self.nodes[i as usize].width).unwrap_or(Width::W1)
    }

    /// Whether node `i` is a constant (without reading its value).
    #[inline]
    pub(crate) fn is_const(&self, i: u32) -> bool {
        self.nodes[i as usize].op == OpCode::Const
    }

    /// The value of a constant node.
    pub(crate) fn const_val(&self, i: u32) -> Option<BitVec> {
        let n = self.nodes[i as usize];
        if n.op != OpCode::Const {
            return None;
        }
        let width = Width::new(n.width).ok()?;
        if n.aux & AUX_POOLED != 0 {
            let len = nlimbs(n.width);
            let off = n.a as usize;
            Some(BitVec::wrapping_from_limbs(
                width,
                &self.wide_consts[off..off + len],
            ))
        } else {
            Some(BitVec::wrapping_from_u64(
                width,
                u64::from(n.a) | (u64::from(n.b) << 32),
            ))
        }
    }

    // ----- interning ------------------------------------------------------------------------

    fn table_hash(&self, shash: u64) -> u64 {
        combine(self.config.hash_seed, shash)
    }

    /// The structural hash of a (non-constant, non-symbol) node from its children's hashes.
    fn node_hash(&self, n: &Node) -> u64 {
        let mut h = combine(u64::from(n.op as u8), u64::from(n.width));
        if n.op.as_ext().is_some() {
            // The operation by name and revision, not by registry position.
            let op = self.registry.as_deref().map_or(0, |r| r.hash_at(n.aux));
            h = combine(h, op);
        }
        if n.op.is_fp() {
            // The rounding mode and format; a conversion's target exponent width too.
            h = combine(h, u64::from(n.aux));
            if n.op == OpCode::FConvert {
                h = combine(h, u64::from(n.b));
            }
        }
        match n.op {
            OpCode::Extract | OpCode::ArrConst => {
                h = combine(h, u64::from(n.b));
                h = combine(h, self.meta[n.a as usize].shash);
            }
            _ => {
                for c in n.children() {
                    h = combine(h, self.meta[c as usize].shash);
                }
            }
        }
        h
    }

    fn const_hash(v: &BitVec) -> u64 {
        let mut h = combine(u64::from(OpCode::Const as u8), u64::from(v.width().bits()));
        for &l in v.limbs() {
            h = combine(h, l);
        }
        h
    }

    /// Appends a node that the caller has checked is not already interned.
    fn push(&mut self, n: Node, shash: u64) -> Result<u32, Error> {
        self.room()?;
        let idx = self.nodes.len() as u32;
        if n.op == OpCode::ArrIte {
            let (index, _) = self
                .array_sort_of(n.b)
                .ok_or_else(|| Error::Contract("conditional arm has no array sort".into()))?;
            self.array_ite_widths.insert(idx, index);
        }
        let (mut height, mut tree) = (0u32, 1u32);
        let mut ops = 1u128 << (n.op as u8);
        for c in n.children() {
            let m = self.meta[c as usize];
            height = height.max(m.height);
            tree = tree.saturating_add(m.tree);
            ops |= m.ops;
        }
        let height = if n.op.arity() == 0 {
            0
        } else {
            height.saturating_add(1)
        };
        self.nodes.push(n);
        self.meta.push(Meta {
            shash,
            height,
            tree,
            ops,
        });
        let seed = self.config.hash_seed;
        let meta = &self.meta;
        self.interner
            .insert_unique(combine(seed, shash), idx, |&i| {
                combine(seed, meta[i as usize].shash)
            });
        if self.engine_mode {
            self.counters.engine_nodes += 1;
            if let Some(a) = &mut self.engine_allowance {
                *a -= 1;
            }
        } else {
            self.counters.caller_nodes += 1;
        }
        Ok(idx)
    }

    /// Interns a canonical non-constant, non-symbol node.
    pub(crate) fn mk(&mut self, n: Node) -> Result<u32, Error> {
        let shash = self.node_hash(&n);
        let nodes = &self.nodes;
        if let Some(&i) = self
            .interner
            .find(self.table_hash(shash), |&i| nodes[i as usize] == n)
        {
            return Ok(i);
        }
        self.push(n, shash)
    }

    /// The interned node `n` (canonical, neither a constant nor a symbol), without creating it.
    pub(crate) fn find(&self, n: &Node) -> Option<u32> {
        let nodes = &self.nodes;
        self.interner
            .find(self.table_hash(self.node_hash(n)), |&i| {
                nodes[i as usize] == *n
            })
            .copied()
    }

    /// The interned constant `v` of width `w <= 64`, without creating it.
    pub(crate) fn find_const_u64(&self, w: u16, v: u64) -> Option<u32> {
        if w == 0 || w > 64 {
            return None;
        }
        let v = if w == 64 { v } else { v & ((1u64 << w) - 1) };
        let shash = combine(combine(u64::from(OpCode::Const as u8), u64::from(w)), v);
        let nodes = &self.nodes;
        self.interner
            .find(self.table_hash(shash), |&i| {
                let n = &nodes[i as usize];
                n.op == OpCode::Const
                    && n.width == w
                    && (u64::from(n.a) | (u64::from(n.b) << 32)) == v
            })
            .copied()
    }

    /// Interns a constant of at most 64 bits, `v` with no bit set at or above `w`: the node and
    /// structural hash [`mk_const`](Self::mk_const) gives the same value, without a `BitVec`.
    pub(crate) fn mk_const_u64(&mut self, w: u16, v: u64) -> Result<u32, Error> {
        debug_assert!(
            w <= 64 && (w == 64 || v >> w == 0),
            "a canonical small constant"
        );
        // `const_hash` of a one-limb value.
        let shash = combine(combine(u64::from(OpCode::Const as u8), u64::from(w)), v);
        let nodes = &self.nodes;
        let found = self.interner.find(self.table_hash(shash), |&i| {
            let n = &nodes[i as usize];
            n.op == OpCode::Const && n.width == w && u64::from(n.a) | (u64::from(n.b) << 32) == v
        });
        if let Some(&i) = found {
            return Ok(i);
        }
        self.room()?;
        self.push(
            Node::new(OpCode::Const, w, v as u32, (v >> 32) as u32, 0),
            shash,
        )
    }

    /// Interns a constant.
    pub(crate) fn mk_const(&mut self, v: &BitVec) -> Result<u32, Error> {
        let w = v.width().bits();
        if w <= 64 {
            return self.mk_const_u64(w, v.limbs()[0]);
        }
        let shash = Self::const_hash(v);
        let (nodes, wide) = (&self.nodes, &self.wide_consts);
        let limbs = v.limbs();
        let inline = w <= 64;
        let lo = limbs[0];
        let found = self.interner.find(self.table_hash(shash), |&i| {
            let n = &nodes[i as usize];
            n.op == OpCode::Const
                && n.width == w
                && if inline {
                    u64::from(n.a) | (u64::from(n.b) << 32) == lo
                } else {
                    let off = n.a as usize;
                    wide[off..off + limbs.len()] == *limbs
                }
        });
        if let Some(&i) = found {
            return Ok(i);
        }
        self.room()?;
        let node = if inline {
            Node::new(OpCode::Const, w, lo as u32, (lo >> 32) as u32, 0)
        } else {
            let off = self.wide_consts.len() as u32;
            self.wide_consts.extend_from_slice(limbs);
            let mut n = Node::new(OpCode::Const, w, off, 0, 0);
            n.aux = AUX_POOLED;
            n
        };
        self.push(node, shash)
    }

    /// Whether one more node may be created: the arena's `max_nodes`, and in engine mode the
    /// engine's node allowance (refusing marks `engine_refused`).
    fn room(&mut self) -> Result<(), Error> {
        let limit = self.config.max_nodes;
        if self.nodes.len() >= limit as usize {
            return Err(Error::ArenaFull { limit });
        }
        if self.engine_mode && self.engine_allowance == Some(0) {
            self.engine_refused = true;
            return Err(Error::ArenaFull { limit });
        }
        Ok(())
    }

    /// Runs `f` in engine mode, creating at most `allowance` new nodes: a node past it is
    /// refused (as a full arena) before it is created. Returns whether one was refused.
    pub(crate) fn as_engine_limited<T>(
        &mut self,
        allowance: u64,
        f: impl FnOnce(&mut Self) -> T,
    ) -> (T, bool) {
        let prev = (
            self.engine_allowance.replace(allowance),
            core::mem::replace(&mut self.engine_refused, false),
        );
        let r = self.as_engine(f);
        let refused = self.engine_refused;
        (self.engine_allowance, self.engine_refused) = prev;
        (r, refused)
    }

    /// Runs `f` with new nodes counted as engine nodes.
    pub(crate) fn as_engine<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let prev = core::mem::replace(&mut self.engine_mode, true);
        let r = f(self);
        self.engine_mode = prev;
        r
    }

    // ----- canonical operand order ----------------------------------------------------------

    /// The canonical order of two nodes: compound < symbol < constant; compounds by
    /// (operator rank, structural hash); symbols by key; constants by value. Independent of the
    /// context and of construction order (a hash collision falls back to the index).
    pub(crate) fn order(&self, x: u32, y: u32) -> Ordering {
        if x == y {
            return Ordering::Equal;
        }
        let (nx, ny) = (self.node(x), self.node(y));
        let class = |op: OpCode| match op {
            OpCode::Const => 2u8,
            OpCode::Sym => 1,
            _ => 0,
        };
        class(nx.op)
            .cmp(&class(ny.op))
            .then_with(|| match (nx.op, ny.op) {
                (OpCode::Const, OpCode::Const) => {
                    let (a, b) = (self.const_val(x), self.const_val(y));
                    match (a, b) {
                        (Some(a), Some(b)) => {
                            let (la, lb) = (a.limbs(), b.limbs());
                            la.len()
                                .cmp(&lb.len())
                                .then_with(|| la.iter().rev().cmp(lb.iter().rev()))
                        }
                        _ => Ordering::Equal,
                    }
                }
                (OpCode::Sym, OpCode::Sym) => {
                    let ka = &self.symbols.entries[nx.a as usize].key;
                    let kb = &self.symbols.entries[ny.a as usize].key;
                    ka.cmp(kb)
                }
                (OpCode::ArrSym, OpCode::ArrSym) => {
                    let ka = &self.arr_symbols.entries[nx.a as usize].key;
                    let kb = &self.arr_symbols.entries[ny.a as usize].key;
                    ka.cmp(kb).then(nx.b.cmp(&ny.b))
                }
                _ => (nx.op as u8).cmp(&(ny.op as u8)).then(
                    self.meta[x as usize]
                        .shash
                        .cmp(&self.meta[y as usize].shash),
                ),
            })
            .then(nx.width.cmp(&ny.width))
            .then(x.cmp(&y))
    }

    /// If `difference` is spelled `total - part`, return `total`. A constant
    /// product may carry its minus sign in the coefficient instead of the sum.
    fn difference_total(&self, difference: u32, part: u32) -> Option<u32> {
        let n = self.node(difference);
        if n.op == OpCode::Sub && n.b == part {
            return Some(n.a);
        }
        if n.op != OpCode::Add {
            return None;
        }
        let p = self.node(part);
        for (term, total) in [(n.b, n.a), (n.a, n.b)] {
            let t = self.node(term);
            if (t.op == OpCode::Neg && t.a == part) || (p.op == OpCode::Neg && p.a == term) {
                return Some(total);
            }
            if t.op == OpCode::Mul
                && p.op == OpCode::Mul
                && t.a == p.a
                && let (Some(k), Some(m)) = (self.const_val(t.b), self.const_val(p.b))
                && BitVec::bin_unchecked(BinOp::Add, &k, &m).is_zero()
            {
                return Some(total);
            }
        }
        None
    }

    /// `total - a == b` and `total - b != a` assert and deny the same
    /// modular equality. Neither the terms nor their coefficients are divided.
    fn transposed_differences(&self, p: Node, q: Node) -> bool {
        for (left, b) in [(p.a, p.b), (p.b, p.a)] {
            for (right, a) in [(q.a, q.b), (q.b, q.a)] {
                if let Some(total) = self.difference_total(left, a)
                    && self.difference_total(right, b) == Some(total)
                {
                    return true;
                }
            }
        }
        false
    }

    /// Whether arena nodes `a` and `b` are syntactic bitwise complements (`a == ~b`) at their
    /// shared width, including complements absorbed by canonicalization (`x ^ c` vs `x ^ ~c`,
    /// `c1 - x` vs `x + c2` with `c1 + c2 == -1`, and 1-bit complementary comparisons).
    pub(crate) fn are_bitwise_complements(&self, a: u32, b: u32) -> bool {
        if a == b || self.wid(a) != self.wid(b) {
            return false;
        }
        let (na, nb) = (self.node(a), self.node(b));
        if (na.op == OpCode::Not && na.a == b) || (nb.op == OpCode::Not && nb.a == a) {
            return true;
        }
        if na.op == OpCode::Xor && nb.op == OpCode::Xor {
            let xa = match (self.const_val(na.a), self.const_val(na.b)) {
                (None, Some(k)) => Some((na.a, k)),
                (Some(k), None) => Some((na.b, k)),
                _ => None,
            };
            let xb = match (self.const_val(nb.a), self.const_val(nb.b)) {
                (None, Some(k)) => Some((nb.a, k)),
                (Some(k), None) => Some((nb.b, k)),
                _ => None,
            };
            if let (Some((va, ca)), Some((vb, cb))) = (xa, xb) {
                return va == vb && BitVec::bin_unchecked(BinOp::Xor, &ca, &cb).is_ones();
            }
        }
        let sub_from_const = |id: u32| -> Option<(u32, BitVec)> {
            let n = self.node(id);
            (n.op == OpCode::Sub && !self.is_const(n.b))
                .then(|| self.const_val(n.a).map(|c| (n.b, c)))
                .flatten()
        };
        let add_const = |id: u32| -> Option<(u32, BitVec)> {
            let n = self.node(id);
            match n.op {
                OpCode::Add => match (self.const_val(n.a), self.const_val(n.b)) {
                    (None, Some(c)) => Some((n.a, c)),
                    (Some(c), None) => Some((n.b, c)),
                    _ => None,
                },
                OpCode::Sub if !self.is_const(n.a) => self
                    .const_val(n.b)
                    .map(|c| (n.a, BitVec::un_unchecked(UnOp::Neg, &c))),
                _ => None,
            }
        };
        for (p, q) in [(a, b), (b, a)] {
            if let (Some((vp, cp)), Some((vq, cq))) = (sub_from_const(p), add_const(q))
                && vp == vq
                && BitVec::bin_unchecked(BinOp::Add, &cp, &cq).is_ones()
            {
                return true;
            }
        }
        if na.width == 1 {
            return matches!(
                (na.op, nb.op),
                (OpCode::Eq, OpCode::Ne) | (OpCode::Ne, OpCode::Eq)
            ) && ((na.a == nb.a && na.b == nb.b)
                || (na.a == nb.b && na.b == nb.a)
                || self.transposed_differences(na, nb))
                || (na.op == OpCode::Ult && nb.op == OpCode::Ule && na.a == nb.b && na.b == nb.a)
                || (na.op == OpCode::Ule && nb.op == OpCode::Ult && na.a == nb.b && na.b == nb.a)
                || (na.op == OpCode::Slt && nb.op == OpCode::Sle && na.a == nb.b && na.b == nb.a)
                || (na.op == OpCode::Sle && nb.op == OpCode::Slt && na.a == nb.b && na.b == nb.a);
        }
        false
    }

    // ----- inspection -----------------------------------------------------------------------

    /// The width of an expression.
    pub fn width(&self, e: Expr) -> Result<Width, Error> {
        Ok(self.width_of(self.id(e)?))
    }

    /// The structural hash of an expression: a function of the expression alone (its
    /// operators, widths, constants and symbol keys), the same in every context and
    /// whatever was built before it, under one [`HASH_VERSION`](crate::HASH_VERSION). Equal
    /// expressions hash alike; as with any hash, different ones may too. A fresh symbol
    /// ([`fresh_symbol`](Self::fresh_symbol)) hashes by its number, which is of its context.
    pub fn structural_hash(&self, e: Expr) -> Result<u64, Error> {
        Ok(self.meta[self.id(e)? as usize].shash)
    }

    /// The hash of each root's shape: its operators and widths with every constant read as
    /// "a constant of its width" and every symbol as "a symbol of its width", and the
    /// operands of a commutative operator in no order. Expressions that differ only in
    /// constants, in which symbols they read, or in the order construction gave such
    /// operands (it depends on both) have one shape: the key under which what was learned
    /// from one is looked up for the others. A function of the expression alone, under one
    /// [`HASH_VERSION`](crate::HASH_VERSION).
    pub fn shape_hashes(&mut self, roots: &[Expr]) -> Result<Vec<u64>, Error> {
        let ids = self.ids(roots)?;
        let mut shape: crate::hash::IdMap<u32, u64> = Default::default();
        Ok(ids
            .iter()
            .map(|&i| self.shape_into(i, &mut shape))
            .collect())
    }

    /// Can this particular extension call exchange its first two operands?
    pub(crate) fn ext_can_swap(&self, node: Node) -> bool {
        let Some((arity, _)) = node.op.as_ext() else {
            return false;
        };
        let args = [node.a, node.b, node.c];
        self.registry
            .as_deref()
            .and_then(|r| r.op_at(node.aux))
            .is_some_and(|op| op.traits().can_swap(&args[..arity], |i| self.width_of(i)))
    }

    /// The shape hash of node `n` ([`shape_hashes`](Self::shape_hashes)), with `memo` holding
    /// the shapes of the nodes met: what a caller asks next of the same memo costs what is
    /// new below it.
    pub(crate) fn shape_into(&self, n: u32, memo: &mut crate::hash::IdMap<u32, u64>) -> u64 {
        let mut stack = vec![(n, false)];
        while let Some((i, ready)) = stack.pop() {
            if memo.contains_key(&i) {
                continue;
            }
            let node = self.node(i);
            if !ready {
                stack.push((i, true));
                stack.extend(node.children().map(|c| (c, false)));
                continue;
            }
            // A different stream from the structural hash: the two never mean the same.
            let mut h = combine(
                0x7368_6170_6521,
                combine(u64::from(node.op as u8), u64::from(node.width)),
            );
            match node.op {
                OpCode::Const | OpCode::Sym => {}
                OpCode::ArrSym => {
                    h = combine(h, u64::from(node.b));
                }
                OpCode::Extract | OpCode::ArrConst => {
                    h = combine(h, u64::from(node.b));
                    h = combine(h, memo[&node.a]);
                }
                _ => {
                    if node.op.as_ext().is_some() {
                        let op = self.registry.as_deref().map_or(0, |r| r.hash_at(node.aux));
                        h = combine(h, op);
                    }
                    if node.op.is_fp() {
                        h = combine(h, u64::from(node.aux));
                        if node.op == OpCode::FConvert {
                            h = combine(h, u64::from(node.b));
                        }
                    }
                    let commutative = node.op.as_bin().is_some_and(BinOp::is_commutative)
                        || matches!(node.op, OpCode::Eq | OpCode::Ne | OpCode::ArrEq)
                        || self.ext_can_swap(node);
                    if commutative {
                        let (a, b) = (memo[&node.a], memo[&node.b]);
                        h = combine(combine(h, a.min(b)), a.max(b));
                        if node.op.arity() == 3 {
                            h = combine(h, memo[&node.c]);
                        }
                    } else {
                        for c in node.children() {
                            h = combine(h, memo[&c]);
                        }
                    }
                }
            }
            memo.insert(i, h);
        }
        memo[&n]
    }

    /// A read-only view of an expression's top node.
    pub fn view(&self, e: Expr) -> Result<View, Error> {
        let i = self.id(e)?;
        Ok(self.view_of(i))
    }

    pub(crate) fn view_of(&self, i: u32) -> View {
        let n = self.node(i);
        let h = |j: u32| self.handle(j);
        match n.op {
            OpCode::Const => View::Const(self.const_val(i).unwrap_or(BitVec::zero(Width::W1))),
            OpCode::Sym => View::Sym(SymbolId(n.a)),
            OpCode::Zext => View::Zext(h(n.a)),
            OpCode::Sext => View::Sext(h(n.a)),
            OpCode::Extract => View::Extract {
                lo: n.b as u16,
                src: h(n.a),
            },
            OpCode::Concat => View::Concat {
                hi: h(n.a),
                lo: h(n.b),
            },
            OpCode::Select => View::Select {
                cond: h(n.a),
                then: h(n.b),
                els: h(n.c),
            },
            OpCode::ArrSym => View::ArraySym(ArraySymbolId(n.a)),
            OpCode::ArrConst => View::ArrayConst {
                index_width: Width::new(n.b as u16).unwrap_or(Width::W1),
                value: h(n.a),
            },
            OpCode::ArrStore => View::ArrayStore {
                base: self.array_handle(n.a),
                index: h(n.b),
                value: h(n.c),
            },
            OpCode::ArrIte => View::ArrayIte {
                cond: h(n.a),
                then: self.array_handle(n.b),
                els: self.array_handle(n.c),
            },
            OpCode::ArrSelect => View::ArraySelect {
                array: self.array_handle(n.a),
                index: h(n.b),
            },
            OpCode::ArrEq => View::ArrayEq(self.array_handle(n.a), self.array_handle(n.b)),
            op if op.as_ext().is_some() => {
                let (arity, k) = op.as_ext().unwrap_or((1, 0));
                View::Ext {
                    op: self
                        .registry
                        .as_deref()
                        .and_then(|r| r.id_at(n.aux))
                        .unwrap_or_else(crate::ext::ExtId::dangling),
                    output: k as u8,
                    args: crate::ext::ExtArgs::new(&[h(n.a), h(n.b), h(n.c)][..arity]),
                }
            }
            op => {
                if let Some(u) = op.as_un() {
                    View::Un(u, h(n.a))
                } else if let Some(b) = op.as_bin() {
                    View::Bin(b, h(n.a), h(n.b))
                } else if let Some(c) = op.as_cmp() {
                    View::Cmp(c, h(n.a), h(n.b))
                } else if let Some(d) = self.fp_desc(i) {
                    let arity = d.kind().arity();
                    View::Fp {
                        op: d.op,
                        format: d.format,
                        args: crate::fp::FpArgs::new(&[h(n.a), h(n.b), h(n.c)][..arity]),
                    }
                } else {
                    unreachable!("every opcode is covered")
                }
            }
        }
    }

    /// The operation of a floating-point node.
    pub(crate) fn fp_desc(&self, i: u32) -> Option<crate::fp::node::Desc> {
        let n = self.node(i);
        crate::fp::node::Kind::of(n.op)?;
        crate::fp::node::Desc::decode(&n, self.wid(n.a))
    }

    /// The expression's direct operands, in order.
    pub fn children(&self, e: Expr) -> Result<impl Iterator<Item = Expr> + '_, Error> {
        let i = self.id(e)?;
        Ok(self.node(i).children().map(|c| self.handle(c)))
    }

    /// The value, if the expression is a constant node.
    pub fn as_const(&self, e: Expr) -> Result<Option<BitVec>, Error> {
        Ok(self.const_val(self.id(e)?))
    }

    /// Whether the expression is a constant or a symbol.
    pub fn is_leaf(&self, e: Expr) -> Result<bool, Error> {
        Ok(self.node(self.id(e)?).op.arity() == 0)
    }

    /// Structural depth (leaves are 0), saturating at `u32::MAX`. O(1).
    pub fn height(&self, e: Expr) -> Result<u32, Error> {
        Ok(self.meta[self.id(e)? as usize].height)
    }

    /// The size of the expression unfolded as a tree, saturating at `u32::MAX`. O(1).
    pub fn tree_size(&self, e: Expr) -> Result<u32, Error> {
        Ok(self.meta[self.id(e)? as usize].tree)
    }

    // ----- symbols --------------------------------------------------------------------------

    /// The symbol for `key`, created at width `width` on first use. A key has exactly one
    /// width per context.
    pub fn symbol(&mut self, key: impl Into<SymbolKey>, width: Width) -> Result<Expr, Error> {
        let key = key.into();
        if let Some(&id) = self.symbols.index.get(&key) {
            let e = &self.symbols.entries[id as usize];
            if e.width != width {
                return Err(Error::SymbolWidthConflict {
                    key,
                    have: e.width,
                    want: width,
                });
            }
            return Ok(self.handle(e.node));
        }
        self.new_symbol(key, width).map(|i| self.handle(i))
    }

    fn new_symbol(&mut self, key: SymbolKey, width: Width) -> Result<u32, Error> {
        let id = self.symbols.entries.len() as u32;
        let shash = combine(
            combine(u64::from(OpCode::Sym as u8), u64::from(width.bits())),
            key.structural_hash(),
        );
        let node = self.push(Node::new(OpCode::Sym, width.bits(), id, 0, 0), shash)?;
        self.symbols.index.insert(key.clone(), id);
        self.symbols.entries.push(SymEntry {
            key,
            width,
            node,
            known: None,
        });
        Ok(node)
    }

    /// A new symbol with a key that is not yet used in this context.
    pub fn fresh_symbol(&mut self, width: Width) -> Result<Expr, Error> {
        loop {
            let key = SymbolKey::Fresh(self.symbols.next_fresh);
            self.symbols.next_fresh += 1;
            if !self.symbols.index.contains_key(&key) {
                return self.new_symbol(key, width).map(|i| self.handle(i));
            }
        }
    }

    /// The symbol for `key`, if it exists. Never creates.
    pub fn find_symbol(&self, key: &SymbolKey) -> Option<Expr> {
        let id = *self.symbols.index.get(key)?;
        Some(self.handle(self.symbols.entries[id as usize].node))
    }

    /// The symbol id, if the expression is a symbol node.
    pub fn symbol_id(&self, e: Expr) -> Result<Option<SymbolId>, Error> {
        let n = self.node(self.id(e)?);
        Ok((n.op == OpCode::Sym).then_some(SymbolId(n.a)))
    }

    /// A symbol's key.
    pub fn symbol_key(&self, id: SymbolId) -> Option<&SymbolKey> {
        self.symbols.entries.get(id.0 as usize).map(|e| &e.key)
    }

    /// A symbol's width.
    pub fn symbol_width(&self, id: SymbolId) -> Option<Width> {
        self.symbols.entries.get(id.0 as usize).map(|e| e.width)
    }

    /// The number of symbols.
    pub fn symbol_count(&self) -> usize {
        self.symbols.entries.len()
    }

    // ----- array symbols --------------------------------------------------------------------

    /// The array symbol for `key` with index width `index` and element width `elem`, created on
    /// first use. A key has exactly one `(index, elem)` sort per context.
    pub fn array_symbol(
        &mut self,
        key: impl Into<SymbolKey>,
        index: Width,
        elem: Width,
    ) -> Result<ArrayExpr, Error> {
        let key = key.into();
        if let Some(&id) = self.arr_symbols.index.get(&key) {
            let e = &self.arr_symbols.entries[id as usize];
            if e.index_width != index || e.elem_width != elem {
                return Err(Error::Unsupported(format!(
                    "array symbol `{key}` declared as Array<{},{}>, requested Array<{},{}>",
                    e.index_width, e.elem_width, index, elem
                )));
            }
            return Ok(self.array_handle(e.node));
        }
        self.new_array_symbol(key, index, elem)
            .map(|i| self.array_handle(i))
    }

    fn new_array_symbol(
        &mut self,
        key: SymbolKey,
        index: Width,
        elem: Width,
    ) -> Result<u32, Error> {
        let id = self.arr_symbols.entries.len() as u32;
        let shash = combine(
            combine(
                combine(u64::from(OpCode::ArrSym as u8), u64::from(elem.bits())),
                u64::from(index.bits()),
            ),
            key.structural_hash(),
        );
        let node = self.push(
            Node::new(OpCode::ArrSym, elem.bits(), id, u32::from(index.bits()), 0),
            shash,
        )?;
        self.arr_symbols.index.insert(key.clone(), id);
        self.arr_symbols.entries.push(ArrSymEntry {
            key,
            index_width: index,
            elem_width: elem,
            node,
        });
        Ok(node)
    }

    /// A new array symbol with a key not yet used in this context.
    pub fn fresh_array_symbol(&mut self, index: Width, elem: Width) -> Result<ArrayExpr, Error> {
        loop {
            let key = SymbolKey::Fresh(self.arr_symbols.next_fresh);
            self.arr_symbols.next_fresh += 1;
            if !self.arr_symbols.index.contains_key(&key) {
                return self
                    .new_array_symbol(key, index, elem)
                    .map(|i| self.array_handle(i));
            }
        }
    }

    /// The `(index_width, elem_width)` sort of an array expression.
    pub fn array_sort(&self, a: ArrayExpr) -> Result<(Width, Width), Error> {
        let i = self.array_id(a)?;
        self.array_sort_of(i)
            .ok_or_else(|| Error::Contract("array node without array sort".into()))
    }

    /// An array symbol's key.
    pub fn array_symbol_key(&self, id: ArraySymbolId) -> Option<&SymbolKey> {
        self.arr_symbols.entries.get(id.0 as usize).map(|e| &e.key)
    }

    /// An array symbol's `(index_width, elem_width)` sort.
    pub fn array_symbol_sort(&self, id: ArraySymbolId) -> Option<(Width, Width)> {
        self.arr_symbols
            .entries
            .get(id.0 as usize)
            .map(|e| (e.index_width, e.elem_width))
    }

    /// The number of array symbols.
    pub fn array_symbol_count(&self) -> usize {
        self.arr_symbols.entries.len()
    }

    /// Declares what the host knows of the value of symbol `s`: every bit `known` has as zero
    /// or one is that bit of every value the symbol stands for (a compiler's known bits of a
    /// parameter, a load or a call result). It replaces any earlier declaration;
    /// [`KnownBits::unknown`](crate::KnownBits::unknown) withdraws it.
    ///
    /// The declaration becomes part of the symbol's meaning. Facts, proofs and the simplifier
    /// use it, and a result is equal to its input for every value of the symbols that agrees
    /// with their declarations, not for others. Evaluating at a value that does not agree is
    /// the host's error. A declaration drops the context's facts and simplification memo
    /// (both may depend on it), so declare right after creating the symbol. Existing assumption
    /// sets are repropagated from their original constraints when subsequently queried;
    /// [`Assumptions::refresh`](crate::Assumptions::refresh) also updates their diagnostics.
    ///
    /// ```
    /// use bitwright::{BitVec, Context, KnownBits, ParseOptions, Query, Truth, Width};
    ///
    /// let mut cx = Context::new();
    /// let x = cx.symbol("x", Width::W8)?;
    /// // The top four bits of `x` are zero.
    /// let zero = BitVec::from_u64(Width::W8, 0xf0)?;
    /// cx.declare_known(x, KnownBits::new(zero, BitVec::zero(Width::W8)).unwrap())?;
    /// let high = cx.parse("x >>u 4", &ParseOptions::width(Width::W8))?;
    /// assert_eq!(cx.prove(Query::IsZero(high))?, Truth::True);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn declare_known(&mut self, s: Expr, known: crate::KnownBits) -> Result<(), Error> {
        let i = self.id(s)?;
        let n = self.node(i);
        if n.op != OpCode::Sym {
            return Err(Error::Unsupported(
                "known bits are declared for symbols only".into(),
            ));
        }
        if known.width().bits() != n.width {
            return Err(crate::error::WidthError::Mismatch {
                left: n.width,
                right: known.width().bits(),
            }
            .into());
        }
        let known = (!known.known().is_zero()).then_some(known);
        let entry = &mut self.symbols.entries[n.a as usize];
        if entry.known == known {
            return Ok(());
        }
        entry.known = known;
        self.declaration_revision = NEXT_DECLARATION_REVISION.fetch_add(1, AtomicOrdering::Relaxed);
        // Every cached fact and result may rest on the old declaration.
        self.facts.clear();
        self.memo.clear();
        #[cfg(feature = "eqsat")]
        self.eqsat_memo.clear();
        Ok(())
    }

    /// The known bits declared for symbol `s` ([`declare_known`](Self::declare_known)), if any.
    pub fn declared_known(&self, s: Expr) -> Result<Option<crate::KnownBits>, Error> {
        let i = self.id(s)?;
        Ok(self.declared_at(i))
    }

    /// Whether some symbol has known bits declared (at once where none ever was).
    #[cfg_attr(not(feature = "prove"), allow(dead_code))]
    pub(crate) fn any_declared(&self) -> bool {
        self.declaration_revision != 0 && self.symbols.entries.iter().any(|e| e.known.is_some())
    }

    /// The known bits declared for node `i`, if it is a symbol with a declaration.
    pub(crate) fn declared_at(&self, i: u32) -> Option<crate::KnownBits> {
        let n = self.node(i);
        (n.op == OpCode::Sym)
            .then(|| self.symbols.entries[n.a as usize].known)
            .flatten()
    }

    // ----- traversal ------------------------------------------------------------------------

    /// Every node reachable from `roots`, each once, children before parents. Iterative.
    pub fn post_order(&mut self, roots: &[Expr]) -> Result<Vec<Expr>, Error> {
        let ids = self.ids(roots)?;
        let order = self.post_order_ids(&ids);
        Ok(order.into_iter().map(|i| self.handle(i)).collect())
    }

    pub(crate) fn post_order_ids(&mut self, roots: &[u32]) -> Vec<u32> {
        self.post_order_ids_pruned(roots, |_| false)
    }

    /// Opaque calls are atoms during simplification, including any shared arguments.
    #[inline]
    pub(crate) fn is_opaque_call(&self, id: u32) -> bool {
        let node = self.node(id);
        node.op.as_ext().is_some()
            && self
                .registry
                .as_deref()
                .and_then(|r| r.op_at(node.aux))
                .is_some_and(|op| op.traits().opaque)
    }

    pub(crate) fn simplification_order(&mut self, roots: &[u32]) -> Vec<u32> {
        self.try_simplification_order(roots, &mut || Ok::<_, core::convert::Infallible>(()))
            .unwrap()
    }

    /// Like `post_order_ids`, emitting opaque calls as leaves. Their arguments can
    /// still be reached through ordinary parents in the same graph.
    pub(crate) fn try_simplification_order<E>(
        &mut self,
        roots: &[u32],
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Vec<u32>, E> {
        self.try_post_order_with_leaves(roots, |_| false, Self::is_opaque_call, visit)
    }

    /// A post-order walk that omits nodes `skip` answers and their descendants, unless a
    /// descendant is also reached through another, unskipped path.
    pub(crate) fn post_order_ids_pruned(
        &mut self,
        roots: &[u32],
        skip: impl Fn(Expr) -> bool,
    ) -> Vec<u32> {
        self.try_post_order_ids(roots, skip, &mut || Ok::<_, core::convert::Infallible>(()))
            .unwrap()
    }

    /// Like the pruned traversal, visiting each discovered node before descending into it.
    pub(crate) fn try_post_order_ids<E>(
        &mut self,
        roots: &[u32],
        skip: impl Fn(Expr) -> bool,
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Vec<u32>, E> {
        self.try_post_order_with_leaves(roots, skip, |_, _| false, visit)
    }

    fn try_post_order_with_leaves<E>(
        &mut self,
        roots: &[u32],
        skip: impl Fn(Expr) -> bool,
        leaf: impl Fn(&Self, u32) -> bool,
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Vec<u32>, E> {
        let mut out = Vec::new();
        let mut stack: Vec<(u32, u8)> = Vec::new();
        let mut begun = false;
        for &r in roots {
            if skip(self.handle(r)) {
                continue;
            }
            if !begun {
                self.marks.begin(self.nodes.len());
                begun = true;
            }
            if self.marks.test_and_set(r) {
                continue;
            }
            visit()?;
            stack.push((r, 0));
            while let Some(top) = stack.last_mut() {
                let (i, k) = *top;
                let n = self.nodes[i as usize];
                if (k as usize) < n.op.arity() && (k != 0 || !leaf(self, i)) {
                    top.1 += 1;
                    let c = [n.a, n.b, n.c][k as usize];
                    if !self.marks.test_and_set(c) && !skip(self.handle(c)) {
                        visit()?;
                        stack.push((c, 0));
                    }
                } else {
                    stack.pop();
                    out.push(i);
                }
            }
        }
        Ok(out)
    }

    /// The symbols reachable from `roots`, sorted by key.
    pub fn symbols_in(&mut self, roots: &[Expr]) -> Result<Vec<SymbolId>, Error> {
        let ids = self.ids(roots)?;
        let mut syms: Vec<SymbolId> = self
            .post_order_ids(&ids)
            .into_iter()
            .filter_map(|i| {
                let n = self.node(i);
                (n.op == OpCode::Sym).then_some(SymbolId(n.a))
            })
            .collect();
        syms.sort_by(|a, b| {
            self.symbols.entries[a.0 as usize]
                .key
                .cmp(&self.symbols.entries[b.0 as usize].key)
        });
        Ok(syms)
    }

    /// The number of distinct nodes reachable from `roots`, walking at most `cap + 1` nodes.
    /// Exact single-root results are cached.
    pub fn dag_size(&mut self, roots: &[Expr], cap: u32) -> Result<Bounded, Error> {
        let ids = self.ids(roots)?;
        self.dag_size_ids(&ids, cap, &mut || Ok(()))
    }

    pub(crate) fn dag_size_ids<E>(
        &mut self,
        ids: &[u32],
        cap: u32,
        visit: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Bounded, E> {
        if let [r] = ids[..]
            && let Some(&n) = self.dag_cache.get(&r)
        {
            return Ok(if n <= cap {
                Bounded::Exact(n)
            } else {
                Bounded::AtLeast(cap.saturating_add(1))
            });
        }
        self.marks.begin(self.nodes.len());
        let mut count: u32 = 0;
        let mut stack: Vec<u32> = Vec::new();
        for &r in ids {
            if !self.marks.test_and_set(r) {
                stack.push(r);
            }
        }
        while let Some(i) = stack.pop() {
            visit()?;
            count += 1;
            if count > cap {
                return Ok(Bounded::AtLeast(cap.saturating_add(1)));
            }
            for c in self.nodes[i as usize].children() {
                if !self.marks.test_and_set(c) {
                    stack.push(c);
                }
            }
        }
        if let [r] = ids[..] {
            self.dag_cache.insert(r, count);
        }
        Ok(Bounded::Exact(count))
    }
}

/// A dense side table keyed by expression index.
#[derive(Clone, Debug)]
pub struct ExprMap<T> {
    data: Vec<Option<T>>,
}

impl<T> Default for ExprMap<T> {
    fn default() -> Self {
        ExprMap { data: Vec::new() }
    }
}

impl<T> ExprMap<T> {
    /// An empty map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts a value, returning the previous one.
    pub fn insert(&mut self, e: Expr, v: T) -> Option<T> {
        let i = e.index() as usize;
        if self.data.len() <= i {
            self.data.resize_with(i + 1, || None);
        }
        self.data[i].replace(v)
    }

    /// The value for `e`.
    pub fn get(&self, e: Expr) -> Option<&T> {
        self.data.get(e.index() as usize)?.as_ref()
    }

    /// Removes and returns the value for `e`.
    pub fn remove(&mut self, e: Expr) -> Option<T> {
        self.data.get_mut(e.index() as usize)?.take()
    }

    /// Whether `e` has a value.
    pub fn contains(&self, e: Expr) -> bool {
        self.get(e).is_some()
    }

    /// Removes every entry, keeping the allocation.
    pub fn clear(&mut self) {
        self.data.clear();
    }
}

/// A dense set of expressions (a bitset keyed by index).
#[derive(Clone, Debug, Default)]
pub struct ExprSet {
    bits: Vec<u64>,
}

impl ExprSet {
    /// An empty set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts `e`; returns whether it was newly inserted.
    pub fn insert(&mut self, e: Expr) -> bool {
        let i = e.index() as usize;
        if self.bits.len() <= i / 64 {
            self.bits.resize(i / 64 + 1, 0);
        }
        let m = 1u64 << (i % 64);
        let fresh = self.bits[i / 64] & m == 0;
        self.bits[i / 64] |= m;
        fresh
    }

    /// Whether `e` is in the set.
    pub fn contains(&self, e: Expr) -> bool {
        let i = e.index() as usize;
        self.bits
            .get(i / 64)
            .is_some_and(|w| w & (1 << (i % 64)) != 0)
    }

    /// Removes every element, keeping the allocation.
    pub fn clear(&mut self) {
        self.bits.clear();
    }
}
