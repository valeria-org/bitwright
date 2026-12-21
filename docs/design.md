# bitwright design

Status: **accepted design, pre-implementation** (v0 of this document). It is the reference for
milestones M0–M8 in §13. Where the code and this document disagree once implementation starts, the
code and its tests win and this document is corrected.

bitwright is a Rust library for **fixed-width bit-vector expressions**. It provides:

- an exact bit-vector value type, 1..=512 bits;
- a hash-consed, context-owned expression arena with construction-time canonicalization;
- bit-level facts (known bits, an unsigned strided interval, a signed range) and tri-state proofs;
- a directed simplifier built from normal-form passes plus a small rule corpus;
- a rule language (`.bwr`) with a mandatory, machine-checked soundness gate;
- optional services (Cargo features, on by default; nothing of them runs unless asked for): MBA (mixed boolean-arithmetic) simplification with pluggable
  solvers, and a bounded equality-saturation search.

The intended users are binary-analysis tools, deobfuscators, decompilers, lifters, and anyone who needs
to simplify or reason about machine-integer expressions with predictable cost.

---

## 0. Direction: a solver first

This section is later than the rest of the document and takes precedence over it where they
disagree. Sections 1 to 14 describe the simplifier bitwright began as; it stays, as one product
of a solver.

**The goal.** An SMT-LIB 2 solver for the questions deobfuscation asks, which also returns
readable simplified expressions. Word-level decision procedures answer first; bit-blasting and
CDCL are the complete fallback; what one hard question taught is reused on the next. Losing to
general solvers on general QF_BV is acceptable; losing on obfuscated code is not.

**The layers**, each depending only on those below it:

| Layer | What it holds |
|---|---|
| clients | compiler-transformation verification, lifters, the bindings, the CLI |
| front ends | the SMT-LIB session (`smtlib::run`, `smtlib::Session`), the Rust API (`solve::Solver`), bitwright text |
| solver core | the assertion stack, the schedule of a check, the answer cache, models and cores |
| reasoning | the word-level procedures as analyses (linear and MBA forms, facts, invertibility), and satisfiability-preserving preprocessing with model reconstruction |
| back end | the circuit, CNF and the SAT search, incremental, behind a trait |
| substrate | the term store, values, the evaluator |
| database | remembered answers, strategies, and guarded lemmas in the rule language |
| proof | attribution of every step, certificates by tier, Lean export and import |

**Two classes of transformation** over one term store, never confused. *Value-preserving*
simplification is the product of sections 6 to 9 and obeys principle 1 as written.
*Satisfiability-preserving* preprocessing (solving an equation for a variable, dropping an
unconstrained one, narrowing a width) is the solver's alone; each such step records how to
complete a model of what it produced into a model of what it was given. A pass declares which
it is.

**The schedule of a check** replaces "simplify first". In order: constants; independent
slices; the last model; remembered answers; a quick attempt on the circuit; the simplifier and
the full search. Each stage is bounded, and the stage that decided is reported.

**Determinism** (principle 2) is kept per input and database snapshot: learned state is an
immutable, content-addressed input of a run, and what a run learns is journalled for the next
snapshot. A deadline is the one thing that depends on time, and only ever stops work.

**Trust.** Every answer carries how it is known: a model checked by evaluation, a rule trace
that replays, a typed witness of a pass, a SAT certificate, or sampling. An entry known only
by sampling is a candidate the question that uses it must prove.

**What the simplifier-era text gets wrong today.** "bitwright never runs a solver itself" and
"does not decide satisfiability" no longer hold. The 512-bit ceiling, the absence of Boolean
and array sorts, and the engine's size-only commit rule are limits to lift, not decisions.

The [subexpression relations proposal](proposals/subexpression-relations.md) examines how MBA,
bit-field and predicate reasoning could share proved facts about differently spelled terms.

---

## 1. Principles and key decisions

**Principles.** These are part of the contract, not aspirations.

1. **Sound or silent.** A transformation either preserves the value of every root at every input, or it
   does not happen. Unsupported input stays unsupported. A decline is never replaced by an
   approximation.
2. **No hidden state.** There are no process globals, no thread-locals that affect results, and no
   environment variables. Every knob is a typed configuration field. All mutable state lives in a
   `Context`, an `Engine`, an `Allowance`, or a caller-supplied backend.
3. **Deterministic.** The same inputs and configuration give bit-identical output. The only wall-clock
   input is an optional, caller-injected deadline, and a deadline can only *stop* work. It never
   changes what a completed result is.
4. **Bounded and accountable.** Every loop is bounded by a caller-visible budget. Exhausting a budget is
   an *outcome*, reported per root, never an error and never a panic. Work spent is never refunded.
5. **Termination by construction.** The rewrite system terminates because every directed rule
   strictly decreases a well-founded measure, which the rule compiler checks. Budgets bound latency,
   not correctness or termination.
6. **Few rules, strong passes.** Algebra that can be decided by a normal form (linear forms, truth
   tables, comparison lattices) is decided by a normal form, not approximated by thousands of rules.
7. **No panics on data.** Every constructor, decoder and query returns `Result` or `Option`. The crates
   are `#![forbid(unsafe_code)]`.

**Key decisions.**

| # | Decision | Alternatives considered | Why |
|-|-|-|-|
| D1 | **Total, SMT-LIB QF_BV semantics** for every operator, including division and remainder | partial division with a "may be invalid" flag per node | Every rule becomes a closed QF_BV validity that an enumerator, an SMT solver or Lean `BitVec` can check without side conditions. "Equal handle ⇒ equal value" holds unconditionally. The definedness-erasure class of bugs cannot be written. Hosts that need fault semantics build explicit trap guards (§3.4), which they can simplify and often prove false. |
| D2 | **Directed core**; equality saturation is an opt-in boundary service | an e-graph core | Workloads are large shared DAGs under tight per-call latency. Measured prototypes found saturation's wins narrow and its cost dominated by unproductive search; normal forms carry the deobfuscation workload (§10). |
| D3 | **Context-independent canonical form**: commutative operands ordered by a structural key, constants on the right | order by creation index | The same expression built in any order, in any context, has the same shape and prints the same text; cache keys derived from structure are portable. |
| D4 | **Exact up to 512 bits, a native fast path at ≤128** | cap at 128 | 256- and 512-bit vector lanes are real inputs, and 128-bit multiply-high needs a 256-bit intermediate anyway. Narrow nodes never pay for wide storage (§4.2). |
| D5 | **Termination by a Knuth–Bendix-style order**, checked by the rule compiler | recursion caps, re-entry counters | A capped system produces output that depends on where a counter saturated. |
| D6 | **One text syntax** for the expression parser, the printer, rule patterns and templates, diagnostics and counterexamples | separate rule syntax | Users read rules the way they read printed output; `parse(print(e)) == e` is a tested property. |
| D7 | **Identities and rewrites are distinct declarations** (`identity … <=>` vs `rule … =>`) | inferring equations from guard-free rules | The equality-saturation service must admit only unconditional equations; the distinction must be explicit and machine-checked. |
| D8 | **Own e-graph**, in-crate | `egg`, `egglog` | Budgets must be charged inside insertion, matching and rebuild against a caller-owned allowance; no wall clock; deterministic iteration; no global symbol table; MSRV under our control. |

---

## 2. Workspace, features, dependencies

```text
bitwright/                       workspace; edition 2024; rust-version 1.100; MIT
├─ bitwright/                    the library (published)
│  ├─ src/value/                 Width, BitVec, u64/u128/wide kernels
│  ├─ src/ops.rs                 operator kinds, typing, semantics metadata
│  ├─ src/expr/                  Context, Expr, Node, builder, canonicalizer, OrderKey, views, maps
│  ├─ src/facts/                 KnownBits, URange, SRange, transfers, proofs, assumptions
│  ├─ src/eval.rs                iterative evaluator, substitute
│  ├─ src/ext/                   ExtOp trait, Registry, contract self-test
│  ├─ src/text/                  lexer, expression parser, bounded DAG printer, diagnostics
│  ├─ src/rules/                 RuleIr, compiler, termination order, reference matcher, corpus/ (*.bwr, *.bwr.proof)
│  ├─ src/check/                 soundness checker, evidence, ledger (feature "check")
│  ├─ src/engine/                Engine, Strategy/Phase, Run/Outcome, budgets, dispatch net, memo, stats
│  ├─ src/passes/                linear, xor, bitwise, compares, casts, demanded, linear_mba, shuffle, division, carries, words, fact_fold
│  ├─ src/mba/                   classifier, MbaExpr, lower/lift, gate, traits, certificates, batched evaluator, nf/ (normal-form solver) (feature "mba")
│  └─ src/eqsat/                 e-graph, admission, schedule, extraction (feature "eqsat")
├─ bitwright-ref/                independent bit-serial reference evaluator (publish = false)
├─ bitwright-cli/                `bitwright check | lint | smt | catalog | explain | simplify` (published after 0.1)
├─ fuzz/                         cargo-fuzz targets (publish = false)
└─ xtask/                        regenerate corpus tables, verify ledgers, release checks (publish = false)
```

`bitwright-ref` shares **no code** with the library's kernels. It evaluates its own tiny term type
bit by bit, transcribed from the SMT-LIB definitions. Tests convert bitwright expressions and rule
instances into it. The kernels are checked against it (exhaustively at every width ≤ 8, where the
rule checker's exhaustive tier lives, and by boundary sampling to 512), and the rule checker evaluates
with those kernels, so a kernel bug cannot hide a rule bug in the region the checker proves.

**Features of `bitwright`** (additive; none changes the result of a computation that does not use it).
The rule compiler is not optional: the built-in corpus is compiled from embedded source (§7.3).
Features other than `check` arrive with their milestones.

| Feature | Default | Adds |
|-|-|-|
| `check` | yes | `bitwright::check`: the rule soundness checker, evidence and ledgers |
| `smtlib` | no | SMT-LIB export of expressions and rule obligations; import of a QF_BV subset |
| `mba` | no | `MbaExpr`, lowering/lifting, the evidence gate and its certificates, solver/prover/cache traits, `SignatureSolver`, `NormalFormSolver`, `NativeProver`, `MemoryCache`, `Phase::Mba` |
| `eqsat` | no | `bitwright::eqsat`: the bounded equality-saturation search service and its built-in equations |
| `deobf` | no | GF(2) linear-map normal form (mixer inversion is in the core: §8.1) |
| `serde` | no | serialization of configs, stats, values, facts |

**Dependencies.** One required dependency: `hashbrown` (no default features) for `HashTable<u32>`
interning without duplicated keys. Hashing uses an in-crate, specified, versioned 64-bit mixer, so
there is no hasher dependency. Optional: `serde`. Dev-only: `criterion`
(benches), `libfuzzer-sys`/`arbitrary` (fuzz). Random numbers in tests come from in-crate SplitMix64
with explicit seeds. The library has **no `build.rs`** and embeds no binary artifacts; the built-in rule
corpus is embedded `.bwr` source compiled at run time, with a checked-in proof ledger and a
freshness test (§7.3, §7.4).

---

## 3. Semantics

### 3.1 Widths and values

```rust
/// A bit width in 1..=512. Invalid widths cannot be constructed.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Width(NonZeroU16);
impl Width { pub const MAX_BITS: u16 = 512; pub const fn new(bits: u16) -> Result<Width, WidthError>; pub const fn bits(self) -> u16; }

/// Exact W-bit value. Bits at and above W are always zero (canonical), so derived Eq/Hash are exact.
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
pub struct BitVec { width: Width, limbs: [u64; 8] }
```

`BitVec` is `Copy` (72 bytes) and lives on the stack; nodes never store it (§4.2). Constructors that could
violate canonical padding return `Result`; explicit truncation is spelled `wrapping_from_*`. Every
operation is dispatched once on the width: a native `u128` path for W ≤ 128 (multiply-high above 64
bits excepted) and `u64`-limb kernels up to 512 bits. Wide multiplication is schoolbook; wide
division is shift-subtract long division over whole limbs (about 3 µs at 512 bits), with Knuth's
algorithm D as the planned replacement if profiling shows it matters. `BitVec` orders by width,
then unsigned value (`Ord`), and implements `FromStr`/`Display` (`0xff:8`, `-1:32`, `8'hff`).

### 3.2 Operators (node kinds)

Shift and rotate counts have the same width as the value and are read as unsigned. `c` below is the
full W-bit unsigned count.

| Kind | Typing | Semantics at every W | SMT-LIB |
|-|-|-|-|
| `Const`, `Sym` | → W | literal; free symbol `(key, W)` | `#x…`, `declare-const` |
| `Not`, `Neg` | W → W | complement; two's-complement negation | `bvnot`, `bvneg` |
| `Popcnt`, `Clz`, `Ctz` | W → W | counts; `clz(0) = ctz(0) = W` | expansion |
| `Bswap` | W → W, **W % 8 = 0** (typing rule) | byte reversal | expansion |
| `BitRev` | W → W | bit reversal | expansion |
| `Add`, `Sub`, `Mul` | W,W → W | modulo 2^W | `bvadd`, `bvsub`, `bvmul` |
| `UMulHi`, `SMulHi` | W,W → W | high W bits of the 2W-bit unsigned / signed product | `extract` of 2W `bvmul` |
| `UDiv`, `URem` | W,W → W | `udiv(x,0) = ones`, `urem(x,0) = x`; else ⌊x/y⌋, x mod y | `bvudiv`, `bvurem` |
| `SDiv`, `SRem` | W,W → W | truncating; `sdiv(x,0) = (x <s 0 ? 1 : −1)`, `sdiv(smin,−1) = smin`; `srem(x,0) = x`, `srem(smin,−1) = 0`; remainder takes the dividend's sign | `bvsdiv`, `bvsrem` |
| `And`, `Or`, `Xor` | W,W → W | bitwise | `bvand`, `bvor`, `bvxor` |
| `Shl`, `LShr` | W,W → W | c ≥ W gives 0 | `bvshl`, `bvlshr` |
| `AShr` | W,W → W | c ≥ W gives the sign fill | `bvashr` |
| `RotL`, `RotR` | W,W → W | rotate by c mod W (W need not be a power of two) | `ite` expansion |
| `Pdep`, `Pext` | W,W → W | bit deposit / extract of x under mask y | expansion |
| `Eq`, `Ne`, `Ult`, `Ule`, `Slt`, `Sle` | W,W → 1 | comparison | `=`, `distinct`, `bvult`, … |
| `Zext<N>`, `Sext<N>` | W → N, N > W | extension (N = W is the identity at construction; N < W is an error) | `zero_extend`, `sign_extend` |
| `Extract<lo,N>` | W → N, lo + N ≤ W | bits [lo, lo + N) | `extract` |
| `Concat` | H, L → H + L ≤ 512 | hi · 2^L + lo | `concat` |
| `Select` | 1, W, W → W | c ? a : b | `ite` |
| `Ext(op, k)` | per registry | output k of a registered total extension operation | user body or uninterpreted |
| `FAdd`, `FMul`, `FDiv`, `FFma`, `FSqrt`, `FRem`, `FRound`, `FMin`, `FMax` | F,F(,F) → F | IEEE 754 in format F, the rounding mode in the node (§3.5) | FloatingPoint theory |
| `FEq`, `FLt`, `FLe` | F,F → 1 | IEEE comparisons (false with a NaN) | `fp.eq`, `fp.lt`, `fp.leq` |
| `FConvert`, `FFromS`, `FFromU`, `FToS`, `FToU` | F → G, N → F, F → N | conversions (to integers saturating, NaN → 0) | `to_fp`, `fp.to_sbv`, … |

That is 80 kinds, the floating-point ones last (so every earlier kind keeps its rank, and so
its hash and canonical order); the opcode is a `u8`.

**Derived constructors** build existing kinds and are not node kinds: `ugt uge sgt sge` (operand
swap), `trunc<N>` (= `extract<0,N>`), `umin umax smin smax` (compare + select), `andn orn xnor`,
`bit(x, i)`, `low_mask`, `abs`, `add_carry`, `sub_borrow`, `sadd_overflow`, `ssub_overflow`,
`mul_wide_{u,s}`, and saturating arithmetic (`add_sat_{u,s}`, `sub_sat_{u,s}`). Each is defined in
one place and checked against its definition on every operand pair at widths 1 to 5
(`derived_constructors_are_exact`); the text syntax spells the binary ones by name. (The printer
does not yet raise them back to their idioms.)

### 3.3 Extension operations

```rust
pub trait ExtOp: Send + Sync + 'static {
    fn name(&self) -> &str;                                     // namespaced: "acme.avgu"
    fn revision(&self) -> u32 { 1 }                             // bump when `eval` changes; enters hashes
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String>;   // 1..=3 args, 1..=8 outputs
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]);        // exact and TOTAL
    fn known_bits(&self, _args: &[KnownBits], _out: &mut [KnownBits]) {}
    fn expand(&self, _cx: &mut Context, _args: &[Expr]) -> Option<Result<Vec<Expr>, Error>> { None }
    fn smtlib(&self, _output: u8, _args: &[&str], _widths: &[Width]) -> Option<String> { None }
    fn traits(&self) -> ExtTraits { ExtTraits::default() }      // commutative, opaque
    fn invertible(&self, _output: u8, _arg: u8, _args: &[KnownBits]) -> Invertible { Invertible::No }
    fn invert(&self, _output: u8, _arg: u8, _args: &[BitVec], _value: &BitVec) -> Option<BitVec> { None }
}
```

- Operations are registered into an immutable `Registry` (at most 256), which a context is built
  with (`Context::with_registry`, or `extend_registry` with a registry keeping every current
  operation, its revision and traits at its position). Registration runs a **contract
  self-test** at up to 64 argument-width tuples the signature accepts, drawn from widths 1 to 512
  (every width for one argument, every pair for two, every triple with two equal for three, so
  mixed widths such as a value and a count are covered): declared output widths, determinism (two
  calls), a commutative operation's symmetry, known-bits soundness against `eval` on random
  partial-knowledge inputs, `expand ≡ eval`, and every invertibility declaration (`invert`
  recovers the argument from the output at a completion of the other arguments' known bits, and
  for a bijection finds an argument for a random output value). An operation no tuple is
  accepted for is refused.
  The self-test samples: an operation that breaks its contract only elsewhere is not caught.
  `ext::check` runs it alone, and `register_unchecked` skips it, for a host that registers the
  same operations in many registries (one per arena) and checks them once in its own tests.
- An `ExtId` is a position plus a tag of the operation's name and revision; a registry refuses an
  id whose tag does not match the operation at that position.
- **Representation.** Each output is a node of its own whose children are the call's arguments
  (1 to 3): the opcode says the arity and the output (24 opcodes after the built-in ones, so
  built-in ranks are unchanged), and `aux` holds the operation's registry index. So an output's
  value is a function of its children like any node's, and every traversal (evaluation, facts,
  substitution, the engine's bottom-up walk, sampled verification) needs no special case beyond
  asking the operation. Outputs are hash-consed by operation (its name and revision enter the
  structural hash), output and arguments; commutative operations get their first two arguments in
  canonical order when those have one width; calls on constants fold (unless `eval` breaks its
  contract on them; the node is built instead). An operation that must never be merged takes a fresh
  symbol as an argument (an occurrence key).
- Every `eval`/`known_bits` result is checked against the declared widths; a violation is
  `Error::Contract` in construction and evaluation, and `top` in facts. Facts are exact when every
  argument's facts pin it, otherwise from `known_bits`.
- To rules and passes, an extension node is an atom (no rule has one as a pattern; the dispatch net
  has no entries for their opcodes, and a static assertion keeps every opcode inside its mask;
  passes and MBA lowering treat unknown operators as atoms). Equality saturation declines a root
  containing one under its default `UnsupportedPolicy::Decline` and treats it as an atom under
  `Atomize`. The engine simplifies the arguments and rebuilds the call through the
  builder, unless `traits().opaque`, which makes the call an atom arguments included.
- Text: `@name(args)` for output 0 and `@name[k](args)` otherwise; literal arguments carry their
  widths, and the output width comes from the signature (leaves under a call's arguments take the
  default width before other leaves, so a leaf next to an output takes its width). SMT-LIB: the
  operation's `smtlib` term (refused unless it is one balanced expression), or an uninterpreted
  function `|ext!name#rev[k]@w1,w2|` (the `ext!` prefix is reserved) declared once per output and
  argument widths, in which case scripts declare `QF_UFBV`: `unsat` still proves, but a `sat` model
  may rest on values the real operation never takes. Import does not read such functions back.

### 3.4 Faults and traps

Division by zero and signed overflow are **values** in bitwright (D1). A host that models a trapping
divide builds a trap guard next to the value:

```rust
let q    = cx.udiv(x, y)?;
let trap = bitwright::traps::udiv(&mut cx, x, y)?;   // (y == 0), a 1-bit expression
```

The guard is an ordinary expression: the host keeps its effect anchor while
`prove(trap == 0) != True`, and may drop it once the guard is proved false. `traps::{udiv, urem, sdiv,
srem}` cover `y == 0` and, for signed forms, `x == smin & y == −1`; `traps::{shift, rotate}` cover a
count `>=u W`, for hosts where an out-of-range count faults or is undefined. On a path that does not
fault, the host assumes the guard false (§5, constraints).

### 3.5 Floating point

A float is a bit-vector holding an IEEE 754 interchange encoding of a format `(eb, sb)`
(`2 ≤ eb ≤ 31`, `sb ≥ 2` counting the hidden bit, `eb + sb ≤ 512`); x87's 80-bit encoding
converts to `(15, 64)` by load and store compositions. The semantics are total and portable
(the book's chapter "Floating point" is the contract): correctly rounded results in the node's
static rounding mode (RNE, RNA, RTP, RTN, RTZ; a dynamic mode is a select over the five), the
canonical quiet NaN for every NaN result, `min`/`max` as IEEE 754-2019 minimumNumber and
maximumNumber (`−0 < +0`), conversions to integers saturating with NaN → 0, and `neg`, `abs`,
`copysign` as sign-bit operations. A node keeps its rounding mode and its format's `eb` in `aux`
(`rm << 5 | eb`), a conversion between formats the target's `eb` in `b`; `sb` follows from the
operand's width. The sign and class operations, `sub`, `>` and `≥`, and x87's load and store are
built from bit-vector kinds. Rules (§7.2) rewrite floating-point nodes generically in the format
and the rounding mode.

The arithmetic is software (`fp::soft`), exact by construction: operands decode to `m · 2^e`
with `m` normalized to `p` bits, each operation computes its exact result or a truncation with a
sticky bit jammed at least two places below the rounding position, and one rounding function
encodes it. It runs in `u64`, `u128`, a 320-bit or a 1,280-bit integer, the smallest that holds
the operation's intermediates (sums, comparisons and conversions of formats up to 64 bits in
`u64`). It never uses the host's floating-point unit, whose flush-to-zero and rounding state a
host may change. Validation (§12): an independent exact-rational implementation
(`bitwright-ref::fp`) exhaustively on every format up to 8 bits, the host's binary32 and binary64,
and z3 and Bitwuzla on exported terms.

---

## 4. Term store

### 4.1 Ownership and handles

```rust
pub struct Context { /* Arc<Registry>, arena, facts, memo, config */ }
#[derive(Copy, Clone, PartialEq, Eq, Hash, Debug)]
pub struct Expr { index: u32, tag: NonZeroU32 }     // tag: unique per context generation
```

- An `Expr` is valid only in the context *and generation* that created it. Every new context and
  every `Context::clear()` draws a fresh 32-bit tag from a process-wide counter (the only
  process-wide state; it never affects results), so a stale or foreign handle is rejected with
  `Error::StaleExpr`/`Error::ForeignExpr` (one compare per call). Tags repeat only after 2^32
  generations have been created in one process. `Mark`s carry the tag too.
- Traversals (`post_order`, `symbols_in`, `dag_size`, `eval`, facts) take `&mut self` because they
  reuse generation-stamped scratch owned by the context; `Context` is `Send`, not `Sync`.
- The arena is **append-only**, and every child index is lower than its parent's, so **ascending index
  is a topological order**. There is no API that mutates or replaces a node.
- `Context::new(registry)` allocates nothing until the first node. Hosts can afford one context per
  basic block, region or function.
- "Equal `Expr` ⇒ equal value" is a documented, tested contract (hosts use handles as value numbers).
  The converse does not hold.

### 4.2 Layout

```rust
#[repr(C)] struct Node { op: OpCode /*u8*/, aux: u8, width: u16, a: u32, b: u32, c: u32 }   // 16 B
// side columns, one entry per node:
//   shash: u64    structural hash (also the interning fingerprint and the OrderKey payload)
//   height: u32   saturating structural depth
//   tree: u32     saturating unfolded tree size
```

Constants of ≤ 128 bits live in a `u128` pool; wider constants in a limb pool. Extension arguments live in
an argument pool. About 32 bytes per node plus the interner slot. Facts, memo and pass products are
separate side tables, allocated lazily. A `BitVec` takes 72 bytes whatever its width (a `Facts`,
six of them and a stride, 440), so the tables that hold a value per node pack widths up to 64 into
words: base facts are seven words per node (the known bits, both ranges' bounds and the stride) in
computation order, found
through a slot per node index; facts under assumptions and the linear and xor passes' forms are
packed the same way; the rewrite memo keeps result nodes in pages of 512 node indices per phase,
with the constraints a result relied on apart (there are none without assumptions). Wider values
are kept whole. At 520k nodes this is a ninth of the memory for facts and a fifth for a
simplification, which also takes a sixth of the last-level cache misses.

**Interning.** `hashbrown::HashTable<u32>` keyed by `shash`; full node equality is checked on every
hit; hits are free against the node budget. The hash seed changes table layout only, never results.

### 4.3 Canonicalization at construction

Every stored node is in canonical form; there is no raw mode, because matching relies on the invariant.
All steps are O(1), documented, and exhaustively tested at W ≤ 4 against the reference evaluator.

1. **Validation.** Arity, widths, conversion direction, `Bswap` byte width. Errors, never panics.
2. **Folding.** All-constant operands evaluate, for every core kind and for extension ops.
3. **Operand order.** Commutative operands (`Add Mul UMulHi SMulHi And Or Xor Eq Ne`, and an extension
   op's declared pair) are ordered by `OrderKey`, with constants always on the right.
   `ugt/uge/sgt/sge` build the swapped `ult/ule/slt/sle`.
4. **Normalizing spellings.** `sub(x, c) → add(x, −c)`, `sub(0, x) → neg(x)`, `rotr(x, c) → rotl(x, (W − c
   mod W) mod W)` for constant c, constant rotate counts reduced mod W, `not(cmp) → inverse cmp`.
5. **Identities that are sound under total semantics:** `x+0, x·1, x·0, x&0, x&ones, x|0, x|ones, x^0,
   x^x, x−x`, shifts and rotates by 0, shifts by a constant ≥ W, `not∘not`, `neg∘neg`, `bswap∘bswap`,
   `bitrev∘bitrev`, reflexive compares, `select` with a constant condition or equal arms,
   `select(c, 1, 0) → c` at width 1.
6. **Cast collapse.** Same-width casts vanish; `zext∘zext`, `sext∘sext`, `sext∘zext → zext`;
   `extract` of the full width; `extract∘extract`; `extract` of a `zext/sext/concat` that stays inside
   one part; `concat` of constants and of adjacent extracts of one value.

The construction table is itself covered by the soundness gate (§7.5) and never increases the
termination measure (§6.5).

**OrderKey** (u64, context-independent): 2 bits of class (compound < symbol < constant), 6 bits of op
rank, 56 bits of payload (the top of `shash` for compounds, the key for symbols, the value for
constants). Ties are broken deterministically by the full key, then a bounded structural comparison,
then the index. The hash function is part of the output-stability contract (§11).

### 4.4 Symbols

`cx.symbol(key, w)` with `SymbolKey::{U64(u64), Str(Arc<str>)}` returns the one symbol for that key. A
key has exactly one width per context; asking for another width is `Error::SymbolWidthConflict`
(there is no width-polymorphic identity). `find_symbol(&key)` is O(1) and never creates.
`fresh_symbol(w)` draws from a reserved namespace. `symbol_key(id)` is the reverse lookup.

### 4.5 Structural metadata and growth accounting

- `height(e)`, `tree_size(e)`: exact up to saturation, O(1). Depth-triggered maintenance in a host is a
  field read, never a traversal.
- `dag_size(roots, cap) -> Bounded` walks with reusable generation-stamped marks, no sorting, and stops
  at `cap + 1`, returning `AtLeast(cap + 1)`. Exact results for a root are cached. **An unknown size
  never establishes profitability.**
- `counters() -> ArenaCounters { caller_nodes, engine_nodes }` and `mark()`/`caller_growth_since(mark)`
  let a host retry maintenance only after enough *input* growth; nodes built by bitwright's own
  simplification, MBA or search are counted separately.

### 4.6 Views, traversal, evaluation, substitution, text

- `view(e) -> View<'_>`: an allocation-free `Copy` enum carrying children; `children(e)` iterator;
  `post_order(roots)` iterative, multi-root, deduplicated; `symbols_in(roots)` sorted by key.
- `ExprMap<T>` / `ExprSet`: dense side tables and reusable bitsets.
- `eval(roots, &dyn Env) -> Result<Vec<BitVec>>`: iterative, memoized per call; an unbound symbol is an
  error.
- `substitute(roots, &[(Expr, Expr)])`: simultaneous, width-checked, DAG-preserving, rebuilt through
  the builder (so re-canonicalized and folded), charged before allocating.
  `substitute_bounded(roots, &mut Substitution, max_visits)` does the same incrementally: it never
  walks below a replaced or already-rewritten node, stops at `max_visits` new nodes (`Ok(None)`)
  and resumes its own walk on the next call over the same roots, so total work stays linear; the
  `Substitution` keeps every node's image (`image`, `changed`) for hosts carrying metadata along.
- `set_max_nodes(n)`: changes the node limit at run time; interning an existing node never counts.
- `cx.parse(src, &ParseOptions)` and `cx.display(e)`: the shared text syntax (§7.1). The printer is
  DAG-aware (`let`-binds shared subterms), bounded by `max_nodes`/`max_chars` with an explicit
  truncation marker, and never walks a DAG as a tree.
- **SMT-LIB 2.6** (feature `smtlib`). `smtlib::export(cx, roots)` writes one `declare-const` per
  symbol and one `define-fun` per node, operands first (sharing kept; no nesting deeper than a
  constant), then `rootK` per root. Operators without a QF_BV counterpart (population count,
  leading/trailing zeros, byte swap, bit reverse, `pdep`, `pext`, high products, rotations by a
  symbolic count) are expanded through flat chains of helper definitions. Symbols keep their names
  where SMT-LIB can spell them (`|name|`, `|#k|` for integer keys, `|$k|` for fresh keys) and are
  otherwise `sym!id`; names of the exporter's own form are never used for symbols.
  `equivalence_query(cx, a, b)` is a complete script whose `unsat` proves `a = b`.
  `smtlib::import(cx, script)` reads a QF_BV subset: `declare-const`, `declare-fun` and
  `define-fun` without parameters, `assert`, `let`, `ite`, `=`, `distinct`, the Boolean core, every
  QF_BV operator and its extensions (`bvsmod` expanded); Booleans become 1-bit expressions. It
  checks the whole script's syntax first (a syntax error leaves the context untouched), then reads
  one top-level command at a time, its tokens borrowed from the script, and evaluates it before
  reading the next, so memory follows the largest command, not the script. It reads with an
  explicit stack and evaluates terms recursively within the same 512-level nesting cap, refuses
  widths outside 1..=512, and returns an error, never a panic, for
  anything else. Symbols named after SMT-LIB's reserved words and theory symbols (`and`, `true`,
  `_`, `bvadd`, …) are exported as `sym!id`, never as `|name|`, which would redefine them. An exported script imports back to the
  same function over the same symbol keys.

---

## 5. Facts and proofs

```rust
pub struct KnownBits { width: Width, zero: [u64; 8], one: [u64; 8] }   // zero & one == 0
pub struct URange { lo: BitVec, hi: BitVec, stride: u64 }               // lo, lo + stride, …, hi; no wrap
                                                                         // (stride 0 iff lo = hi, else it divides hi − lo)
pub struct SRange { lo: BitVec, hi: BitVec }                            // signed order
pub struct Facts { /* private: known, urange, srange — always mutually reduced */ }
impl Facts { pub fn new(k: KnownBits, u: URange, s: SRange) -> Option<Facts>;   // width-checked
             pub fn known(&self) -> KnownBits; pub fn urange(&self) -> URange; pub fn srange(&self) -> SRange;
             pub fn meet(&self, o: &Facts) -> Option<Facts>; pub fn join(&self, o: &Facts) -> Option<Facts>; }
pub enum Truth { True, False, Unknown }
#[non_exhaustive] pub enum Query<'q> {
    IsZero(Expr), IsNonZero(Expr), Bit { e: Expr, bit: u16, value: bool }, Eq(Expr, Expr),
    Cmp(CmpOpExt, Expr, Expr), InURange { .. }, InSRange { .. }, Aligned { e: Expr, log2: u16 },
    MaskRedundant { e: Expr, mask: &'q BitVec }, FitsUnsigned { e: Expr, bits: u16 },
    FitsSigned { e: Expr, bits: u16 }, IsConstant(Expr),
    Injective { e: Expr, of: Expr }, Bijective { e: Expr, of: Expr },   // §8.1
}
impl Context {
    pub fn facts(&mut self, e: Expr) -> Result<Facts, Error>;             // cap reached → top (sound)
    pub fn try_facts(&mut self, e: Expr) -> Result<Option<Facts>, Error>; // None: cap reached; resumable
    pub fn prove(&mut self, q: Query<'_>) -> Result<Truth, Error>;        // Err only for bad handles/widths
    pub fn exact(&mut self, e: Expr) -> Result<Option<BitVec>, Error>;   // constant or fully known
    pub fn enumerate_values(&mut self, e: Expr, limit: u32) -> Result<Option<Vec<BitVec>>, Error>;
    pub fn facts_with(&mut self, e: Expr, a: &Assumptions) -> Result<Option<Facts>, Error>; // None: infeasible
    pub fn prove_with(&mut self, q: Query<'_>, a: &Assumptions) -> Result<Truth, Error>;
    pub fn prove_under(&mut self, q: Query<'_>, a: &Assumptions) -> Result<Proof, Error>; // + reliance
}
```

- **Lazy, iterative, cached, resumable.** Facts are computed on demand in topological order (no
  recursion) and cached per node; each query runs at most `ContextConfig::fact_work` transfers.
  A node is cached only when its transfer completed; reaching the cap answers a sound `top`, and the
  next query for the same expression resumes from a saved post-order, so total work stays linear.
- **Fact queries never allocate arena nodes.** The fact engine borrows the arena immutably.
- **Reduced product.** After every transfer, known bits refine the intervals and the intervals refine
  known bits, until nothing changes (at most three rounds). Known bits move each end of both
  intervals to the nearest value they allow (the odd values in `[4, 10]` are `[5, 9]` by 2), and their
  known low bits are a residue class that the stride's class is intersected with (Chinese remainder
  theorem: 1 mod 4 and 0 mod 3 make 9 mod 12); the intervals give the known bits their bounds' common
  high bits, and the stride's factor `2^a` the low `a` bits. An interval on one side of the sign
  boundary is both an unsigned and a signed one. The steps run on one or two machine words up to 128
  bits (the same results as the `BitVec` code, which a test checks), which made the facts about twice
  as fast there as the range-only product before strides; 512-bit facts cost 18 % more.
- **Strides** follow arithmetic where it is exact: sums and differences step by the operands' gcd,
  products by `gcd(lo_a·s_b, lo_b·s_a, s_a·s_b)`, left shifts by `s·2^c`, right shifts and divisions by
  a constant that divides the stride by the quotient; a remainder by `d` keeps the class modulo
  `gcd(s, d)`; complements, negations, extensions and low extractions keep the stride, a select
  joins (`gcd` of both strides and the distance of their lower bounds), a concatenation steps by
  `gcd(s_hi·2^L, s_lo)`. Strides are 64-bit; one that does not fit is replaced by a divisor that does.
- **Transfers** for every kind, each exhaustively tested at W ≤ 4 over all known-bit input states and
  sampled above: carry-propagating add/sub; multiply low bits and trailing zeros; multiply-high leading
  zeros from ranges; division and remainder by constants and by ranges; shifts and rotates by constant
  and by symbolic counts (bounded by the count's range); counts; byte and bit permutations;
  pdep/pext; casts; select (join); compares decided from bits and ranges; extension ops through their
  declared transfer, width-validated. Three refinements read the node's structure as well as its
  operands' facts: a select between the operands of its own comparison (a minimum or maximum), a
  `concat` of a high product and its low product (the wide product), and a right shift by the
  value's own top bits, `a >>u (a >>u k)` (when the count is `t`, `a < (t + 1)·2^k`, so the
  result is below `2^k` wherever `2^t ≥ t + 1`: the data-dependent xorshift of murmur-style
  mixers changes only its low `k` bits).
- **Proofs** are tri-state and fail closed; `Unknown` is always legal. `Eq(a, b)` is `True` iff the
  handles are equal, `False` iff the facts conflict.
- **Constraints** (`Assumptions`, consumer-defined): facts about expressions
  (`assume(cx, e, facts)`) and 1-bit predicates assumed true or false (`assume_true`,
  `assume_false`), each numbered by a `ConstraintId` (its position). A constraint restricts values
  and never changes an operator's meaning, so every proof under constraints is valid wherever
  they hold. `predicates(cx)` expresses every original seed exactly as a Boolean premise,
  including signed/unsigned intervals, masks and strides. Native questions and SMT-LIB
  queries preserve these premises in proofs and counterexample replay. Propagation records
  the symbol-declaration revision: facts and simplification queries refresh original seeds
  when declarations change, rather than retaining withdrawn global bits. `refresh(cx)`
  also updates the set's propagation diagnostics while preserving constraint ids.
  Adding one propagates it, bounded at 4096 steps with 3 re-propagation rounds
  (`is_truncated` reports a stop):
  *backwards* through a backward transfer per operator (`facts/backward.rs`: bitwise with known
  bits, add/sub/odd-multiply low bits and constant offsets, constant shifts and rotations,
  permutations, bit counts, casts, extract/concat, select, comparisons against the other operand's
  range), and *between comparisons*: an assumed comparison of two expressions records their
  possible orderings (five worlds: unsigned and signed order, equal in both or neither), which
  decide every other comparison of the pair, in the overlay and in `prove_under`. Equalities are
  transitive: expressions assumed equal (or ordered so only equality is left) join one class
  (union-find, the lowest index represents it), and orderings are kept between classes, so
  `x == y`, `y == z`, `x != z` is a contradiction and `x == y`, `y <u w` decides `x <u w`. Every derived
  fact carries the constraints it rests on (`Reliance`, a 64-bit over-approximating set, from the
  64th constraint on tracked together). Contradictions make the set infeasible
  (`conflict()` names the constraints involved); an infeasible set proves every well-formed query
  and the engine proves nothing from it. Facts under constraints live in an overlay keyed by the
  set (pointer equality first), never pollute the base cache, and are computed only for nodes at
  or above the lowest constrained node; every node a query walks is cached in the overlay (those
  depending on no constraint with their base facts), so later queries stop at it. Propagation
  drops only the cached facts at or above a changed node, and re-propagates only from recorded
  facts whose operands have a changed node below them (each costing a step), so adding
  constraints takes linear work. A set used with another context, or kept across `clear`, is an
  error (`StaleExpr`, `ForeignExpr`) in every query and in `Engine::run`; the engine ignores an
  infeasible set (simplifies as without constraints). Sets are `Arc`-shared: a clone is O(1), and
  the first change to a shared clone copies it (adding to a set that is also the context's
  overlay key does not: the key is dropped instead). Validation: every backward transfer is sound exhaustively at
  W ≤ 3 and sampled at 4..6; end to end, facts, proofs, orderings and infeasibility are checked
  against every satisfying assignment; engine results are checked equal to their inputs wherever
  the constraints they rely on hold, exhaustively, and by z3 and bitwuzla at widths up to 64.
- **Public transfers.** `Facts::apply_un/apply_bin/apply_cmp`, `zext/sext/extract/concat/select`
  and `KnownBits::apply_un/apply_bin` expose the transfer functions (width-checked), so a host can
  compose facts for its own operations.
- **Declared known bits** (host-supplied facts for symbols). `Context::declare_known(s, k)`
  makes `k` part of symbol `s`'s meaning. The symbol's base facts are `k` instead of top, so
  every fact query, proof, guard and pass sees it without the per-run cost of assumptions: an
  exact copy in the memo key, an overlay, reliance.

  A result is equal to its input for every value of the symbols that agrees with their
  declarations. Everything that evaluates at invented points uses points fitted to the
  declarations (the engine's sampled verification, the search service's check), and
  `smtlib::export` asserts them.

  Declaring drops the base facts, the overlay and the memos, since all may rest on the old
  declaration. `Context::import` carries declarations and refuses a conflicting one. Only
  known bits are declared: they are what a compiler has (`computeKnownBits`), and points can
  be fitted to them exactly. Path conditions stay assumptions.
- **Storage (current).** The cache is a sparse map keyed by node, filled only for nodes that were
  queried or lie under a queried node (a `Facts` is 432 bytes). A compact dense tier for
  ≤ 128-bit nodes is planned once the engine's access pattern is measured (M4).
- **Enumeration.** `enumerate_values` returns every value the facts allow (from the unsigned range
  when it is narrow, from the known bits otherwise), so it includes every value the expression can
  take and may include impossible ones.
- **Validation.** Every transfer is sound exhaustively at W ≤ 3 over every known-bits state plus
  facts of random value sets and intervals, sampled at W = 4..8 and wide widths; the known-bits
  transfers of the bitwise, additive, constant-shift/rotate and cast operators are *optimal* at
  W ≤ 3 (equal to the best transformer). Planted transfer bugs, including precision-only ones, are
  used to check that the suite catches them.

---

## 6. The simplifier

### 6.1 Engine, strategy, run, outcome

```rust
pub struct Engine { /* Arc: linked rules, Strategy, dispatch nets, Verify, config hash */ }
impl Engine {
    pub fn standard() -> Engine;                               // built-in corpus, Strategy::standard()
    pub fn builder() -> EngineBuilder;                         // .builtin(), .program(p, &ledger),
                                                               // .unproven_program(p), .allow_unproven(b),
                                                               // .strategy(s), .verify(v), .build()
    pub fn simplify(&self, cx: &mut Context, e: Expr) -> Result<RootOutcome, Error>;
    pub fn run(&self, cx: &mut Context, roots: &[Expr], run: Run<'_>) -> Result<Outcome, Error>;
}
pub struct Run<'a> {
    pub allowance: Option<&'a mut Allowance>,   // caller-owned, shared across calls; None = none
    pub per_call: Budget,                       // caps on this call, applied inside the allowance
    pub admission: Admission,                   // per-root caps, checked before any work
    pub observer: Option<&'a mut dyn Observer>, pub hooks: Option<&'a dyn Hooks>,
    pub assumptions: Option<&'a Assumptions>, pub deadline: Option<Deadline<'a>>,
}
pub struct Outcome { pub roots: Vec<RootOutcome>, pub stats: Stats }   // roots[i] answers input i
pub struct RootOutcome { pub expr: Expr, pub changed: bool, pub end: End, pub relies_on: Reliance }
pub enum End { Completed, BudgetTerminated(Exhausted), Declined(Decline) }
pub enum Decline { AdmissionCap(Cap) }        // Unsupported(..) arrives with extension ops
```

- **Every root reports one outcome**, and `changed` is orthogonal: a root may be changed *and*
  budget-terminated. Roots may repeat and arrive in any order; each distinct root is processed once
  and output *i* always answers input *i*.
- A `BudgetTerminated` root is still **value-equivalent** to its input (every committed step preserves
  value), but it is not final. A call's budget or deadline stops the call; the context's per-query
  fact cap (`ContextConfig::fact_work`) or the matcher's per-application step cap only declines the
  rule at hand, the call goes on, and a root whose result depends on such a decline also ends
  `BudgetTerminated` (with `FactWork` or `MatchSteps`). `Completed` therefore always means final.
- A budget-terminated root keeps the work of the phase that was stopped (`Runner::salvage`): every
  node that phase finished is replaced by its result, every node it rewrote but had not finished
  by what the rewrite has become, and the nodes above are rebuilt over them, within the new-nodes
  cap (a node it cannot rebuild stays as it was, operands included). No rule or pass runs. The
  rebuilt nodes are charged, and so is the walk: the nodes the stopped phase had reached are
  charged already, and each node below them is a node visit, as in the phase's own walk. A node
  the budget does not cover stays as it was, so once node visits have run out a root costs no
  more than what its phases reached.
- `Engine` is `Send + Sync` and cheap to clone. `Context` is `Send`, not `Sync`. The engine never
  spawns threads.
- **Linking.** Every rule must be vouched for by its program's ledger (name and content hash), or the
  build fails (`BuildError::Unproven`) unless `allow_unproven` is set; unproven rules get sampled
  verification by default (§6.4). The built-in corpus is compiled once per process into an
  immutable cache (it never influences a result).

`Strategy` is named, typed and hashable policy:

```rust
pub enum Phase {
    Local { groups: Vec<String> },   // directed rules of these groups, bottom-up fixpoint
    FactFold, Linear, Xor, Bitwise, Compares, Casts, Demanded, LinearMba, Shuffle,  // passes (§8)
    Division,                        // divisions by constants (§8, deobfuscation only)
    Carries,                         // carry networks, proved (§8, deobfuscation only, feature "prove")
    Words,                           // limb arithmetic read as arithmetic on the words (§8, deobfuscation only)
    Invert,                          // equalities through invertible maps (§8.1)
    // M6: Mba(MbaConfig); later: Raise (display idioms, last phase only)
}
pub struct Strategy { pub name: Cow<'static, str>, pub phases: Vec<Phase>, pub max_rounds: u8,
                      pub float_values: bool, pub sharing: Sharing, pub max_region: u32 }
pub enum Sharing { Roots /* default */, Ignored }
// Strategy::standard(), Strategy::deobfuscate(), Strategy::compile(), Strategy::new(name, phases),
// .with_max_rounds(n), .with_sharing(s), .with_max_region(n)
```

Phases run in order within a round; rounds repeat until nothing changes or `max_rounds` is reached.
A `Local` phase reaches its fixpoint within one round by itself; rounds exist for the interplay of
phases. A run that ends at `max_rounds` with its last round still changing the root is counted
(`Stats::rounds_capped`): its result is as valid as any, but running it again may go further.
So is a call that stops running roots again for what they share (§8, three times at most) while
one is still changing (`Stats::reruns_capped`).

`sharing` and `max_region` are the passes' commit policy (§8).
- **`Sharing::Roots`, the default.** The commit rule counts the nodes a rewrite frees against
  the uses from every root of the call. A decision that sharing made is not final (§6.5). With
  every value of a function as a root, it is made again for each root, so the call's cost grows
  with the function's size.
- **`Sharing::Ignored`.** The rule counts only the uses inside the region below the node, so a
  decision depends on the node alone. Every result is final and memoized, and a node is decided
  once per context. A committed rewrite still shrinks that node's own DAG, but may keep alive a
  subterm another root uses.
- **`max_region`** (1024 by default) caps the region and the candidate the rule examines, and
  (up to 256) the demanded-bits pass's visits per operand. A region cut short counts fewer
  nodes freed, so fewer rewrites commit, never a wrong one.

The policy enters the engine's id only when it is not the default, so default engines keep
their ids and contexts their memos.

**Host rewrites** (`engine::Rewrite`) are Rust code linked at run time
(`EngineBuilder::rewrite`, `trusted_rewrite`). They join `Local` phases by group name, like a
program's groups, and are tried after the phase's rules through a `Site`: views, facts under
the run's assumptions and declared bits, and construction as engine work. With no static proof
of termination, a result commits only when `rules::order::ground_greater` shows it smaller than
the node (the order every directed rule decreases), so rules and host rewrites together keep
§6.5's termination argument. Results then pass §6.4's postconditions, with sampled
verification unless the rewrite is trusted, and a failing rewrite is quarantined for the call.
Name, revision and trust enter the configuration hash. `check::rewrite` tests one offline:
width, determinism, the order, and values at every node of host-given inputs and their
constant variations (exhaustive over few bits, sampled otherwise).

`bitwright::translate` is the host's IR in and out, without text. `Semantics` lowers an
instruction; `Lowering` maps host values to expressions and makes fresh symbols, optionally
declared, for values defined outside; `Raise` emits instructions for the nodes no host value
computes (hash-consing makes this value numbering). `Template` compiles text semantics once
per operand widths and instantiates by `Context::import` with the parameters mapped.

`Strategy::compile()` is `[FactFold, Local(core), Linear, Xor, Casts, Invert, Compares,
Bitwise, Local(core)]`, one round, `Sharing::Ignored`, `max_region` 64: for a compiler, which
simplifies every value of every function. Demanded bits is left out: measured on the `compile/*`
workload, deciding it node by node made results larger and cost a quarter of the time.

### 6.2 Budgets and allowances

```rust
pub struct Budget { pub node_visits: u64, pub candidates: u64, pub match_steps: u64,
                    pub rewrites: u64, pub new_nodes: u64, pub fact_work: u64,
                    pub pass_work: u64, pub mba_calls: u64, pub mba_steps: u64,
                    pub eqsat_nodes: u64, pub eqsat_work: u64 }                   // #[non_exhaustive]
// Budget::UNLIMITED, Budget::ZERO, Budget::fuel(f) (every cap scaled by one number),
// Budget::default() == Budget::fuel(1 << 22) (generous per-call caps)
pub enum Exhausted { NodeVisits, Candidates, MatchSteps, Rewrites, NewNodes, FactWork,
                     PassWork, MbaCalls, EqsatNodes, EqsatWork, Deadline, ArenaCapacity,
                     MbaSteps }                                                   // #[non_exhaustive]
pub struct Allowance { /* remaining: Budget, spent: Budget */ }
pub trait Clock { fn now_ticks(&self) -> u64; }
pub struct Deadline<'a> { pub clock: &'a dyn Clock, pub at: u64, pub check_every: u32 }
pub struct Admission { pub max_root_height: u32, pub max_root_tree_size: u32,
                       pub max_root_dag_size: Option<u32> }
```

- An `Allowance` is a spendable account that can span every call of a unit of work (for example every
  block of one pass). **Spent work is never refunded.** A call's effective limit is the minimum of
  its `per_call` budget and what remains of the allowance. Budgets for passes, MBA and search join
  the struct with their milestones (it is `#[non_exhaustive]`).
- Charging is by a fixed schedule: one per node visit, per candidate after the dispatch prefilter,
  per matcher step (pattern/node pair), per committed rewrite, per created node, and per fact
  transfer run for a guard (each fact query is capped by what remains, so the budget is never
  overrun); sampled verification charges one visit per node it evaluates, and a node answered from
  the memo is free. Budgets are therefore deterministic; deadlines are not, and are for hosts that
  prefer wall-clock bounds. A passed deadline stays passed: every later root of the call stops too.
- **Admission is checked first**, from O(1) node metadata (height, tree size) and, if requested, a
  bounded `dag_size`. A declined root costs no visits.

### 6.3 The `Local` phase

An iterative post-order over the reachable DAG of all roots, with one shared memo per phase:

1. Rebuild node *n* from its already-normal children through the builder (which canonicalizes and
   folds); if that makes a different node, normalize that node instead.
2. Look up candidates in the **dispatch net**: root operator, then per-operand operator masks
   (commutative roots in either order), giving a short candidate slice in priority order (the
   phase's group order, then source order). The net is a pure prefilter, tested as such.
3. For each candidate: the matcher (a complete backtracking search, §7.3, under a per-application
   step budget), the rule's width admission, then the guard. **A rejection moves to the next
   candidate.**
4. On acceptance, the template is instantiated through the builder, the postconditions run (§6.4),
   and the result is normalized in turn (a rewrite can create a new redex at the same node). There is
   no recursion: 10^5-deep chains are processed with an explicit stack.
5. When no candidate applies, *n* is normal. It is memoized as final only if no candidate was
   declined for lack of work (a capped fact query, an exhausted matcher step budget, no fact budget)
   and all of its operands were final; otherwise the result is kept for this call only, so a later
   call with more budget still reaches the true normal form. This holds through rewrites: a node
   rewritten by a later candidate after an earlier one was declined for lack of work is not final
   either, and neither is a node that skipped a rule quarantined for the call.

**Guards** are evaluated directly over the rule IR: pure parts from the constant parameters, fact
predicates from the context's facts (under the run's assumptions, if any). A fact query that hits
the context's per-query work cap answers "unknown", which declines the rule and marks the node as not
final.

### 6.4 Postconditions (every application, by a rule or a pass)

- The result width equals the matched width. The compiler proves it; a violation (a compiler bug or a
  malformed program) rejects the rewrite and quarantines the rule for the call.
- `Hooks::admit(cx, before, after, by)` is a deterministic host veto; `by` is `By::Rule(&Rule)`
  or `By::Pass(name)`. A rule or pass that fails a width, verification or tripwire check is
  quarantined for the call: it is not tried again on any node or root, and a result it might
  have changed is not final.
- `Verify { sampled_points, unproven_points, tripwire, termination }`: sampled evaluation of both
  sides at points seeded per symbol (by default 16 points for unproven rules only; a failure
  quarantines the rule; values are cached per node for the call, so verification is linear in the
  DAG), the fact tripwire (both sides' facts must meet), and, for rules, the ground termination
  order (the result must not be shown larger; a comparison undecided because tree sizes saturate is
  no evidence against the compiler's static proof and accepts). Passes are held to their own commit
  rule (§8) instead of the termination order. `Verify::strict()` turns everything on and is
  used by the engine tests. A rewrite that relied on constraints is compared only at the points
  where those constraints hold (sampled points ignore constraints, so a rewrite valid only under
  them would otherwise be rejected and its rule quarantined).

### 6.5 Termination

- Every `Local` rule satisfies, checked at compile time: (i) the variable condition, `occ_rhs(x) ≤
  occ_lhs(x)`; (ii) a strict decrease of a Knuth–Bendix order: total weight (every operator ≥ 1,
  variables and constants 1), then operator precedence (for example `Sub > Add`, `Mul > Shl`,
  `Add > Or`) to orient cost-neutral canonicalizations.
- The order is monotone and stable under substitution, so rewriting anywhere in a term strictly
  decreases the whole term: the system terminates, and a template can never rebuild an ancestor that
  is still being reduced.
- Passes commit only when the DAG gets strictly smaller (§8), so the rules' order and the passes'
  size decrease together bound every chain of changes made at one node; rounds are capped by
  `max_rounds`.
- A pass's decrease is measured in the DAG at hand, with its sharing, but its result for a node
  is remembered and reused wherever the node appears. A remembered result can therefore rebuild
  a node that a pass has just rewritten away: seen with the MBA phase, where a sub-product's
  answer (smaller alone) rebuilt its parent's previous form, whose answer (smaller where the
  sub-product's operand was shared) held the sub-product again, 10,534 times until the budget
  stopped it. The walk cuts such cycles in favor of the rewrite, not final: in a pass's phase a
  node is not rebuilt over its operands' results into one a pass rewrote it from in the same
  call, in any phase not into one whose own result is still being worked out, and a node
  rewritten into such a one takes it (`Stats::cycles_cut` counts them). So the call settles on
  the rewrite's form in the round that made it. Rules' phases rebuild freely: their rewrites
  decrease the order above and cannot cycle.
- Rule terms are compared as the builder stores them (closed and constant-only subterms are one
  constant, comparisons in stored form, commutative operands as a multiset; §7.3), so
  construction canonicalization of a template does not undo the decrease. This is tested: every
  application of every built-in rule on random instances strictly decreases the ground order on
  the actual nodes (`rules::order::ground_greater`), which the engine can also assert. Normal-form passes commit only on
  a strict decrease of DAG cost (§8). `max_rounds` bounds the pass/rule interplay deterministically.
- An `identity` whose authored direction does not decrease the order is not a directed rule at all; it
  is available only to the search service (§10).

### 6.6 Memo

The memo lives in the `Context`: per phase, a map from node to its completed result. Its key (the
epoch) is the engine's configuration hash (linked rule ids and proof status, strategy, verification
settings) combined with the presence of hooks and their revision, plus an exact copy of the run's
assumptions. Up to three inactive sets of phase results can be retained across epoch changes.
Only final results enter the per-node memo. A budget stop, deadline, capped fact query or
provisional word rewrite can require fresh work. Each stored result keeps the constraints its
rewrites relied on, so a memo hit reports the same `RootOutcome::relies_on` as the run that
filled it. The [whole-batch entry](#8-normal-form-passes) has a separate lifetime and is
discarded when the epoch changes.

### 6.7 Telemetry and hooks

`Stats` is always collected (plain counters): visits, memo hits, candidates, matcher steps, the
decline taxonomy (no match, guard false, degraded for lack of work, applied without change), rewrites, host vetoes,
postcondition rejections and quarantines, new nodes, fact work, rounds (and the runs and calls
that stopped at a cap of the driver's own, `rounds_capped` and `reruns_capped`), and the
root-outcome matrix {completed, budget-terminated} × {unchanged, changed} plus declined roots.
**No-op work is a first-class number.**

`Observer` receives per-rule events (candidate, no match, guard false, degraded, no change, applied,
vetoed, rejected) and structural ones: `Root` when a distinct root's work begins (again, with
`again`, when sharing let it be revisited), `PhaseBegin`/`PhaseEnd` around every phase of every
round (the end carries the root it left, the meter's delta over the phase and the limit that
stopped it, if any), `Stage` for a rewrite of the whole root outside the phases (the MBA
service's context push, case tables and opaque sweep), and `Relied` after an `Applied` that
holds only under some assumptions. Together they account for every change of the root: from
`Root` through each `Stage` and phase, the last root reported is the result. Near misses are
events too: `GuardFailed` (the guard predicate that did not hold, with its operands' nodes),
`NotSmaller` (a pass's candidate the commit rule dropped, with the nodes it needs and frees,
reported from `worth_building` and `pays`), and `Folded` (a rebuild the constructors turned into
another operator). With `Observer::detail` at `Detail::Explain`, each pass records its reasoning
for the step under way (`Runner::explain_with`) and `accept` emits it as `Explain` after the
`Applied` (any commit or rejection consumes it, so it never outlives its step). `Explanation` is
outside the compatibility promise: it follows the passes. With no observer the cost is one
predictable branch per event; the structural events are not built at all.
`RuleCensus` (per-rule counts) and `Trace` (every event, written out as JSON Lines with the
nodes they name, each root's result and the counters; deterministic, so traces diff) ship with
the library.

`Hooks { admit(cx, before, after, by) -> bool, fold_known(cx, e) -> bool, revision() -> u64 }` is
deterministic host policy (`fold_known` gates every pass that turns known bits into a constant:
fact folding and the demanded-bits pass); its revision enters the memo epoch. `Event::{Applied,
Vetoed, Rejected}` carry `by` as well, and `Stats` reports `pass_work` and per-pass counters.

### 6.8 Cache validity

| Cache | Owner | Stores | Depends on | Invalidated by |
|-|-|-|-|-|
| interner, node columns | Context generation | structure (immutable) | nothing | `clear()` |
| fact cache (base) | Context | completed transfers only | provider revision, symbol declarations | `clear()`, provider revision, `declare_known` |
| fact overlay | Context | facts under assumptions | assumptions and declaration revisions | new assumptions, changed declarations, `clear()` |
| rewrite memo (per phase) | Context | final results only | memo epoch (§6.6) | epoch change, `clear()` |
| analysis products | Context | exact values; bounded sizes as `AtLeast` | node only | `clear()` |
| eqsat memo | Context | completed candidates, stable declines | eqsat epoch | epoch change, `clear()` |
| MBA cache store | host (`MbaCacheStore`) | gate-accepted results, complete "no simpler" | solver, prover, trust, lowering and program versions (in the key) | never (content-addressed) |
| dispatch net, linked programs, registry | Engine / Arc | compiled tables | — | build a new engine |

No cache holds an `Expr` beyond the context generation that created it.

---

## 7. The rule language (`.bwr`)

### 7.1 Expression syntax (shared with the parser and printer)

Hacker's-Delight-style infix with explicit signedness and Rust precedence:

```text
| ^ &  << >>u >>s  + -  *  ~x -x   == != <u <=u >u >=u <s <=s >s >=s
udiv sdiv urem srem rotl rotr umulhi smulhi pdep pext popcnt clz ctz bswap bitrev
zext<N>(x) sext<N>(x) trunc<N>(x) extract<LO, N>(x) concat(h, l) select(c, a, b)   umin umax …
literals: 42  0xff  0b1010  -1  true  false        width ascription: e:W  (0xff:8, x:64)
symbols: name  #123 (integer key)  $7 (fresh key)  "any name"      shared subterms: let %0 = …; …
rule-only literals: ones  zero  one  smin_lit  smax_lit  lowmask(N)  bit(K)
extension ops: @acme.avgu(a, b)  @acme.divmod#1(a, b)
```

A bare `>>` is an error ("write `>>u` or `>>s`"); a bare `<` only opens width generics, so ordering
comparisons are always signed-explicit. There is no ternary operator (`select` keeps `:` free for width
ascription). Widths of symbols and literals are inferred by unification where possible. Parser
nesting is limited (128 levels in expression text, 64 in rule text, including width expressions)
so untrusted text cannot exhaust the stack; the printer binds
subterms with `let` well before that depth. `parse(print(e)) == e` is a tested property.

### 7.2 Rules and identities

```text
bitwright 1;                                    // language edition

group core.bitwise {
    /// Absorption. One orientation is authored; the compiler emits the others.
    #[example("(q | p) & p" => "p")]
    rule and_absorb_or<W>(x: W, y: W) { x & (x | y) => x }

    /// Unconditional identity: directed (it decreases the order) AND admissible to eqsat.
    identity add_and_or<W>(x: W, y: W) { (x & y) + (x | y) <=> x + y }

    /// Fact-guarded.
    rule and_mask_redundant<W>(x: W, c: const W) {
        x & c => x
        if zero_bits(x, ~c)
    }

    /// Proof-guarded (never an arithmetic adjacency guess that can wrap).
    rule eq_eq_distinct<W>(a: W, b: W, c: W) {
        (a == b) & (a == c) => false
        if proves(b != c)
    }
}

group core.arith {
    /// Does not decrease the order: eqsat-only (note BW0409).
    identity mul_distrib<W>(x: W, y: W, z: W) { x * (y + z) <=> x * y + x * z }

    rule mul_pow2<W>(x: W, c: const W) {
        x * c => x << k
        if is_pow2(c)
        let k: W = ctz(c)
    }
}

group core.casts {
    /// Sign extension spelled as "value | (sign word << W)". Needs U <= 2W to be exact.
    rule sext_from_sign_word<W, U>(a: W) where W < U, U <= 2 * W {
        zext<U>(a) | (zext<U>(a >>s (W - 1)) << W) => sext<U>(a)
    }
}
```

- **Parameters are declared**: `x: W` binds anything of width W; `c: const W` binds only constants;
  `sym` binds only symbols; `nonconst` binds anything else. Multiple width variables with linear
  constraints (`where W < U, U <= 2 * W`, and moduli such as `W % 8 == 0`).
- **Literals are bidirectionally typed** from context; an ambiguous literal is an error ("write
  `1:W`"). A width expression in value position (`W - 1`) becomes a literal at the inferred width.
  The compiler checks every width assignment the constraints admit: a rule that is ill-typed at any
  of them (a literal or width value that does not fit, an extract out of range) is rejected
  (BW0107, "add a `where` constraint"). Nothing is silently truncated.
- **Guards** (`if …`) combine, with `&&`, `||` and `!`:
  - *fact predicates*, answered by the fact engine and true only when proven: `zero_bits(x, m)`
    (every bit of `m` is zero in `x`), `one_bits(x, m)`, `nonzero(x)`, `disjoint(x, y)` (no bit can
    be one in both), and `proves(a OP b)` for a comparison of parameters, literals and `let`s;
  - *constant predicates* on `const` parameters: `is_pow2`, `is_lowmask`, `is_shifted_mask`;
  - *pure conditions*: comparisons and arithmetic over `const` parameters, literals and `let`s;
  - `one_use(e)`, where `e` is a parameter or a subterm written as in the pattern: the node it
    matched has one user, so the rewrite frees it (LLVM's `m_OneUse`). It is about sharing, not
    values: the checker, the prover and the exports take it as true, and so does an application
    outside the engine or under `Sharing::Ignored`. In the engine it is answered from the use
    counts of the live DAG (those of the passes' commit rule, counted on first need in a phase
    run), and a "no" from it leaves the node not final, since the sharing may change.

  Fact predicates are **monotone**: they may not appear under `!` (BW0106). A fact engine can only
  prove, never refute, so a guard must become no truer when the engine knows less. This is what lets
  the checker test a rule against exact facts and conclude it is sound for every sound, weaker fact
  engine (§7.4). Masks and `let`s are constant computations (BW0105); a `let` is evaluated once per
  application, and an application whose `let` is undefined does not fire.
- **Casts carry their target width as a type argument**; matching binds widths from node widths and
  never allocates.
- **Floating point** (§3.5) is written as in the text syntax with the format as width expressions,
  `fp.mul.r<E, S>(x, y)` over operands of width `E + S` (`RNode::Fp`), plus constants such as
  `fp.one<E, S>` (`Literal::Float`). A parameter `r: rm` is a rounding-mode variable (`Rule::modes`,
  at most two): the matcher binds it and `E` from the node's `aux`, the checker and the SMT export
  enumerate its five values, and an assignment of a rule's variables lists the modes after the
  widths. The operations the builder composes from bit-vector kinds (neg, abs, copysign, sub, gt,
  ge, the tests) desugar to those compositions, so their patterns match what the builder makes.
- **The template's width must equal the pattern's width** (compile error otherwise). Every template
  variable must be bound.
- **`identity` vs `rule`** is explicit and checked at three levels: syntax (an identity has no `if`,
  `let`, capture kinds or extension ops, and uses `<=>`; `where` may only constrain widths); compiler
  (every variable occurs on both sides; the kind is part of the rule id); checker (identities are
  proven with no oracles and get the `unconditional` evidence tag). A `rule`, even a guard-free one, is
  never treated as an equation.

### 7.3 Compile pipeline

```text
.bwr ─lex→ tokens ─parse→ RuleIr (names resolved, sorts unified, widths linear)
     ─check→ static checks (guard monotone, purity, identity restrictions, every parameter bound)
     ─type→ every admitted width assignment well formed ─order→ KBO ─identify→ RuleId
     ─lint→ reachability through the construction canonicalizer, examples
     └─ RuleProgram (owned)   [CompileLimits bound untrusted text]
```

`RuleIr` is public and read-only (`#[non_exhaustive]` enums) so the checker, lints, SMT export and
third-party tools share one representation.

**The built-in corpus is embedded source**, compiled at run time from `include_str!`, not emitted as
generated Rust tables. Compiling it takes well under a millisecond per rule, it keeps one code path
for built-in and user rules, and there is no generated code to keep in sync. If the engine
(§6) later needs pre-built dispatch tables, they are derived from the `RuleProgram` at engine build
time. Guards are evaluated directly over `RuleIr`; a bytecode form is introduced only if the engine
measures the interpreter as a cost.

**Width validation** (BW0107) runs over a representative domain: every width for a rule with one
width variable; every width to 64 plus boundary widths up to 512 for two; every width to 16 plus
boundary widths for three. Validation is a diagnostic aid, not the safety argument: the matcher
refuses any width assignment at which the constraints fail or any part of the rule is not well
formed (the same `admitted` test the checker uses), so a width the compiler did not visit can
never produce a wrong rewrite. Validation work is bounded by `CompileLimits::max_work`, nesting
by the depth limits, width expressions by a magnitude bound, and diagnostics by
`CompileLimits::max_diagnostics`. Every width variable must be determined by the pattern (BW0102);
a `let` may use only earlier `let`s; conditions are values only under `&&`, `||` and `!`.

**Rule identity.** `RuleId` is a 128-bit hash of the normalized `RuleIr` (kind, number of width
variables, constraints, parameter kinds and widths, and every node with its sort, across pattern,
template, guard and lets), independent of name, file, position, docs and examples. The name
`group::rule` must be unique. Priority is source order within a group; there are no numeric priorities.

**Rule application** (`rules::apply`, internal) is the reference reading of a rule by the engine:
the reference matcher binds parameters and width variables (a complete backtracking search over the
operand orders of commutative nodes, with width expressions bound as soon as they have one unknown
and closed subterms such as `W - 1` compared as values once every width is bound; a step budget
bounds the search, and a search over budget is no match), the guard is answered from the
context's facts, and the template is built through the canonicalizing constructors. The engine's fast matcher (M4) is tested differentially against it.

### 7.4 Soundness gate

**Obligation.** For every width assignment satisfying the constraints and every value of the
parameters, if the guard holds then `lhs = rhs`. The checker evaluates fact predicates *exactly*
(`zero_bits(x, m)` is `x & m == 0` on the concrete value). Because fact predicates are monotone
(§7.2), any sound fact engine makes a guard true on a subset of the cases the exact reading does, so
**a rule proven this way is sound for every sound fact engine**: rule soundness and fact-engine
soundness are verified separately (§5 has its own suite).

**Evidence** (derived, never declared) is recorded per rule:

| Part | Meaning (defaults of `CheckConfig`) |
|-|-|
| exhaustive | every admitted width assignment with all widths ≤ 6 and every assignment of the parameters, when the parameters total ≤ 16 bits (`thorough()`: ≤ 8 and 24 bits; at most 40 bits are ever enumerated) |
| sampled | the widths `7, 8, 9, 12, 16, 31, 32, 33, 63, 64, 65, 96, 127, 128, 129, 192, 255, 256, 257, 384, 511, 512` (as admitted) × 64 boundary-biased points (0, 1, −1, smin, smax, powers of two, short values) from a fixed seed; half of the points are *steered* toward the guard (a `proves(y == e)` sets `y` from `e`, `zero_bits` clears the mask, `is_pow2` picks a power of two, …) |
| fired | per tier, how many checked cases satisfied the guard |
| complete | every admitted width assignment was covered exhaustively |
| SMT (feature `smtlib`) | `smtlib::rule_obligation(rule, widths)`: the negated obligation at an admitted width assignment, translated from the rule IR itself (not through the builder, whose folding would stand between the rule and the proof); `unsat` from any SMT-LIB 2.6 solver proves the rule there. Fact predicates read as the value statements they make (`zero_bits(x, m)` is `x & m = 0`). bitwright never runs a solver, so this is not recorded in the ledger; the nightly suite proves every built-in rule with z3 and with bitwuzla at up to 8 admitted assignments with widths up to 512 |

The verdict is `Sound` only when there is no counterexample, the guard held in the exhaustive
tier, and either the check is complete or the guard also held in the sampled tier; otherwise it is
`Inconclusive` with the missing tier named. This is testing, not proof: above the exhaustive
widths a rule is sampled, and a guard that only holds at values neither the boundary bias nor the
steering produces can hide a defect. Proof at wide widths is the SMT export's job. An unsound rule
yields a `Counterexample` in the expression syntax, for example
`W = 2; x = 0x0:2: lhs = 0x3:2, rhs = 0x1:2`.

The **built-in corpus** must be `Sound` with at least one guard-true case per rule, in `cargo test`.
`check::check_examples` applies each rule to its `#[example]` inputs and compares the results
(part of every `RuleCheck`, and failing `bitwright check`); every built-in example holds.
Three further tests hold every built-in rule to its engine-side reading: each `#[example]` must fire
through rule application and produce the stated result; random instances of each pattern (parameters
replaced by random subexpressions, constants biased to powers of two and masks) are rewritten and the
result is compared with the input exhaustively over its symbols; and a fixture program covers the
guard and template features the corpus does not use. The random-instance test also asserts that
every application strictly decreases the ground termination order (§6.5). These catch matcher, guard and template bugs
that the semantic obligation cannot see (each was mutation-tested with planted bugs).

**Negative fixtures.** Deliberately unsound rules (for example `sext_from_sign_word` without
`U <= 2 * W`, and a comparison merge guarded by `b <=s c - 1`, which wraps at the signed minimum)
must each be refuted with a counterexample; malformed rules must each be rejected with their code.

**The ledger.** Each built-in `.bwr` has a generated `.bwr.proof`: sorted text, one record per
`Sound` rule with its id, kind and evidence (refuted and inconclusive rules are not entered). A test recomputes it and fails on any difference, so the ledger cannot
vouch for anything that was not proven. The engine (M4) refuses to link a rule the ledger does not
vouch for, unless the builder explicitly allows unproven rules (counted in its statistics).

### 7.5 Diagnostics and lints

Diagnostics carry stable codes and byte spans, and render rustc style with `file:line:col`. Errors
are never suppressible; `#[allow(..)]` accepts only the lints marked *allowable*. `rules::explain(code)`
(and `bitwright explain`) says what each code means and how to fix it; a test fails when the
compiler emits a code without an explanation. `bitwright catalog` renders a rule file (by default
the built-in rules, `rules::builtin_sources()`) as Markdown: per group, each rule's doc comment,
text, kind (rewrite, identity directed and searchable, or search-only identity) and examples.

| Code | Level | Meaning |
|-|-|-|
| BW0001–BW0004 | error | syntax, unknown attribute, missing `bitwright 1;` header, duplicate group or rule |
| BW0100–BW0107 | error | limits, sort/width mismatch, unknown width variable, bad literal or parameter, misplaced or malformed predicate, impure mask or `let`, negated fact predicate, ill-typed at an admitted width |
| BW0302 | error | a `rule` fails the order decrease or the variable condition (it could loop) |
| BW0304 | error | an `identity` uses a guard, `let`, capture kind or extension op, or a variable on one side only |
| BW0402 | warn, allowable | unreachable: construction canonicalization rewrites every instance of the pattern (constant on the left, `ugt`, all-constant, …) |
| BW0407 | note, allowable | no `#[example]` (the built-in corpus has one for every rule) |
| BW0409 | note | an identity that does not decrease the order is eqsat-only |

Planned after 0.1: shadowing by an earlier rule, a guard never true, authored commutative
variants, width-instantiation copies, subsumption by a pass, and guard-free rules that could be
identities.

The **construction table and every normal-form pass** have their own obligation tests (exhaustive at
W ≤ 6 over generated inputs from each pass's fragment), so the gate covers every transformation the
library performs, not only rules.

---

## 8. Normal-form passes

Every pass runs in the same iterative walk as `Local` (operands first, a per-phase memo of final
results in the context), proposes a replacement for the *region* rooted at a node (the subgraph of
the pass's fragment, down to its *atoms*), and builds it through the builder.

**Cost of a rewrite.** Normally a candidate is committed only when the nodes it
needs (those not already in the region or atoms, counted against the structure, not against which
nodes happen to exist in the arena) are fewer than the nodes replacing the region frees. A node is
freed when every use of it comes from freed nodes, with uses counted over the live DAG of the call
(the current version of every root), kept up to date as nodes are created and replaced. A node
that takes another's place (its rewrite, or its rebuild over rewritten operands) counts the uses
of the one it replaced until the walk has rebuilt those users over it, and is live though the
arena held it before the phase: without that, a node several users share looked like one a
rewrite at the first of them could free (`x & (p & z)` beside `popcnt(p & z)` was put in order
as `p & x & z`, a second copy of the chain). The region is bounded (the nodes nearest the root),
which only under-counts what is freed. With `Sharing::Roots`, a live use outside
the region generally keeps that node in the cost estimate.
Linear, xor and bitwise candidates are costed from their form before they are built, so a
rejected candidate builds nothing.

With `Sharing::Roots`, another output can keep an operand alive. The per-phase memo key
omits the set of sibling roots. Word rewrites whose cost depends on sharing therefore
recheck the current roots. A rewrite useful alone can cost more alongside a sibling.
A refusal caused by sharing may cease to apply once the sibling disappears. The
[batch benchmark](word-predicates.md#shared-outputs-and-cache-reuse) measures the extra work.

For four or more distinct roots, the engine can maintain the sibling graph between
active roots in a call. A reachable parent contributes its outgoing edges once.
Removing the last reference to a non-root removes those edges recursively. The
count of each alias is separate from reachability by actual edges. A newly learned
alias invalidates the sibling summary when it can affect the next root. Updating
the summary charges the same number of nodes as a new traversal. Tight budgets
and deadlines retain the ordinary walk. Candidate selection in the view, class and
demanded-bits passes can consult this exact reachability when it fits the existing
4,096-node limit. Larger sets retain the original traversal order and prefix.

The context can also keep one completed, sharing-dependent batch of 2–512 slots.
The key includes the whole ordered sequence of input IDs, duplicates included.
The result is eligible only with default budgets and admission, no observers,
deadlines, hooks, assumptions, host rewrites, declared facts, extension registry
or MBA service. A call that learned a new Local, Linear or Casts alias must
reconsider earlier prices on its next run. Interrupted calls, quarantines,
unsettled rounds and incomplete retries cannot populate this entry. A different
request or memo epoch discards it. A hit returns one result per input slot and
counts completed roots and memo hits per distinct input. A provisional word
rewrite or refusal stays out of the per-node memo.

Some directed rewrites allow equal cost, including `Division` replacing a bare
`umulhi(x, M)` by the `udiv` it equals and `Compares` reducing the width of
a comparison of extended operands. Every commit goes through the postconditions and the
host veto (§6.4). Per-node descriptions are cached for the call and derived from a node's own
structure. Work is charged to `Budget::pass_work`, fact queries to `fact_work`; `Stats::passes`
counts `{calls, noop, changed, rejected_cost, rejected, atomized}` per pass, and for a pass that
proves its candidates (`Carries`) `{proofs, proved, refuted, unknown}`.

| Pass | Fragment and algorithm |
|-|-|
| `FactFold` | A node whose facts pin one value becomes that constant, subject to `Hooks::fold_known`. |
| `Linear` | `c + Σ kᵢ·aᵢ` over Z/2^W through `+ − neg`, `~a = −a − 1`, multiplication by a constant, left shifts by a constant, and `\|`/`^` of operands the facts prove disjoint. Coefficients are `BitVec`s, so every width to 512 works; at most 64 terms a node: a longer sum is an atom of the sums over it, and keeps its whole form (up to 1024 terms), which a sum over it is read through where a term of one meets a term inside the other, so `(v0 + … + v99) − v0` is the other 99 terms. Emitted with atoms in canonical order, positive coefficients first, power-of-two coefficients as shifts, the constant last, or traded for complements where that is smaller: into a term of the same coefficient (`−x − 1` is `~x`), into a term of coefficient 1 beside another (`a + t + 1` is `a − ~t`), splitting one of coefficient 2 (`2·t + 1` is `t − ~t`), or complementing the negated rest (`−1 − 2·x` is `~(x << 1)`). Cancels additive masking. Terms that read one 1-bit condition (`zext`, `sext`, a select between constants, the carry of a partial-width `x + k` in `concat(H, trunc_j(x + k))`, `zext(trunc_j(x + k))` or `(x + k) & (2^j − 1)`) are read over one `zext` of it (`pass/conditions.rs`); a condition is keyed as `trunc_j(x) <u t` where its spelling allows (`<u`, `<=u`, a zero test of a run of bits or of an extraction) and up to polarity. Nodes a reading builds are not leaves of the commit rule, so they count. A product of three or more values (up to 256) is written with its factors in canonical order, multiplied left to right, so `a·b·c − c·b·a` is 0. |
| `Xor` | `k ⊕ ⊕ᵢ (aᵢ & mᵢ)` over GF(2)^W through `^`, `~x = x ⊕ ones`, `&`/`\|` with a constant (`x \| c = (x & ~c) ⊕ c`), and disjoint `\|`. At most 64 terms a node, and whole forms of up to 1024 for the xors over that, as in `Linear`. Cancels boolean masking over any number of atoms. A constant that misses every mask is emitted as `\| k`, each mask widened by `k`, when that leaves a mask out (so `x \| c` comes back as itself, after a cancellation too). Selects among the terms are read as the bilinear form `⊕ (cᵢ · vⱼ & mᵢⱼ)`, each `cᵢ` one bit of a node and each `vⱼ` a value: `select(c, t, e)` is `e ⊕ c·(t ⊕ e)`, its condition an xor of bits read through slices and xor forms (`extract<i, 1>(x ^ y)` is `x[i] ⊕ y[i]`). Products of one bit and one value meet across selects and across xors over the cap, so carry-less products of one multiplicand add up by their multipliers; the form is written with each value gated once, by the xor of its bits, and the values of one gate under one select. A select whose condition is the xor of more than 16 bits, or that reads as more than 64 products, stays an atom. |
| `Bitwise` | A pure bitwise function of ≤ 3 atoms (plus 0/ones) has an 8-bit truth table, exact at every width; it is replaced by the minimum-size form from a table of all 256 functions, found by a breadth-first search over expression sizes (computed once, verified exhaustively by the tests). Variables follow the atoms' canonical order; atoms the table ignores are pruned. A region of more than 3 atoms is an atom of the regions above it, which can hide that a function reads few of the atoms below: a node one of whose atoms is such a region is read again flat, over ≤ 6 atoms (a 64-entry table, one `u64`; regions of more than 6 are atoms, constants are atoms too; a node whose three-atom reading has no such atom has the same table, repeated), and when that table depends on ≤ 3 atoms other than the node itself it is written as their minimum form, so masking over more atoms cancels (`((a ^ m) & (b ^ n)) ^ ((a ^ m) & n) ^ (m & (b ^ n)) ^ (m & n)` is `a & b`). A node of more than 3 atoms is read by classes first (constants fold there). Variables move between atom sets by delta swaps, so a table costs a few word operations. A chain of `&` or of `\|` over three or more operands (up to 256) is written with its operands in canonical order, each once, and decided by an operand beside its complement: one node however it was parenthesized and ordered, so `(a & b & … & g) ^ (g & … & b & a)` is 0 over any number of atoms. Measured against 0.21.1: `simplify/standard/*` +0.6 % to +0.7 % instructions. Writing functions of 4 atoms or more (NPN classes) is a later option. |
| `Compares` | Boolean combinations of comparisons. For one operand pair: the five relations {EQ, (LTu,LTs), (LTu,GTs), (GTu,LTs), (GTu,GTs)}, each predicate a set, `& \| ^ ~` set operations, emitted when the set is one predicate, true or false (at W = 1 only three relations occur). For one operand against constants: exact unsigned interval sets (signed comparisons split at the sign boundary, at most 8 intervals), emitted as a comparison or the wrapped range check `x − lo <=u hi − lo`. Over a few atoms (the *order* reading, `pass/order.rs`): a combination of comparisons between up to 5 terms of one width, a term being an atom or a `select` between terms on such a condition (a minimum or maximum written out), is read in every total preorder the atoms can stand in (constants in their order, facts' disjoint ranges, `x & y <=u x`, `x <=u x \| y`, shifts, remainders and quotients by a nonzero divisor below their dividend, `x >>u s`, `udiv(x, d)` and `x >>s s` monotone), and emitted when it is one value, one comparison of two atoms, a part of itself, one atom, or a minimum or maximum of two. Checked exhaustively at W ≤ 6. `e == c` is also decided by the residues of `e` (`pass/residue.rs`: the low `k ≤ 4` bits of `+ − * neg ~ & \| ^` and constant shifts are a function of the leaves' low bits, tabled over up to 3 leaves): false when no residue matches `c`. |
| `Casts` | An extract/trunc is pushed through `+ − * neg` (low bits), `& \| ^ ~` and `select` (any bits), constant shifts (one straddling a truncation as the operand's low bits shifted at the narrow width), extensions, `concat` and nested extracts (re-indexing, becoming 0, or extending the remaining part); above bit `lo`, through `+ −` where the carry into `lo` is decided by the operands' known bits (run from bit 0 as a three-valued majority: a guard bit known zero in both stops it), adding a decided `± 1`, and through `*` where a factor's low `lo` bits are known zero; the whole bounded narrowing is compared with the original region. |
| `Demanded` | An operand observed only through some bits (`& c`, `\| c`, an extract, a constant shift) is simplified under that mask: masks that keep every demanded bit are dropped, constants that settle every demanded bit replace the operand, operands whose demanded bits the facts know become constants, arithmetic demands only its low prefix (where a constant becomes its residue modulo `2^k`, extended with zeros or its sign, the smaller; a nonzero one only, a zero one being the facts', under `fold_known`; and a factor of −1 there a negation), and shifts, extensions and `concat` re-index the mask. A sum whose terms read one condition several ways (see `Linear`) is read with them merged, modulo `2^j` for its low prefix of `j` bits, so a condition whose coefficient vanishes there is not read. A sum, difference or product demanded only in its low `k ≤ 4` bits is replaced by a constant or a leaf when its residues show those bits are one (`(x·x) & 1` is `x & 1`). |

In `Strategy::deobfuscate()` only, and all but `LinearMba` and `Words` in `Strategy::decompile()` (`LinearMba` and `Shuffle` added in M6, `Division` in 0.17,
`Carries` in 0.22, `Words` after 0.27):

| Pass | Fragment and algorithm |
|-|-|
| `LinearMba` | Linear combinations of bitwise functions of ≤ 6 atoms. The operands of `& \| ^` are read as bitwise: only `& \| ^ ~`, atoms, and 0 or all-ones constants may appear there, so a linear term or a non-uniform mask under a bitwise operator is an atom, and so is a node read both ways. Atoms are ordered canonically (by structure, not node index), so the result does not depend on construction order. Every bitwise function is an integer combination of conjunctions (`AND_∅ = −1`), bit by bit and so exactly in Z/2^W, so the values at the 2^t corners where every atom is 0 or all-ones determine the expression. A Möbius transform gives the conjunction coefficients; the emission is the cheapest of the affine form (when no conjunction of two or more atoms remains), the conjunction form `c + Σ k_S·AND_S` itself (any number of atoms), and `u₀ + Σ (u₀ − uₖ)·gₖ` over the distinct corner values, `gₖ` a minimum-form bitwise function (≤ 3 atoms). Only mixed regions (linear and bitwise operators) are considered. |
| `Division` | Multiply-high sequences of ≤ 64 bits (intermediates ≤ 128) that divide by a constant, as compilers emit them: `umulhi(x, M) >>u s`, the add-and-halve step for a multiplier of `W + 1` bits, a pre-shift, the product in a double-width register (`trunc((zext(x) · M) >>u k)`), and `smulhi` with `± x`, an arithmetic shift and a correction by the quotient's or the dividend's sign bit. From the multiplicand `n` (found below the node), the node is read as `floor((a·n + b) / c)` per interval of `n`, in 512-bit integers, through `+ − neg ~`, constant products and shifts, `umulhi`/`smulhi`, `udiv`/`sdiv` by constants, extensions, extracts, the add-and-halve step, and bitwise operations of values constant on the interval; an interval is split where a step's bits wrap or an operand that must be exact takes a few values (a sign bit), at most 8 pieces. On each piece `floor((a·n + b)/c) = floor(n/d)` (or the truncating quotient, by sign) is decided at ≤ 8 points: with `n = q·d + r`, the difference `q·(a·d − c) + a·r + b` is affine in `(q, r)`, so its extremes over the rows of `r` are at the ends of the first and last row and the corners of the full rows. The divisor comes from where the value first leaves 0. A dividend `x >>u j` merges into `udiv(x, d·2^j)` when that fits. The whole range of the input is tried first, then the facts' bounds on it (a multiplier exact only below a bound). In a linear sum, `c·x − c·d·q` over `q = udiv(x, d)` (or `sdiv`) and `c·x − c·(udiv(x, y)·y)` become `c·rem`. Checked exhaustively: every multiplier and shift of every form at W ≤ 8 (unsigned to 10) is rewritten exactly when it divides, and every divisor at W ≤ 10 with the Hacker's Delight magics. Only in `Strategy::deobfuscate()`: it undoes strength reduction. |
| `Shuffle` | Values of ≤ 128 bits assembled from bit slices: every output bit is traced to a constant or to one bit of a source through `&` with a constant, `\|` (with constant-one bits), `^`/`+` of pieces whose traced bits do not overlap, constant shifts and rotations, extensions, `extract`, `concat` and `bswap`. A fully traced value is re-emitted as the source, a rotation, a byte swap, one source in place with constant bits (`(s & ~zeros) \| ones`), or a `concat` of slices and constant runs. |
| `Carries` | Carry and borrow networks (feature `prove`): a parallel-prefix adder or subtractor of ≤ 64 bits, a ripple chain written out of up to about 40. The region is `& \| ^ ~` and left shifts by constants over 1 to 3 atoms, constants as leaves, at most 256 nodes, read when a bitwise operator in it reads a shift (what carries are): with shifts only above a bitwise function `g`, `g << k` is affine only when `g` is an atom's complement or a constant (forms the other passes give) or at its lowest bit (`k = W − 1`, no smaller than a minimal `g << k`), and without a shift it is the bitwise pass's. A right shift by a constant or a mask whose region is one value through `& | ^ ~ + − neg *` and constant shifts, at least 6 nodes that multiply or shift right and add (how bits are counted in parallel), is compared with `popcnt`, `ctz` and `clz` of the value at the same points, and replaced by the one that agrees once the prover proves it (the SWAR population count). Below a `concat` the region is read through slices instead: also `+ − neg`, `extract`, `zext`, `sext` and `<u` of at most 64 bits (each lane value at its node's width), over 1 to 3 atoms of the `concat`'s width, read when it both takes an `extract` and adds; so a sum split at any boundary with its carry written out is fitted, proved and recombined. Shifts of one atom alone are `2^k·a` exactly and need no proof (a single shift is its own form). Otherwise, read as a function `f` of its atoms, the only affine form it can be is `c = f(0,…,0)`, `aᵢ = f(eᵢ) − c`; `c + Σ aᵢ·xᵢ` is compared with `f` at 64 fixed points (the fit's; the boundary values 0, 1, all-ones, the sign bit and all-ones without it, a grid of them over two or three atoms; `c`, `−c`, `c + 1` and `~c` on one atom for up to four of the region's constants `c`, where a sum with `c` carries far; and seeded pseudo-random values, plain, sparse and dense, for long carries; the first 16 first, so a region that fails there is not evaluated at the rest), which rejects almost every other region (a truncated or miswired prefix tree, and the partial sums of a chain, among them), and costed against the region like the other passes' candidates, so no proof is spent on a form the commit rule refuses. Then the native prover decides the identity, on a copy of the region in a scratch context where each atom is a fresh symbol: an identity over free symbols holds at any values of the atoms (their facts and the run's assumptions are not needed), and the engine's arena, memo and use counts are not touched; the prover's own simplification is off, so the pass never re-enters the engine, and there is no certificate. Only a proof commits (as the linear pass's emission); a network wrong at inputs the points miss is refuted. A proof is capped at 2^16 AIG nodes and 2^22 propagations (3.4 times the 64-bit prefix subtractor's 1.24 M; the adder takes 0.54 M, the 32-bit ones 0.11 M and 0.22 M; a 40-bit ripple adder about 3.2 M, and from 48 bits on a ripple chain is past the cap) and runs within what is left of the pass work, charged its AIG nodes plus 4 units of pass work a propagation (85 to 100 ns a propagation against 20 to 40 ns a unit of the other passes' work), as the MBA certifier's symbolic comparison runs: stopped by what is left, the node is not final (the root ends `BudgetTerminated(PassWork)`). Refuted, too large and undecided within the caps are final: the caps are the pass's own, so the answer is the same under any budget; and a region holding a node left undecided is not read again in the call (it is larger still), so a chain past the caps costs one capped proof. The walk is charged a unit a node and the evaluation a unit per 8 lanes of a node. The MBA certifier's bit-serial carry certificate (§9) decides the same identities only for shifts of at most 8 and 32 bits of carry state, so the prover is the general path. Measured against 0.21.1: `simplify/mba/*` +1.6 % to +1.8 % instructions, `simplify/mba-native/*` −2.8 % to −2.9 % (smaller results). |
| `Words` | Limb arithmetic read as arithmetic on the words: digits of wide values computed apart, the carries and borrows between them written as comparisons of the digits below (`(a >>u k) + (b >>u k) + zext(trunc<k>(a + b) <u trunc<k>(a))`), XORs spelled `x + y − 2·(x & y)` and products by constants done digit by digit, constants added limb by limb, registers read limb by limb through `select`s; and operations of many operands (XORs, sums, ANDs, ORs) as one value whatever the order and the grouping they were written in. Every node of at most 64 bits is read as an integer *form* `c + Σ kᵢ·tᵢ` over the integers (`i128` coefficients below `2^100`, at most 256 terms; past a bound the node is an atom), the atoms `tᵢ` being nodes, `floor(F / 2^k)` of a form, `(X mod 2^p) & (Y mod 2^p)` of two forms, the XOR of up to 256 forms as integers (values that are not negative), and a choice `C ? A : B`. A slice is two floors; a result that may wrap at `w` bits is `S − 2^w·floor(S / 2^w)`, the floor dropped where the bounds of `S` put it in `[0, 2^w)`. The bounds are interval arithmetic over the atoms' bounds, which come from the nodes' facts, with three rules: `α·x + β·y + γ·(x & y) + δ·(x ^ y)` is bounded bit by bit (an operand that is one wider atom read by its low bits); `R − 2^k·floor(R / 2^k)` is a digit, in `[0, 2^k)`; and so is `floor(R / 2^a) − 2^(b − a)·floor(R / 2^b)`, in `[0, 2^(b − a))`. `x \| y` and `x ^ y` are sums where the known bits say no bit is set in both, else `x + y − (x & y)` and an XOR (below); `x <u y` is `−floor((x − y) / 2^k)` at any `k` both fit in, and its complement `y <=u x` however it is spelled (`(x == y) \| (y <u x)`, as a virtual machine writes it); `x == y` is `floor(d / 2^k) − floor((d − 1) / 2^k)` for `d = x − y` read through wrapping sums; `[g = 0] & c \| [x <u y]` is a sum when `x − y` is `g − 1 + c` modulo `2^k` (a carry with a carry in) or `−g − 1 + c` (a borrow with a borrow in), written as the carry the high digits meet; a `select` between two values a constant apart modulo the width (`x − t` and `x + ~t`, each wrapped on its own) is the one plus the constant where the condition holds, wrapped. Floors are kept in one shape by identities of the integers: `floor((E + 2^k·Q) / 2^k) = floor(E / 2^k) + Q` (every coefficient leaves its multiple of `2^k` outside and keeps the residue nearest 0), `floor((floor(E / 2^a) + R) / 2^k) = floor((E + 2^a·R) / 2^(a + k))`, `floor((−E − 1) / 2^k) = −floor(E / 2^k) − 1` (the form whose first atom is positive stays), and the floor of one atom that takes two values is linear in it; an AND of two floors by the same `2^k` is the floor of the AND, the floor of an AND with a constant the AND of the floor, an AND with a run of ones a slice, and a choice between the same floor or slice of two forms that floor or slice of the choice (one taken from higher up than the other from where the other is, of a floor; a floor below `2^len` being its own low `len` bits: a register chosen between the low half of one and the high half of another). In that shape the digits' terms cancel by collecting terms: nothing is matched against a pattern of limb code and nothing is proved. An XOR has two readings, and three kinds of forms come of them. As an atom it is the XOR of its operands as integers, each once and in one order (by structure), the operands of an XOR among them its own, two of one gone, a constant kept beside them (all ones a complement, one run of ones slices): one value however it was grouped. One value with constants that are together one run of ones makes no atom: it is the value and a slice of it, as the plain forms have it. An XOR of operands that are all the same floor of forms is that floor of the XOR of the forms, and the floor of an XOR drops the operands below `2^k`, so the limbs of an XOR are slices of the one atom. An AND of two values (two bits or more) then has the relation `2·(x & y) = x + y − (x ^ y)` with the atom, and every sum is moved along the relations of its ANDs (and of the XORs a part of which and the rest are terms of it) to the member of its class with the fewest terms, an AND counted as two: `x + y − 2·(x & y)` is the atom, `(x ^ y) + 2·(x & y)` is `x + y`, an OR is `(x ^ y) + (x & y)`. The operands of an atom are the words truncations are of where those are not negative (`n` for `trunc<32>(n)`: the atom is then wider than the node, which is it modulo `2^w`, as a sum is), or, in the second kind of forms, the values as they are; a node's bounds are read for that and nowhere else. In the third kind, the plain forms, an XOR is `x + y − 2·(x & y)`, there are no atoms and no relations and a form has at most 40 terms: what the pass made before there were atoms, and what arithmetic done on an XOR in limbs is read by (its carries are the sum's). With the atoms, a chain of ANDs or of ORs of three operands or more (through at most 256 nodes) is read with its operands in one order, each once; and a choice against a constant is taken apart, `c ? K : b` being `K·c + (c ? 0 : b)` and `c ? a : K` being `K − K·c + (c ? a : 0)`, so that the same floor or slice of the other arm is that of the choice against 0 whatever digits of the constant each limb is chosen against, the floor of `q + μ·C + λ·(c ? A : 0)` (`C` the form of `c`; or with 0 and `B`) being the choice between the floors of what it is where `c` holds and where it does not. What is written back is decided on a whole root (at most 1024 nodes under it; a larger root is left to its operands), its nodes read in an order that does not depend on node indices (height, then the canonical order), the forms read anew for each root. A root is asked with the first kind of forms; with the second where an operand was taken for a word that is not its value; and with the plain ones where arithmetic was done on an XOR, a form was moved along a relation, a chain was put in order, a choice was taken apart or a form has more than 40 terms. The smallest root is taken, of two as small the plain forms', and the root that is the plain forms' answer is asked with them again whatever the atoms read there, so a root nothing of the kind is under is read as before, step by step. Where the atoms' answer is the smaller, the smallest is not known yet (an answer is asked in turn; the plain forms find in several steps what they find, each from the root the one before left, and the atoms' smaller root may be one nothing more is found from): both answers are built and followed to where nothing more is found, the plain forms' with the plain forms alone and the atoms' with every kind, the smallest answer taken at each step, and the end with the smaller DAG is taken, the atoms' of two as small; the nodes built on the way to the other are retired as a refused candidate's are. A later question may take twice the work of the first and 2^14 more (the plain forms at their own answer are not held to that), and once those not taken have cost a call 2^23 only the first is asked. From the root down, each node's form is written out as nodes in a scratch DAG, hash-consed with the expression's own: a part some node below already is (by its form modulo its width, or as the atom it is) is that node; `λ·G + λ·H − 2λ·(G & H)` is `λ·(G ^ H)` and with `−λ` `λ·(G \| H)`, and `λ·(G ^ H) + λ·(G & H)` is `λ·(G \| H)`; `λ·P·C + λ·(c ? 0 : B)` is `λ·(c ? P : B)`, and with `(c ? A : 0)` it is `λ·(c ? A : −P) + λ·P`; an XOR atom is the XORs of some of its operands that nodes below are, the longest first, and its other operands; the floors of one form `E` (each `floor(R / 2^k)` with `R ≡ E` modulo `2^k`) are runs of the bits of one word, weighted bit by bit, the word taking with it the multiples of its atoms and of 1 among the other terms and what cuts the high part of one of its atoms off (`−2^j·floor(t / 2^j)`: the word has the low bits of `t`), and a word `t + 2^j·R` read from bit `j` up written `floor(t / 2^j) + R` (as it was before the slice of `t` went into the floors); a floor known to be 0 or −1 is a sign-extended bit. Each node is written at its width and, where only its low `d` bits are read (a demand computed over the scratch DAG), as those bits extended and as any value of its width that has them, in up to three ways (with the words, without moving terms into them, without them), with at most as many new nodes as the root reaches only through it. A candidate is sized by what it adds to what the root reaches without the node (the root is built to count where the candidate is a node there was, above which nodes may become nodes there are), the smallest is taken where the root's DAG gets smaller, for all the node's users at once, and what was written earlier for the nodes above reads the node as it is now. The root so found replaces the old one by the commit rule (strictly smaller), compared at the verification points first as an unproven rule's application is, and is asked again until nothing is found, so a result is a fixed point. The pass asks in a round over a root the other phases left as it was, and in the one round past the strategy's last (what it writes of a root they are still folding takes the forms their questions read). A node under a root that was asked has no answer of its own (its result is not memoized: asked as a root it may have one). A question's work (scratch nodes and terms, 2 a unit of pass work) is capped at 2^23, the questions of a call at 2^26. |

Feature `deobf` keeps one planned item: a GF(2) linear-map normal form over rotations, shifts and
xors (which would also decide invertibility of maps with cyclic bit dependencies, such as
`x ^ rotl(x, a) ^ rotl(x, b)`). Mixer recognition and inversion, and the odd inverse, are in the
core (§8.1).

**Pipeline order is part of the contract:** `Strategy::deobfuscate()` is the standard pipeline with
`Division` after `Casts`, `Carries` (with feature `prove`), `LinearMba` and `Shuffle` after
`Bitwise`, and `Words` after `Demanded`. `Strategy::standard()` is `[FactFold, Local(core), Linear,
Xor, Casts, Invert, Compares, Bitwise, Demanded, Local(core)]` for up to 4 rounds (`Invert` before
`Compares`, so comparisons it solves are combined in the same round). Measured on a 700k-node
random chain of mixed bitwise and additive steps: 2.9 s in release, linear in size; other shapes
differ, and a deep DAG can exhaust the default visit budget before the later phases run.

**Corpus.** Local rules are written fresh, carry evidence and an example, and are added only when a
measurement (a firing census on a real corpus, or a missing-simplification report) shows a need the
passes do not cover; the seed corpus is 33 rules.

### 8.1 Invertibility (`Phase::Invert`, `Query::Injective`, `Query::Bijective`)

Hash comparisons are equalities through chains of invertible maps. An expression is read as a
chain of **layers** from a subexpression (the *inner* value) up to its root; a layer is one node
that is injective in one operand when the others (its *parameters*) are fixed:

| Layer | Kind | Preimage of a constant `c` |
|-|-|-|
| `~v`, `-v`, `bswap(v)`, `bitrev(v)` | bijective | the same operator of `c` |
| `v + k`, `v - k`, `k - v`, `v ^ k`, `rotl(v, k)`, `rotr(v, k)`, any `k` | bijective | the inverse operation |
| `v * k`, `k` proved odd (constant, known bit 0, or assumed) | bijective | `c · k⁻¹` (Newton's iteration) |
| `zext(v)`, `sext(v)`, `concat(v, k)`, `concat(k, v)` | injective | the part of `c`, if `c` is an image |
| extension output declared `Invertible::{Injective, Bijective}` in an argument | as declared | `ExtOp::invert`, checked by evaluation |
| a region of nodes over a hole, recovered bit by bit (below) | injective (bijective at one width) | recovered bit by bit, checked by evaluation |

A chain of layers is injective (bijective when every layer is); nothing else is claimed. A node
whose operands both depend on the inner value is a layer only as a **region**: the nodes between it
and a *hole* (a node every varying path from it goes through), at most 256 of them, the hole at most
128 bits, over which a **pivot analysis** proves injectivity. For every bit `k` of every node it
computes `D_k`, the hole bits the bit can depend on, and its *pivots* `P_k ⊆ D_k`, the hole bits `j`
with bit `k = hole_j ⊕ φ(D_k \ {j})`: bitwise operators bit by bit (`^` keeps the pivots of each
operand that the other does not read; `&`, `|` pass an operand's bit where the other is known 1,
resp. 0), `+ − neg` from every lower bit (keeping the pivots no carry reads), a product with a
non-varying factor whose low `t` bits are known zero and bit `t` known one as the other factor's
carry chain moved up by `t`, a product `a·c` of two varying factors from `a`'s bits up to `k − tc` and
`c`'s up to `k − ta` (their low bits known zero) with the pivots of one passed through when the other
is known odd, a square `a·a` from `a`'s bits below `k − ta` (bit `2ta` being `a_ta`), `a + a` and
`a − ~a` as `a << 1` and `(a << 1) | 1` (so permutation polynomials such as `2x² + x` are proved), constant shifts, rotations, casts and `concat` re-indexed, variable
shifts and rotations over every count their range allows (a rotation's counts reduced modulo the
width from their full values, never saturated) plus the count's own dependencies (no pivots), a
select by a non-varying condition keeping the pivots both arms share, everything else from every bit
of every operand; a bit the facts pin depends on nothing. The facts are computed afresh over the
region with the hole unknown (the context's facts of the hole would describe only the values it
takes in context), parameters keeping their facts. By induction over the region, two values of the
hole that agree on `D_k` give equal bit `k`, and one pivot changed alone flips it. The region is
injective when every hole bit is *recovered*: it is the only unrecovered dependency of some output
bit, and a pivot of it; equal images then force equal hole bits in recovery order, and a preimage is
recovered the same way, one evaluation of the region per level, then checked (a value that does not
check proves that no preimage exists). The criterion is monotone, so the closure finds every
recoverable bit. Candidate holes are the dominators of the varying leaves, nearest first (at most
8): one large region is not compositional (a product mixes every lower bit, so `S((x ^ k) · k)` is
proved over `(x ^ k) · k`, not over `x`). This admits the xorshift involution `h ^ ((h >>u 32) >>u
(h >>u 60))`, xorshift steps, T-functions such as `u - (((u << 1) | b) & h)`, and block-triangular
maps such as the pointer encoding `compact` (low bits a bijection of the low bits; high bits, given
those, one of the high bits), and refuses by construction `f(x) ^ x`, `f_a(x) ^ f_b(x)`, `f_a(x) |
f_b(x)` and `u - ((u | b) & h)`.

**The pass** acts on `==` and `!=` with the injective layers above (a bijection preserves no
ordering), and on `<u`, `<=u`, `<s`, `<=s` with **strictly monotone layers** (`invert::monotone`):
`zext` (unsigned → unsigned or signed), `sext` (signed → signed, unsigned → unsigned), `concat`,
and, where the facts about the inner value keep it on one piece of the wrapping operation, `v + k`,
`v - k`, `v ^ smin` (increasing, between any two orders for a constant `k`), `k - v`, `~v`, `-v`
(decreasing), `v * k` (by the sign of `k`, no overflow) and `v << s` (no bit shifted out); with
constant parameters the orders are handled in one key space (`v ^ smin` for a signed order), where
a map between different orders is the same map shifted by `smin`. On both sides, two inner values
compared through one layer must lie on the same piece; the comparison becomes one of the inner
values in the order the layer is monotone from, swapped for a decreasing layer. Against a
constant, the threshold is found by bisection over the inner value's range (the comparison changes
at most once there), after a bottom-up check that the image of that range stays inside the ranges
the layers above were classified on. For equalities: both sides the same
layer over different inner values with the same parameters (the same nodes; for a region, the
sides anti-unified as one function of a pair of different subterms, as deep as their structure
allows, commutative operands in either order, under a step cap, and the region taken over the
nearest dominator of that pair on side one that the analysis accepts) become a comparison of the
inner values, repeatedly; a side against a
constant is solved through every layer whose parameters are constants, down to `x op f⁻¹(c)`, or
a truth value when `c` has no preimage; `a₁ | … | aₙ == 0` and `a₁ & … & aₙ == ones` are solved
leaf by leaf and intersected (one value equal to two constants is false), and kept only when the
result is a smaller tree. Every rewrite replaces a comparison by one of proper subterms of its
operands and constants, or by a constant: like a rule it strictly decreases the termination
order, so the pass commits it whether or not the operands stay live for other users (the DAG
grows by at most the new comparison and constant), under the usual postconditions and host
veto. Facts about parameters come under the run's assumptions and fact budget, and the result
relies on the constraints they used. Analysis work is charged to `pass_work`. Measured against
the previous pipeline: +1.5 % to +2.6 % instructions on the `simplify/standard` benchmarks (one
more walk per round over DAGs with few comparisons), no change to fact benchmarks.

**Observations.** The demanded-bits pass, the equality rewrites and the ordering rewrites are
one idea: what a parent can *observe* about an operand licenses replacing the operand by anything
the parent cannot tell apart. The observations differ in two ways that fix the implementation. A
mask `m` (`Bits`) has *independent* representatives: each node under it may be replaced on its
own by any value agreeing on `m`, so the demanded-bits pass is a recursive region rewrite launched
at one parent (`x & c`, a shift, an extraction), each node simplified under the mask the path to
it implies. Equality (`Partition`) and an ordering (`Order(u|s)`) have *joint* representatives:
every value that reaches the comparison must be relabelled by one map, injective for equality,
strictly monotone for an ordering, so these rewrites act at the comparison node over all its
leaves at once. The structure that passes an observation to its operands unchanged is `select`
(min and max are selects), whose condition observes nothing of the arms, so the invert pass takes
the leaves of the `select` trees on both sides of a comparison (at most 16, without repeats),
peels one common layer from every leaf (a constant leaf standing for its exact preimage: under an
injective layer with constant parameters by `preimage`, under a monotone layer by bisection, and
only through a layer monotone at every input, since a constant has no facts to keep it on one
piece), rebuilds the trees over the inner values and compares those, in the order the layer is
monotone from, swapped for a decreasing layer: `select(c, zext(x), zext(y)) <u zext(z)` is
`select(c, x, y) <u z`, `select(c, ~x, ~y) <u ~z` is `z <u select(c, x, y)`, and
`select(c, x * 3, 7) == y * 3` is `select(c, x, 0xad) == y`. The conditions are left alone;
where one is itself a comparison of leaves (a minimum written out), its own step rewrites it, so
`select(zext(x) <u zext(y), zext(x), zext(y)) <u zext(z)` ends as `select(x <u y, x, y) <u z`.
A lattice *join* of observations (a node read by a mask here and compared there) never arises in
this form, because each rewrite is launched by one parent and sees only what that parent observes;
a node shared by several parents is simply rewritten at each, and the hash-consed DAG shares the
results. `Dead` (a node whose value nothing observes) does not arise either: construction folds
`x & 0` and `select(c, x, x)`.

**Queries.** `Query::Injective { e, of }` (`Bijective`) is `True` when the chain from `e` down to
`of` is proved, reading `e` as a function of a value put in place of `of` with every value not
depending on `of` fixed; `False` when `e` does not depend on `of`, or is narrower (for
`Bijective`, of another width); `Unknown` otherwise. Under assumptions, facts about parameters are
read under them and reported as reliance.

**Facts proved elsewhere.** A finite-domain fact (say, proved by exhausting 2³² inputs) is a rule
guarded by a fact predicate that proves the domain (`if proves(x <=u 0xffffffff)`). The checker
cannot decide it (`Inconclusive`), so it is linked with `unproven_program`: the host vouches for
it, and gets sampled verification.

---

### 8.2 Word-level predicates

`Phase::Compares` can replace a predicate without representing the full
value of its operands. These arguments use modular arithmetic at the observed
width W. The emitted expression still goes through the pass's ordinary cost,
sharing and host checks.

- **Quotient and remainder.** For a common divisor d and signedness, equal
  quotients and equal remainders imply equal dividends by `x = q*d + r`.
  This still holds at d = 0 and signed minimum divided by −1. Equal dividends
  imply both equalities. Negating the conjunction gives the dual disjunction.
  Opposite weak bounds justify equality only in the same order. The proof
  path retains both source indices when two separate bounds are needed.
- **Quadratic equality.** The difference between `x*(a*x+c)` and
  `y*(a*y+c)` is `(x-y)*(a*(x+y)+c)`. For odd c, either the first
  factor is odd, or x+y is even and the second factor is odd. An odd factor
  is a unit. The product vanishes exactly when at least one factor vanishes.
  Even a makes the second factor odd everywhere. With a = c = 1, the roots
  are x = y and x = ~y. The same derivation works for low slices, subtraction
  and any common coefficient expression. When oddness uses an assumption,
  the result records the reliance. A cost guard avoids introducing costly
  mixed-width comparisons in strategies that run demanded bits.
- **Population counts.** On sets of bit positions ordered by inclusion, full
  population count is strictly increasing along proper inclusions. Given
  A ⊆ B, equal counts mean A = B. Small Boolean regions use a truth
  table of up to six atoms. Structural submask checks and aligned
  constant-mask column classes handle other cases.
  Truncated counts are excluded. Signed order needs a nonnegative range.
- **Rotation sums.** Fix an assignment, including any data-dependent counts.
  At a power-of-two width the rotations commute and repeated squaring over
  GF(2) gives `P^W = I` for their odd XOR sum P. P also fixes zero and all
  ones. Thus P(x) = 0 means x = 0, and P(x) = P(y) means x = y only when
  both sides use the same operator for that assignment. The recognizer
  compares directions and counts modulo cancelling pairs and spends at most
  64 walk steps. Different assignments may induce different operators.
- **Homogeneous zero tests.** A positive degree d certifies that shifting
  all inputs left by t shifts the output left by d·t. Products add degrees.
  Add, subtract and bitwise AND, OR and XOR of equal degrees preserve that
  degree. Set `s = ceil(W/d)` and `k = W - (s-1)*d`. If no tuple with
  an odd component yields zero modulo `2^k`, the result is zero exactly when
  every leaf has s low zero bits. Indeed the smallest trailing-zero count
  t below s leaves a primitive tuple after division by `2^t`, and its
  nonzero bit below k survives the shift because `d*t+k <= W`. If t is
  at least s the entire result is shifted out. The residue compiler limits
  each attempt to 32 nodes, three leaves and 4,096 combinations. A smaller
  k can certify success too. A failed test provides no conclusion. Repeated
  factors may be treated consistently as independent opaque words.
- **Translated quadratics.** Expand the difference on one or two word
  inputs as `Q(x,y)+dx+ey+f` with `Q=ax²+bxy+cy²`. A common factor
  `2^g` reduces the precision to `m=W−g≥2`. Choose odd a by swapping
  inputs if necessary and let `s=ceil(m/2)`. For odd a, b and c the
  gradient matrix has odd determinant `4ac−b²`. Solve for the translation
  h and verify `Q(h)=f`. Since Q is odd on every primitive pair, both
  translated words must vanish modulo `2^s`. For even b and d, complete
  `aU²` with `U=x+uy+v`, `2au=b` and `2av=d`. Check that the residue
  vanishes or is exactly `2^k C(y+h)²` with C odd. Odd k prevents equal
  valuations. For even k, let `V=2^(k/2)(y+h)`. Odd squares equal one
  modulo eight. When `t=ctz(a+C)<3`, only valuation `s−1` can cancel
  below s. If `2(s−1)+t≥m`, require `U=V mod 2^s` and
  `V=0 mod 2^(s−1)`. Otherwise both summands must vanish. The reader
  declines deeper cancellation. It reuses the bounded residue compiler.
- **Counts and order.** The count checker can transpose a partial bit
  permutation through an intersection and test parity. With full counts
  and at least two bits for count arithmetic, balance detects the absence
  of carries or borrows. A common translation or multiplication by an odd
  word preserves the first differing bit. A safely clipped sum of trailing
  zero counts gives the count for a product. Correcting a translated
  comparison requires the wrap flags for both operands.
- **Zero sets and guards.** Paired linear MBA signatures can prove zero-set
  equality or inclusion at a common width of 2–512 bits with at most
  five distinct atoms across both predicates.
  At 65–512 bits the prover can check a directed implication directly when
  the atoms are unconstrained symbols. A nonconstant result can skip a
  redundant round but supplies no model. Larger tables cost more work and
  may exceed the same 4,096-unit limit. Single-predicate projection stays
  limited to 64 bits.
- **Quadratic identities.** A proposed zero set can use affine roots or the sum
  of two full-width trailing-zero counts. The prover checks the proposal at
  the observed precision. For a difference confined to the top bit, it
  checks the four input parities where a zero is possible. For the two
  highest bits, it checks 16 residue pairs modulo four and uses the
  partial derivatives to bound how many low bits stay fixed. A constant
  odd residue or an impossible translated square rules out a zero.
- **Modular conflicts.** The polynomial trial can combine two equations
  or reduce a difference by multiples of up to eight premises. The product
  trial can substitute equal signed factor pairs from longer chains. It
  preserves multiplicity, never divides a premise by a shared factor and
  records original assertion and assumption indices. Products with opaque
  factors retain separate counts on the two sides. Substitution is greedy,
  using each row at most once. The scheduler accounts
  for atoms in mandatory rows. After a miss, a two-term goal of the form
  `t*(M^k - N^k)` can follow from `t*(M - N) = 0` with the original scale t.
  If the derived row is `c*(M-N) = 0` with c nonzero, the low W−ctz(c)
  bits agree. A power k guarantees another ctz(k) matching bits, plus
  one when only parity agreed and k is even and at least four. The
  precision must reach W−ctz(t). These searches share the polynomial
  conflict allowance. See the
  [derivations](word-predicate-research.md), [word proof examples](word-residuals.md)
  and [additional cases](word-variants.md). The [follow-up](word-followup.md)
  documents proof bounds, model checks and remaining limits.

With simplification enabled, `prove::Question` can try one round of `Linear`,
`Shuffle` and `Compares` on selected small predicates. It skips this round
for nonempty assumptions, supplied checked pairs, escalations and lane
subproofs. The round needs 4,096 node visits left and gets at most one
sixteenth of the remaining allowance, capped by `Budget::fuel(2048)`.
The round proves validity only on a completed rewrite to true without reliance.
Refutations require a model checked against the original question. For small
comparisons of two equalities, the solver can try a coordinate root during
model repair. An even slope fixes only a prefix of low bits when the
intercept has enough trailing zeros. For quadratic equalities, repair can
try the translated origin, an axis or a diagonal, including when a mask
or extract observes only a contiguous field above one or two hidden bits.
For a direct link `y = ±x + t`, the solver can substitute the link into
the quadratic, normalize a second time and reconstruct the dependent
variable at the original width. This second proposal requires enough
remaining work for both the ordinary point and the extra replay.
For lowered trailing-zero counts, three samples can suggest two affine
words. The solver can invert the sampled system to place a word near
the count boundary or set both words to zero when the count sum can wrap.
These model searches cannot prove a contradiction. The solver fits
declared bits and replays every original assertion and active assumption
in the slice before accepting any proposal. Separate
quotient/remainder and polynomial conflict checks can use scoped premises.
Each gets at most one eighth of the remaining pass work, capped at 512 units.
Certificate requests bypass both shortcuts and retain the original circuit.
Clause proofs use DRUP and can be converted to LRAT. Enumeration certificates
have no clauses.

Before incremental search, `solve::Solver` can reject one unconditionally
false assertion or find a conflict in a slice of 3–16 assertions, including
check-time assumptions. A product goal (`≠`, `<u` or `<s`) can also
be stored separately from 16 same-width equalities between signed
symbol pairs. The two sides of each equality must have disjoint symbols.
Mixed and powered trials still accept at most 16 assertions in total.
The early check requires simplification in the deciding prover,
no certificate in either configuration, and a configured quick attempt with
positive node, conflict and propagation limits. Arrays, a host simplifier or
an external backend bypass this early check. Disabling quick or incremental
search leaves the later prover's own settings intact. Misses debit the
simplification allowance. The deadline is checked before accepting either
shortcut. A skipped search supplies no training evidence. See the [benchmark
and validation report](word-predicates.md) for measurements and limitations.

---

## 9. MBA (feature `mba`)

```rust
pub mod mba {
    pub struct MbaExpr { /* nodes in operand-first order over declared variables; ops Const, Var,
                            Add, Sub, Mul, Neg, And, Or, Xor, Not, Shl(k), LShr(k), Zext, Sext,
                            Trunc; per-node widths */ }
    impl MbaExpr { new, push, push_cast, eval, key /* 128-bit content hash */, shape, is_linear }
    pub struct Shape { pub vars: u32, pub nodes: u32, pub height: u32, pub mixed: bool, pub degree: u32 }
    pub fn lower(cx: &Context, e: Expr, lim: &MbaLimits) -> Result<(MbaExpr, Bindings), Error>;
    pub fn lift(cx: &mut Context, m: &MbaExpr, b: &Bindings) -> Result<Expr, Error>;

    pub trait MbaSolver: Send + Sync { fn id(&self) -> &str; fn solve(&self, p: &MbaExpr, b: &MbaBudget) -> MbaAnswer;
        fn solve_counted(&self, p: &MbaExpr, b: &MbaBudget) -> (MbaAnswer, u64) /* the steps it spent; default: its limit */; }
    pub enum MbaAnswer { Simplified { expr: MbaExpr, claim: Claim }, NoSimpler, Unsupported(String), Exhausted }
    pub enum Claim { Unverified, Sampled, Proved, Certified }
    pub trait EquivalenceProver: Send + Sync { fn id(&self) -> &str;
        fn prove_equal(&self, a: &MbaExpr, b: &MbaExpr, b: &MbaBudget) -> Verdict; }  // Proved | Refuted | Unknown
    pub trait MbaCacheStore: Send + Sync { fn get(&self, k: &CacheKey) -> Option<CacheEntry>;
                                           fn put(&self, k: &CacheKey, e: &CacheEntry); }
    pub struct SignatureSolver;   // native, complete for linear MBA
    pub struct NormalFormSolver;  // the default: native normal forms, linear, semi-linear, polynomial MBA, atoms
    pub struct NativeProver;      // bitwright's own certificates as an EquivalenceProver
    pub struct MemoryCache;       // bounded, oldest evicted first
    pub struct NoCache;
    pub struct MbaConfig { pub limits: MbaLimits, pub trust: MbaTrust, pub budget: MbaBudget }
    pub struct MbaBudget { pub steps: u64 /* default 2^20 */, pub evidence: bool /* default true */ }
    pub struct MbaTrust { pub backend_certificates: bool /* default false */, pub sampled: bool /* default false */ }
}
// EngineBuilder::mba_solver(Arc<dyn MbaSolver>), ::mba_prover(..), ::mba_cache(..); Phase::Mba(MbaConfig)
```

- **Placement.** `Phase::Mba(config)` runs in the same walk as the passes. A fragment is
  `+ − * neg & | ^ ~`, constant shifts below the width, extensions, truncation and a `concat`
  whose high part truncates a value of the full width (`x·2^k + c`); anything else is an atom
  (a variable of the `MbaExpr`). Only mixed fragments (arithmetic and bitwise) within
  `MbaLimits` (variables, nodes 2,048, width, a minimum size of 4 nodes) are asked about. The
  question at the *top* of a fragment (a root, or a node whose user in the walk is not asked,
  or is over the limits) is asked first, over the fragment as it is: an answer to a part can
  hide what only the whole shows (a relation between atoms that rewrites one factor of the
  product identity `(x & y)·(x | y) + (x & ~y)·(~x & y) = x·y`). When it is not taken, the
  operands are walked bottom-up as before, innermost fragments first, and the top is asked
  again only if one of them changed. Inside a chain of sums (or of products) a link is not
  asked when its user in the chain is (a sum of `n` terms would otherwise be `n` questions, each
  a little larger); such a node is not final, so a later call may ask it.
- **Gate.** An answer must have the input's variables and width, agree with the input at 64
  points (a refutation check that always runs: zero, all-ones, one and the signed minimum, the
  constants of both sides with their neighbours `c ± 1`, `−c`, `~c`, points whose set bits lie
  at one position, and seeded random points), make the DAG smaller once lifted (§8; checked
  before any proof, so an answer that would be rejected for cost is not proved), and carry
  exact evidence, in this order: bitwright's own certificates (below), a configured
  `EquivalenceProver`'s proof, the backend's `Proved` or `Certified` claim if
  `trust.backend_certificates` (not the default), or agreement at the sampled points only if
  `trust.sampled`. When the backend's claim is not trusted it is not asked for either
  (`MbaBudget::evidence` off): a solver may then skip checking an answer it built exactly. The
  lifted result must then agree with the original expression at seeded
  symbol values (this checks lowering and lifting, which no proof about the lowered form
  can), and pass the postconditions and the host veto (§6.4). **Trusting backend
  certificates means trusting the backend**: an answer wrong at a point no sample reaches is
  caught only when bitwright's own evidence applies, so it is off by default; hosts that trust
  their backend set `backend_certificates: true`. The gate's own evaluations (sampling and certificates, in
  blocks of 256 points on a compiled, batched evaluator) are charged to `Budget::pass_work`,
  so a budget or deadline can stop them; a certificate larger than what is left is not
  started, and the node stays non-final (more budget may prove it). An answer refuted after
  lifting, or rejected for cost, leaves no live nodes behind.
- **Certificates** (`mba::certify`, also `NativeProver`). Each is a finite evaluation test,
  complete for its fragment, sized before it runs; the cheapest that applies is run.
  - *Signature*: linear MBA with only 0 and all-ones constants inside bitwise parts is
    determined by its 2^t corner values.
  - *Sparse points*: a **polynomial MBA** is built with `+ − · neg ~ <<k` and constants over
    bitwise functions of the variables (`& | ^ ~` of variables and constants); its syntactic
    degree `d` is the most bitwise factors in a product (a variable counts 1, a constant 0).
    Writing each variable as `Σ_j 2^j·x[j]` makes the difference of two sides an integer
    polynomial in the input bits (reduction mod 2^W is a ring homomorphism, so carries need no
    care); after `b² = b` it is multilinear and each monomial touches at most `d` bit
    positions, one per factor. Multilinear representations over a commutative ring are unique
    and Möbius inversion recovers each coefficient from points supported inside its monomial,
    so the sides are equal iff they agree wherever the set bits of all variables together lie
    in at most `d` positions: `Σ_{k≤d} C(W,k)·(2^t − 1)^k` points (99,233 for `W = 64`, three
    variables, `d = 2`). Degree 1 is the semi-linear test (`1 + W·(2^t − 1)` points).
  - *Grid*: without `& | ^`, two polynomials of degree `≤ d_i` in variable `i` are equal iff
    they agree on `Π_i {0..d_i}` (forward differences give `α!·h_α` for the falling-factorial
    coefficients, and `(x)_k` is a multiple of `k!`).
  - *Exhaustive*: when the variables total at most 20 bits.
  - *Compositional*: when a side leaves the polynomial fragment, right shifts, casts and
    arithmetic read by a bitwise operator become **atoms**. Both sides are merged into one
    hash-consed DAG (commutative operands ordered), every node is evaluated at the refutation
    sample, and atoms are put in classes of nodes proved equal: by structure, by congruence
    (`f(a) = f(b)` when `a` and `b` are), and by comparing their definitions' skeletons with a
    test above (operands first, among nodes that agree at the sample). The roots' skeletons,
    with one variable per class (the variable itself when a class contains one), are then
    compared by a direct test; an identity over independent atoms holds for any values of
    them. Skeletons that differ only prove nothing (`Unknown`); `Refuted` always comes with a
    real input where the sides differ. Every class is cross-checked against the sample; a
    disagreement would be a bug and declines. Atoms are paired by evaluation and proof only,
    never by the solver's normal forms: definitions with equal normal forms agree at the
    sample and are then proved equal like any others, so the gate's soundness does not depend
    on the normal-form code. Three readings widen what the atoms let through, each an equality
    at every input: every atom's complement joins the DAG (so `x − 1` and `−x`, complements of
    each other, meet at the sample and are paired); an atom whose bits at the sample are a
    bitwise function of the leaves of its definition (at most five, at 64 bits or fewer) has
    that function tried as a member of its class, proved like any pairing; and a second
    skeleton reads an atom whose class has such a bitwise member as that function, and a
    bitwise function of atoms read arithmetically as its Möbius expansion
    `−a_∅ + Σ_T a_T·AND_T` (exact at every width) with lone atoms as their definitions (so
    `~a | ~b` is `−1 − (a & b)`). When those skeletons still differ, an atom a side reads
    only as `γ·v` (its class variable `v`: the side is its value at `v = 0` plus `γ·v`, proved
    by a direct test with `γ` read at one point) stands for `γ` times its definition, and the
    sides are compared again (at most four definitions). A pairing or an elimination step,
    whichever test proves it, decides only itself: the question is proved only when the roots
    fall in one class or their skeletons are proved equal. At 64 bits or fewer every skeleton is
    checked against its side's values at the sample (its variables taking their nodes' values)
    before a test decides on it, and any refutation's counterexample is checked on the two
    sides; either failing would be a bug, and the question is declined (`CertStats::internal`,
    an assertion in debug builds).
  - *Bit-linear*, first: a side that is a constant plus a multiple of each bit of the
    variables, modulo the width, is read as that form. Sums, differences, negations,
    complements, left shifts and products by a constant keep such a form whatever it is;
    `& | ^` and a right shift take operands every bit of which is a constant, a variable bit
    or its complement (a form that sets or clears one bit for each variable bit it reads, with
    no carry) and give one. Two forms are the same function exactly when their constants and
    multiples are the same (at zero and at each single variable bit), so where both sides have
    one the comparison decides, with a counterexample when they differ: a 25-term sum of
    masks of one rotated value by 64-bit constants, under a mask, against `rotl(x, 13) ^ k`.
    At 64 bits or fewer and up to 256 bits of variables; it gives up at the first node with
    no form and is charged (a unit per node read and 16 variable bits) only where it decides.
    Reported as a symbolic certificate.
  - *Symbolic*: both sides are expanded as polynomials over symbols (variables, conjunctions
    of the leaves of a bitwise function by its Möbius expansion, one leaf under a mask for a
    bitwise function of that leaf and constants (`f(0)` plus the leaf under the bits the
    function sets less the leaf under the bits it clears, so `m − (~t & m)` and `t & m` are
    one polynomial), other bitwise subterms by their structure; at most 4,096 monomials). Equal polynomials are equal functions whatever
    the symbols' values; unequal ones decide nothing (`(x & 1)² = x & 1` holds bit by bit, not
    as polynomials). It runs when no direct test fits a pair of polynomial sides (or the test
    is over its budget), and before a polynomial test that would take far longer: within half
    the test's estimated time (at a thousand node evaluations per unit of its work, a monomial
    operation, for that ordering) and within what is left. It is charged `SYMBOLIC_RATE`, 256
    units per unit of its work, what one costs in node evaluations (measured: 208 in
    instructions and 308 in time on identical certificates, 250 to 350 over the corpora), so a
    budget bounds it as it bounds a test; where no test fits it runs within what is left and,
    stopped there, reports over budget. It proves only pairs the test finds equal; when it
    decides nothing the test runs, or is over budget when what is left no longer covers it:
    `(x & y)·(x | y) + (x & ~y)·(~x & y) = x·y` at 64 bits takes 43 units of its work (11,008
    charged) instead of the degree-2 test's 18,337 points (256,718 units). Inside the
    compositional test it compares skeletons the same way. (`docs/proposals/symbolic-charge.md`
    has the measurements.)
  - *Carries*: sides built from `+ − neg ~ & | ^`, constants, left shifts by at most 8 and
    products by a constant of at most 9 bits (or its negation, whichever needs less state: a
    sum of shifts) are T-functions: bit `j` depends on bits `0..=j` of the variables through a
    few bits of state (each adder's carry, each shift's last bits; at most 32, over at most six
    variables of one width). Walking every reachable state through every combination of the
    variables' bits at every position decides equality exactly, whatever the carries do, and a
    difference comes with the path to a real counterexample (`(y + y) & y & −y` is 0). It runs
    after the compositional test when that leaves the question open for a reason other than
    budget, and is charged by the work done.
  - *Known bits*: when the tests above leave the question undecided (and none was skipped
    for lack of budget), `x op k` (`op` bitwise, `k` a constant) is read as arithmetic
    wherever the bits of `x` that are known cover the bits `k` is 1 at, or those it is 0 at
    (known by the transfer functions of `facts`, whose soundness is tested exhaustively on
    their own; charged as evaluating each node at 64 points). With `z` and `o` the known-zero and
    known-one bits of `x`: `x & k = k & o`, `x | k = x + (k & z)`, `x ^ k = x + (k & z) −
    (k & o)` in the first case, and `x & k = x − (~k & o)`, `x | k = k | o`,
    `x ^ k = (~k & o) − (~k & z) − 1 − x` in the second. The rewritten sides are equal
    functions, so a verdict on them is one on the question, at the same points (so
    `−2·(x & 1) | 1` meets `1 − 2·(x & 1)` as a polynomial).
  - *Cases*: then a variable is split into cases over a few of its bits (at most four, so 16
    cases; nested at most two deep, on different variables; a split that spends more than
    the test cap across its cases declines). When both sides read it only as `v & M` for
    constant masks, they depend only on the bits of the masks, and each assignment of those
    is a case with the variable replaced by that constant, which folds away (so
    `(x + y)·(1 − 2·(z & 1))²` is two polynomial questions). Otherwise, when bitwise
    operations with constants read only the low `j` bits of arithmetic over it (`t op k` with
    `t` built by `+ − · neg <<`, `k` all zeros or all ones above bit `j`), each value `b` of
    those bits is a case with the variable replaced by `(v << j) + b`, which covers exactly
    the values with those low bits as `v` ranges over all, and makes those operations read
    known bits. Each case is proved on its own; the cases cover every input. A refutation in
    one case is a real counterexample: the variable is set to its value in that case.

  The degree-`d` test was derived for this design and is confirmed by exhaustive tests at
  `W ≤ 6` in both directions, with every test also run on its own; planted wrong answers
  (corner-invisible products, terms nonzero only when three different positions are set,
  point functions) are never proved at any width.
- **The normal-form solver** (`NormalFormSolver`, id `bitwright.nf.v5;…` with its
  answer-affecting options, including whether it renders basis sums).
  One pass over the question, operands first, gives every node the normal form of the smallest
  fragment containing it; *atoms* are the variables and every subterm the fragments cannot see
  through. The first version takes one width (nodes of other widths only below casts, which are
  atoms rendered as they are).
  - *Bit classes.* The constants read by `& | ^` partition the positions: `j ~ j'` when every
    such constant has the same bit at both (0 and all-ones never split). Inside a class every
    bitwise subterm is one Boolean function, so a bitwise function of atoms is a **truth table
    per class** (at most 12 atoms each), combined bit-parallel.
  - *Masked conjunctions.* Möbius over a class's table writes the function as
    `Σ_T a_T·(AND_T & M_c)` exactly at every width (`AND_∅ & M_c = M_c`). A linear combination
    of bitwise functions is a polynomial of degree 1 over the symbols `m_{c,S} = AND_S & M_c`;
    `m_{c,S}` is a multiple of `2^τ_c` (`τ_c` the class's lowest position), so its coefficient
    matters modulo `2^(W−τ_c)`, and reduced there (signed) the form is canonical: two class
    corners per class and atom set determine it.
  - *Recognition.* A degree-≤1 form is a bitwise function exactly when, in every class, the
    constant's bits there are all 0 or all 1 (`k_c`) and `k_c + Σ_{∅≠S⊆p} γ_{c,S}` is 0 or 1
    modulo `2^(W−τ_c)` at every corner `p`; that is the table.
  - *Atoms.* Arithmetic read by a bitwise operator is first tested for being a bitwise
    function (so `((x ^ y) + 2·(x & y) − y) & z` is `x & z`); otherwise it is an atom keyed by
    its reduced normal form over lower atoms, so equal definitions share one atom
    (`((x ^ y) + 2·(x & y)) & z` is `(x + y) & z`, and `((x + y) & z) + ((x + y) & ~z)` is
    `x + y`). A right shift is an atom keyed by its amount and its operand's normal form (so
    `(s >> 3) + ((x + y) >> 3)` with `s` equal to `x + y` is `2·((x + y) >> 3)`). Casts, sums
    or products over the size limits, and bitwise functions read arithmetically whose
    polynomial would have more than `max_terms` monomials are atoms kept as they are. Every atom is rendered
    once, lower atoms first, from its own cheapest form (the input subterm as it is among the
    candidates; the form by the decompositions a peel's rest gets, not the searches below that
    are for a question's own form), and shared by everything that uses it. Relations between atoms (between
    `x >> 1` and `x`) are not seen: that loses completeness, never soundness.
  - *Known low bits.* Every non-constant monomial of a polynomial is a multiple of `2^j`
    (its coefficient's trailing zeros plus `τ·e` per factor `m^e` of a class starting at
    `τ`), so its low `j` bits are the constant term's. A bitwise operation of it with a
    constant that reads only those bits, and is all zeros or all ones above them, is
    arithmetic again, with no atom: setting, clearing or flipping known bits adds a
    constant, and above them the result is the polynomial, its complement, zeros or ones (so
    `−2·(x & 1) | 1` is `1 − 2·(x & 1)`, and `(x + y)·(−2·(z & 1) | 1)²` is `x + y`). The
    question itself is first read so wherever the facts know the bits (as the certificates read
    it), when that leaves fewer bit classes: `x·−100 | 1`, which the core rules make of
    `x·−100 + 1`, stays a polynomial in `x`. Answers are still measured against the question
    as asked. Likewise a bitwise operation of two polynomials that are multiples of `2^k`
    (every coefficient and the constant) is `2^k·(a/2^k op b/2^k)`, arithmetic, when the
    halves are bitwise functions: bitwise operators commute with a left shift (`(y + y) ^ ((x ^
    z) + x − z)` is `2·(y ^ (x & ~z))`). The certificates do not read halves, so the fixed
    point below does not take an answer only they reached.
  - *Atom reuse.* An atom's definition (arithmetic read by a bitwise operator) may also
    appear arithmetically: in `p + x + (x ^ 4) − ((x ^ 4) & p)` the normal form holds `p`'s
    terms beside the atom `p`. When a normal form of at most 64 terms contains `c` times an
    atom's whole definition (`c` solved 2-adically from the definition's term with the fewest
    factors of two, then checked on every other term), replacing it by `c` times the atom is
    the same function. Atoms are taken lower first, each substitution kept while the finished
    form does not grow, and the result is rendered beside the normal form (once, with the
    input's factors), the cheapest winning: here `x + ((x ^ 4) | p)`, sharing `p`.
  - *Atoms, further.* Of `p` and `~p = −1 − p` the atom is the one with the smaller constant,
    so bitwise readers of either read one atom, complemented or not (`x − 1` and `−x`).
    Arithmetic read by a bitwise operator is a bitwise function when it is one once other
    atoms stand for their definitions: a multiple of an atom's definition becomes the atom, or
    a variable the definition reads alone and unmasked, with an odd coefficient `α`, becomes
    `α⁻¹·(n − rest)` (`d − (n & s)` with `s = a + d` is `s − a − (n & s)`; up to three passes;
    a variable masked to a class is not `α⁻¹·((n & M) − rest)`, so it stays).
    Otherwise its bits at the refutation sample may follow, class by class, a bitwise function
    of the atoms it mentions that no linear reading shows (`−(x & −x)` is `x | −x`): that
    function is used once a certificate proves the subterm equal to it (at most four such
    proofs per question; a subterm of degree at most 1 over the variables alone is canonical
    and not looked at).
  - *Relations between atoms.* A conjunction that is zero at the sample although no reduction
    shows it (`(y + y) & y & −y`) is dropped once a certificate proves it zero under its
    class's mask. A degree-≤1 form whose values follow, in every class over the patterns of
    the atoms' bits that occur at the sample, a function of fewer atoms (derived atoms dropped
    first) is that function, with the constant the dropped atoms leave in each class, once a
    certificate proves the two equal (`((y + 1) & (~y + ~y)) | y | x` is `x | y`).
  - *Other forms.* Beside atom reuse, more forms of the same function are rendered too: a
    variable eliminated through an atom whose definition reads it once,
    alone, with an odd coefficient (at most two; `−a·c + c·(n & a) + n·(n & a)` with `n` the
    atom `−c` is `a·n`); zero added, `±(n − d)` for an atom `n` with a linear definition `d`
    that the form reads bitwise, to the normal form and to the one with atoms reused,
    completing a bitwise function of it (`−(b & n)` with `n = −b` is `b | n`; at most four, on
    forms of at most 32 terms; `(p | (a ^ d)) + (a ^ D)` with `D` the atom `a + a` and `p` the
    atom `a·d` needs `D − 2·a` added to the reused form); and, first, zero that makes the form
    a bitwise function: one or two relations `n − d` of the first five such atoms times ±1 or
    ±2, kept only when the sum is one (`(n & m) − 1` with `n = c − e` and `m = e − c` is
    `~(n | m)`: one each of both relations). These forms are optional: each renders on at most
    half of the budget left while a quarter of it is, and running short only stops it.
  - *Polynomials.* A product of two non-constants multiplies the operands' forms out
    (`|A|·|B|` monomial products, sized and charged first; beyond `max_terms` or
    `max_degree` the product is an atom, the degree taken after the exact reductions below,
    which fold high powers into lower degrees at narrow widths: at 8 bits no power from `x^10`
    on survives). Symbols are treated as independent variables, which
    is exact, and the form is reduced by exact rules that hold for any values of them: a
    monomial whose factors' classes start at `τ` (summed) is a multiple of `2^τ`, so its
    coefficient matters modulo `2^(W−τ)`; `(x)_κ = Π(x_i)_{κ_i}` is a multiple of `κ!`, so
    `2^(W−v₂(κ!))·(x)_κ = 0`, and from the highest degree down each coefficient is brought into
    `(−2^(m−1), 2^(m−1)]` for the larger modulus, the falling-factorial one moving the
    difference into lower monomials (so `2^(W−1)·(x² + x)` is 0, and `−x²` stays `−x²`); a
    symbol of a one-position class `{j}` has `m^e = 2^{j(e−1)}·m`. For polynomials in
    independent atoms (no bitwise operator) the result is canonical. Relations between
    symbols (`2^(W−1)·(AND_S·AND_T − AND_{S∪T}) = 0`) are not rules: the terms whose
    coefficients are divisible by `2^(W−v₂(d!))` (`d` the degree; every univariate null
    polynomial of degree `d` has such coefficients) are tried as a null part, whole and then
    grouped by the atoms they mention, and dropped only when a certificate proves the part
    zero.
  - *Unmasking.* With several classes, products expand per class. Before rendering, each
    shape (a monomial with classes erased), highest degree first, becomes one unmasked term
    `c·Π AND_S^e` when subtracting `c` times its full expansion over the classes (`c` read
    from class 0, which has every precision) leaves no term of that shape (checked with the
    same exact reductions; the one-position rule applies only after this step). A conjunction
    proved zero in a class (above) takes whatever coefficient the others have there, `c` read
    from the class of most precision that is not zero: `2·(a & y & ~1)` with `a = y + y` is
    `2·(a & y)`, so `2·(~(a ^ y) & 1) − ((a ^ y) ^ 1)` is `1 − (a ^ y)`.
  - *Rendering.* Candidates are built into one builder with local interning and costed by the
    nodes their root reaches, a shift's amount counted as the constant node it is once lifted;
    the cheapest wins (then by an operator-weighted size, then by structure), and only if it
    is strictly smaller than the input (else `NoSimpler`). A degree-≤1 form renders as a
    bitwise function when it is one (the minimum-form table for at most three atoms, the
    algebraic normal form, `((g ^ A) | B) & ~C` over classes whose tables are `g`, `¬g`,
    all-ones and zero, or the or of masked groups), and otherwise over *groups of classes*
    whose coefficient vectors can be chosen equal (each only defined modulo its class's
    precision), also after taking out each atom set's widest-class coefficient as an unmasked
    term: per group the masked conjunction form, the masked indicator forms
    `b·M + Σ_{v≠b} (v − b)·(g_v & M)` over the distinct corner values `v` (every base `b`), and
    `c·(g & M)` plus an affine rest for every bitwise function `g` of at most three atoms whose
    conjunction coefficients `c` scales to the group's (solved 2-adically). With one group
    every rendering is a candidate (constants merged); with several each group's is chosen in
    turn for the cheapest whole. Every decomposition also comes with complements traded for
    the constant (`c·~h = −c·h − c` and back; `−1 + R` as `~(−R)`, `k + 2k·t` as `k·t −
    k·~t`) and with a coefficient several terms share taken out, with the sign most of them
    have (`−5·a − 5·b` is `(a + b)·−5`) and a constant that is a small multiple of it inside
    (`6·x − 6·y − 6` is `(x + ~y)·6`). Sums put positive coefficients first, powers of two as
    shifts, choose each sign so a constant already needed is reused, and merge a term into
    another whose node is its power-of-two multiple (`−2·a` beside an atom rendered `a + a`).
    The builder writes what the engine's rules would rewrite as they would: `a − c` as `a +
    (−c)`, a constant of its own, and `~(−x) ^ y` as `~(−x ^ y)`; a `~(−x)` or `−(~x)` whose
    inner node has other uses costs a node more (the rules make it `x − 1` or `x + 1`, which
    share nothing with them). Higher degrees render as the linear part's cheapest
    decompositions (the eight cheapest, each joined with every rendering of the nonlinear
    part) plus the nonlinear part monomial by monomial (powers by squaring), or factored: by
    a symbol common to all its monomials, by a symbol most of them share with the others
    beside (at the top, for at most twelve monomials: `2·c·(a & c) − a·c − c² − a²` is
    `−(a ^ c)·c − a²`), or by exact division (in graded lexicographic order, the divisor's
    leading coefficient odd, which then always finds the quotient) by the normal form of an
    operand of one of the input's products, or by a sum or difference of two such operands no
    longer than either (`(x & y)·(x | y) + (x & ~y)·(~x & y)` is divided by `x`, the sum of the
    first and third), recursively for the quotient; and the whole form as such a product.
    Rendering is repeated with the factors the best candidate multiplies until none is new,
    and the answer is normalized again (its own constants may give coarser classes) until
    that renders nothing smaller: solving an answer again gives `NoSimpler`. Two
    renderings span classes: `g(x₁ ^ A₁, …) ^ O` for a table `g` of at most three atoms when
    every class's table is `g` with some inputs complemented, and maybe its output (`Aᵢ` the
    classes complementing input `i`, `O` those complementing the output; so
    `(x ^ 4) | p`), and `Σ βᵢ·xᵢ ± g (+ k)` over unmasked atoms and one bitwise function
    `g`: a bitwise function's coefficient of a single atom is −1, 0 or 1 in every class, so
    each `βᵢ` is within one of the atom's coefficient in every class (at most three atoms
    with terms of their own, three choices each, at most five atoms in all). A conjunction of
    `k ≥ 2` atoms keeps its coefficient, which a bitwise function bounds by `2^(k−1)`; each
    choice is checked on the tables' corner sums before anything is built, and only the
    cheapest decomposition is kept.
  - *Searches.* A degree-≤1 form is also rendered as `c + a·g + b·h` for bitwise functions `g`
    and `h` of two to six atoms whose symbols are unmasked (such a form takes at most four
    values at the corners; up to three atoms every table is tried, above that the tables are
    read off the values). Up to three atoms the decompositions are ranked by an estimate from
    the minimum-form sizes and the eight cheapest are built; the three best also with other
    minimum forms of their functions, so the two share subterms: the first five forms of each
    in every pairing, eight more pairs whose forms share a subterm (by table), and each
    function read through the other's node and at most two atoms (`y ^ w` beside `~w` as `~(y
    ^ n)`, `n` the node of `~w`). The minimum-form table keeps, per table, the first eight other
    forms of its size and eight more that each bring a subterm the ones before lack, built also
    from the operands' other forms (`(x & y) | ~(y ^ z)` from `~(y ^ z)`, beside `(x | y) & (x ^
    (y ^ z))`). The form is also rendered as `s·g + d` for an odd `s` (`1111·x + 1111·k −
    2222·(x & k)` is `(x ^ k)·1111`), group by group when its atoms fall into independent
    groups, and with a bitwise function of two or three atoms peeled off at an atom whose
    terms are a multiple of that function's (what is left rendered without further groups,
    peels or pairings: `(p | (a ^ d)) + (a ^ D)` comes apart at `D`). A normal form's own
    linear part of three atoms is also split as `k·g + rest`, `g` a function of two of them
    and `k` one of ±1, ±2, where the rest takes at most three values at the corners (the two
    such splits leaving the fewest, the rest's decompositions read off its values): a third
    term beside two, `(x & z) − 6·~((x & y) | (x ^ y ^ z)) − (x & y)` sharing `x & y`. A table
    of four to six atoms is rendered by splitting on an atom down to three (`a ? f₁ : f₀`, with
    its cheap special cases), and of four or five also as `g(free, h(bound))` for a set of two
    or three atoms it reads only through one function `h` of them (its chart has two distinct
    columns), `h` and `g` each by its minimum form (`~((d ^ s) | ((u | v) ^ d))` through `u |
    v`); the best form of each such table is kept per rendering. A function whose bits do not
    all follow the classes renders as `g ^ k`. Sums merge terms of one node, and a mostly
    negative quotient of a division is also subtracted (`d − f·q`, a negation smaller).
  - *Bar.* An answer must be smaller than the question, and every rendering of a form reads all
    of its atoms (the form is canonical over independent atoms). So a form whose atoms'
    renderings and one node joining each further atom that no other contains already reach
    the question's size is not rendered at all (a sum or product it is part of only adds
    nodes), and an atom's definition is rendered only toward fewer nodes than the subterm as
    it is.
  - *Self-check.* The chosen answer is certified against the input (§ Certificates) within the
    solver's remaining budget: `Claim::Proved` when a certificate ran, `Claim::Sampled` when
    none fit but the refutation sample agrees (the gate then decides on its own evidence). A
    caller that asks without evidence (`MbaBudget::evidence` off) gets an answer built exactly
    as `Claim::Unverified`, not checked again.
    Budget exhaustion before an answer is `Exhausted`; every decline is counted
    (`NfStats`: fragments reached, atoms, candidates, null parts, certificates, declines by
    reason). Steps count nodes, table words and monomial products; rendering work (terms and
    table entries visited, four per term operation of a division, each division also bounded
    by its dividend's size); and one per 32 node evaluations of a certificate. Rendering
    stops generating candidates when the budget runs out; if the normal form itself did not
    render within it, the answer is `Exhausted` (nothing says the best was seen), while what
    comes after (the other forms, later rounds with more factors, the fixed point) only stops.
    A question's time is bounded by its budget: a step costs 230 to 930 instructions on
    average (40 to 100 ns), and one question's steps up to 30 times that on generated inputs,
    so tens to hundreds of milliseconds at the default `2^20`. In the engine a call runs within
    the least of `MbaBudget::steps`, a quarter of the run's `Budget::mba_steps` (4 per unit of
    fuel, 2^24 by default; never less than 2^16; a step costs about as much as two to three
    units of pass work) and what is left of them, and is charged the steps it spent
    (`MbaSolver::solve_counted`; a remembered answer the steps finding it cost, so a charge
    never depends on the solver's memory; a solver that does not count is charged its limit).
    The quarter keeps one question from taking a small run whole: at the solver's own limit a
    question that ran out took half of a two-million-step run, and none of the answers
    committed in 140 measured runs had taken more than a quarter. A question the solver ran
    out of steps on is not asked again in the run with no more of them, nor is a fragment
    that holds it. With nothing left a question is not asked, and the node is not final. (`docs/proposals/solver-budget.md` has the measurements.)
    Where the opaque-constant sweep runs, the phase's questions stop a sixteenth of the
    call's steps short, which the sweep after the round has for its certificates; and once
    fewer steps are left than a small certificate takes, the sweep's certificates are charged
    as pass work (32,768 units each at most, an eighth of the call's pass work in all), so a
    call out of solver steps still folds what a comparison of two forms decides.
    A fragment that is not answered whole (it holds one kept as it is, or the solver declined
    it for its size) is asked with the arithmetic under its bitwise operators as atoms, where
    that is another question: a linear MBA over values that are products of one value.
    With the noise forms, the root the rounds settle on is read once more on either side of
    the condition its selects test most: each side with what that case fixes put in, swept
    and given one round, and the two written as one expression again with the choice as far
    down as they agree. The smallest of the settled root, the select of the sides and the
    sides joined is the result. (Split before the rounds, every one of 41 measured roots
    came out larger: the rounds fold what the sides share once.)
    A node's own question also runs within 65,536 steps while the rounds have others to ask
    (times eight in each round after one that changed nothing, up to the quarter): 570 of 601
    answers committed in those runs took fewer, and the questions that take a quarter and
    answer nothing are found among them in no order. One that ran out at that depth is
    provisional, not out of budget; a fragment holding it waits with it. The round that asks
    deeper walks the same root, so it runs without the sweeps and its finality replaces the
    round's before it; where the strategy's rounds end still changing the root, one more
    round asks at the full depth. (A first depth of 16,384 took partial answers in place of
    whole-fragment ones and left ten of the 140 larger; deepening inside one phase run spent
    the budget before the later rounds.)
  - *Memo.* The engine asks about nested fragments bottom-up, and asks some again as the DAG
    around them changes. The solver remembers its last `NfOptions::memo` answers (1,024 by
    default) by question and budget, keeping each question to compare on use (a hash
    collision is a miss); that never changes an answer or where the budget runs out (tested
    with the memo off, on, and forgetting constantly). Rendering keeps each form's renderings
    per product depth, and a reuse costs the lookup: products render their factors for every
    quotient, and charging each reuse the rendering's work again spent most of a budget on
    nothing. On the corpus diff they take about 30 % off the proposed configuration's
    instructions on random DAGs, and half to three quarters on nonlinear MBA.
  - *Synthesis* (`NfOptions::synthesis`, on by default). A table holds the smallest
    expressions of up to seven nodes over the atoms `a`, `b`, `c` and the constant 1 with
    `+ − · & | ^ ~` and negation, one per vector of values at 24 fixed probe points (the eight
    corners of 0 and all-ones, four small points, twelve seeded random ones); among equal
    sizes it keeps the one with the fewest distinct subexpressions. It is built once per
    process at 64 bits (28,828 entries, about 17 ms). These operators carry nothing downward,
    so narrower widths read it by truncated values and wider ones by their low 64 bits. A
    normal form over one to three atoms is evaluated at the probes (in 64-bit arithmetic,
    exact for the low bits), looked up, and a hit cheaper than every other candidate is
    certified against the normal form with the atoms as independent variables. Proved, it is
    a candidate like any other; refuted, it is dropped; undecided (no certificate fits, as for
    three atoms at degree 2 and 512 bits), it can be the answer only as `Claim::Sampled`,
    after a certificate against the input also fails to decide and the refutation sample
    agrees. This is the only way the solver returns an answer that is not exact by
    construction; the gate with backend certificates off refuses it unless its own certificate
    proves it. So `x·y + x + y + 1` is `~x·~y`, `x·y − x − y + 1` is `(1 − x)·(1 − y)`, and
    `x² + 2xy + y²` is `(x + y)²`. On the corpus diff it shrinks linear MBA results further
    (1,645 to 1,635 nodes) for about 4 % more instructions on random DAGs; on small corpora
    the one-time table build dominates.
  - It asks to see polynomials too (`MbaSolver::polynomial_fragments`, default false):
    `Phase::Mba` then also asks about fragments without bitwise operators in which two
    non-constants are multiplied, and about fragments rooted at a constant left shift (the
    arena spells `2^k·t` as `t << k`).
  - On linear MBA it is never costlier than `SignatureSolver`: its conjunction form is one of
    the candidates, emitted more tightly. Measured on every question the deobfuscation
    strategy asks on 1,200 linear MBA inputs in the benchmark corpus's shape (4,275
    questions): none answered more expensively; end to end the results have 9,517 nodes
    against 10,360 (smaller on 542 inputs, larger on 2, where later passes reach a
    four-term form from the signature solver's unchanged input).
  - It is the default solver since 0.11, with backend certificates not trusted, as
    `docs/proposals/mba-defaults.md` proposed with a corpus diff (`bitwright-bench
    --corpus-diff`): much smaller results on MBA, at a time cost that is largest on code that
    is not obfuscated. `SignatureSolver` stays available for hosts that want linear MBA only,
    fast.
- **Caching.** Keys hash the lowered input, the solver and prover ids, the trust setting, and the
  lowering version. A solver's id must record everything that changes its answers. Only results
  accepted by the gate under the key's trust
  setting and complete `NoSimpler` answers are stored, so an answer accepted on the backend's word
  or on sampling is never reused where that evidence is not accepted; `Exhausted` is never stored and
  leaves the node non-final (a later call with more budget asks again). bitwright performs no file
  IO; `MemoryCache` and `NoCache` ship, and persistent stores belong to hosts.
- **Budget and telemetry.** `Budget::mba_calls` bounds solver calls (`Exhausted::MbaCalls`);
  `Stats::mba` counts calls, cache hits, simplifications, no-simpler, unsupported, exhausted,
  refuted, proof-unknown and not-smaller answers, and refusals (too many variables, too large, too
  wide, too small).
- **Deadlines.** `ThreadedSolver<S>` (for any solver, and for a backend without a caller-visible
  budget in particular) runs each question on its own thread with a hard wait deadline: a late
  answer is abandoned as `Exhausted` (never cached, the node stays non-final), and new questions
  are refused while `max_abandoned` abandoned ones are still running (checked before each
  question starts, so concurrent callers may briefly exceed it). A panic in the wrapped solver is
  answered as unsupported and never counts as abandoned. The threads are the instance's own;
  nothing is global.

---

## 10. Equality-saturation search service (feature `eqsat`)

**Position.** A bounded *alternative-expression search* over immutable graphs. It is **not** a phase
and never runs inside `Engine::run`. The host decides when (output or checkpoint boundaries, never
routine maintenance), which roots, and which allowance. An extracted expression is a **candidate**
that the host's own profitability and verification gates decide to publish.

```rust
pub mod eqsat {
    pub struct Saturator { /* Arc: admitted equations as e-patterns, config, epoch */ }
    impl Saturator {
        pub fn new(programs: &[(&RuleProgram, &Ledger)], groups: &[&str], cfg: SaturateConfig)
            -> Result<(Saturator, AdmissionReport), BuildError>;
        pub fn builtin(cfg: SaturateConfig) -> (Saturator, AdmissionReport);   // eqsat.bwr, every group
        pub fn builtin_groups(groups: &[&str], cfg: SaturateConfig) -> (Saturator, AdmissionReport);
        pub fn search(&self, cx: &mut Context, batch: &[Expr], run: SearchRun<'_>) -> Result<SearchReport, Error>;
    }
    pub struct SaturateConfig { pub fragment: Fragment, pub iterations: u8 /*8*/,
        pub matches_per_rule_iter: u32 /*16*/, pub admission: Admission, pub max_root_nodes: u32,
        pub unsupported: UnsupportedPolicy /* Decline (default) | Atomize (opt-in) */ }
    // SaturateConfig::default() (conservative) and ::exploratory() (16 × 64, for larger budgets)
    pub struct SearchRun<'a> { allowance, per_call: Option<Budget> /* 2048 e-nodes, 100 000 work */, deadline }
    pub struct SearchReport { pub roots: Vec<SearchRoot>, pub publication: Publication, pub stats: EqsatStats }
    pub enum RootEnd { Saturated, IterationCap, Stopped(Exhausted), DeclinedUnsupported, DeclinedAdmission(Cap), Memo, Skipped }
    pub enum Publication { Published, Withheld { cause: RootEnd } }
}
```

**Equations** (conservative admission, once, in `Saturator::new`): proven by the program's ledger,
exactly one width variable and no width constraints, homogeneous in that width, no guard or `let`,
every operator in the fragment. `identity` items are used in both directions; guard-free `rule`s
(with only unconstrained parameters) in their authored direction only, since their right side may
drop variables: this is how cancellations such as `(x + y) − y → x` enter, which no identity can
express. Inside the e-graph nothing canonicalizes, so the built-in equations (`eqsat.bwr`, with its
own ledger) include forms the arena builder folds on its own. They come in groups a host selects
per search (`builtin_groups`): `eqsat.assoc`, `eqsat.distrib` (`*` over `+`), `eqsat.distrib_and`
(`&` over `|` and `^`), `eqsat.distrib_or` (`|` over `&`), `eqsat.negation` (De Morgan and
negation) and `eqsat.cancel`. Groups exist because publication needs saturation (below) and some
combinations never saturate: `distrib_and` with `distrib_or` rewrite each other's results without
end. For the same reason there is no MBA group: equalities such as `x ^ y = (x | y) − (x & y)`
produce, in both directions, terms the others match again, so a search over them never
saturates; linear MBA belongs to the `LinearMba` pass and the MBA service (§8, §9). The `AdmissionReport` lists every rule and why
it was or was not admitted. `Fragment::conservative()`: widths 1..=128, homogeneous per root,
operators {constant, symbol, `+ − * & | ^`, unary `−`, `~`}.

**Inputs**, per root, before import: O(1) height and tree-size caps, then a bounded fragment and
homogeneity check (at most `max_root_nodes` distinct nodes, and at most
`Admission::max_root_dag_size` when that is set). Out-of-fragment roots are
`DeclinedUnsupported`, oversized ones `DeclinedAdmission`; nothing is built for them.
`UnsupportedPolicy::Atomize` (maximal out-of-fragment subterms become opaque atoms) is sound under
total semantics but stays opt-in until validated on real workloads.

**E-graph.** In-crate, iterative, deterministic: classes in insertion order; union by lower id with
path compression; a hash-cons of canonical e-nodes (commutative operands sorted by class id; the
matcher tries both orders, so no commutativity equations exist); deferred rebuild through a
worklist with congruence repair; constant folding. **A union of two different constants is a
contract violation** (`Error::Contract`): only an unsound equation can cause it.

**Schedule.** Per iteration: e-match every equation (and direction) in program order over the
canonical classes in ascending id (backtracking; repeated variables compare `find()`), taking up
to `matches_per_rule_iter` *new* matches (matches already applied, canonicalized, do not count, or
an early redex would starve every later one), apply them in collection order (instantiate the
other side, unite), rebuild. The matcher stops enumerating as soon as it has the matches it may
look at, and an equation whose quota is spent stops being matched once saturation is ruled out.
A root is `Saturated` only when an iteration changed nothing and no equation had more new
matches than it took (matches already applied are skipped before they count, so a class with
many applied matches cannot look unsaturated forever). Every insertion, match step, union, repair and extraction cost step is
charged to the caller's allowance (`Budget::eqsat_nodes`, `eqsat_work`) before it is done, so a
search never spends past its limit or its allowance, and never refunded; every charge also counts
toward the deadline's clock reads (`Deadline::check_every`). Building the chosen candidate, its
bounded DAG-size comparison and the sampled agreement check are bounded by the admitted root size
and are not charged.

**Extraction.** Positive tree-size cost by iterative fixpoint from ∞, so cyclic classes are handled
and the selection is acyclic. Ties keep the original imported e-node, then the lowest index. A
candidate must be strictly cheaper as a tree, no larger as a DAG (bounded), and agree with the
input at 32 seeded symbol vectors (a mismatch is `Error::Contract`: an unsound equation linked with
a forged ledger is reported, never published). It is built through the owning context's builder.

**Publication is transactional per batch.** Each root is searched in its own graph (a root's result
does not depend on its batch-mates), sharing only the allowance. The batch is `Published` only if
every searched root saturated; roots declined at admission do not spoil it. Reaching the iteration
cap, a budget or a deadline yields `Withheld { cause }`: the rest of the batch is not searched (a
budget stop reports the remaining roots as stopped, the others as `Skipped`), and every candidate
of a withheld batch is `None`. The deadline is also read once before the batch, so a deadline
already passed withholds even answers the memo would give. Allocations already made stay in the append-only arena (logical
rollback only), and spent allowance stays spent. Measured over 2,000 random fragment roots
(depth 5, widths 1..=64) under the default configuration and budget: with every group, 79 %
saturate, 21 % reach the iteration cap and 1 root stops on the budget; with the groups other than
`distrib_or`, 90 % saturate; with `distrib` and `cancel`, 99.7 %. A tenfold budget changes none of
these, so the defaults match each other. `SaturateConfig::exploratory()` searches longer (16
iterations of 64 matches) for hosts with a larger allowance.

**Memo.** Per `(root, saturator epoch)` in the context: saturated searches and admission declines.
Never an incomplete search (the iteration cap, a budget or a deadline). A context holds one epoch at
a time, so alternating two saturators over one context re-searches.

**Stats.** Roots declined (unsupported, admission), saturated, iteration-capped,
budget-terminated, answered from the memo, changed; e-nodes inserted, work charged, unions,
iterations, withheld batches. Unproductive search is measured, not hidden.

The fragment grows only with its own validation, one step at a time (constant shifts as scaling, typed
casts, compares), each with new admission tests.

---

## 11. Stability

- The crate stays 0.x until the API has been used in production for a release cycle. MSRV 1.100; raising
  it is a minor-version change. `cargo-semver-checks` runs in CI.
- Every public enum and configuration struct is `#[non_exhaustive]`, and so is every record the
  library returns (outcomes, reports, diagnostics, the rule IR). The one exception is a closed
  set: `Truth` (true, false, unknown). Configuration structs have `Default` (or a constructor, as
  `Deadline::new`) and a `with_*` setter per field, so other crates build them without struct
  literals; `tests/api.rs` compiles only while that holds. Types whose invariants matter have no
  public fields.
- **Result stability** is its own contract, because users snapshot printed output: patch releases never
  change simplification results except to fix unsoundness (named in the changelog by rule id); minor
  releases may, and list them under "Behavior changes" with a corpus diff. The `OrderKey` hash and the
  printer format change only in minor releases. The rule-language edition (`bitwright 1;`) is frozen
  within a major version.
- `unstable` (feature) exposes matcher internals and the static program layout without semver.

---

## 12. Validation

1. **Reference evaluator.** Kernels (native path and limb path separately) are compared with
   `bitwright-ref` exhaustively for every operator at W ≤ 8 (unary ≤ 10; casts across widths
   included); at boundary-biased random points at 23 widths straddling every limb edge (150 samples
   per width per pull request, 20,000 nightly); and at every width 1..=512. The generator produces
   values with random significant lengths so multi-limb divisions of every shape occur. Nightly:
   random terms exported to SMT-LIB and evaluated by z3 and bitwuzla, and every built-in rule's
   obligation proved by each of them at widths up to 512 (feature `smtlib`).
2. **Construction.** Every stored node is canonical and a fixed point of the builder;
   child-before-parent holds; padding is canonical; the **construction table** (every operator over
   every operand shape — symbols, special constants, and the composites the rules look through — at
   W ≤ 3, checked on every assignment) and random trees agree with the reference; building the same
   expression in shuffled orders in two contexts prints identically. Planted canonicalization bugs
   are used to check that the suite catches them.
3. **Facts.** For random DAGs, the evaluated value lies within the facts; `prove` never contradicts a
   counterexample; transfers exhaustive at W ≤ 4 over all known-bit input states.
4. **Rule gate** (§7.4): semantic obligation, compiled check, negative fixtures, ledger verification,
   ledger freshness, examples fire, every corpus application decreases the ground order, lints clean.
5. **Passes.** Each pass's obligation test is exhaustive at W ≤ 6 over its fragment's generators; the
   comparison lattice and range emitter exhaustive at W ≤ 8; the bitwise table at W = 1 (complete).
   Invertibility: every region the analysis accepts is checked to be injective, and every
   preimage (or its absence) exact, over all values at W ≤ 6, for `v ⊙ g(v)` forms (also for
   inner values with narrow facts) and for random block maps (disjoint joins of transformed
   halves, `concat` of extracts, carries through comparisons, selects, and non-injective decoys);
   an 8-bit `compact` with symbolic parameters is proved and checked at 64 parameter values;
   every cancellation, primitive or by region, against every assignment of both inner values and
   a parameter at W ≤ 4, including near misses (`g₂` not quite `g₁` over `v₂`); every
   `Injective` answer, `True` and `False`, against every assignment. Planted analysis bugs (a
   dropped carry, a pivot kept across `^` from a read bit, an even multiplier, a factor's low
   zeros miscounted, a select by a varying condition, two open bits recovered at once, a count's
   range ignored, an unchecked preimage, facts of the hole from context, a non-dominating hole)
   are each caught.
6. **Engine properties** over random DAGs with sharing (explicit seeds, biased to MBA, casts and
   compares): value preservation against the reference; idempotence of `Completed`; determinism
   across runs and construction orders; budget safety (every budget from 0 upward: no panic, sound
   roots); memo safety (a truncated run followed by a full run equals a single full run); allowance
   accounting (per-call spends sum to the total; withheld work is not refunded); every cell of the
   outcome matrix reachable and counted.
7. **Search-service regression categories:** expansion before cancellation (`x*(y+z) − x*y → x*z` only
   through `mul_distrib`, while the directed engine provably leaves it unchanged); repeated-variable
   e-class matching; cyclic classes with acyclic extraction; width and arithmetic boundaries;
   unsupported inputs declined and never atomized by default; deep graphs (10^5-deep chains) and heavy
   sharing with no recursion and bounded work; budget exhaustion and batch rollback; stale handles and
   memo entries after `clear()`; duplicate and unsorted roots; early rejection of oversized inputs with
   no allocation proportional to the input (allocation counter); before/after against the reference.
   The same categories apply to `Engine::run` where meaningful.
8. **Fuzzing:** the expression parser, the rule compiler (text and mutated IR), SMT import, `run` on
   arbitrary byte-encoded DAGs, and the static program validator; every target asserts no panic and
   sound results.
9. **MBA:** adversarial backends (a solver that lies must never get a result through); lowering/lifting
   round trips with casts, exhaustive at small widths.
10. **Benchmarks** (criterion): construction throughput, fact queries, local-phase throughput, decline-
    memo re-simplification, each pass, growing-chain workloads whose cost must stay linear in new
    nodes, search on productive **and unproductive** workloads, solver round trips. Every benchmark
    reports declined and unsuccessful work alongside successes. Performance claims are paired
    before/after measurements from the same build.
11. **Native prover.** `prove::tests::sat_families` checks cardinality, parity, graph coloring,
    long watched clauses, normalization, renamed variables, and incremental clause/model blocking
    against truth tables or mathematical verdicts; UNSAT certificates go through the independent
    DRUP checker, including negative tests of proof steps and deleted reasons.
    Zero budgets preserve fresh and paused searches; one-, two- and seven-literal propagation
    allowances interrupt chains through 4096 implications while preserving the uninterrupted
    model, proof log and final counters. Preparation propagation is reported before search.
    `prove::tests::bitvectors` compares circuits directly with `bitwright-ref`: every integer
    operator and comparison exhaustively at widths 1–4, boundary operands through 129 bits,
    mixed-width DAGs through 512 bits, and a nightly suite for every operator at 255–512 bits.
    Constant products are exhaustive through six bits, cover dense signed-digit constants
    and terminal carry through 1024-bit intermediate widths, and retain fixed upper bits and
    zero-extended domains. `prove::tests::cuts` checks shared and distinct predicates, real
    counterexample fallback and bounded descent through deep DAGs. Raw dispatch fixtures
    prove with a one-node circuit limit and independently checked certificates.
    Masked source projections and single-bit extracts preserve pure wiring, overlap and
    complements without expanding unavailable wide words. Independent small truth tables,
    sparse masks through 512 bits, changed declarations, explicit caps and spurious opaque
    tuples check the conservative domain guarantee. False cuts require replayed original
    models; abstract bit assignments are never reported as guest witnesses.
    Constant products also cover affine modular factors with both source-correction
    signs. Bit-parallel signed-digit cost masks are checked against serial carries on
    complete 16-bit coefficients and generated 64-bit values. Full and fixed-upper
    coefficient identities have zero-search certificates, while omitted corrections
    retain original-symbol counterexamples.
    Majority CNF recognition checks all input/output polarities, observed inner gates and
    near misses against truth tables and independently checked proofs.
    `prove::tests::relations` checks root-conditioned signed bit equalities, including
    inconsistent cycles, long components, and target-one coverage that must not force every
    OR operand. Derived lemmas are checked as proof prefixes against satisfiable premises;
    contradictory systems also have complete independently checked certificates. XOR
    normalization covers complemented/shared nonlinear leaves and bounded fallback on deep
    parity cones. Selector preferences retain all count values and exact resumed search.
    Bounded shared-input cancellation rebuilds just the input's XOR path and retains opaque
    arithmetic branches. Its tests check both sides of the depth bound, separately observed
    branches, zero-conflict paired-product certificates through 129 bits, declared model bits
    and exact resumed counterexamples. Correlated shift counts are differentially checked
    against the reference through 1,024 bits, including repeated/complemented count literals
    and unsigned/arithmetic overshifts; the self-selected shift's high zeros fold structurally.
    `prove::tests::peepholes` checks factoring a common XOR operand out of positive OR
    targets, including polarities, shared outputs, unrelated near misses, mixed-target models,
    retained zero-target aliases and complete native certificates. Fact soundness checks
    nonwrapping offsets in self-shift counts, wrapping near misses and wide range bounds.
    `prove::tests::parity_encoding` checks opt-in three-input parity gates over every polarity,
    including repeated operands, observed intermediate/product gates, fixed root aliases,
    independently checked wrong-output certificates and exact resumed original-symbol models
    through 129 bits. The long mixer suite also profiles all sixteen first-selector cases per
    hard query; it checks range coverage and any conditional certificate without narrowing
    symbol declarations or presenting unresolved cases as a complete proof.
    `prove::tests::carry_save` covers opt-in modular product column compression: exhaustive
    small constant and variable products, independent reference results through 1,024 bits,
    negative-row corrections, fixed/correlated literals, declared-bit model replay, checked
    certificates and exact one-propagation resumption with both parity encodings.
    `prove::tests::sampling` exercises opt-in small-integer assignments across wide domains,
    fixed declared bits, multiple symbols and assumptions. Sample exhaustion leaves SAT search
    open; the full-width guard integration fixture finds and replays its small witness.
    Early machine-word sampling adds exhaustive integer operator checks against the independent
    reference, mixed-width generated DAGs against the generic evaluator, bounded deep-DAG
    fallback, original declared-symbol restoration, sampling-order parity with the circuit
    sampler, and checked certificates after samples exhaust. Thirty-six cross-key guard
    variants recover original-width witnesses with zero circuit nodes.
    Reconstructed-word sampling checks complete input cubes with overlapping concatenations
    and fixed bits, generated programs after coordinate reordering, repeated-byte near misses
    with checked certificates, wide fallback and original eight-byte cross-key models that
    ordinary traversal-order prefixes miss. Independent and diagonal streams recover later
    words under one shared allowance, reject witnesses excluded by assumptions, and keep
    native certificates after exhaustion. A captured two-word dispatch replays all sixteen
    original byte bindings. Sampling never replaces shared bytes with independent word symbols.
    Complete ordered word enumeration can prove when the joint stream covers every legal
    input assignment. Independent generated truth tables check proofs and counterexamples;
    sparse high declared bits, constrained domains, zero divisors and requested DRUP
    certificates cover the proof path. Partial prefixes, individual-word and diagonal
    exhaustion remain inconclusive. Mixer integration checks online proofs with 8, 12
    and 16 free input bits without finite-fact preparation or circuit construction.
    `prove::finite` checks complete finite-domain facts before they can be supplied explicitly
    to a query. Its tests cover verification limits, exact candidate coverage, even keys,
    source identity and range checks, shift semantics, mask strengthening, residual symbols,
    original assumptions and model restoration. Certificate requests retain the original
    bit-blast path. A long integration verifies both 32-bit domains and settles bounded
    fingerprint/uniqueness/loaded-word questions while leaving unrestricted sources open.
    A shared-mixer capture also checks reconstructed comparison operands numerically at
    full-width boundary inputs. Its incorrect-anchor control differs at the pair level even
    when both Boolean guards evaluate false; both shift spellings preserve the original
    eight-byte source. Diagnostic guard profiles audit each key pair and source bound before
    measuring forward or inverse coordinates.
    Correction regressions check the selected XOR's signed difference bound and decoded
    high-bit preservation. A zero-error relaxation point differs from the actual mixer
    image; both shift spellings require original-model replay and checked original point
    certificates. Necessary-condition models are not admitted as original witnesses.
    `prove::sat::restart_tests` checks that discarded implications participate in restart
    priorities, retained levels and root assignments stay valid, and a completed model
    does not rebuild its trail. Output-prefix regressions require original-domain model
    replay and reject promotion of a partial fingerprint match into a full counterexample.
    `prove::tests::problems` forces SAT without word-level simplification or circuit sampling
    for arithmetic identities and near misses, overflow, overshifts, path conditions, aliased
    stores, and IEEE NaN classification. Model enumeration also exercises simplification and
    sampling with declared bits. Under `smtlib`, fixed SAT/UNSAT scripts exercise QF_BV, Boolean,
    array read-over-write and floating-point input, and unsupported theories are refused.

Run these suites with `cargo test -p bitwright --all-features --lib prove::tests::`.
Run the additional large-width circuit suite with
`cargo test -p bitwright --release --all-features --lib prove::tests::bitvectors:: -- --ignored`.

CI: stable and MSRV `check`; feature matrix; clippy `-D warnings`; rustfmt; docs; `cargo publish
--dry-run`; the gate; fuzz smoke; `cargo deny` (MIT, Apache-2.0, BSD-style, Unicode licenses only).

---

## 13. Milestones

| M | Deliverable | Exit criterion |
|-|-|-|
| M0 | Workspace, CI, `bitwright-ref`, `Width`/`BitVec` with u64/u128/limb kernels for every operator | kernels ≡ reference, exhaustive W ≤ 8 + boundary random to 512 |
| M1 | `Context`, handles, builder, canonicalization, `OrderKey`, symbols, metadata, views, maps, eval, substitute, `dag_size`, growth counters, text parser and bounded printer | construction invariants; order independence; 10^5-deep chain; `parse(print(e)) == e` |
| M2 | Facts: KnownBits, ranges, transfers, reduced product, `prove`, `exact`, `enumerate_values`, assumptions, providers | fact soundness suite |
| M3 | Rule language: lexer, parser, typer, `RuleIr`, KBO, lints, runtime compiler, reference matcher and application, checker (evidence, ledger), seed corpus, negative fixtures | gate green; every negative fixture rejected |
| M4 | Engine: `Engine`/`Strategy`/`Run`/`Outcome`, ledger linking, dispatch net, `Local` phase, `Allowance`/`Budget`/`Deadline`, admission, memo, `Stats`, `Observer`, `Hooks`, postconditions (`Verify`) | engine properties; outcome matrix |
| M5 | Passes (§8) with obligations; `Strategy::standard`; **release 0.1.0** | pass suites; masking and comparison fixtures |
| M6 | MBA module, `LinearMba` and `Shuffle` passes, `Strategy::deobfuscate`, `CobraSolver`, `ThreadedSolver`, cache traits; release 0.2 | adversarial-backend tests; MBA-identity fixtures; public MBA identity catalog accepted with exact evidence |
| M7 | Equality-saturation service with the §12.7 categories; release 0.3 (still default-off) | category suite; unproductive-search benchmark |
| M8 | SMT-LIB import/export, `bitwright-cli`, mdBook, rule catalog, fuzzing in CI, semver baseline | docs complete; fuzz clean |

---

## 14. Risks and open questions

1. **Matcher speed.** The engine currently applies rules with the reference matcher behind the
   dispatch net. Measured on a 700k-node DAG with 33 rules: about 380 ns per node visit (release),
   linear in size, and a repeated run is a memo lookup. A specialized, allocation-free matcher,
   differentially tested against the reference one, is the lever if profiling asks for it.
2. **The order may reject useful canonicalizing rules.** Precedence orients equal-weight rules; the rest
   become passes or eqsat-only identities.
3. **Coverage.** Replacing a large rule corpus by passes and a small corpus is a bet that must be
   measured; rules are added from firing censuses and missing-simplification reports, not guessed.
4. **Total division and host expectations.** A host that forgets trap guards can lose a fault. The
   `traps` helpers, the integration guide and host-side regression tests are the mitigation.
5. **Exhaustive checking cost** (a 3-variable rule at W = 8 is 2^24 cases): W ≤ 6 on pull requests,
   W ≤ 8 nightly, parallel across rules; the ledger means users never pay this at build time.
6. **cobra's internal wall clock** until the upstream change lands (contained by pre-filtering,
   `catch_unwind` and `ThreadedSolver`).
7. **The search service may never pay for itself.** It stays default-off, provisional, boundary-only and
   measured (including no-op cost) until an end-to-end benefit on a real workload is shown.

Open questions: 4-atom `Bitwise` via NPN classes; wrapped ranges (`CRange`) instead of the plain pair;
eager (construction-time) application of a small rule tier; `no_std + alloc`; an egglog export of
`identity` items; DAG-aware extraction cost for the search service.
