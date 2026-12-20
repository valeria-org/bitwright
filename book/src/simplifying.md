# Simplifying

An `Engine` holds linked rules and a `Strategy`: an ordered list of phases, run bottom-up over
each root and repeated for a few rounds until nothing changes. Build it once and share it (it is
cheap to clone and `Send + Sync`); run it on any context.

```rust
use bitwright::engine::{Engine, Strategy};
use bitwright::{Context, ParseOptions, Width};

let engine = Engine::builder()
    .builtin() // the built-in rules, vouched for by their proof ledger
    .strategy(Strategy::standard())
    .build()?;
let mut cx = Context::new();
let e = cx.parse("((x & 0xff) | (x & 0xff00)) + (y ^ y)", &ParseOptions::width(Width::W32))?;
let out = engine.simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x & 65535");
assert!(out.changed);
# Ok::<(), Box<dyn std::error::Error>>(())
```

## Ways to simplify

The same expressions can be simplified in several ways, depending on what a tool needs:

| To | Use | See |
|-|-|-|
| clean up compiler or lifter output | `Engine::standard()` | below |
| simplify every value of every function, in a compiler | `Strategy::compile()` | [below](#inside-a-compiler) |
| undo obfuscation, MBA included | `Strategy::deobfuscate()` with the MBA service, or the command line's `simplify` | [Deobfuscation and MBA](deobfuscation.md) |
| run only some passes, or more rounds | a `Strategy` of your own `Phase`s | below |
| simplify under a path condition | `Run::with_assumptions` | [Constraints](constraints.md) |
| decide a condition without rewriting | `Context::prove`, `Context::facts` | [Facts and proofs](facts.md) |
| rewrite a target's own idioms | rules of your own, linked with their proof ledger | [Writing rules](rules.md) |
| find a smaller form the directed engine misses | the equality-saturation search | [Equality saturation](eqsat.md) |
| keep some rewrites out, or watch them | `Hooks` and `Observer`s | below |
| check a result independently | an SMT-LIB equivalence query | [SMT-LIB](smtlib.md) |
| use a solver's results, or simplify its terms | SMT-LIB import | [SMT-LIB](smtlib.md) |

[Examples](examples.md) shows each of them on a task from reverse engineering.

## Strategies

`Strategy::standard()` is fact folding, the built-in rules, the normal-form passes (linear
arithmetic, xor forms, casts, equalities through invertible maps, comparisons, bitwise truth
tables, demanded bits) and the rules again. `Strategy::decompile()` adds the passes that
recover what compilers emit: divisions by constants, byte swaps, rotations and double-word
shifts, carry networks and bit counts spelled out (the SWAR population count is `popcnt`).
`Strategy::deobfuscate()` adds linear MBA to those (see
[Deobfuscation and MBA](deobfuscation.md)). You can build your own from `Phase`s.

A strategy of your own runs just the phases you name, in your order. One that only folds what
the facts pin and collects linear sums cancels additive masking and leaves everything else as
the lifter wrote it:

```rust
use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{Context, ParseOptions, Width};

let unmask = Engine::builder()
    .builtin()
    .strategy(Strategy::new("unmask", vec![Phase::FactFold, Phase::Linear]))
    .build()?;
let mut cx = Context::new();
let e = cx.parse("(x + y) * 3 - 3 * y + ((z | 0xff) & (z | 0xff00))", &ParseOptions::width(Width::W32))?;
let out = unmask.simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x * 3 + ((z | 255) & (z | 65280))");
// The standard strategy merges the masks too.
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x * 3 + z");
# Ok::<(), Box<dyn std::error::Error>>(())
```

`Phase::Local` runs the rules of the groups it names (the built-in groups are listed in the
[rule catalog](catalog.md)), and `Strategy::max_rounds` bounds the rounds.

Each pass commits a rewrite only if it makes the expression DAG strictly smaller, counted over
everything the call keeps alive, so shared subexpressions are never duplicated to "simplify"
one user. Equal-size rewrites are never made, which is why passes and rules cannot fight. The
one exception is `Phase::Invert` (see [Invertibility](invertibility.md)): like a rule, it
replaces a comparison by one of proper subterms of its operands, so it commits even when those
operands stay alive for other users.
`Strategy::sharing` can make the passes decide by each node's own subexpressions instead
(`Sharing::Ignored`, see [Inside a compiler](#inside-a-compiler)), and `Strategy::max_region`
bounds how many nodes a pass examines to decide.

## Checking for a fixed point

`End::Completed` means the strategy finished. A settled round can still leave a
rewrite for a second call. For example, the entry sweep may have expressed two
choices in terms of one another. Once one choice disappears, folding the other
back can look like a cycle for the rest of that call.

Check `out.roots[0].idempotent` to skip a verification call on a single result.
The guarantee applies to an immediate retry in the same context with the same
engine, assumptions, effective budget and solver behavior. A false flag means
the engine could not establish this. In particular, a new memo entry can
leave more work for other passes on a retry.

To replace a loop of up to four calls, give each attempt its usual budget
and the entire run a total budget. With the default four rounds, the driver
makes at most four attempts. It starts another only on a changed, uncertified
result, with enough budget for a full attempt, and stops on a repeated
expression. Each attempt starts with fresh cycle and pass state. The result
counts one root and includes the work and required assumptions of all attempts.

```rust
use bitwright::engine::{Budget, Engine, Run};
use bitwright::{Context, ParseOptions, Width};

let engine = Engine::deobfuscate();
let mut cx = Context::new();
let e = cx.parse("(x | y) + (x & y)", &ParseOptions::width(Width::W64))?;
let step = Budget::fuel(1 << 19);
let run = Run::default()
    .with_per_call(Budget::fuel(4 << 19))
    .with_fixpoint_budget(step);
let out = engine.run(&mut cx, &[e], run)?;
assert_eq!(cx.display(out.roots[0].expr).to_string(), "x + y");
# Ok::<(), bitwright::Error>(())
```

By default a single root gets one attempt. Multi-root runs keep their own
sharing policy and ignore `fixpoint_budget`.

## Budgets, allowances and deadlines

Every run is bounded. A `Budget` caps node visits, rule candidates, matcher steps, rewrites, new
nodes, fact work, pass work, MBA solver calls, the MBA solver's steps and equality-saturation
work, each in counted units of work, never time; `Budget::fuel(n)` scales every cap by one number
(`Budget::default()` is `Budget::fuel(1 << 22)`). `Run` carries the per-call budget and
optionally an `Allowance`, an account several calls share. A run its budget stops keeps the
rewrites it made; its result is as valid as a completed one, but not final. Work is charged before
it is done (the MBA solver works within what is left of its steps and is charged what it spent),
so a call never spends past its limit:

```rust
use bitwright::engine::{Allowance, Budget, End, Engine, Exhausted, Run};
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let e = cx.parse("((x + 1) + 2) + (y - y)", &ParseOptions::width(Width::W32))?;
let engine = Engine::standard();
let out = engine.run(&mut cx, &[e], Run::default().with_per_call(Budget::default().with_rewrites(0)))?;
assert_eq!(out.roots[0].end, End::BudgetTerminated(Exhausted::Rewrites));
assert!(!out.roots[0].changed);
// Unchanged from how it was built (construction already folded `y - y`).
assert_eq!(cx.display(out.roots[0].expr).to_string(), "x + 1 + 2");

// One account for a whole analysis.
let mut account = Allowance::new(Budget::default().with_node_visits(10_000));
let out = engine.run(&mut cx, &[e], Run::default().with_allowance(&mut account))?;
assert_eq!(out.roots[0].end, End::Completed);
assert_eq!(cx.display(out.roots[0].expr).to_string(), "x + 3");
assert!(account.spent().node_visits > 0);
# Ok::<(), Box<dyn std::error::Error>>(())
```

A root stopped by a budget still has a correct result (every rewrite made is kept); it is just
not final, and a later call with more budget continues from it. A `Deadline` stops a run at a
time your own `Clock` reports; bitwright never reads a clock itself. Budgets are the
deterministic choice; a deadline makes results depend on timing.

A deadline also means *stop now*: the root it stops is returned as the phases before it left it
(its stopped phase is not salvaged, which would walk that root's whole DAG again), and the roots
after it are not started — `Stats::salvaged` and `Stats::not_started` say so. A budget stop is
the other way around: every root keeps its own work, so a call with many roots salvages each of
them. Salvaging is charged like the rest: reading a node the stopped phase had not reached is
a node visit, and once those have run out, a root is kept no deeper than its phases got.

Admission caps (`Admission`) decline roots that are too large before any work is done.

## What the result tells you

`Outcome::roots` has one `RootOutcome` per input: the result, whether it changed, and how the
run ended (`Completed`, `BudgetTerminated`, `Declined`). `Outcome::stats` counts everything:
visits, memo hits, candidates, no-match and guard-false declines, rewrites, rejections, each
pass's calls and commits, and the MBA service's answers. Unproductive work is counted like
productive work. `Stats::rounds_capped` counts the runs that ended at `Strategy::max_rounds`
with the last round still changing the root: such a result is correct, and simplifying it
again may go further.

The context can reuse final phase results on the same node or a larger expression that
contains it. The engine, host hooks and assumptions must agree. Decisions that depend on
which other outputs share an operand can require fresh work.

### Comparing extended words

The comparisons pass removes redundant sign and zero extension from both
operands. For an 8-bit `x`, `sext<32>(x) != zext<32>(x)` is just bit 7 of
`x`. When the bit is clear the words agree. When it is set the sign-extended
word is smaller in signed order and larger in unsigned order.

Different source widths can also simplify. With an 8-bit signed input
`x` and a 16-bit unsigned input `y`, the pass can compare
`sext<17>(x) <s zext<17>(y)` in place of the same comparison at 64 bits.
The extra zero above `y` keeps values such as 65,535 positive. Two
zero-extended operands can instead use unsigned order at the larger
source width. The pass accounts for other readers that keep wide casts live.

### Sharing bit relations

During a run the engine can combine proofs of equality on different bits of
the same words. If `x` and `y` agree on bits 0 through 11, and `y` and `z` agree
on bits 0 through 7, then `trunc<8>(x - z)` is zero. Bit 8 remains unknown.
The result records both assumptions in `relies_on`.

The same mechanism can track known XOR differences, transport a mask through
matching extracts and extensions, and use the trailing zeros of an additive
offset. Casts, demanded bits, comparisons, fact folding and
[Rust rewrites](compilers.md#asking-which-bits-agree) can reuse these proofs.
The search is bounded and charged to pass work. Each new run starts with an
empty relation table, including when you reuse `Scratch`.

## Many expressions at once

`Engine::run` takes several roots and processes them one after another, in one context: work
on shared subexpressions is done once, and a rewrite is weighed against every root that uses
a node. A rewrite held back only because another root shared its subterms is reconsidered once
every root is done, when those roots may no longer use them (up to three times; a call that
stops there with roots still changing counts in `Stats::reruns_capped`). For many independent expressions (every instruction of a function, a dataset of
obfuscated expressions), `Engine::run_each` simplifies each root on its own, as a call with
that root alone would, on threads. Each root is copied into a context of its own
(`Context::import`, which also moves expressions between contexts in general), simplified
there, and its result copied back. The results do not depend on the number of threads, and
`Outcome::stats` sums the roots':

```rust
use bitwright::engine::{Each, Engine, Strategy};
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W32);
let roots = [
    cx.parse("(x ^ y) + 2 * (x & y)", &o)?,
    cx.parse("(x | y) - (x & ~y)", &o)?,
    cx.parse("((a - b) >>u 31) ^ (((a ^ b) & (a ^ (a - b))) >>u 31)", &o)?,
];
let engine = Engine::builder().builtin().strategy(Strategy::deobfuscate()).build()?;
let out = engine.run_each(&mut cx, &roots, Each::default().with_threads(4))?;
let shown: Vec<String> = out.roots.iter().map(|r| cx.display(r.expr).to_string()).collect();
assert_eq!(shown, ["x + y", "y", "zext<32>(a <s b)"]);
# Ok::<(), Box<dyn std::error::Error>>(())
```

`Each` takes a per-root budget, admission caps, assumptions (copied into each root's context)
and hooks that are `Sync`; observers, allowances and deadlines are `run`'s. On a target
without threads the calling thread does all the work. The command line's `simplify --file`
does the same for a file of expressions, one per line.

## Inside a compiler

A compiler simplifies every value of every function, and most of them are already simple, so
it needs a cost per value that stays the same however large the function grows.
`Strategy::compile()` is built for that. It runs the standard phases without demanded bits, in
one round. Its passes decide as if each node's subexpressions were used by that node alone
(`Sharing::Ignored`), and look at most 64 nodes deep (`Strategy::max_region`). A decision
therefore depends only on the node, never on which other values the call has, so every
result is final and memoized. One call over every value of a function costs time in
proportion to its size. A later call over the same values, or over values built on them, is
answered from the memo.

The standard strategy weighs sharing across all the roots of a call. That gives smaller
results, but some decisions must then be made again for every root, so a call over every value
of a function costs time growing with its size. `Strategy::compile()` can leave a result
larger where values share subterms: a rewrite may keep alive a subterm another value still
uses. The compiler keeps its own use counts and decides what to replace.

With `Sharing::Roots`, an exact repeat of the last request with 2–512 input slots
can reuse a completed result with default options. Keep the same order and duplicates.
Changing even one sibling requires a new cost decision. In particular, simplifying a
predicate alone after a batch may reveal a smaller answer because an intermediate
value is no longer needed. Calls with hooks, observers, assumptions, explicit
allowances or deadlines bypass whole-batch reuse.

Build values through the builder, not text, with the compiler's value numbers as symbol keys,
and reuse one context per function (`Context::clear` keeps its allocations, and
`Context::reserve` makes room for a function you know the size of):

```rust
use bitwright::engine::{Engine, Run, Strategy};
use bitwright::{BinOp, Context, Width};

let engine = Engine::builder().builtin().strategy(Strategy::compile()).build()?;
let mut cx = Context::new();
let w = Width::W64;
// The parameters %0 and %1.
let a = cx.symbol(0u64, w)?;
let b = cx.symbol(1u64, w)?;
let seven = cx.constant_u64(w, 7)?;
let v2 = cx.bin(BinOp::Add, a, seven)?; // %2 = add %0, 7
let v3 = cx.bin(BinOp::Sub, v2, seven)?; // %3 = sub %2, 7
let v4 = cx.bin(BinOp::And, v3, b)?; // %4 = and %3, %1
let v5 = cx.bin(BinOp::Or, v3, b)?; // %5 = or %3, %1
let v6 = cx.bin(BinOp::Add, v4, v5)?; // %6 = add %4, %5
let values = [v2, v3, v4, v5, v6];
let out = engine.run(&mut cx, &values, Run::default())?;
let shown: Vec<String> = out.roots.iter().map(|r| cx.display(r.expr).to_string()).collect();
assert_eq!(shown, ["#0 + 7", "#0", "#0 & #1", "#0 | #1", "#0 + #1"]);
// Every result is final: the same values again are answered from the memo.
let again = engine.run(&mut cx, &values, Run::default())?;
assert_eq!(again.stats.node_visits, 0);
assert_eq!(again.roots, out.roots);
# Ok::<(), Box<dyn std::error::Error>>(())
```

Equal handles always mean equal values (see [Semantics](semantics.md)). A result that is already
the expression of another value (`%3` is `%0` above) is that value, and the compiler can
replace the uses of one with the other.

A compiler also knows things about values bitwright sees only as symbols: a parameter
zero-extended from 32 bits, an aligned pointer, a load's range, a value computed in another
block. `Context::declare_known` states such knowledge as known bits of the symbol. Facts,
proofs and the simplifier all use it:

```rust
use bitwright::engine::{Engine, Strategy};
use bitwright::{BitVec, Context, KnownBits, ParseOptions, SymbolKey, Width};

let engine = Engine::builder().builtin().strategy(Strategy::compile()).build()?;
let mut cx = Context::new();
let w = Width::W64;
let o = ParseOptions::width(w);
let p = cx.symbol("p", w)?;
let n = cx.symbol("n", w)?;
// `p` is 8-byte aligned; `n` was zero-extended from 32 bits.
cx.declare_known(p, KnownBits::new(BitVec::from_u64(w, 7)?, BitVec::zero(w)).unwrap())?;
let high = BitVec::from_u64(w, 0xffff_ffff_0000_0000)?;
cx.declare_known(n, KnownBits::new(high, BitVec::zero(w)).unwrap())?;
let checks = cx.parse("((p & 7) == 0) & (zext<64>(trunc<32>(n)) == n)", &o)?;
let bump = cx.parse("(p + 8 & -8) + (n >>u 32)", &o)?;
let out = engine.simplify(&mut cx, checks)?;
assert_eq!(cx.display(out.expr).to_string(), "1:1");
let out = engine.simplify(&mut cx, bump)?;
assert_eq!(cx.display(out.expr).to_string(), "p + 8");
# Ok::<(), Box<dyn std::error::Error>>(())
```

Without the declarations both stay as they are, apart from construction's canonical forms. A
declaration becomes part of the symbol's meaning. A result is equal to its input for every
value that agrees with the declarations, and SMT-LIB export states them as assertions. Declare
right after creating a symbol: a declaration drops the facts and results the context has
cached, since they may depend on it.

[In a compiler](compilers.md) covers the rest: translating instructions into expressions and
results back, templates read at run time, and rewrites written in Rust.

One call over every value of a function is the fastest way to use it. A call per value as it
is created (`Engine::simplify`) gives the same results, and values already simplified are
answered from the memo. It costs more, because the passes' own caches last one call.
`compile/*` in `bitwright-bench` measures both shapes.

## Hooks and observers

`Hooks` let the host veto a rewrite (`admit`) or a fold of a fact-known value into a constant
(`fold_known`). An `Observer` receives an event per rule candidate and per rewrite;
`RuleCensus` is one that counts them per rule.

```rust
use bitwright::engine::{By, Engine, Hooks, Run, RuleCensus};
use bitwright::{Context, Expr, ParseOptions, Width};

/// Keeps the linear pass out (say, because a later stage wants to see the original terms).
struct NoLinear;
impl Hooks for NoLinear {
    fn admit(&self, _: &Context, _before: Expr, _after: Expr, by: By<'_>) -> bool {
        by.name() != "linear"
    }
    fn revision(&self) -> u64 {
        1 // part of the memo key: change it whenever the policy changes
    }
}

let mut cx = Context::new();
let e = cx.parse("(x + 1) - 1 + y * 2 - y", &ParseOptions::width(Width::W8))?;
let out = Engine::standard().simplify(&mut cx, e)?;
assert_eq!(cx.display(out.expr).to_string(), "x + y");

let mut census = RuleCensus::default();
let out = Engine::standard().run(
    &mut cx,
    &[e],
    Run::default().with_hooks(&NoLinear).with_observer(&mut census),
)?;
assert_eq!(cx.display(out.roots[0].expr).to_string(), "x + 1 - 1 + (y << 1) - y");
assert!(out.stats.hook_vetoes > 0);
assert_eq!(census.rules["core.arith::mul_pow2"].applied, 1);
# Ok::<(), bitwright::Error>(())
```

### Tracing a run

Events also say where in the run they happen. Each distinct root's work begins with
`Event::Root`. Each phase of each round sits between `Event::PhaseBegin` and
`Event::PhaseEnd`, and the end carries the root the phase left, the work it spent (in the units
of `Budget`) and the limit that stopped it, if one did. `Event::Stage` reports a rewrite of the
whole root made outside the phases: the MBA service's context push, case tables and
opaque-constant sweep, and the late stage of the rounds given up (the root goes back to the
one the stage began from, where the stage left it no smaller). `Event::Relied` follows a
rewrite that holds only under some of the run's assumptions. Between them, the root never
changes without an event saying so: from `Root` through each `Stage` and phase, the last root
reported is the result.

They also say what almost happened. `Event::GuardFailed` follows a `GuardFalse` with the
guard's predicate that did not hold (`disjoint`, `is_pow2`, `proves`, …) and the nodes bound to
its operands. `Event::NotSmaller` reports a candidate a pass built, or estimated, and dropped
because it would not make the DAG smaller: the node, the candidate when it was built, the nodes
it needs and the nodes it would free. `Event::Folded` reports a node that, rebuilt over its
operands' new results, the constructors turned into something else (`x ^ 0` into `x`). And an
observer whose `detail()` is `Detail::Explain` gets `Event::Explain` after each pass rewrite:
the pass's reasoning as an `Explanation`, such as the linear form it read, the truth table, the
relations of a compared pair, the layers the invert pass undid with the preimage under each, the
divisor behind a magic number, or the evidence that vouched for an MBA answer. What a pass
records follows how it works, so `Explanation` is not covered by the crate's compatibility
promises and may change in any release.

`Trace` is an observer that records all of it and writes the run as JSON Lines: a header with the
strategy's phases, the rules the events name (with their text and the evidence their proof
ledger records), the nodes they name (operands first, numbered as in the context, so equal
numbers are equal expressions), the events in order, each root's result and the run's counters.
`with_explanations` asks for the passes' reasoning, `with_facts` writes the known bits and
intervals of every node the events name, `with_assumptions` the run's constraints, and
`with_source` the text of rule programs of your own. The same run writes the same trace, so two
traces diff cleanly: across engine versions, strategies or budgets. `bitwright simplify --trace`
writes one from the command line, and the Workbench in the repository's `workbench/` shows one:
each step with the whole expression before and after, the rule or the pass's reasoning, the
phases, the candidates that did not make it, and the facts.

```rust
use bitwright::engine::{Engine, Run, Trace};
use bitwright::{Context, ParseOptions, Width};

let engine = Engine::standard();
let mut cx = Context::new();
let e = cx.parse("((x ^ 0x5a) + 3 - 3) ^ 0x5a", &ParseOptions::width(Width::W32))?;
let mut trace = Trace::new(&engine);
let out = engine.run(&mut cx, &[e], Run::default().with_observer(&mut trace))?;
let text = trace.to_jsonl(&mut cx, &[e], &out)?;

let first = text.lines().next().unwrap();
assert!(first.starts_with(r#"{"trace":"bitwright","format":1,"#));
// The linear pass cancels `+ 3 - 3` in the first round, in phase 2 (`linear`).
let (mut in_linear, mut seen) = (false, false);
for line in text.lines() {
    if line.starts_with(r#"{"ev":"phase_begin""#) {
        in_linear = line.starts_with(r#"{"ev":"phase_begin","round":0,"phase":2,"#);
    }
    if line.starts_with(r#"{"ev":"applied","pass":"linear","#) {
        assert!(in_linear);
        seen = true;
    }
}
assert!(seen);
# Ok::<(), bitwright::Error>(())
```

## Verification

Rules linked from a proof ledger are trusted; every application still passes cheap
postconditions (the width is unchanged, the facts of the result are compatible with the input's,
the result is smaller in the termination order). `Verify` adds sampled evaluation of every
application (`Verify::strict()` for tests), and rules linked without a ledger
(`allow_unproven`) are always sampled.
