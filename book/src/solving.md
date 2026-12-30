# Solving (feature `prove`)

A [`Solver`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html) answers
whether a set of 1-bit predicates can hold together: with a model when they can, and with the
predicates that conflict when they cannot. It is the answer to "is this path feasible", "which
value takes this branch", "is this predicate opaque", asked of the expressions a tool already
holds.

```rust
use bitwright::solve::{CoreItem, Solver, Status};
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W32);
let mut s = Solver::default();

// A path condition: a keyed check of an input.
let path = cx.parse("(input ^ 0x5bd1e995) * 0x9e3779b1 == 0xdeadbeef", &o)?;
s.assert(&cx, path)?;
assert_eq!(s.check(&mut cx)?, Status::Sat);
// The multiplier is odd, so there is one such input, and the model has it.
let input = cx.parse("input", &o)?;
let found = s.value(&mut cx, input)?.unwrap();
let again = cx.eval(&[path], &[("input".into(), found)][..])?;
assert_eq!(again[0].to_u64(), Some(1));

// A question against the path, in a scope of its own.
s.push();
let small = cx.parse("input <u 0x1000", &o)?;
s.assert(&cx, small)?;
assert_eq!(s.check(&mut cx)?, Status::Unsat);
assert_eq!(
    s.unsat_core(&mut cx)?.unwrap(),
    [CoreItem::Assertion(0), CoreItem::Assertion(1)]
);
s.pop(1)?;

// Or without asserting it: an assumption is of one check.
assert_eq!(s.check_assuming(&mut cx, &[small])?, Status::Unsat);
assert_eq!(s.check(&mut cx)?, Status::Sat);
# Ok::<(), bitwright::Error>(())
```

## What a check does

A check stops at the first of these that decides, and
[`decided_by`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html#method.decided_by)
says which:

1. **Constants.** Construction already folds much of what obfuscation writes.
2. **Slices.** The assertions that share no symbol with the others are answered on their own:
   smaller questions, remembered apart, and a core within one.
3. **The last model.** When a path condition grows, the solver remembers
   how much of the assertion stack its model already satisfies. It checks
   new assertions and the current assumptions. A pop shortens the saved
   prefix, and changes to declared bits or the context invalidate it.
4. **Memory.** The solver remembers answers for previously checked slices
   and can reuse a refutation for a larger slice. For slices with arrays,
   including functions stored as tables, this cache holds only refutations.
   Replaying a satisfying assignment would also require the array entries.
5. **Floating-point bounds** (`DecidedBy::Roundoff`). For a conjunction
   of comparisons, asserted lower and upper bounds can establish that an
   input is finite. A negated comparison alone cannot exclude NaN.
   For example, if `x`, `y` and `z` are binary32 values between −1 and 1,
   how far apart can the two groupings of `x + y + z` be? Their real
   polynomials cancel. The error bounds still include the rounding of
   all four additions. The solver rounds these bounds outward using
   integer arithmetic and accounts for subnormal spacing.

   For linear combinations, the solver can search a relaxation of several
   inequalities together. It checks a proposed contradiction with exact
   integer weights and replays a proposed model on the original assertions.
   For one bounded input, it can also split the interval of finite values
   and evaluate each operation at the relevant endpoints. Every interval
   must exclude a solution before that comparison proves a contradiction.
   If a denominator may be zero, the solver subdivides or falls back.

   A numerical equality can also propagate through negation, addition
   and multiplication. This step treats the two zeros as equal and
   preserves the possibility of NaN. It stops before operations such as
   division that observe the sign of a zero. For a small absolute
   residual the solver can try inputs near a change of sign. The result
   still has to satisfy the original floating-point operations exactly.

   A strict interval between adjacent representable numbers is empty.
   The solver can also use integer counters in a floating-point
   comparison if the active bounds guarantee exact conversion and
   exact intermediate operations. It checks both the significant bits
   and the exponent range. A bound on just one arm of a conditional
   cannot justify a conversion on another arm.

   These checks apply to formats of at most 64 bits with at most 15
   exponent bits. They use the simplification budget and are skipped in
   strict and certificate modes.
6. **Finite orders** (`Config::orders`, enabled by default) collapse mutually
   ordered terms, propagate signed or unsigned bounds, and follow definitions
   whose inputs have a unique value. Modular offsets keep track of wraparound.
   For up to 128 variables with at most 128 possible values each, a search
   can remove values without a compatible partner and branch on the smallest
   remaining domain.
7. **Equality and arrays** (`Config::congruence`, enabled by default) combine
   Boolean search with congruence closure. Equal arguments force equal
   function results. When a branch violates this rule, its supporting
   equalities explain the conflict. On conjunctions of array equalities
   and disequalities the solver can enumerate possible equalities among
   indices and compare the resulting cells.
   For example, two stores may exchange places if their addresses
   cannot coincide, or if they must write the same value whenever
   the addresses coincide. In a read after many writes, subtracting
   the base address at the original bit width keeps the alias test
   valid when the address wraps.

   The solver can also prove that a short range is sorted. If adjacent
   outputs are inverted, some threshold separates them. Marking each
   value below that threshold turns a minimum into Boolean OR and a
   maximum into Boolean AND. Comparisons between values on the same
   side can go either way. A separate proof tracks all copies of a
   potentially missing value through reads, writes and conditional
   exchanges. The latter proves presence, which by itself says nothing
   about multiplicities. When the simplified question admits a possible
   counterexample, the solver continues with the original constraints.

   A small array holding words that only pass through bitwise
   operations can sometimes be checked with one bit per cell. Every
   true equality holds at each bit. A disequality has at least one
   differing bit, but two disequalities may require different bits.
   This proof checks how many differences any satisfying branch needs
   and applies only if one witness suffices across all assertions.
   Addresses and control signals must be independent of that choice.

   For a disjunction of output differences, the solver may first give
   each distinct array read or wide arithmetic operation an arbitrary
   result. If no output can differ even with this extra freedom, the
   original disjunction is unsatisfiable. The individual checks share
   a SAT solver and retain the clauses learned on earlier outputs.
8. **Boolean clauses** in a large conjunction can go directly to the native
   SAT solver. When positive clauses need one choice each and pairwise
   exclusions group the choices into mutually exclusive sets, the solver can
   assign each clause a distinct resource by bipartite matching. When
   exclusions overlap, the solver can try a local assignment and check
   the resulting model. Failure of this search leaves the clauses for SAT.
9. **A few assignments** (`Config::probes`, four by default), before any circuit. First the
   last model repaired at the level of words: a predicate that is false there is made true
   by solving it for one symbol through the operators that can be undone (an equality to
   either side, sums, exclusive ors, products by an odd constant, masks, shifts, extracts),
   the predicate with the fewest symbols still open first, so that a chain of definitions
   is followed like one. Then every symbol all ones, and values drawn from zero, one, small
   numbers and other values. On floating-point expressions, the probes
   can sample adjacent values near a bound or balance powers of two in a
   chain of products or quotients. For a table of constants, they can try
   different indices in successive fields of the input. The solver
   evaluates the original assertions before it accepts a model.
10. **2-adic Hensel lifting** (`Config::hensel`, on by default). When a slice is a causal
   T-function system over `1..=512`-bit words, bit-by-bit root lifting from the low bit up
   either produces a model or proves unsatisfiability directly without bit-blasting
   (`DecidedBy::Hensel`).
11. **A quick search** (1,000 conflicts and 5,000,000 propagations by default) on a circuit
   the solver keeps: each assertion is built once, and what one search learns the next ones
   use. Uninterpreted
   extension operations are handled natively through Ackermann functional-consistency axioms,
   declared injectivity, and lazy point-evaluation (`ExtOp::eval`) CEGAR refinement.
12. **The prover**: definitions solved (`x == t` puts `t` for `x`, including invertible
   extensions and split-register `concat` equations), the simplifier with its word-level
   procedures, then a circuit and a search of its own (with Wallace-tree 3:2 carry-save
   blasting for multi-operand sums and products). Where simplifying made the circuit clearly larger,
   it is built from the question as it was. A search that goes on for long is joined by one
   of the other form. The two take turns, the second one much shorter ones, within the
   limits given for one. Circuits of more than 2^20 gates, and those another SAT solver
   takes over, are searched in one form.

In both searches a wide product, quotient or remainder, those of floating-point significands
included, starts as an unknown word and not as a multiplier or divider
(`Config::abstraction`, on by default). When a candidate gets one wrong, the search is told a
fact that holds for all operands and that the candidate breaks: a bound, the zeros below the
lowest set bit, the exact low bits, or what follows for a whole range of operands. The complete
circuit comes when such facts have cost as many gates. (After Niemetz, Preiner and Zohar,
["Scalable Bit-Blasting with Abstractions"](https://bitwuzla.github.io/data/NiemetzPZ-CAV24.pdf),
CAV 2024.) Turn it off with `with_abstraction(false)` or `bitwright solve --no-abstraction`.

The solver evaluates candidate assignments against the original assertions.
A failed candidate leaves the next stage available. The `DecidedBy` values
`Order`, `Congruence` and `Clauses` identify the corresponding paths.
[Arithmetic sessions](smtlib.md#arithmetic-sessions) report `Difference`
for graph constraints and `Linear` for general linear arithmetic.

For a product used only in a zero test, the native prover checks where the first
set bits of the two operands can meet. In a word of width `W`, a nonzero product
requires two set bits whose positions sum to less than `W`. The lowest such
pair always survives, so the test is exact. For example, 16 times 16 is zero
in 8 bits and nonzero in 9 bits. The circuit grows linearly with the width.

An extract from a product needs all columns up to its highest observed bit,
including the lower columns that contribute carries. For example, testing
`extract<0, 8>` and `extract<4, 8>` of the same product in one predicate
uses a single 12-bit multiplication. Contiguous low masks participate in
the same calculation. A zero test can inspect the factors independently.
If another operation needs the entire product, the prover builds it once
and reuses it. Later questions can always request the complete value.

The lower-level `prove::Incremental` interface keeps its circuit between
questions. Each successful model includes the symbols for the current
question, including symbols reached during extension expansion. Bindings
used only by earlier questions are omitted. Each solve uses the current
declarations of the relevant symbols.

Inside the prover (`prove::Config`), a question the first attempt leaves open (its search out
of limits, or its circuit too large) is asked again, once (`escalation`): the first attempt is
the prover as it was before these stages, so what it decides it decides as before, and the
escalation can only decide more. The escalation simplifies the values the predicate compares
before the predicate, so a comparison's rewrites do not stop the passes that fold its operands;
its engine has the semantic classes stage. A question with few unknown input bits is decided
by evaluating it at all of them, wherever that costs at most `enumeration_work` (2^26
instruction evaluations by default): a hash of a 16-bit field compared with a constant is a
needle no search finds as fast. What is still open is split into the cases of the small
conditions in its simplified goal (`case_splits`, 3 deep by default; see
[Values by cases](deobfuscation.md#values-by-cases)), and each case is asked through this
solver's front end: the cases that fail are found by a search of their few path conditions,
and the question holds when every case does (`Stats::cases`).

Before its search, a circuit is read as polynomials over GF(2) (`algebra_work`, 2^14 products of
monomials by default and never fewer than the circuit has nodes): each node's algebraic normal
form in the circuit's inputs, a conjunction
the product of two and an exclusive or their sum. The form is unique, so the question holds
exactly when the polynomial of "the constraints hold and the goal does not" is zero, and one
that is not zero names a counterexample (the inputs of one of its monomials of least degree, and
no others). What holds by the linearity of xor over conjunctions is decided here with no search:
carry-less products, the arithmetic of GF(2ⁿ), CRCs, masks split into xor shares. Clause
learning needs conflicts exponential in the width for these
(`clmul(a, b) ^ clmul(a, c) ^ clmul(a, b ^ c ^ 1) == a` is undecided at 16 bits after a million
conflicts, and proved here at 64 bits with none). A circuit whose polynomials are large, as the
carries of an addition are, is left to the search once the allowance is spent
(`Stats::algebra`).

A check never runs longer than its budgets, and with a deadline
([`check_within`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html#method.check_within))
not much longer than that.

## Optimization, fact tightening, enumeration and functional witnesses

Beyond satisfiability, `Solver` answers four queries directly against the current assertion stack
(each with a `*_within` deadline form):

- **Optimization modulo bit-vectors.** `minimize`, `maximize`, `minimize_signed` and
  `maximize_signed` find the exact unsigned or signed extremum of a `1..=512`-bit term under the
  asserted constraints by MSB-to-LSB bit-binary search with model-guided fast-forwarding.
- **Solver-tightened facts.** `tighten_facts` starts from the sound abstract-domain `Facts` of a
  term and tightens its exact unsigned range, signed range and known bits against the asserted
  path conditions, returning `None` if the stack is unsatisfiable.
- **Exact value enumeration.** `enumerate_values` enumerates every distinct value an expression
  can take up to a caller-supplied cap (using Hensel root enumeration when applicable and
  blocking-clause search otherwise), useful for jump-table targets and finite state machines.
- **Functional dependency and closed-form witnesses.** `is_determined_by(y, inputs)` proves
  whether `y` is uniquely determined by `inputs` under the assertions (via a prime-renamed
  self-composition miter). `functional_def(y, inputs)` goes further and extracts or synthesizes
  (by CEGIS) a closed-form expression `f(inputs)` proved equal to `y` on all satisfying
  assignments.

```rust
use bitwright::solve::{Optimum, Solver, Status};
use bitwright::{Context, ParseOptions, Truth, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W16);
let mut s = Solver::default();
let (x, y) = (cx.parse("x", &o)?, cx.parse("y", &o)?);
let range = cx.parse("(x >=u 10) & (x <=u 20)", &o)?;
let rel = cx.parse("y == (x ^ 5) + 1", &o)?;
s.assert(&cx, range)?;
s.assert(&cx, rel)?;

// Exact unsigned minimum and maximum of `x`.
let Optimum::Found(lo) = s.minimize(&mut cx, x)? else { panic!() };
let Optimum::Found(hi) = s.maximize(&mut cx, x)? else { panic!() };
assert_eq!((lo.to_u64(), hi.to_u64()), (Some(10), Some(20)));

// Solver-tightened known bits and bounds of `x`.
let f = s.tighten_facts(&mut cx, x)?.unwrap();
assert_eq!((f.urange().lo().to_u64(), f.urange().hi().to_u64()), (Some(10), Some(20)));

// `y` is uniquely determined by `x`, with a proved closed-form witness.
assert_eq!(s.is_determined_by(&mut cx, y, &[x])?, Truth::True);
let witness = s.functional_def(&mut cx, y, &[x])?.unwrap();
let differs = cx.parse(&format!("y != ({})", cx.display(witness)), &o)?;
s.push();
s.assert(&cx, differs)?;
assert_eq!(s.check(&mut cx)?, Status::Unsat);
s.pop(1)?;
# Ok::<(), bitwright::Error>(())
```

## Batches across contexts

Use `bitwright::batch::Session` to schedule independent simplifications, proofs and
constant queries. A single call to `run_contexts` accepts borrowed contexts and a
slice of questions for each. The two indices of the returned replies preserve the
input order. Each simplified expression belongs to the context that asked for it.

```rust
use bitwright::{Assumptions, Context, Width};
use bitwright::batch::{Ask, Config, Session, Split};

let session = Session::new(Config::default().with_threads(4).with_split(Split::none()));
let mut left = Context::new();
let mut right = Context::new();
let p = left.symbol("flag", Width::W1)?;
let q = right.symbol("flag", Width::W1)?;
let mut left_path = Assumptions::new();
let mut right_path = Assumptions::new();
left_path.assume_true(&mut left, p)?;
right_path.assume_false(&mut right, q)?;
let replies = session.run_contexts(&mut [
    (&mut left, &[Ask::simplify(p).under(&left_path)]),
    (&mut right, &[Ask::simplify(q).under(&right_path)]),
])?;
assert_eq!(replies.len(), 2);
# Ok::<(), bitwright::Error>(())
```

For whole-expression requests, `Split::none()` skips planning shared
subexpressions. For questions with many common subexpressions, try
`Split::shared()` and compare the number of tasks and the total work.
`Split::with_equivalences` uses simulation to propose equivalent or complementary
words. The solver certifies the relations before substituting them.

A single question can use multiple workers as its independent proofs become
ready. There is no need to pad the batch with cancelled questions. Cancelled
questions still undergo validation and can share stored or duplicate answers.
When every request for a fresh question has already been cancelled, the
scheduler skips sampling and planning it.

`Split::shared()` lets an intermediate hub split once and leaves the primary
proof's depth unchanged. Deeper splits can prove more hubs at the cost of
additional searches. Use `.with_hub_cases(u8::MAX)` for the full depth set
by `with_cases`, or `.with_hub_cases(0)` to disable splits on hubs.

Keep the session across batches to reuse answers. Matching requires the
same expression and ordered constraints. Symbol widths and declared bits,
context configuration and extension registry identity must agree. Changing
one path condition can produce a different answer even when the printed
expression is identical. `Session::stats` reports hits, tasks, stored nodes
and flushes. `Config::store_nodes` bounds retention between calls. It does
not cap peak memory during a call. Split unusually large inputs into smaller
batches to control that peak, or use `Session::forget` to drop all answers.

### Sharing threads between sessions

Calls on one session take turns. To answer unrelated questions side by side, give
each caller a session of its own. By default every call starts threads of its own,
up to `Config::threads`, so many callers at once can start many more threads than
there are CPUs. A `Pool` is one set of threads for all of them:

```rust
use std::sync::Arc;
use bitwright::batch::{Answer, Ask, Config, Pool, Session};
use bitwright::{Context, ParseOptions};

let pool = Arc::new(Pool::new(8));
std::thread::scope(|scope| {
    for k in 0..4 {
        let session = Session::new(Config::default()).with_helpers(pool.clone());
        scope.spawn(move || {
            let mut cx = Context::new();
            let text = format!("(x:32 ^ y:32) + 2 * (x & y) + {k} == x + y + {k}");
            let claim = cx.parse(&text, &ParseOptions::default())?;
            let replies = session.run(&mut cx, &[Ask::valid(claim)])?;
            assert_eq!(replies[0].answer, Answer::Proved);
            Ok::<(), bitwright::Error>(())
        });
    }
});
```

The calling thread always works on its own call and never waits for a helper to
become free. A thread of the pool that becomes free joins whichever call offered
work first, and after a few tasks it looks at the other calls again. A session may
be asked from inside a task of another one, for example by an MBA solver of yours,
even if every thread of the pool is busy. Do not ask a session from inside one of
its own tasks: that call waits for itself.

- **Size.** The callers come on top of the pool. With 4 callers and a pool of 8, up
  to 12 threads work at once. For a hard limit, subtract the callers from the CPUs.
  `Pool::new(0)` makes every call work alone.
- **`Config::threads`** still limits one call, with the caller counted.
- **Answers and costs** do not depend on the pool, its size or its load.
- **Speed.** A pool saves the start of threads, which matters for batches of
  questions that take well under a millisecond each. For longer ones expect about
  the same time as with threads of the call's own.

To use an executor of your own, implement `Helpers`. Its one method gets a `Help`,
to run on another thread now or later, or to drop. Its threads need a large stack
(`Help::STACK`), because expressions can be nested deeply.

A call waits while another one uses the same session. It stops waiting within about
10 milliseconds once **all** of its questions are cancelled, and replies `Cancelled`
to each.

### Retrying complex batches

Enable shared normalization to reuse unconditional rewrites on common
subexpressions, even under different assumptions. A hash lookup for a repeated
question only proposes a match. The session checks every operation, immediate
operand, constant and input declaration before using the stored node.

Each refinement pass works on a strictly smaller expression and has its
own simplification budget. The session stops at a constant, a stalled pass or
the retry limit. With proof feedback enabled it can also prove a remaining
predicate and replace it by true. A single counterexample only refutes
validity. Returning false as the simplification would require knowing that
the predicate is false on **every** permitted input.

The adaptive policy spends less on word results and predicates with many
inputs. It can leave larger expressions than a uniform search. The proof
budget applies to each attempt. Check `Reply::cost` for the aggregate work,
including cached dependencies counted once per question. Independent calls
with the same settings return the same logical cost.

The following settings give a starting point for batches of mixed
Boolean and arithmetic expressions. They are opt-in. The session runs up
to four extra reductions on deep expressions. Small predicates receive
at most one extra reduction. A word result or a formula with at least
32 distinct inputs gets a single bounded simplification. Ask for validity
separately when you need a verdict or a witness.

```rust
use bitwright::batch::{Config, Portfolio, Split};
use bitwright::{engine::Budget, prove};

let mut budget = Budget::fuel(1 << 14);
budget.pass_work = 1 << 17;
let limits = prove::Config::default()
    .with_simplify_budget(budget)
    .with_max_nodes(200_000)
    .with_max_conflicts(2_000)
    .with_max_propagations(400_000)
    .with_escalation(false);
let first = Config::default()
    .with_threads(6)
    .with_split(Split::none())
    .with_prove(limits)
    .with_shared_normalization(true)
    .with_adaptive(true)
    .with_refinement(4)
    .with_proof_feedback(true);

let retry = first.with_adaptive(false).with_prove(
    limits.with_simplify_fuel(1 << 16)
        .with_max_nodes(400_000)
        .with_max_conflicts(8_000)
        .with_max_propagations(1_600_000),
);
let portfolio = Portfolio::new(first).with_retry(retry);
```

With adaptive proof feedback the session can split a shared multiplier
whose only possible values are zero and one. For a negated conjunction,
each branch can first try a stronger statement that omits unrelated
conjuncts. If one branch succeeds, the remaining branch retains the original
guards. A counterexample to the stronger statement cannot refute the
original question.

`Portfolio::run` and `Portfolio::run_contexts` accept the same batches
as a session. The first stage sees every question. Only a search budget
or circuit size limit sends a question to the next stage. This includes
guarded unknowns with either reason. Each retry uses the original expression,
constraints and cancellation token. A partial simplification is a result,
so ask for validity when you want the portfolio to seek a proof.

Stages run in order, and each can use all six workers. A second attempt
in this example runs uniform refinement with a larger budget. A remaining
unknown is still undecided. See the [corpus replay](https://github.com/valeria-org/bitwright/blob/main/bitwright/tests/obfuscated_corpus.rs)
for an example that also checks every counterexample against the original
expression and guards.

Reuse the portfolio for similar batches. Each stage has its own cache and
checks its retention threshold the next time it runs. Inspect per-stage
work with `portfolio.stages()[i].stats()` and clear all the caches with
`portfolio.forget()`. The reply cost includes every attempt. A stored
reply means every attempted stage had the answer cached.

## A session that lasts

A context grows with every expression built in it. A tool that asks millions of small
questions against a state that stays takes a checkpoint, and rolls back to it after each
question:

```rust
use bitwright::solve::{Solver, Status};
use bitwright::{Context, ParseOptions, Width};

let (mut cx, mut s) = (Context::new(), Solver::default());
let o = ParseOptions::width(Width::W32);
let path = cx.parse("x * 3 <u 100", &o)?;
s.assert(&cx, path)?;
let (base, size) = (cx.checkpoint(), cx.len());
for k in 0..100u32 {
    s.push();
    let q = cx.parse(&format!("(x ^ {k}) + {k} == 77"), &o)?;
    s.assert(&cx, q)?;
    assert!(!matches!(s.check(&mut cx)?, Status::Unknown(_)));
    s.pop(1)?;
    // Before the rollback: the solver forgets what it holds of the question.
    s.forget_since(base)?;
    cx.rollback(base)?;
}
assert_eq!(cx.len(), size);
# Ok::<(), bitwright::Error>(())
```

Handles created after a checkpoint must not be used after the rollback: see
[`Context::rollback`](https://docs.rs/bitwright/latest/bitwright/struct.Context.html#method.rollback).

The rollback also makes a question's answer the one a context of its own would give. What
the simplifier makes of an expression can depend on what the context was given before, where
the two share parts: always an equal expression, not always the same one. Asked between a
checkpoint and a rollback, each of 96 questions of a deobfuscator's log gets exactly the
result it gets alone, in either order; asked one after another without it, 12 of the 27 that
share parts do not.

## Answers that outlive the process

[`Answers`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Answers.html) are what
checks answered, kept by what the questions are and not where they were asked: a solver that is
given them answers a question it has seen, in any context and any later run, from them. A model
from them is checked before it is used; an "unsatisfiable" is taken on the question's hashes,
and `decided_by` says `Remembered`. bitwright does no IO: the host keeps the text.

```rust
use bitwright::solve::{Answers, DecidedBy, Solver, Status};
use bitwright::{Context, ParseOptions, Width};

let o = ParseOptions::width(Width::W64);
let hard = "(x ^ y) + 2 * (x & y) + (x | z) - (x & z) - (x ^ z) != x + y";
let text = {
    let (mut cx, mut s) = (Context::new(), Solver::default().with_answers(Answers::new()));
    let e = cx.parse(hard, &o)?;
    s.assert(&cx, e)?;
    assert_eq!(s.check(&mut cx)?, Status::Unsat);
    s.answers().unwrap().to_text()
};
let (mut cx, mut s) =
    (Context::new(), Solver::default().with_answers(Answers::from_text(&text)?));
let e = cx.parse(hard, &o)?;
s.assert(&cx, e)?;
assert_eq!(s.check(&mut cx)?, Status::Unsat);
assert_eq!(s.decided_by(), Some(DecidedBy::Remembered));
# Ok::<(), bitwright::Error>(())
```

The simplifier has the same for its results
([`Remembered`](https://docs.rs/bitwright/latest/bitwright/engine/struct.Remembered.html),
[`Engine::run_remembering`](https://docs.rs/bitwright/latest/bitwright/engine/struct.Engine.html#method.run_remembering)):
an expression it has simplified, or a part of one that it took down to a few nodes, is replaced
by the result the next time it appears, whatever is around it.

## Rules while solving, and theorems from Lean

A solver given a simplifier of the host's
([`Config::simplifier`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Config.html#structfield.simplifier))
runs it on what a check has left before the prover is asked, each conjunct under the ones
before it: the host's rules take part in solving. They may be theorems: `bitwright lean-rules`
reads `theorem` statements about `BitVec` from a Lean 4 file and writes them as a rule file,
refusing any whose proof is `sorry`, and with `--verify` only after `lean` has checked the file.

```text
$ cat theorems.lean
theorem udiv_mul_ule {w : Nat} (x y : BitVec w) (h : y != 0#w) :
    ((x / y) * y).ule x = true := by
  ...
$ bitwright lean-rules theorems.lean --verify > theorems.bwr
$ bitwright check theorems.bwr
$ bitwright solve --rules theorems.bwr question.smt2
```

That theorem (a quotient times its divisor does not pass the dividend) decides in a
millisecond a 64-bit question that z3, Bitwuzla and bitwright alone do not decide in twenty
seconds.

The other way, an unsatisfiable core is a theorem for Lean to prove again:
[`Solver::lean_theorem`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html#method.lean_theorem)
(and `(get-proof)` in a script) writes it with the proof `by bv_decide`. The statement is the
conflicting assertions as given, so nothing of bitwright is in what Lean trusts. Lean proves
again what a circuit and a search can prove; what bitwright decided at the level of words (a
multiplication done limb by limb) it mostly does not.

## How an answer is known

[`Solver::tier`](https://docs.rs/bitwright/latest/bitwright/solve/struct.Solver.html#method.tier)
(in a script, `(get-info :tier)`) says which of these the last answer is:

| Answer | By | What it rests on |
|---|---|---|
| `Sat` | any stage | the model, checked by evaluation |
| `Unsat` | the kept circuit, the search | bitwright's circuit and SAT search, and the facts told of wide products and divisions (`with_abstraction(false)` builds their circuits); `lean_theorem` for an independent check |
| `Unsat` | the prover's simplifier | proved rules and passes that are decision procedures, and the limb-arithmetic pass, which commits what it derives without a proof. [`prove::Config::strict`](https://docs.rs/bitwright/latest/bitwright/prove/struct.Config.html#structfield.strict) (`solve --strict`) leaves that pass out, and `proved_words` (`solve --proved-words`) has it write only what a circuit and a search prove: of 24 hard limb questions the default decides 24, that 20, and `strict` 13 |
| `Unsat` | `Remembered` | an earlier answer, by the hashes of the question |

## A simplification that can be checked

An answer of the search has its clauses to show. A simplification has its steps:
[`Engine::derive`](https://docs.rs/bitwright/latest/bitwright/engine/struct.Engine.html#method.derive)
runs the engine and returns, with the result, a `Derivation`: every rewrite with the rule or
pass that made it and both sides as text, grouped into the stretches of the phases that ran.
`Derivation::check` then proves each step again without the engine: by polynomial
arithmetic, by the values of a linear MBA at the corners, or by the circuit and the search.
What it could not prove it lists, and `certified()` says whether the whole chain from the
expression to the result stands on proved steps alone.

```rust
use bitwright::engine::{Engine, Run, Strategy};
use bitwright::{Context, ParseOptions, Width};

let engine = Engine::builder().builtin().strategy(Strategy::deobfuscate()).build()?;
let mut cx = Context::new();
let e = cx.parse("(x ^ y) + 2 * (x & y) - y", &ParseOptions::width(Width::W64))?;
let (_, derivation) = engine.derive(&mut cx, e, Run::default())?;
assert_eq!(derivation.to, "x:64");
let checked = derivation.check(&bitwright::prove::Config::default())?;
assert!(checked.unproved.is_empty());
# Ok::<(), Box<dyn std::error::Error>>(())
```

On 12 simplification questions of the slow log, 97% of 8,297 steps are proved this way and
192 of 199 stretches are accounted for step by step, the opaque-constant sweep's among them
(it reports each subexpression it proves constant). No question is certified from end to
end yet: the nearest is one step and one stretch short, and what is left are steps of the MBA
passes that this check cannot follow. `Derivation::lean` writes the steps as Lean theorems.

With the feature `check`, `engine::learn` turns the steps passes made into rules: the
subexpressions both sides share become parameters, and a candidate is kept when the rule
checker finds it sound and it is proved at the widths asked about. The rules come with the
ledger an engine asks for. This is the narrow kind of memory: on the slow log, rules learned
from half of the questions matched 347 times in the other half and made nothing smaller or
faster, where remembering whole results ([above](#answers-that-outlive-the-process)) takes a
second pass to 8% of the first. It is there for a host whose passes are its own.

## Another search

bitwright's own SAT search has no dependency and is enough for what the word level leaves it.
For long searches the `bitwright-cadical` crate puts CaDiCaL behind
[`prove::Backend`](https://docs.rs/bitwright/latest/bitwright/prove/trait.Backend.html)
(`solve --cadical` in a build with the `cadical` feature): the solver's kept circuit is
searched by it, and after the prover's own short search it is given what the simplifier left.
