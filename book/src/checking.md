# Checking rules

**Regenerate ledgers written before 0.53.0.** The previous checker could mark a
rule as completely checked while missing widths allowed by its constraints.
Reloading an old ledger would bypass the corrected checker. Recheck the source
with `bitwright check my.bwr --ledger my.bwr.proof` and review any failed or
inconclusive rules. The reader rejects v2 ledgers. Changing the header by hand
would preserve the old evidence.

The default checker (feature `check`) tests a rule on concrete inputs. Whenever the
guard holds, the pattern and the template must evaluate to the same value.
The checker collects two kinds of evidence.

- **Exhaustive checks** cover every admitted width assignment with widths up to 6, over every value of
  the parameters when they total at most 16 bits (and under every rounding mode of a rule's
  rounding-mode parameters, so a floating-point rule is checked in every format up to
  `(6, 6)`).
- **Sampling** uses 22 widths up to 512 bits (7, 8, 9, 12, 16, 31, 32, 33, 63, 64, 65, …), with
  boundary-biased values (0, 1, −1, the signed extremes, powers of two), half of them steered
  toward making the guard true.

With the default settings the verdict is `Sound` only when there is no counterexample and the guard actually held in the
exhaustive tier (and in the sampled tier, unless the exhaustive tier covered every admitted
width). Otherwise it is `Unsound` with a counterexample, or `Inconclusive` with the missing tier
named. The `complete` flag requires evaluation of every case at every admitted assignment.
For a rule with multiple widths, a separate bounded search checks for assignments outside
the compiler sample before setting that flag. A newly found wide tuple joins the sampling
and native proof tiers. Custom exhaustive limits above eight allow up to 65,536 extra
assignments and 1,048,576 extra cases beyond the compiler sample. A coverage limit or
unavailable evaluation makes the check inconclusive unless a counterexample is found.
A `Sound` verdict with `complete == false` leaves inputs untested. The proof
ledger records the evidence collected. For proof at wide widths, ask the native prover (see
[Proving rules](#proving-rules)) or export the obligations to an SMT solver (see
[SMT-LIB](smtlib.md)).

```rust
use bitwright::check::{CheckConfig, Verdict, check_program};
use bitwright::rules::RuleProgram;

let src = "bitwright 1;
group demo {
    #[example(\"p & (p | q)\" => \"p\")]
    rule absorb<W>(x: W, y: W) { x & (x | y) => x }

    #[allow(BW0407)]
    rule wrong<W>(x: W, y: W) { x + y => x | y }
}";
let program = RuleProgram::compile(src).map_err(|e| e.to_string())?;
let checks = check_program(&program, &CheckConfig::default());
assert!(checks[0].is_sound() && checks[0].examples.is_empty());
match &checks[1].verdict {
    Verdict::Unsound(cx) => println!("counterexample: {cx}"), // W = 1; x = 0x1:1, y = 0x1:1: …
    other => panic!("{other:?}"),
}
# Ok::<(), String>(())
```

## Proving rules

`CheckConfig::with_proofs(n)` (`bitwright check --prove` uses `n` = 3) asks the native
prover about up to `n` selected width assignments above the exhaustive width limit.
It prefers widths 8, 32 and 64 for bit-vectors and binary16, binary32 and binary64
for floating point. It checks every rounding mode for those assignments. For fixed
widths it checks every admitted assignment. The prover
bit-blasts the obligation, floating-point operations included, and decides it with its own SAT
solver; a constant parameter under a guard (`c` a power of two) is split into the constants the
guard admits when the whole question is too hard. A refutation is a counterexample, checked by
evaluation; a rule with no assignment small enough to enumerate is `Sound` when every one of
its proofs succeeds; the evidence counts the assignments proved and those left open (the
solver has a conflict budget, `with_proof_conflicts`).

`prove::rule` asks about one assignment, with a certificate on request: the clauses and a DRUP
proof, checked by an independent checker (`Certificate::lrat` gives the same proof as LRAT,
each learned clause with the clauses it follows from, for a checker that does no search).
`prove::rule_all_widths` considers every admitted assignment up to the requested bound.
It stops on the first refutation, reports undecided proofs individually, and returns
an error if the domain exceeds the search budget or 1,048,576 assignments including
rounding modes. Use a smaller bound or `prove::rule` for specific assignments in that case.
It can settle a rule of bitwise operations on its parameters and the constants 0 and
all ones for every width at once: bit `i` of each side is one Boolean function of bit `i` of
the parameters, the same at every position and every width, so width 1 decides it.

```rust
use bitwright::check::{CheckConfig, check_program};
use bitwright::prove::{self, Config, RuleOutcome};
use bitwright::rules::RuleProgram;

let src = "bitwright 1;
group demo {
    #[allow(BW0407)]
    rule wide(x: 64, y: 64) { (x ^ y) + 2 * (x & y) => x + y }

    #[example(\"p & (p | q)\" => \"p\")]
    rule absorb<W>(x: W, y: W) { x & (x | y) => x }
}";
let program = RuleProgram::compile(src).map_err(|e| e.to_string())?;
// At 64 bits there is nothing to enumerate: sampling alone would be inconclusive.
let checks = check_program(&program, &CheckConfig::default().with_proofs(3));
assert!(checks[0].is_sound());
assert_eq!(checks[0].evidence.proved_instances, 1);

// One rule at chosen widths, with a certificate that an independent checker verifies.
let absorb = &program.rules()[1];
match prove::rule(absorb, &[128], &Config::default().with_certificate(true))? {
    RuleOutcome::Proved(Some(certificate)) => certificate.check()?,
    other => panic!("{other:?}"),
}
// Bitwise operations only: width 1 settles every width.
assert!(prove::rule_all_widths(absorb, 64, &Config::default())?.every_width);
# Ok::<(), Box<dyn std::error::Error>>(())
```

### Asking in steps

`prove::valid`, `valid_under` and `equal` answer `Proved`, `Refuted` with a counterexample, or
`Unknown` with the reason: `Budget` (the search reached `max_conflicts` or `max_propagations`; a
larger budget may decide it), `TooLarge` (the circuit passed `max_nodes`, whatever the budget)
or `Unsupported`. A question the prover split into cases it decided all but some of is
`Guarded`: it holds wherever the expression `unless` is false, it fails wherever `unless` holds
where `exact`, and `why` (also `Unknown::reason`) is why the rest is undecided. A check no
search here decides (a hash of an input compared with a constant, a subset sum against a
target) comes back as that `unless`: the value is one thing where the check passes and another
where it does not.

The prover spends nothing on such a check (`Config::opaque_checks`). It recognizes one by its
values, never its spelling: a comparison no sample meets, about as wide as the inputs it reads
(so about one input meets it), each of whose input bits moves many of the bits it compares.
Those values are also an invertible mixer's, which the simplifier undoes into `x == c`, so the
reading is taken where the simplifier cannot be what undoes the check. Before simplifying, of
a check of more nodes than a quarter of the simplifier's node visits: the question is then
asked without the check, once with it at the value every sample gave it and once at the other.
A counterexample of a side is the question's, a question both sides hold is proved, and where
the common side holds the answer is the guard, with `why` `Opaque` where the other side fails.
The check itself is neither simplified, blasted nor searched. After simplifying, of the goal
as it is left: where the common side folds to `true`, the answer is the same guard and no
circuit is built. `Opaque` is the same under any budget, and `is_budget` is false of it, so a
caller that retries undecided questions with more does not retry these.

A caller that does retry undecided questions under larger budgets keeps a
`prove::Question` instead. The question is simplified, blasted and encoded once, and each
`solve` goes on where the last one stopped, learned clauses included. Asking under 5,000
conflicts and then 15,000 more does what asking under 20,000 once does.

Proofs usually close early, and refutations take the search longest. Before searching, the
prover evaluates the circuit on `Config::samples` assignments (256 by default). A refutation
that many values give is found there, with no clauses built. `Question::stats` reports the
work so far: nodes, samples, variables and clauses, conflicts, decisions and propagations.
Propagations bound time more closely than conflicts do, since a conflict costs more
propagation on a larger circuit.

```rust
use bitwright::prove::{Config, Limits, Outcome, Question};
use bitwright::{Context, ParseOptions, Width};

let mut cx = Context::new();
let o = ParseOptions::width(Width::W32);
let p = cx.parse("x * (y | 1) != 0x9e3779b1", &o)?;
let cfg = Config::default().with_samples(0).with_max_nodes(2_000_000);
let mut q = Question::valid(&mut cx, p, &cfg)?;
let mut budget = 10;
let answer = loop {
    match q.solve(&mut cx, Limits::conflicts(budget))? {
        Outcome::Unknown(why) if why.is_budget() => budget *= 2,
        other => break other,
    }
};
assert!(matches!(answer, Outcome::Refuted(_))); // y = 0x9e3779b1 * x⁻¹, for any odd x
assert!(q.stats().conflicts > 10);
# Ok::<(), bitwright::Error>(())
```

Each `solve` reports its own cost too: `last_conflicts`, `last_decisions`, `last_propagations`
and `last_lemmas` are the last search's, `searches` counts them, `lemmas` the clauses learned
in all, and `fixed` the variables the search has settled for good. A search goes on from where
the one before stopped, so the marginal costs add up to the totals and nothing is searched
twice. Every count is of work, not time: a question asked the same way reports the same numbers
on every run.

### Simplifying within a budget

Before blasting, the prover simplifies the question with bitwright's engine
(`Config::simplify`, on by default). Identities it settles at the word level answer the question
with no circuit at all: an invertible mix compared with itself at another input (see
[Invertibility](invertibility.md)), products of mixed boolean-arithmetic expressions. What it
does not settle is blasted smaller. The engine works within `Config::simplify_budget`, an
`engine::Budget` of work units (node visits, rewrites, pass work, MBA solver calls), never time,
so a question stops at the same place on every run. `Budget::default()` is generous, and
`Config::with_simplify_fuel(n)` scales every cap by one number (`Budget::fuel`). When the budget
stops the engine, the rewrites it made are kept and the rest of the question is blasted as it
stands. `Stats::simplification` says whether the engine ran, what it spent, which cap stopped
it, and whether it decided the question alone. The engine remembers finished work in the
context, so a question asked after related ones in the same context may cost it less.

```rust
use bitwright::engine::Exhausted;
use bitwright::prove::{Config, Limits, Outcome, Question};
use bitwright::{Context, ParseOptions, Width};

// A keyed mix with a data-dependent shift: equal images under one key are equal inputs.
let mix = |v: &str| {
    let t = format!("(0x87c37b91114253d5 * ({v} ^ 0x87c37b91114253d5))");
    format!("(0x87c37b91114253d5 * ({t} ^ (({t} >>u 32) >>u ({t} >>u 60))))")
};
let src = format!("({} == {}) == (x == y)", mix("x"), mix("y"));
let o = ParseOptions::width(Width::W64);
// Proved by the engine, with no circuit and no search.
let mut cx = Context::new();
let p = cx.parse(&src, &o)?;
let mut q = Question::valid(&mut cx, p, &Config::default())?;
assert!(matches!(q.solve(&mut cx, Limits::conflicts(1_000))?, Outcome::Proved(_)));
let s = q.stats();
assert!(s.simplification.decided && s.nodes == 0 && s.conflicts == 0);
// Too little fuel to get there: the engine says which cap stopped it, and the search, which
// finds this question hard, takes over. (Split on `x == y`, each case folds at once: the
// escalation, off here, decides it when the first search runs out; see Solving.)
let mut cx = Context::new();
let p = cx.parse(&src, &o)?;
let cfg = Config::default().with_simplify_fuel(16).with_escalation(false);
let mut q = Question::valid(&mut cx, p, &cfg)?;
assert_eq!(q.stats().simplification.stopped, Some(Exhausted::NodeVisits));
for n in 1..=2 {
    assert!(matches!(q.solve(&mut cx, Limits::conflicts(50))?, Outcome::Unknown(_)));
    assert_eq!((q.stats().searches, q.stats().last_conflicts), (n, 50));
}
assert_eq!(q.stats().conflicts, 100);
# Ok::<(), bitwright::Error>(())
```

### Rules as Lean theorems

`bitwright lean rules.bwr` (`rules::lean::lean`) writes the rules as Lean 4 theorems over
`BitVec`, for every width: the width variables universally quantified (positive, and meeting
the `where` constraints), the guard a hypothesis, the proof `sorry` for you to write. A proof in
Lean covers every width at once, which neither the checker nor the prover can. `--at 8` writes
each rule instead at the widest widths up to 8 it admits, proved by `bv_decide`, whose
certificates Lean's kernel checks: an oracle that shares nothing with bitwright. Division is
SMT-LIB's (`BitVec.smtUDiv`), and the counts are `BitVec.clz`, `BitVec.ctz` and `BitVec.cpop`;
floating point, byte swaps, `pdep` and `pext`, which Lean's core `BitVec` lacks, leave a rule
out with a comment (and a population count leaves it out of the instances for `bv_decide`,
which does not read one yet).

```text
$ bitwright lean --at 8 > rules8.lean && lean rules8.lean
```

At 8 bits `bv_decide` proves every built-in rule Lean can state but the distributivity and
associativity of multiplication, which run out of its budget.

## Proof ledgers

A proof ledger records, for every `Sound` rule, its content hash and the evidence. The engine
links a program only together with a ledger that vouches for each of its rules; change a rule
and its hash changes, so the ledger no longer vouches for it until you check it again.

```rust
use bitwright::check::{CheckConfig, check_program};
use bitwright::engine::{Engine, Run, RuleCensus, Strategy};
use bitwright::rules::{Ledger, RuleProgram};
use bitwright::{Context, ParseOptions, Width};

let src = "bitwright 1;
group my.rules {
    /// Whatever y is, x stays.
    #[example(\"(p | q) & (p | ~q)\" => \"p\")]
    rule and_or_complement<W>(x: W, y: W) { (x | y) & (x | ~y) => x }
}";
let program = RuleProgram::compile(src).map_err(|e| e.to_string())?;
let ledger = Ledger::from_checks(&check_program(&program, &CheckConfig::default()));
let text = ledger.render(); // check this in next to the rules

let engine = Engine::builder()
    .builtin()
    .program(program, &Ledger::parse(&text)?)
    .strategy(Strategy::standard().with_rule_groups(&["my.rules"]))
    .build()
    .map_err(|e| e.to_string())?;
let mut cx = Context::new();
let e = cx.parse("(a | b) & (a | ~b)", &ParseOptions::width(Width::W64)).map_err(|e| e.to_string())?;
let mut census = RuleCensus::default();
let out = engine
    .run(&mut cx, &[e], Run::default().with_observer(&mut census))
    .map_err(|e| e.to_string())?;
assert_eq!(cx.display(out.roots[0].expr).to_string(), "a");
assert_eq!(census.rules["my.rules::and_or_complement"].applied, 1);

// Without a ledger that vouches for it, a program does not link.
let again = RuleProgram::compile(src).map_err(|e| e.to_string())?;
assert!(Engine::builder().program(again, &Ledger::default()).build().is_err());
# Ok::<(), String>(())
```

For experiments, `EngineBuilder::allow_unproven(true)` with `unproven_program` links rules
without a ledger; each of their applications is then verified by sampling, and the statistics
count them.

`bitwright check rules.bwr --ledger rules.bwr.proof` writes a ledger from the command line, and
`--against` compares an existing one, which is how a CI job keeps ledgers fresh.
