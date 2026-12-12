# Extension simplification audit

The [baseline review](#baseline-review) describes Bitwright 0.32.49 at `6a7d302`, 12 December 2026. Its source line numbers and measurements refer to that revision. The [reproducer](tools/extension-audit/src/main.rs) links the local library in a separate Cargo workspace.

## Implementation and verification

The [relation table](bitwright/src/engine/pass/relations.rs) shares proofs of `(a ^ b) & mask == delta` during one run. It intersects masks along a path and combines disjoint contributions across paths. A complete answer carries the supporting assumptions. An incomplete search returns unknown. The graph admits up to 1,024 edges and each traversal examines at most 64 directed steps. There is also a direct lookup for full-width proofs. [Regression tests](bitwright/tests/word_relations.rs) cover sparse masks, borrows, signed fill, multiple paths, budgets, scratch reuse and 512-bit inputs.

| Check | Baseline | Updated library |
|---|---|---|
| False mixer goal under the out-of-mask inequality | Proved | Refuted for expanded arithmetic. Unknown for the unexpanded host operation. Both results hold in strict mode too. |
| Mixed-width cancellation | False proof | Both proof entry points produce counterexamples |
| Product slice at `x=y=1` outside the guard | Output 0 marked unconditional | Output 1, using the factor with an unconditional proof |
| Incremental circuit with a 65-node limit | Exceeded the limit | Stops at 65 with `Unknown(TooLarge)` |
| 1,024 unsuccessful cast probes | 2,150,910 pass-work units and 2,048 new nodes | 4,101 units and no new nodes, also with 5,000 unrelated nodes |
| 2,048 unsuccessful probes | 4,099 units and 4,096 new nodes, lookup disabled | 8,197 units and no new nodes, lookup enabled |
| Rotation questions | 11 of 13 simplified | 13 of 13 simplified. The two recovered cases use 622,022 units each, up from 608,441 for incomplete results. |

The updated library also preserves opaque arguments during recall and guard specialization, resolves the nested flag expression, registers the distinct-width triple, and evaluates nonopaque constant inputs selected by a shared condition. Shape hashes now account for equal-width commutative extension arguments. Persisted caches using hash version 1 load empty.

The arithmetic check found no mismatches in 312,108 small-width inputs or 14,176 boundary cases. All 11 built-in narrowing patterns matched the trial rules over the 720,128 eligible byte input pairs, including the guarded division results. The new `--verify-stock` switch checks agreement, guard reliance and all 13 rotation expectations.

```powershell
cargo run --release --locked --offline --target-dir target --manifest-path tools/extension-audit/Cargo.toml -- --gf2 --verify-stock
```

The release run passed 1,862 tests across 83 suites covering the core library, integrations,
CLI and documentation. Of 72 ignored cases, the heavy extension case passed separately.
The other 71 were not run. The polynomial stack fix followed this run. All 51 selected
product and polynomial cases then passed with optimization disabled, including the
100,000-term stack test. The extension and word relation suites passed 47 cases with
default features disabled. With only `prove`, 64 selected cases passed. With
only `eqsat`, all three cost tests passed. The workspace build check, formatting
and strict Clippy checks passed.

```powershell
cargo test --release --locked --offline -p bitwright -p bitwright-cli --no-fail-fast
cargo test --release --locked --offline -p bitwright --test heavy_ext -- --ignored
$hostTests = @('extension_construction', 'extension_evaluation', 'extension_factoring', 'extension_finite', 'extension_transfers', 'extension_limits') | ForEach-Object { '--test', $_ }
cargo test --locked --offline -p bitwright --no-default-features @hostTests --test word_relations --test extension_provenance --test extension_inference --test extension_narrowing --test extension_compare_more
cargo test --locked --offline -p bitwright --no-default-features --features prove @hostTests --test mixed_synthesis --test active_incremental --test product_demand --test extension_compare_more --test expanded_array_theory
cargo test --locked --offline -p bitwright --no-default-features --features eqsat --test bit_work_cost
```

### Mixed-width synthesis and cost

The [typed search](bitwright/src/synth/typed.rs) enumerates intermediate widths, including
the carry bit for promoted sums and the full width of promoted products. Only a proved
improvement is returned. With `Config::with_bit_work()`, the [shared objective](bitwright/src/cost.rs)
charges multiplication quadratically in its width and counts distinct nodes once. Equality
saturation offers the same weights through `CostModel::bit_work()`.

The [product probe](tools/extension-audit/src/rules.rs) synthesizes the 16-bit version below
from each of the other two. Both inputs are signed bytes. Each expression returns 64 bits.
Each circuit uses a fresh incremental solver with 100 conflicts allowed. The first
query compares the product to zero. The second compares all 64 result bits with
a fresh, unrestricted 64-bit target.

| Multiply width | DAG nodes | Estimated bit work | Zero test, previous nodes | Zero test, current nodes | Full equality, current nodes |
|---|---:|---:|---:|---:|---:|
| 64 | 5 | 4,100 | 6,622 | 32 | 6,878 |
| 32 | 6 | 1,029 | 2,803 | 32 | 3,059 |
| 16 | 6 | 261 | 1,113 | 32 | 1,369 |

All three zero queries now return SAT, including the 16-bit version that previously
ran out of conflicts. The full equality query still runs out of conflicts at 16 bits
even though the circuit is 80% smaller than at 64 bits. The wider versions return SAT.
The equivalence proof is a separate question and succeeds for both source expressions.

For the unrestricted target, `solve::Solver` finds and replays a witness during
its initial word-level probes. With the target fixed at 37, the direct 16-bit
query takes 1,113 nodes and returns SAT. The higher-level solver also succeeds,
this time in the prover. Both higher-level tests disable the quick solver and
give the prover a one-node limit and zero SAT conflicts. For finding a witness
to a full-word equality, try the word-level solver before increasing SAT limits.

Mixed synthesis first tries bounded exhaustive evaluation over up to 16 demanded input
bits within the prover's word-evaluation budget. The signed byte pair fits even with
only the `prove` feature. A separate check compares all three expressions with native
signed multiplication on all 65,536 byte pairs.

The [synthesis tests](bitwright/tests/mixed_synthesis.rs) cover typed operations through
512 bits, high-limb counterexamples, proof budgets, conditional answers, grammar restrictions
and cheaper candidates with identical sample values. The [cost tests](bitwright/tests/bit_work_cost.rs)
compare all 19 binary operators at all 512 widths and check shared roots in equality saturation.

### Building only the product bits a query needs

The [product planner](bitwright/src/prove/products.rs) recognizes zero tests, slices
and masks retaining a contiguous low prefix. It counts every use of a product in
the current traversal. When any use requires the full word, all readers reuse it.
The [audit](tools/extension-audit/src/costs.rs) compares two unconstrained inputs of
the same width. Each query gets 100 conflicts and at most 100,000 circuit nodes.
The slices ask for the byte value 37. The measurements below include the input bits.

| Input bits | Zero, before | Zero, after | Low byte, before | Low byte, after | Bits 4–11, before | Bits 4–11, after |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1,299 | 79 | 1,291 | 297 | 1,291 | 700 |
| 32 | 5,612 | 159 | 5,588 | 329 | 5,588 | 732 |
| 64 | 23,419 | 319 | 23,363 | 393 | 23,363 | 796 |
| 128 | 95,751 | 639 | 95,631 | 521 | 95,631 | 924 |
| 512 | Limit | 2,559 | Limit | 1,289 | Limit | 1,692 |

Previously all zero tests used up the conflict or node allowance. All 15 updated
queries returned a model that satisfied the original expression on concrete replay.
The 512-bit baseline hit the size cap, so its complete circuit size is unknown.

The next experiment asks for 37 in bits 0–7 and 2 in bits 4–11 of one product.
Previously, joining both predicates with `AND` hid the opportunity to truncate.
The planner now shares a single 12-bit multiplication across both slices.
The extra node in the joined version is the conjunction itself.

| Input bits | Joined before sharing | Joined after sharing | Separate predicates |
|---:|---:|---:|---:|
| 16 | 1,299 | 708 | 707 |
| 32 | 5,596 | 740 | 739 |
| 64 | 23,371 | 804 | 803 |
| 128 | 95,639 | 932 | 931 |
| 512 | Limit | 1,700 | 1,699 |

The [timing control](tools/extension-audit/src/costs.rs) complements the product
and complements each slice again. This forces full multiplication while keeping
the same output bits and adding no AND gates. The control builds exactly the
previous joined node counts. Both versions must produce SAT within 100 conflicts,
and each sample witness is replayed against both expressions.

| Input bits | Full product | Shared prefix | Speedup |
|---:|---:|---:|---:|
| 64 | 1.059 ms | 0.279 ms | 3.8× |
| 128 | 3.897 ms | 0.274 ms | 14.2× |

Each timing includes creating a fresh incremental solver, solving and dropping
it. Expression construction and separate witness checks are outside the timer.
The table gives the median of three standalone release runs on this machine.
Each run uses three warmups and the median of nine batches of five solves.
Elapsed times are informational. The audit enforces node ceilings and replay.

```powershell
cargo build --release --locked --offline --target-dir target --manifest-path tools/extension-audit/Cargo.toml
1..3 | ForEach-Object { & target/release/extension-audit.exe --products --time-products --verify-stock }
```

For nonzero factors, let `i` and `j` be the positions of their lowest set bits.
After removing these powers of two, multiplying two odd numbers gives an odd
number. The product therefore survives modulo `2^W` exactly when `i+j < W`.
The circuit grows a prefix OR of one operand while scanning the other backwards,
using at most three gates per bit. A square only needs the low half rounded up.
With sufficiently widened inputs, testing both original words for nonzero suffices.

A slice ending just below bit `k` uses multiplication modulo `2^k` to preserve
carries from every lower column. Ordering the factors by their actual input bits
lets the circuit share all those gates with a separately written narrow product.
Partial products live only in the current traversal. A later request for the
whole word can reuse completed gates without seeing an incomplete value.

At 512 bits, 1,024 of the 1,289 low-byte nodes are input bits. The next
experiment worth measuring is to allocate only demanded input bits, with
stable bit identities when later queries ask for more. A correct implementation
would have to preserve declarations, model replay and retries.

[Differential tests](bitwright/src/prove/tests/bitvectors.rs) compare with the
independent bit-serial evaluator. [Integration tests](bitwright/tests/product_demand.rs)
check proof certificates, signed overflow boundaries, retries, sparse masks,
changing declarations and later use of the complete product.

### Keeping polynomial analysis within the stack budget

The [long-chain test](bitwright/src/engine/pass/tests.rs) factors a 100,000-term
sum and a 100,000-factor product under a sum on a 2 MiB thread stack. With
optimization disabled, the baseline overflows that stack. The usual test profile
enables light optimization. A deep product can visit all 512 allowed expansion
steps before it returns the first monomial. The [polynomial pass](bitwright/src/engine/pass/poly.rs)
now keeps the large temporaries for bit masks and shuffles out of the recursive
frames for additions, subtractions and multiplications. The step limit and the
test stack size are unchanged.

```powershell
cargo --config 'profile.test.package.bitwright.opt-level=0' --config 'profile.test.debug=0' test --locked --offline -p bitwright --lib -- product poly::
```

### Comparing widened words

The [comparison pass](bitwright/src/engine/pass/compares.rs) resolves all six
predicates between opposite extensions of the same word from its sign bit alone.
With distinct inputs, two sign extensions or two zero extensions can compare at
the larger source width. A mixed pair needs at least one zero above the unsigned
operand. For an 8-bit signed input and a 16-bit unsigned input this reduces a
64-bit comparison to 17 bits. [Tests](bitwright/tests/extension_compare_more.rs)
cover both operand orders, small exhaustive domains, 512-bit boundaries and
other readers that keep a wide cast live.

### Host operations and value sets

The [eight-output fixture](tools/extension-audit/src/costs.rs) counts callbacks for a
32-bit input and outputs `x + i`. The table gives totals for all eight projections of
one call. The release reproducer checks these counts with `--verify-stock`.

| Work | Baseline | Updated library |
|---|---:|---:|
| Signature checks during symbolic construction | 9 | 1 |
| Signature checks during constant construction | 17 | 1 |
| Evaluations during constant construction | 8 | 1 |
| Evaluations with a warm plan | 8 | 1 |
| Known-bit transfers on a cold fact cache | 8 | 1 |
| Known-bit transfers on a warm fact cache | 0 | 0 |
| Expansion callbacks for a fresh circuit | 8 | 1 |

In a standalone release run after the test builds finished, warm evaluation of eight
outputs took 604 ns per call, down from 2,860 ns in the baseline. One output took
443 ns, down from 465 ns. Constructing all eight outputs on constants took 574 ns,
down from 3,835 ns. These are local medians of nine batches of 10,000 calls after
200 warmups. The reproducer asserts callback counts and leaves timings informational.

The [plan](bitwright/src/expr/eval.rs) records where to write each projection. It
recomputes the values in each environment. [Fact transfers](bitwright/src/facts/extensions.rs)
cache raw answers for up to 64 calls and compare the input masks before reuse. The
prover checks the full expansion signature, then builds gates only for requested
outputs. [Regression tests](bitwright/tests/extension_transfers.rs) change declarations,
interleave scopes and roll back an unused sibling before reusing its arena slot.

The [finite search](bitwright/src/facts/finite.rs) handles one to three arguments
of independently chosen widths. It follows common guards and proved equalities
before taking the product of the remaining input sets. Each tuple costs work, even
when another projection has already computed the result. The search uses at most
4,096 units from the remaining fact budget and caches up to 256 concrete tuples.
Cutoffs discard incomplete results. A complete cover may still
contain infeasible values, so matching covers alone cannot prove equivalence.

For `x = select(g, 42, 999)`, both the host increment and native addition yield the
cover `{43, 1000}`. [Case splitting](bitwright/src/engine/pass/cases.rs) evaluates
the difference under each guard value and reduces it to zero. The [casts pass](bitwright/src/engine/pass/casts.rs)
can also turn `select(g, F(k, x), F(k, y))` into `F(k, select(g, x, y))`.
[Sharing tests](bitwright/tests/extension_factoring.rs) include opaque readers of a
shared ancestor and both orders of the live roots.

### Independent incremental questions

The [incremental solver](bitwright/src/prove/incremental/extensions.rs) emits direct
comparisons for the first four unexpanded outputs. After that, a failed concrete
replay triggers a search for conflicting calls in the current question. Grouping by
operation, output and typed model values identifies equal inputs with different
outputs, or different inputs that violate declared injectivity. Only universally
valid implications enter the shared circuit. The one-shot prover keeps its eager
comparisons.

| Independent questions | Baseline circuit nodes | Updated circuit nodes |
|---:|---:|---:|
| 4 | 1,815 | 1,815 |
| 8 | 7,773 | 2,075 |
| 16 | 32,121 | 2,595 |
| 32 | 130,545 | 3,635 |
| 64 | 526,305 | 5,715 |

Each later independent call pays for 64 input bits and one output bit. With only 64
nodes allowed on question 65, construction stops after adding 64 nodes and reports
`Unknown(TooLarge)`. [Solver tests](bitwright/tests/extension_limits.rs) also force
congruence and injectivity conflicts, retry a refused comparison, distinguish two
injective signatures with different input widths, and remove a temporary condition
that made a function injective.

The [active input index](bitwright/src/prove/incremental.rs) limits model decoding,
declarations and host refinement to the current question, including expansion
edges. The 64 independent calls previously returned 2,080 scalar bindings in total.
They now return 64, one per question. A [counting backend](bitwright/tests/active_incremental.rs)
also checks that each one-bit query with one declared symbol passes just two
assumptions to SAT. Rollback rebuilds the index after compacting the symbol list.

The SAT backend still maintains earlier variables and clauses. Related calls can still
require many comparisons and refinement rounds. The solver can return `Unknown`
when a budget runs out. These results do not predict elapsed time on other workloads.

## Baseline review

The following observations were collected before changing the engine. The reviewed code covers zero and sign extension, their consumers, and registered `ExtOp` operations, including the built-in mixer.

**Fix the false proofs first.** A masked mixer inequality can turn a satisfiable counterexample into a proof even in strict mode. A separate mismatch over what “commutative” permits lets the prover cancel two different mixed-width functions. A cast rewrite can discard the assumption that makes its result correct. These need independent regression tests before enabling more rewrites.

**The largest measured circuit reduction came from narrowing signed remainder.** On a comparison to zero, narrowing an 8-to-64-bit case reduced the circuit from 57,273 to 993 nodes. A separate multiplication rule restored all 13 rotation fixture expectations. Both are prototypes. Neither result predicts an end-to-end speedup on an arbitrary workload.

## Findings in priority order

| Priority | Observed behavior | First action |
|---|---|---|
| Critical | False proof under a satisfiable masked mixer assumption | Preserve bits outside the observation mask when determining whether a comparison is possible |
| Critical under the builder’s equal-width convention | Mixed-width cancellation produces a wrong equality and false proof | Share the builder’s width guard with inversion and clarify the trait |
| High | An assumption-dependent product slice is marked unconditional | Choose the shifted operand and its justification together |
| High | The standalone comparison phase changes a two-bit population-count predicate | Require a representable nonnegative count before stripping sign extension |
| High | Mixer elimination panics even for some systems with 128 distinct keys | Index the actual union of keys or return an open system |
| High | Incremental extension calls exceed circuit limits and shared mixer trees trigger repeated visits | Bound construction and deduplicate the inner traversal |
| Medium | Opacity, nested width inference, checked registration and shape hashes disagree with their intended behavior | Unify extension handling across traversal, typing and canonicalization |
| Medium | Failed cast reuse scans grow the arena and repeated output projections rerun the host | Probe without inserting constants and share work per call |

## Correctness

### 1. A tautological assumption proves a false mixer goal

Let `H(x,k)` be `mixer::mk_round` on 64-bit words. Use the following input to [`prove::valid_under`](bitwright/src/prove/mod.rs#L4816).

```text
t          = H(x,3) ^ H(x,5)
assumption = (t & 255) != 496
goal       = t != 0x0ffb3213087493f0
witness    = x = 0x007890def00a3456
```

At the witness, `t` equals the target and its low byte is 240. The assumption holds for **every** input because 496 cannot fit in a byte. Direct evaluation gives `[assumption, goal] = [1, 0]`. [`simplify_predicate`](bitwright/src/prove/mixer.rs#L2596) with zero domain fuel returns true. The default prover and `with_strict(true)` both return `Proved(None)`. This reproduced with the registered mixer and the primitive arithmetic expansion in a plain context. Replacing 496 with 240 makes the implication valid and is a useful positive control. See [the two-context probe](tools/extension-audit/src/mixer.rs).

The [inequality collector](bitwright/src/prove/mixer.rs#L2925) passes 496 to [masked equation construction](bitwright/src/prove/mixer.rs#L920), which retains only 240. [Elimination](bitwright/src/prove/mixer.rs#L2741) now sees a contradiction with the full equality in the negated goal. The [proof driver](bitwright/src/prove/mod.rs#L3124) accepts it. Apply the [equality collector’s check](bitwright/src/prove/mixer.rs#L1028) before masking. When `target & !obs != 0`, a disequality is tautological and contributes no constraint. Test both operand orders and polarity under negation, with and without sampling. Strict mode does not mitigate this case.

### 2. Cancellation assumes more symmetry than registration checks

The [trait](bitwright/src/ext.rs#L122) says the first two arguments can be swapped. [Registration](bitwright/src/ext.rs#L795), [construction](bitwright/src/expr/build.rs#L720) and the [mixed-width test](bitwright/tests/ext_contract.rs#L162) apply that convention to equal widths. [`cancel_layer`](bitwright/src/invert/mod.rs#L1543) tries the swap without checking those widths. It then asks whether the unchanged third position is injective.

The [checked fixture](tools/extension-audit/src/host.rs) accepts triples of 8- or 16-bit words. It returns `z` if `width(a) <= width(b)`, and `~z` otherwise. It is symmetric for equal first-pair widths and bijective in `z`. Its inverse uses the same width test. Registration succeeds. On all-zero arguments the following simplification changes false to true.

```text
F(a:8, b:16, x:8) == F(b:16, a:8, y:8)   →   x == y
```

Default `prove::equal` and `prove::valid` certify the equivalence. With simplification disabled the prover refutes it. Clearing the commutative flag also prevents the cancellation. If the trait was intended to promise symmetry across different signatures, the fixture exceeds that contract. The existing mixed-width behavior makes that interpretation unsafe to assume. Document the equal-width convention and require it on both calls before swapping. Preserve the checked output index, the fixed operands and their width order. Test a genuine equal-width swap as a positive control.

### 3. Product narrowing loses an assumption

Under `(y:8 & 15) == 0`, all four stock engines return this rewrite with empty `relies_on`.

```text
extract<4,8>(zext<16>(concat(x:4,0:4)) * zext<16>(y:8))
→ zext<8>(extract<4,4>(y)) * concat(x,0:4)
```

The rewrite holds under the guard. Empty reliance [authorizes reuse everywhere](bitwright/src/engine/mod.rs#L1218), yet at `x=y=1` the original is 1 and the result is 0. In [the product branch](bitwright/src/engine/pass/casts.rs#L584), both factors have four known low zeros. The left has them structurally and the right needs the assumption. Line 590 records the left justification when both qualify, while line 592 selects the right factor for slicing. Return one tuple of shifted factor, other factor and justification. Prefer the unconditional factor when both qualify. Test swapped construction order and evaluate outside the guard whenever the reported reliance permits it.

### 4. A comparison phase misreads a signed two-bit count

With `Strategy::new("compare", vec![Phase::Compares])`, `sext<8>(popcnt(x:2)) == 2` becomes `x == -1`. At `x=3`, the count is binary `10`, which sign-extends to 254. The original is false and the rewrite is true. The complementary disequality fails too. The stock strategies fold the example correctly before this phase. The [phase-local matcher](bitwright/src/engine/pass/compares.rs#L2590) strips `sext` when the source width is greater than one. The maximum count first fits as a nonnegative signed value at width **three**. Prove the sign bit clear, or conservatively skip the width-two peel. Include `zext(sext(popcnt(x:2)))` and the valid target 254. [Cast probes](tools/extension-audit/src/casts.rs)

### 5. GF(2) reduction can panic at the key limit

A full-width equation with keys `1..=129` panics at [the key lookup](bitwright/src/prove/mixer.rs#L698). So do two rows with keys `1..=127` and `[127,128]`, although their union fits. One row with keys `1..=128` completes. The [collection pass](bitwright/src/prove/mixer.rs#L678) skips a row based on the sum of lengths, while the encoding pass still looks up all its keys. Insert distinct keys up to 128 and return `ReducedSystem::Open` with the original equations on the first additional key. Keep partial-mask rows out of both full-row passes.

### 6. Host contracts and integration

| Reproducer from the [host fixtures](tools/extension-audit/src/host.rs) | Result and recommendation |
|---|---|
| Opaque identity `O` applied to `x+y-y` | Standard simplification preserves the argument. Remembering `x+y-y → x`, serializing, then reloading with minimum tree size 2 produces `O(x)`. [Recall](bitwright/src/engine/remember.rs#L319) walks all children and substitutes globally. [Guard specialization](bitwright/src/engine/pass/compares.rs#L4108) also changes `select(x==1,O(x),y)` to `select(x==1,1,y)` through its [rebuild](bitwright/src/engine/pass/context.rs#L1401). These preserve values but violate the requested opacity. Stop both lookup and rebuilding at opaque calls, including a child shared with an ordinary root. |
| A one-bit flag `F` over equal-width inputs, default width 8 | `F(p,q) ^ 1` parses. Wrapping that expression in an identity call produces a width error. Explicit `1:1` or `p:8,q:8` works. [Resolution](bitwright/src/text/parse.rs#L851) defaults all leaves below any extension together. Resolve inner argument dependencies first and propagate output widths before defaulting neighboring literals. |
| A checked operation accepting only `[64,8,1]` | Registration rejects it because [the battery](bitwright/src/ext.rs#L668) tries triples only with a repeated width. The [64 accepted tuple cap](bitwright/src/ext.rs#L757) can also omit later signatures. Support explicit host examples and sample across arities. Distinguish no sampled signature from a known contract violation. |
| Commutative byte XOR `X(x+1,x+y)` and `X(x+3,x+y)` | Their shape hashes are `d0314d025ac863dd` and `2e626d49d3b0ae79`. Construction reorders the operands while [shape hashing](bitwright/src/expr/mod.rs#L1356) ignores host commutativity. Sort the two eligible child shapes, preserve any third argument and account for persisted hash versions. This loses reuse. No wrong proof was observed from these hashes. |

## Performance and work limits

### Incremental calls can exceed their circuit allowance

Use a registered total function of a 64-bit input returning true, with no expansion or known bits. Submit one call on a fresh symbol per question. [The probe](tools/extension-audit/src/costs.rs) measured the following cumulative and-inverter graph (AIG) sizes via `Incremental::nodes()`.

| Calls | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 65 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Nodes | 66 | 390 | 1,815 | 7,773 | 32,121 | 130,545 | 526,305 | 542,946 |

**Call 65 adds 16,641 nodes under a 64-node question allowance and returns SAT.** A fresh `Incremental::new(65)` also accepts 66 nodes. The SAT answers agree with the function. The problem is the [resource guarantee](bitwright/src/prove/incremental.rs#L123).

[The blaster checks size before each expression node](bitwright/src/prove/mod.rs#L1278). A final [extension output](bitwright/src/prove/mod.rs#L1600) creates inputs, then compares against every earlier matching application. That path does not bound the inner gate creation. [The caller](bitwright/src/prove/incremental.rs#L200) records the growth after a successful return.

1. Bound inputs and axiom construction with [the existing gate mechanism](bitwright/src/prove/aig.rs#L133). Stage the new call, literals and axioms together. On refusal, return `Unknown::TooLarge` without publishing partial terms. Test a retry against a fresh solver, including earlier completed calls.
2. Index prior calls by operation, output and argument widths. This avoids irrelevant signatures but leaves same-signature growth quadratic. For larger groups, generate congruence constraints on conflicting model assignments, retaining concrete model validation, injectivity checks and bounded retries. Compare direct and lazy solving on satisfiable and inconsistent queries.

### Shared mixer expressions can cost exponential work

Set `v₀ = H(x,3)` and `vᵢ₊₁ = (vᵢ | a) | (vᵢ | b)` with three independent 64-bit symbols. Query `mixer::extract_systems(vₙ == 0)`. Every run returns one equation. Each time below is the median of three calls. Each new level adds only three distinct nodes, yet the [inner OR walk](bitwright/src/prove/mixer.rs#L1001) visits the round twice as often. Deduplication [after collection](bitwright/src/prove/mixer.rs#L1087) does not save that work. This traversal also precedes the [domain fuel check](bitwright/src/prove/mixer.rs#L2722).

| Levels | 8 | 12 | 14 | 16 | 18 |
|---|---:|---:|---:|---:|---:|
| Distinct nodes | 31 | 43 | 49 | 55 | 61 |
| Median extraction time, µs | 68 | 1,093 | 4,803 | 19,929 | 77,846 |

Use a visited set local to each observation or keyed by node and observation mask. Charge visits before pushing more children. On a cutoff, skip missing implications. A separate [bounded-solver path](bitwright/src/prove/mixer.rs#L1998) materializes and sorts every solution of a tautology before checking the result cap. With [the default limits](bitwright/src/prove/mixer.rs#L1750), 2²⁴ distinct values cost 128 MiB of element storage even though only 256 are allowed. This is a source-derived estimate. Reject early when distinct cardinality is known. For potentially repeated mapped values, stop after collecting the first excess distinct value.

### A failed cast search allocates constants and recounts roots

Run only `Phase::Casts` over all roots `trunc<16>(x:32) + (0x8001+i):16` for `0 <= i < N` in one fresh context. Padding uses unused 64-bit constants. **Zero roots changed** in every row.

| N | Padding | Arena before → after | Pass work |
|---:|---:|---:|---:|
| 256 | 0 | 514 → 1,026 | 135,827 |
| 512 | 0 | 1,026 → 2,050 | 539,939 |
| 1,024 | 0 | 2,050 → 4,098 | 2,150,910 |
| 1,024 | 5,000 | 7,050 → 9,098 | 2,051 |
| 2,048 | 0 | 4,098 → 8,194 | 4,099 |

[`narrow_to_live_wide`](bitwright/src/engine/pass/casts.rs#L1648) interns both possible widened constants. [Discard](bitwright/src/engine/pass/mod.rs#L1846) retires nodes but does not shrink the arena. Up to 4,096 nodes, the fallback also calls [`refresh_uses`](bitwright/src/engine/pass/mod.rs#L1149), [recounts other roots](bitwright/src/engine/pass/mod.rs#L1391) for each active root and scans the arena. Above that cutoff it skips the fallback entirely.

This changes results too. With roots `(x:32 + 0x12340055) ^ z:32` and `trunc<8>(x) + 85`, padding to 4,095 nodes allows the second root to reuse `trunc<8>(x + 0x12340055)`. Starting at 4,096 loses that reuse after speculative insertion. Use [`find_const_u64`](bitwright/src/expr/mod.rs#L1004) for misses. Index wide candidates by operation, width, base, operand position and low constant bits, then confirm liveness only for matches. Maintain or invalidate the index on retirement and rollback. Require no growth for an all-miss batch and the same result on either side of the old cutoff.

### Eight projections repeat a whole host call

The [counting fixture](tools/extension-audit/src/costs.rs) computes eight outputs `x+i` on 32-bit words. Its counters are reset after checked registration. The four callback counts are for one operation over the selected outputs.

| Operation | Signature | Evaluation | Known bits | Expansion |
|---|---:|---:|---:|---:|
| Construct all symbolic outputs | 9 | 0 | 0 | 0 |
| Construct all constant outputs | 17 | 8 | 0 | 0 |
| First facts for all siblings | 8 | 0 | 8 | 0 |
| Repeat those facts | 0 | 0 | 0 | 0 |
| Evaluate all eight with a warm plan | 8 | 8 | 0 | 0 |
| Lower all eight into a fresh circuit | 0 | 0 | 0 | 8 |

Warm evaluation of 1, 2, 4 and 8 outputs took 465, 791, 1,473 and 2,860 ns per invocation. Repeated construction on the same constants took 488 and 3,835 ns for one and all eight respectively. These are medians of nine batches of 10,000 calls after 200 warmups, including relaxed atomic counters and output collection. They measure this host and machine only.

* [`Context::ext`](bitwright/src/expr/build.rs#L960) queries the signature, calls [`c_ext`](bitwright/src/expr/build.rs#L708) per output, then [`run_eval`](bitwright/src/ext.rs#L602) asks for the signature again on constants. Validate and canonicalize once. Fold the tuple once, then intern projections. Preserve `ext_output` as a single-output path.
* Group sibling projections in the [evaluation plan](bitwright/src/expr/eval.rs#L999). Store computed values for one invocation only. For [facts](bitwright/src/facts/mod.rs#L1408), use the same input facts and scope, and keep assumption dependencies. For [expansion](bitwright/src/prove/mod.rs#L1552), reuse validated output IDs per context revision and call. Preserve arity, argument order, output widths, rollback and array bookkeeping. Keep unrelated registries and scopes separate.
* [Local search](bitwright/src/prove/prop.rs#L804) asks for an inverse without checking `invertible`. An always-false unary operation declaring no inverse saw 1,029 calls to a counting `invert` returning `None` with `with_local_search(4)`. It rechecks proposed values, so this is a callback-contract and cost issue. Gate the call on the applicable declaration or document that speculative inversion is supported.

## More effective simplification strategies

### 1. Narrow expensive operations before bit-blasting

The [current cast pass](bitwright/src/engine/pass/casts.rs#L2029) handles zero-extended unsigned remainder and some divisions. The [11 candidate rules](tools/extension-audit/src/candidates.bwr) extend that approach. Let `Z` and `S` widen equal-width `W`-bit operands to `U > W`. Each row below measures `term == 0` on 8-bit inputs widened to 64 bits, using a fresh incremental solver with 100 conflicts. The [trial](tools/extension-audit/src/rules.rs) uses the actual rewritten terms, with the candidates added to the standard rule groups.

| Original | Candidate | AIG nodes before → after |
|---|---|---:|
| `srem(S(x), S(y))` | `S(srem(x,y))` | 57,273 → 993 |
| `srem(Z(x), Z(y))` | `Z(urem(x,y))` | 20,445 → 829 |
| `Z(x) >>u Z(y)` or `Z(x) >>s Z(y)` | `Z(x >>u y)` | 118 → 103 |
| `Z(x) >>u S(y)` or `Z(x) >>s S(y)` | `Z(x >>u y)` | 286 → 103 |
| `S(x) >>s Z(y)` | `S(x >>s y)` | 203 → 167 |
| `S(x) >>s S(y)` | `S(x >>s y)` | 371 → 167 |

The second row went from unknown to SAT within the same conflict allowance. All other comparisons returned SAT in both forms. Remainder by zero returns the dividend at either width, and `MIN % -1` is zero. A zero-extended word has a clear sign bit. For a count with its source sign bit set, its unsigned value is already at least `2^(W−1) >= W`. The relevant low-width right shifts have saturated. Do not generalize this to a logical shift of sign-extended data or to rotations.

The remaining three rules require guards.

* For either `udiv(Z(x),Z(y))` or `sdiv(Z(x),Z(y))`, use `Z(udiv(x,y))` when `0 <u y` is proved. A lower bound can establish this even if no specific bit is known one. At zero, a wide all-ones quotient differs from a zero-extended narrow one.
* For `sdiv(S(x),S(y))`, the trial requires `W > 1` and proved `y != -1`. A more precise implementation can exclude just the overflowing pair `(MIN, -1)` at these widths. At width one, dividing the negative value by zero gives wide +1 while sign-extending the one-bit quotient gives −1. Retain the width restriction. Record the reliance of every guard.

**Use width as part of the cost model.** Replacing `S64(S32(x:8) * S32(y:8))` with `S64(x) * S64(y)` is value-preserving for these inputs. It shrinks the expression DAG from six nodes to five yet grows the circuit for equality to zero from 2,803 to 6,622 nodes. Prefer the smaller active multiply or divide width when a narrowing proof exists. Count newly duplicated work on shared operands as well.

### 2. Use the consumer’s discarded bits to eliminate a cast

[The rotation suite](bitwright/tests/rotate_slices.rs#L100) fails at question 2. Running all 13 fixtures independently finds two misses, [8667](bitwright/tests/questions/rotate_mask_8667.txt) and [8675](bitwright/tests/questions/rotate_mask_8675.txt), which have identical contents. Both stop at a 33-node residual instead of `0:8`. The companion bounded proof test passes on all 13 originals. This is a missed reduction.

For a `W`-bit word, `0 < k < W`, and `C` divisible by `2^k`, the following identity uses the multiplier to remove the distinction between the narrow and full values.

```text
C * zext<W>(extract<k,W-k>(rotl(v,k)))   →   C * v
```

The extracted slice is `v mod 2^(W−k)`. Multiplication makes the discarded difference zero modulo `2^W`. For the two failures, `k=7` and `C=0x2492492480`. Keep the divisibility test. With `W=64`, `k=7`, `v=2^57` and `C=64`, the two products are 0 and `2^63`.

The [trial host rewrite](tools/extension-audit/src/rotation.rs) took the same deobfuscation strategy with default MBA from **11/13 to 13/13**. It fired once on each missed input and nowhere else. Each affected run used 600,893 pass-work units versus 608,441 before. Ignoring sharing also recovered both at 788,487 units each. Replacing the consumer directly avoids asking an intermediate shuffle to pass [the sharing cost check](bitwright/src/engine/pass/mod.rs#L1702) on its own.

### 3. Prefer small local identities for mixed casts

[Construction](bitwright/src/expr/build.rs#L503) already collapses repeated extensions, `S(Z(x))` and many contained extracts. [The bitwise pass](bitwright/src/engine/pass/bitwise.rs#L1691) expects one extension kind and width across its leaves. The following cases remained unchanged under `Engine::standard()`. Unless a row gives other widths, the inputs are 8 bits and the result of each extension is 32 bits.

| Pattern | Reduction | Condition |
|---|---|---|
| `S(x) == Z(x)`, `S(x) != Z(x)` | Complement of the sign bit, sign bit respectively | Same input and strict widening |
| `S(x) <s Z(x)`, `Z(x) <u S(x)` | Sign bit | Same input |
| `S(x) <u Z(x)` | False | Same input |
| `S(x) & Z(y)` | `Z(x & y)` | Equal source widths |
| `S(x) \| Z(x)` | `S(x)` | Same input |
| `S32(x:8) == S32(y:16)` | `S16(x) == y` | Peel only the common sign-extension layer |
| `-Z(b)`, `-S(b)` | `S(b)`, `Z(b)` respectively | One-bit source |

Deobfuscation already handles several of these. Put cheap tests of matching operand IDs and widths before the more expensive region analysis. Keep a single orientation to avoid cycles. A slice entirely in sign fill can be represented as the sign extension of one extracted sign bit. A slice crossing the boundary needs the remaining source suffix and the original fill kind. Only change equal-cost slices when there is a consumer benefit or reuse.

### 4. Simplify host calls without unconditional expansion

**A tested first step is to evaluate constant selector arms.** The [trial rewrite](tools/extension-audit/src/host.rs#L247) accepts a nonopaque call whose operands are constants or constant-valued arms of the same Boolean selector. It builds the two concrete calls through `Site::ext` and rejoins their outputs. For a registered byte XOR with no expansion, the trial recovered the two-value cover `{84,171}` from `X(select(t,85,170),1)` and folded `X(select(t,85,170),select(t,170,85))` to 255. It declined independent guards and an opaque operation. Evaluation agreed for all Boolean assignments in those four fixtures. This trial uses at most two concrete tuples per matched output and never enumerates the full input domain.

1. **Canonicalize symmetries consistently.** After fixing the mixed-width issue, try both permitted orders when matching [declared round trips](bitwright/src/expr/build.rs#L735) and [injective equalities](bitwright/src/invert/mod.rs#L1577). With a checked commutative, bijective XOR, `X(m,x)==X(m,y)` cancels but `X(m,x)==X(a,m)` does not. `X(m,X(a,m))` survives because canonicalization moves the inner output out of the declared position. Validate the paired slot and its fixed arguments after permutation.
2. **Exploit one varying input.** For the same total nonopaque operation, output, signature and fixed arguments, factor `select(t,F(k,x),F(k,y))` into `F(k,select(t,x,y))` when the live DAG shrinks. [The existing select pairing](bitwright/src/engine/pass/casts.rs#L1173) excludes extensions. For two synchronized selectors, test aligned pairs before considering a Cartesian product. `X(select(t,85,170),select(t,170,85))` is always 255.
3. **Carry small value sets through deterministic calls.** [The finite decoder](bitwright/src/facts/finite.rs#L312) handles native casts. At limit two, native `select(t,85,170) ^ 1` yields `{84,171}` and the corresponding host XOR yields `None`. Start with a bounded complete cover for one varying argument, evaluate with constant siblings, validate output widths, deduplicate and charge per tuple. An incomplete traversal must decline or fall back to a covering abstraction.
4. **Use declared semantics where justified.** [The built-in mixer](bitwright/src/prove/mixer.rs#L2837) checks literal odd keys for round trips. Match identical key IDs with a proved low one bit for `unround(round(x,k | 1),k | 1)`. The even-key inverse is defined as zero. The final multiplication in `round` also guarantees all low zeros of the key. Retain built-in implementation identity checks and assumption dependencies.
5. **Expand selectively.** The eight-output fixture’s second output is `x+1`. Subtracting its exact native expansion leaves a nonconstant expression under standard simplification. Try local expansion for cancellation against an already present expression or a constant result, with a work limit, validated signature, rollback and a live cost check. Keep opaque operations and unsupported array paths out of this optimization. A context-free early expansion of every call can increase both graph size and proof cost.

## Reproduction and limits

From the repository root, with Rust 1.100.1 on x86-64 Windows, the [separate Cargo workspace](tools/extension-audit/Cargo.toml) uses the repository library and the same locked `hashbrown` version. It requires no change to default builds.

```powershell
cargo run --release --locked --target-dir target --manifest-path tools/extension-audit/Cargo.toml
cargo run --release --locked --target-dir target --manifest-path tools/extension-audit/Cargo.toml -- --gf2
```

The first command prints observed defects and asserts the independent oracle and trial-rule checks. A successful process exit means the audit ran. The second also runs the key-limit probes and catches the two expected panics on this revision. The panic hook prints their messages. The rotation and constant-arm rewrites use sampled verification in isolated trial engines. The checker results below apply to the 11 DSL rules separately.

* **Independent arithmetic.** 1,230 expressions over source widths 1–5 and targets `W+1`, `W+4` and 16, with 312,108 exhaustive expression/input pairs. Native integer expectations agreed with original evaluation and standard, deobfuscate, compile and decompile results. All facts and all 923 returned covers at limit 32 included the concrete outcomes. The other 307 queries declined. The separate bit-by-bit oracle checked 14,176 boundary cases up to 512 bits, including crossing slices. No mismatches there.
* **Candidates.** The default checker rated all 11 rules `Sound` on 19,912 exhaustive small-width cases and 253,312 sampled cases. The guards admitted 19,580 and 250,105 cases respectively. A second check compared the actual rewrites on all 720,128 eligible 8-bit input pairs across the 11 patterns. The three guarded examples stayed unchanged without the assumption and reported reliance when applied. This evidence is finite and does not constitute a universal machine-checked proof.
* **Baseline.** 1,148 library tests passed. Across the 19 integration suites below, including the separately enabled heavy extension case, 164 passed and the rotation simplification test failed. In total, **1,312 passed, one failed**, with 55 other ignored tests left unrun. The runner also passed formatting and Clippy with warnings denied.
* **Scope.** This is an extension-focused source review and local release run. It does not certify every host implementation, every width combination or the entire workspace. No external solver comparison, cross-platform timing run or full ignored suite was performed. Timing numbers are local medians. Use callback counts, gate counts, pass work and concrete witnesses as regression criteria.

```powershell
cargo test --release --locked --offline -p bitwright --lib --test ext --test ext_contract --test heavy_ext --test expanded_array_theory --test selected_sext --test width_and_canonical_regressions --test invert --test uf_abv_theories --no-fail-fast
cargo test --release --locked --offline -p bitwright --test heavy_ext -- --ignored
cargo test --release --locked --offline -p bitwright --test heavy_simplify --test heavy_constraints --test heavy_facts --test heavy_roundtrip --test heavy_exprs --test mixer_guards --test keyed_mixers --test mix_identities --test prove_budgets --test rotate_slices --test strided_shift_facts --no-fail-fast
```
