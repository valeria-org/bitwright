# Dispatcher value-set audits

## 0.32.47

On release commit `61f020a`, the audit reproduced one proof API contract violation and two performance regressions relative to 0.32.46. No returned cover omitted a reachable target in the differential checks below. The default exact solver agreed with exhaustive execution on the 640 generated solver queries. All probes used synthetic dispatchers and ran locally.

### Fixes in 0.32.48

- Scoped proofs validate the query and refresh its assumptions, then return a known conflict before consulting stored operand orderings. The regression checks both the pre-conflict answer and the two assumptions needed for the contradictory result.
- Finite enumeration retains connected guard decisions through both operands of arithmetic. It handles a guard used as data, implied signed or unsigned orderings, equal operands, compound Boolean conditions, and arithmetic bounds propagated back to an index. Scalar arms can use the caller's requested cardinality up to the finite-search limit.
- Each completed base fact records an eight-byte summary of its symbolic inputs. This lets a shared decoder reuse work across independent branches. The 48- and 54-guard reproducers return all three addresses at 127 and 133 fuel units respectively, matching 0.32.46. Both construction orders of the 8,003-node dispatcher recover all five addresses. A separate regression uses two symbols that collide in the membership mask.
- A displaced traversal keeps its deepest unfinished frame, and queries for a shared dependency can reuse its pending stack. With five roots and one fact-work unit per call, the audited 256-addition example resolves all five addresses by round 55.

On the patched code, 20,021 of the 38,400 small-width queries returned a cover, and each contained every reachable value. All 640 exact solver answers matched exhaustive evaluation. All 4,234 determinate scoped proofs held under the assumptions they cited. The separate planted-witness check retained its witness in every one of 45,000 scoped fact queries and 31,509 returned covers.

On the same 10,640 wide-word queries, exact covers rose from 6,761 to 9,009. Covers with extra values fell from 2,700 to 1,023, and queries returning no cover fell from 1,179 to 608. Every returned cover contained every concrete target.

The changes add 15 regression tests. The local offline run passed 1,140 library tests and 56 tests across 11 integration suites, with 32 tests marked ignored. Formatting checks passed. CI was skipped.

### Proof on a contradictory path

Assume `x <u y` on two eight-bit symbols and ask `prove_under(y <u x)`. The answer is `False`, relying on constraint 0. Add the negation of the original assumption. The context now reports conflict `{0,1}`, but the same query still returns `False` with reliance `{0}`. The documented answer for every well-formed question on a known infeasible scope is `True`. The same issue occurs with the pair `x == y` and `x != y`. Both 0.32.46 and 0.32.47 reproduce it. This example has no feasible dispatcher target to lose. [Proof contract](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/mod.rs#L2316) · [Early comparison answers](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/mod.rs#L2417)

After query and context validation, check the refreshed scope for a recorded conflict before answering from stored offsets or orderings. A regression should assert the answer and its reliance both before and after the contradiction.

### Fuel and progress

| Finding | Local reproduction | Where the work goes |
|---|---|---|
| Shared arithmetic is recomputed under unrelated guards | At 32 bits, decode `select(h,0x6973aa23,0x122ba211)` through 16 alternating additions and XORs, starting with addition and using constant `0xaac53 + 25*i` at step `i` starting from zero. Wrap the same decoder in `N` independent selectors, each choosing it or the previous expression, with fallback `0x83a19573`. All three targets are reachable. With 48 guards, the smallest successful `fact_work` setting at limit 3 rose from 127 to 3,652. With 54 guards and 145 nodes, 0.32.46 succeeds at 133 and 0.32.47 returns `None` at default fuel. | The arithmetic cache key includes every retained decision, up to four, even when the decoder is independent of all four. Repeated incoming contexts are widened for selector nodes only. The decoder is reevaluated until the 4,096-unit finite-search cap. [Cache](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L110) · [Arm visit](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L266) |
| Five alternating fact queries can starve | At `fact_work=1`, assume `g`. Start with 32-bit `select(g,1,617)`, add 1 in 256 successive nodes, then make five roots by separately adding 300 through 304. Call `facts_under` on all five in order. In 0.32.46 all five singleton answers were available by round 54. In 0.32.47 all 5,120 answers over 1,024 rounds were top. Querying the first root alone then produced 557 after 264 calls. Four alternating roots converged by round 69 in 0.32.47. | The fifth suspended root evicts the oldest stack before it reaches the common descendant. Each subsequent request repeats that prefix. [Pending walks](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/mod.rs#L605) |
| Unrelated symbol creation order changes whether a cover fits | With warm base facts, `select(x <u 3, mix(y) & 3, 0x71a1b)` needed 63 fuel units with `x` created first and 16 with `x` created after the decoder. In an 80-arm version with distinct decoders and guards, both arenas had 8,003 nodes. At default fuel one construction returned `None`, the other all five values. Each decoder alternates odd multiplication and addition for 48 steps using constants `0x5523 + 1536*i + 24*j` for arm `i` and step `j`. | The subtree contains a symbol and its root is newer than the narrowed symbol. Those two conditions trigger a descent even when the particular symbol is absent. [Scalar dependency test](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L137) |

For memoization, discard a guard only when its decision and the restrictions it implies cannot affect the decoder. A newer comparison can still constrain an older operand. For suspended walks, retain progress on the common descendant within the existing per-query step bound. For scalar descent, preserve an affordable complete scalar cover when optional path refinement would consume the remaining work.

### Correlated guards and arithmetic

The following are conservative-cover precision gaps. In the table, `ite` denotes a bit-vector selector and sets list unsigned results.

| Family | Reachable targets | 0.32.47 result and cause |
|---|---|---|
| Two levels of shared decisions: `ite(g,ite(h,1,2),3) + ite(g,ite(h,10,20),30)` | 11, 22, 33 | `None` at limit 3. At limit 8 the cover adds 12 and 21. After splitting on `g`, arithmetic pairs the two inner `h` selectors independently. [Pairing](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L166) |
| A selector paired with its guard: `ite(g,1,7) + zext8(g)` | 2, 7 | `None` at limit 2. A larger cover also includes 1 and 8. The shared-guard check requires a selector in both operand subtrees. [Guard discovery](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L177) |
| Related orderings on sibling or nested branches | `ite(x <u 2,1,7) + ite(x <u 4,3,10)` reaches 4, 10, 17. On four-bit inputs, the eight-bit target `9 + ite(x <u y,ite(y <u x,253,21),73)` reaches 30, 82. | The sibling selectors have different guard IDs, so the first cover includes 11. The nested case also includes 6, from taking both strict orders. Checking the inner selector under the explicit assumption `x <u y` correctly yields 21. The branch-local check tries to decide the reverse comparison from separate operand intervals. [Condition checking](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L72) · [Ordering relation operations](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/constraint.rs#L132) |
| Equality inside arithmetic: `ite(x == y,64 + (x-y),221)` | 64, 221 | At width 8 the cover is `None` at limit 2 and contains all 256 values at limit 256. At width 64 it is still `None` at 256. Using `x xor y` gives the same result. Equal unconstrained operands have identical individual ranges before and after the guard. [Path bounds](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/guarded.rs#L38) · [Operand identity](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L291) |
| Compound guard: `ite((x <u 3) & (y <u 3),x+y,221)` | 0, 1, 2, 3, 4, 221 | `None` at limit 6. Spelling the two tests as nested selectors recovered all six at widths 8, 64 and 129. Path bounds handle negation and direct comparisons but do not decompose a true conjunction. [Guard decomposition](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/guarded.rs#L23) |
| Guard and address use different arithmetic forms: `i=x-113; ite(i <u 3,8*x,221)` | At width 8: 136, 144, 152, 221. At widths 64 and 129: 221, 904, 912, 920. | `None` at limit 4 at each width. Using `904 + 8*i` modulo the word width recovers the set. Branch bounds narrow `i` and stop before inverting its constant offset to constrain `x`. [Bounds](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/guarded.rs#L38) · [Arithmetic backward transfer](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/backward.rs#L276) |
| Scalar arm exceeds 16 candidates: 32-bit `ite(g,y & 31,0x71a1b)` | 0 through 31 and 0x71a1b | Both releases return `None` at limit 33, though enumerating the masked arm alone returns all 32 values. The scalar fallback uses a literal limit of 16. [Scalar limit](https://github.com/valeria-org/bitwright/blob/61f020a7edabcdaccc703c3b051a73850bcb5dec/bitwright/src/facts/finite.rs#L149) |

Useful regression pairs for these fixes include an independent inner guard alongside the shared one, signed and unsigned comparisons across the sign boundary, and modular offsets near zero. These controls distinguish a justified narrowing from one that drops a real arm. For compound guards, a true conjunction implies both operands are true and a false disjunction implies both are false. The opposite polarities require a split or a conservative union.

### Verification coverage

- The small-width oracle checked 13,056,000 expression/assignment rows at widths 2–5. It covered all 19 binary operators, signed and unsigned comparisons, declared bits, three simultaneous temporary guards, and fact budgets 0, 5, 50 and 4,096. Of 38,400 queries, 19,846 returned covers. Every returned cover contained every concrete value. All 4,177 determinate answers from 19,200 scoped proof queries also held under the assumptions named in their reliance. All 640 default-solver exact-set comparisons matched exhaustive evaluation.
- A separate oracle planted feasible assignments in 7,500 scopes involving modular offsets, multiplication, XOR and signed and unsigned order at widths 3, 5 and 8. All 45,000 scoped fact queries and 31,492 returned covers retained the planted witness.
- A Python arbitrary-precision reference checked every assignment to two three-bit inputs on 532 dispatch expressions at widths 65, 127, 128, 129, 193, 257 and 512. Across five scopes and limits 2, 4, 8 and 32, 6,761 covers were exact, 2,700 had extra values, and 1,179 queries returned `None`. Every returned cover contained all reachable targets.
- The 20 existing tests in `dispatcher_value_sets`, `dispatcher_witnesses`, `facts_value_enumeration` and `strided_shift_facts` passed locally with Cargo offline and the lockfile enforced. CI was skipped.

## 0.32.46

The released solver can certify an unreachable target when a symbol has declared bits and the context has zero fact fuel. The conservative value-set API also loses precision on small dispatchers whose guards restrict arithmetic. Concrete checks of those covers found no omitted reachable target in the tested cases.

### Fixes in 0.32.47

- The sampler uses declared bits to generate candidates even at zero fact fuel, then checks every proposed assignment against those declarations before accepting it. Replaying all 1,728 zero-fuel solver queries reduced wrong answers from 45 to zero, including the seven infeasible paths.
- Finite enumeration carries bounded guard decisions through selectors and arithmetic. It uses operand bounds on the selected arm, recognizes matching and complementary guards, and keeps cached results local to their path. Scoped selector chains stay iterative. When many paths share a node, the search can forget decisions to bound work while retaining reachable values.
- Scoped and base fact discovery now share traversal and transfer budgets. Capped queries resume from the saved traversal. Finite arithmetic charges evaluated operand pairs, and scalar scans charge the candidates they inspect.
- The solver uses the cover for the active assertions. For small covers it tries validated witnesses before exhaustive assignment enumeration, then uses the exhaustive or blocking fallback if a witness is missing.

On the same 51,072 small-width cover queries, exact matches to concrete execution rose from 23,788 to 30,853. Covers with extra values fell from 9,481 to 5,672, and queries returning no set fell from 17,803 to 14,547. Every returned cover contained every reachable value. Another 28,728 wide cover checks, 82,320 scoped proof queries and 5,120 default-solver exact-set comparisons passed against their concrete references.

The fixes include 16 new regression tests. Local offline verification passed 1,128 library tests and 54 tests across nine integration suites, with 29 tests marked ignored. The core also passed a build check without default features. CI was skipped.

### Incorrect solver witnesses

**P1. Sampling can lose a declared bit.** Create the Boolean symbol `g` first and the 64-bit symbol `x` second. Build the following expression with 128-bit arms and addition, then declare bit zero of `x` to be zero.

```text
7 + select(g, select(bit(x, 0), 11, 22), 33)
```

Only 29 and 40 are reachable. On a fresh context with `ContextConfig::default().with_fact_work(0)`, the default solver gives these answers.

| Enumeration limit | Released answer |
|---:|---|
| 1 | `AtLeast([18])` |
| 2 | `AtLeast([18, 29])` |
| 3 | `Exact([18, 29, 40])` |

The per-symbol scoped facts may return the full domain when their budget runs out. The sampler projects candidate assignments onto those facts, and its final verification checks the explicit assumptions. With no assumptions it accepts the model immediately. The solver then records the sampled value as a witness. A later unsatisfiable blocking query can establish that the list covers all values, but cannot establish that the earlier samples were reachable. The structural search itself is disabled at zero fact fuel. This defect is reproducible in 0.32.46 and does not require the new structural completion path. [Sample verification](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/sample.rs#L561) · [Enumeration](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/solve.rs#L1815)

In a temporary copy of the release, checking each candidate assignment against the symbol declarations before accepting it changed the limit-1 answer to `AtLeast([29])` and the limit-2 and limit-3 answers to `Exact([29, 40])`. In a separate corpus of 1,728 solver queries at zero fact fuel, the release produced 45 wrong answers, including seven nonempty exact sets on infeasible paths. Every incorrect exact set still contained every reachable target. The candidate change eliminated all 45 wrong answers. A regression should run the three limits on fresh contexts and check the reachability of every reported value. The same final declaration check covers equality-class and boundary moves.

The infeasible case also reproduces with the default solver. Declare bit 1 of four-bit `y` to be one, assert `y <u 2`, and enumerate `zext128(y + 1)` with limit 2. At zero fact fuel the release returns `Exact([1, 2])` even though `y` must be at least 2. The candidate witness check returns `Exact([])`.

### Where the conservative cover loses precision

In the first three examples below, `x` and `y` are 8-bit values and `g = x <u y`. In each case, `Context::enumerate_values` returns the four values shown at limit 32 and returns `None` at limit 2.

| Expression | Reachable | Returned cover |
|---|---|---|
| `s + (s xor 3)`, where `s = select(g, 2, 7)` | 3, 11 | 3, 6, 8, 11 |
| `select(g, 1, 7) + select(y <=u x, 3, 10)` | 10, 11 | 4, 10, 11, 17 |
| `select(g, select(g, 1, 7), select(g, 3, 10))` | 1, 10 | 1, 3, 7, 10 |

**Correlated operands.** The binary rule pairs matching arms only when both operands are immediate selectors with the same guard ID. A decoder around one operand defeats it, as does spelling the complementary guard as a reversed comparison. A bounded split on a shared guard could evaluate both operands under each polarity. Recognizing complements must account for operand order, strictness and signedness. [Operand pairing](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L72)

**Conditions inside an arm.** The selector walk enqueues child IDs without recording the condition that made the arm reachable. This also loses arithmetic bounds in a common jump-table shape. Take `i = x - 0x71` and `target = select(i <u 3, 0x40 + 8*i, 0xdd)`. At both 8 and 64 bits, the unconditional query returns `None` at limit 4. The existing scoped queries recover `{64, 72, 80}` under the guard and `{221}` under its negation. A bounded arm-local fact query could recover this union. Memoized results narrowed under one path must retain that path in their key or be widened before reuse. A cutoff must discard any incomplete union. [Selector walk](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L119)

**Adding an assumption can exhaust the structural depth limit.** Start with `select(g, 0, 65535)` and wrap it with 48 independent selectors whose constant arms cycle through 0, 65535 and 390. All three values are reachable even with `g` true. At limit 3 the unscoped query returns all three. The scoped query succeeds with 47 wrappers and returns `None` with 48. Reliance on the inner guard propagates to the ancestors, making the otherwise iterative walk consume a depth level per selector. Preserve intermediate scoped filters in the iterative walk, or retry with a complete unscoped cover filtered by the scoped root facts. [Scoped selector handling](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L104)

### Work and fuel

| Location | Reproduction and impact | Candidate change |
|---|---|---|
| [Scoped fact walk](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/mod.rs#L2035) | Start with `select(g, 1, 2)` at 32 bits and append 16,384 additions of 1. Assume `g` and set `fact_work=1`. The first query visited 16,387 descendants. The next 31 queries visited another 507,501 for 31 charged units. The walk collects a postorder before consulting the transfer budget. | Bound traversal steps and retain a resumable stack keyed by the active assumptions, root and context revision. |
| [Arithmetic pair charging](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L155) | Add two independent selectors with 52 outcomes each, one yielding `128*i`, the other `j`, for `0 <= i,j < 52`. At limit 56 and budget 4,096, the search reserved 2,704 pair evaluations and correctly stopped after the 57th distinct sum. That consumed 2,647 extra units from the budget shared with subsequent case splits. | Charge attempted pairs, batching charges if needed, and retain the hard cap. |
| [Solver enumeration order](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/solve.rs#L1765) | A 12-bit input passes through 96 rounds of adding a constant, rotating left by 5 and multiplying by an odd constant. Comparing the result with 2,048 selects one of two addresses. The default solver evaluated all 4,096 inputs. With the preliminary exhaustive enumeration disabled, sampled witnesses completed the two-value cover. Both paths returned `Exact([0x12ab, 0x5087])`. | Give a small cover and validated witnesses an opportunity to complete before exhaustive enumeration. Keep exhaustive enumeration available when sampling misses a rare arm. |
| [Solver cover under assertions](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/solve.rs#L1778) | Under `!g`, the target `1 + select(g, 14, select(h, 0, select(j, 6, 31)))` has scoped cover and witnesses `{1, 7, 32}`. With Hensel and preliminary enumeration disabled to isolate this path, the solver still ran an extra blocking check. Its unscoped search also considers 15. | Compute the cover against the same assertion state used by its witnesses. Bind the overlay explicitly so an intervening query cannot change its meaning. |

### Local verification

The packaged crate identifies its source as `358a514c27697f38cf965439bdd0e473e1294e97`, the commit tagged `v0.32.46`. The differential probes used synthetic dispatchers. No downstream timeout expression was available.

- A small-width oracle exercised all 19 binary operators, signed and unsigned guards, wrapping arithmetic, and positive and negative scopes. Across 4,341,120 expression/input combinations, 51,072 cover queries and 6,384 equality proofs, it found no dropped reachable target or incorrect proof.
- A separate arbitrary-precision integer reference checked 28,728 cover queries across 14 widths through 512 bits, including zero divisors and oversized shift and rotate counts. Every returned set contained the concrete targets.
- A two-assumption oracle covered widths 2–5, wrapping carry and subtraction guards, signed comparisons, multiplication high halves, signed division and rotation. It checked 27,440 scoped queries and 82,320 proof queries at fact budgets 1 and 10,000. For each determinate proof it also checked assignments satisfying only the assumptions named in the proof's reliance. All checked results held.
- A solver oracle checked 1,728 answers against concrete assignments with symbol declarations at nonzero fact budgets. Both the ordinary solver and the solver with early shortcuts disabled satisfied the returned value-set contracts on that corpus.
- Two default-solver probes checked another 5,120 exact answers at widths 3–8 under linear and nonlinear arithmetic assertions, bit-table sums, modular collisions and temporary guards. All matched exhaustive concrete evaluation, including all 2,691 empty answers.
- All 13 existing tests in `dispatcher_value_sets`, `facts_value_enumeration` and `strided_shift_facts` passed locally with Cargo offline and the lockfile enforced. CI was skipped.
