# Bitwright 0.32.46 dispatcher value-set audit

The released solver can certify an unreachable target when a symbol has declared bits and the context has zero fact fuel. The conservative value-set API also loses precision on small dispatchers whose guards restrict arithmetic. Concrete checks of those covers found no omitted reachable target in the tested cases.

## Fixes in 0.32.47

- The sampler uses declared bits to generate candidates even at zero fact fuel, then checks every proposed assignment against those declarations before accepting it. Replaying all 1,728 zero-fuel solver queries reduced wrong answers from 45 to zero, including the seven infeasible paths.
- Finite enumeration carries bounded guard decisions through selectors and arithmetic. It uses operand bounds on the selected arm, recognizes matching and complementary guards, and keeps cached results local to their path. Scoped selector chains stay iterative. When many paths share a node, the search can forget decisions to bound work while retaining reachable values.
- Scoped and base fact discovery now share traversal and transfer budgets. Capped queries resume from the saved traversal. Finite arithmetic charges evaluated operand pairs, and scalar scans charge the candidates they inspect.
- The solver uses the cover for the active assertions. For small covers it tries validated witnesses before exhaustive assignment enumeration, then uses the exhaustive or blocking fallback if a witness is missing.

On the same 51,072 small-width cover queries, exact matches to concrete execution rose from 23,788 to 30,853. Covers with extra values fell from 9,481 to 5,672, and queries returning no set fell from 17,803 to 14,547. Every returned cover contained every reachable value. Another 28,728 wide cover checks, 82,320 scoped proof queries and 5,120 default-solver exact-set comparisons passed against their concrete references.

The fixes include 16 new regression tests. Local offline verification passed 1,128 library tests and 54 tests across nine integration suites, with 29 tests marked ignored. The core also passed a build check without default features. CI was skipped.

## Incorrect solver witnesses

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

## Where the conservative cover loses precision

In the first three examples below, `x` and `y` are 8-bit values and `g = x <u y`. In each case, `Context::enumerate_values` returns the four values shown at limit 32 and returns `None` at limit 2.

| Expression | Reachable | Returned cover |
|---|---|---|
| `s + (s xor 3)`, where `s = select(g, 2, 7)` | 3, 11 | 3, 6, 8, 11 |
| `select(g, 1, 7) + select(y <=u x, 3, 10)` | 10, 11 | 4, 10, 11, 17 |
| `select(g, select(g, 1, 7), select(g, 3, 10))` | 1, 10 | 1, 3, 7, 10 |

**Correlated operands.** The binary rule pairs matching arms only when both operands are immediate selectors with the same guard ID. A decoder around one operand defeats it, as does spelling the complementary guard as a reversed comparison. A bounded split on a shared guard could evaluate both operands under each polarity. Recognizing complements must account for operand order, strictness and signedness. [Operand pairing](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L72)

**Conditions inside an arm.** The selector walk enqueues child IDs without recording the condition that made the arm reachable. This also loses arithmetic bounds in a common jump-table shape. Take `i = x - 0x71` and `target = select(i <u 3, 0x40 + 8*i, 0xdd)`. At both 8 and 64 bits, the unconditional query returns `None` at limit 4. The existing scoped queries recover `{64, 72, 80}` under the guard and `{221}` under its negation. A bounded arm-local fact query could recover this union. Memoized results narrowed under one path must retain that path in their key or be widened before reuse. A cutoff must discard any incomplete union. [Selector walk](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L119)

**Adding an assumption can exhaust the structural depth limit.** Start with `select(g, 0, 65535)` and wrap it with 48 independent selectors whose constant arms cycle through 0, 65535 and 390. All three values are reachable even with `g` true. At limit 3 the unscoped query returns all three. The scoped query succeeds with 47 wrappers and returns `None` with 48. Reliance on the inner guard propagates to the ancestors, making the otherwise iterative walk consume a depth level per selector. Preserve intermediate scoped filters in the iterative walk, or retry with a complete unscoped cover filtered by the scoped root facts. [Scoped selector handling](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L104)

## Work and fuel

| Location | Reproduction and impact | Candidate change |
|---|---|---|
| [Scoped fact walk](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/mod.rs#L2035) | Start with `select(g, 1, 2)` at 32 bits and append 16,384 additions of 1. Assume `g` and set `fact_work=1`. The first query visited 16,387 descendants. The next 31 queries visited another 507,501 for 31 charged units. The walk collects a postorder before consulting the transfer budget. | Bound traversal steps and retain a resumable stack keyed by the active assumptions, root and context revision. |
| [Arithmetic pair charging](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/facts/finite.rs#L155) | Add two independent selectors with 52 outcomes each, one yielding `128*i`, the other `j`, for `0 <= i,j < 52`. At limit 56 and budget 4,096, the search reserved 2,704 pair evaluations and correctly stopped after the 57th distinct sum. That consumed 2,647 extra units from the budget shared with subsequent case splits. | Charge attempted pairs, batching charges if needed, and retain the hard cap. |
| [Solver enumeration order](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/solve.rs#L1765) | A 12-bit input passes through 96 rounds of adding a constant, rotating left by 5 and multiplying by an odd constant. Comparing the result with 2,048 selects one of two addresses. The default solver evaluated all 4,096 inputs. With the preliminary exhaustive enumeration disabled, sampled witnesses completed the two-value cover. Both paths returned `Exact([0x12ab, 0x5087])`. | Give a small cover and validated witnesses an opportunity to complete before exhaustive enumeration. Keep exhaustive enumeration available when sampling misses a rare arm. |
| [Solver cover under assertions](https://github.com/valeria-org/bitwright/blob/358a514c27697f38cf965439bdd0e473e1294e97/bitwright/src/solve.rs#L1778) | Under `!g`, the target `1 + select(g, 14, select(h, 0, select(j, 6, 31)))` has scoped cover and witnesses `{1, 7, 32}`. With Hensel and preliminary enumeration disabled to isolate this path, the solver still ran an extra blocking check. Its unscoped search also considers 15. | Compute the cover against the same assertion state used by its witnesses. Bind the overlay explicitly so an intervening query cannot change its meaning. |

## Local verification

The packaged crate identifies its source as `358a514c27697f38cf965439bdd0e473e1294e97`, the commit tagged `v0.32.46`. The differential probes used synthetic dispatchers. No downstream timeout expression was available.

- A small-width oracle exercised all 19 binary operators, signed and unsigned guards, wrapping arithmetic, and positive and negative scopes. Across 4,341,120 expression/input combinations, 51,072 cover queries and 6,384 equality proofs, it found no dropped reachable target or incorrect proof.
- A separate arbitrary-precision integer reference checked 28,728 cover queries across 14 widths through 512 bits, including zero divisors and oversized shift and rotate counts. Every returned set contained the concrete targets.
- A two-assumption oracle covered widths 2–5, wrapping carry and subtraction guards, signed comparisons, multiplication high halves, signed division and rotation. It checked 27,440 scoped queries and 82,320 proof queries at fact budgets 1 and 10,000. For each determinate proof it also checked assignments satisfying only the assumptions named in the proof's reliance. All checked results held.
- A solver oracle checked 1,728 answers against concrete assignments with symbol declarations at nonzero fact budgets. Both the ordinary solver and the solver with early shortcuts disabled satisfied the returned value-set contracts on that corpus.
- Two default-solver probes checked another 5,120 exact answers at widths 3–8 under linear and nonlinear arithmetic assertions, bit-table sums, modular collisions and temporary guards. All matched exhaustive concrete evaluation, including all 2,691 empty answers.
- All 13 existing tests in `dispatcher_value_sets`, `facts_value_enumeration` and `strided_shift_facts` passed locally with Cargo offline and the lockfile enforced. CI was skipped.
