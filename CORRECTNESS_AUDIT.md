# Bitwright 0.32.42 solver correctness audit

This audit identified 19 reproducible defects in Bitwright 0.32.42. Thirteen are high priority because they change expression values, satisfiability, returned models, or hardware verification results. The smallest example uses two Boolean inputs. Under the assumption that both bits have the same value, the standard engine simplifies their conjunction to true. Both bits can be zero.

The review covers commit `704c6971c0250a9251b29dccd4e8a53bcab0959d` on Windows with Rust 1.100.1. It follows the [changelog](CHANGELOG.md) from 0.32.38 through 0.32.42, with emphasis on the 0.32.40 arithmetic rewrites and the subsequent XOR and wide-extract fixes. The scope is a targeted review of recent work. One older SMT name collision surfaced while testing the new SMT paths.

## Remediation

The findings and release-check results below describe the audited commit. The following fixes are included in version 0.32.43.

| Area | Findings addressed | Regression coverage |
| --- | ---: | --- |
| Arithmetic simplification | 3 | Checks the original 64-bit scaled-product and 8-bit subtraction witnesses by evaluation. Reuses one workspace across a fork and across rollback followed by regrowth. [MBA tests](bitwright/src/engine/pass/bitpos_mba.rs) |
| Proving and model construction | 6 | Checks both legal Boolean assignments, packed affine fields, every assertion in a model assembled from reused and newly solved slices, stale and foreign assumptions, and both extreme unsigned high-product targets. [Interval minimization](bitwright/src/engine/pass/intervals.rs) · [Affine inversion](bitwright/src/invert/affine_bits.rs) · [Model assembly](bitwright/src/solve.rs) · [Assumptions](bitwright/src/prove/tests.rs) · [High products](bitwright/src/prove/prop.rs) |
| RTL verification and interchange | 3 | Checks a two-bit register with colliding AIGER labels, BTOR2 initial constraints on both a holding and a toggling register, and the actual memory contents in a replayed BMC trace. [RTL tests](bitwright/tests/rtl_roundtrip.rs) |
| SMT-LIB and floating point | 7 | Checks the four original SMT queries, signed and unsigned conversion limits, both signs of rounded infinity, asymmetric quantization up to 512-bit codes, and binary128 tolerance boundaries. [SMT and FP tests](bitwright/tests/smt_fp_regressions.rs) |

The fixed solver and local Z3 4.15.4 agreed on all four original SMT-LIB scripts. Both returned `unsat` for the defined conversion and `sat` for each of the three name-collision cases.

The original wide-extract harness passed all 4,590 comparisons across 102 width/offset pairs against the fixed library. The affine reproducer enumerated exactly `{0, 128}` and returned `Sat` with the added condition `x != 0`. The two incremental array checks returned the requested values 1 and 2.

Follow-up verification also found a sampling-budget underflow. For eight-bit inputs, asking whether `x != 255` under `y == 1` with zero random samples could panic after exhaustive enumeration returned a witness without an assignment for `y`. The prover now accounts for exhaustive evaluations independently and replays a valid counterexample with `x = 255, y = 1`.

**Final verification.** The default workspace members passed 1,733 tests with zero failures and 72 ignored, including the Node/WebAssembly integration and documentation tests. Cargo ran offline with the lockfile. The five native packages and the WebAssembly package were tested in separate invocations. The core also passed `cargo check --locked --offline -p bitwright --no-default-features --tests`. Optional CaDiCaL, the separate Python workspace and the ignored suites were outside this run.

All 13 failures listed in the original release checks are resolved. Carry elimination and the documented nested-select simplification were restored. One limb fixture now accepts a verified equivalent expression with 24 DAG nodes in place of 25. The Node trace exercises a distinct user rule, and the functional-definition test checks the defining equation. Budget tests cover the intended proof stages, including the fast linear check, while the batch test validates the exact constant when a stronger proof succeeds.

## Arithmetic simplification

### P1. Scaled multipliers can turn a nonconstant expression into zero

At width 64, set `k = 0x300000003`, `a = 3*x`, and `b = k*x`. The public `mba::normalize_linear` rewrites `2*(a | k) - b - k - (a ^ k)` to zero. At `x = 1` the original evaluates to `0xfffffffd00000000`. Algebraically the expression equals `a - b`.

The modular inverse starts from 1. For the odd coefficient 3, five Newton steps guarantee only 32 correct bits, and the scaled-term substitution accepts a quotient of 1. Check the coefficient product at the requested width before substitution and use an inverse with sufficient precision. The MBA lowerer has the same initialization. [Bit-position inverse](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/bitpos_mba.rs#L709) · [Substitution](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/bitpos_mba.rs#L4809) · [MBA lowerer](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/mba/lower.rs#L843)

### P1. Borrow-free subtraction shifts a product twice

At width 8, set `a = x | 0xfe` and `b = 6*y`. The public `mba::normalize_linear` rewrites `((a - b) & 2) + ((b << 1) & 2)` to the constant 2. At `x = y = 1`, the terms are `249 & 2` and `12 & 2`, both zero.

For a direct subtraction, `base_id` already contains the full product. The table builder shifts it again by its count of trailing zeros when it encounters a multiplication. Apply the shift only when the matcher actually peeled a factor from the subtrahend. [Subtraction table](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/bitpos_mba.rs#L3899)

### P1. Reusing an MBA workspace after rollback can return a cached false proof

Declare 8-bit `x` and `y`, take a checkpoint, and call `decide_linear_const` on `(x & y) + (x | y) - x - y`. It correctly returns zero. Roll back and build `x + y + y + y + y + y` so its root occupies the old root's index. The same workspace again returns `Some(0)`. A fresh workspace returns `None`, and the rebuilt expression evaluates to 1 at `x = 1, y = 0`.

The cache checks the context tag and whether the current arena length decreased. Regrowth before the next query hides the rollback. Include rollback identity in cache invalidation. [Workspace synchronization](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/bitpos_mba.rs#L143)

## Proving and model construction

### P1. The standard engine drops jointly constrained Boolean inputs

Assume `(x & y) | (~x & ~y)` for one-bit inputs and simplify `x & y`. Both `Engine::standard().run` and `engine::minimize_interval_predicate` return `1:1`. The allowed assignments are `00` and `11`, with results 0 and 1.

The interval minimizer examines each input against the original partially specified truth table, then projects all apparently irrelevant inputs away at once. Neither input can change alone on the allowed assignments. Recompute dependencies after each projection, or check the synthesized result against every allowed row before accepting it. [Interval synthesis](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/intervals.rs#L1070)

### P1. Affine inversion loses the high bit of a shifted field

Form an 8-bit `S` as the sum of `select(bit_i(x), 2^i, 0)` over all eight bits. Build an 8-bit word from the low nibble of `S` OR the high nibble of `S` shifted left by five, zero-extending each nibble first. Asking for this word to equal zero permits both `x = 0` and `x = 128`. Default `Solver::enumerate_values(x, 4)` reports `Exact([0])`. With the affine stage isolated, adding `x != 0` returns `Unsat`.

The inversion checks that the shifted field fits in 64 bits. In this example the ninth bit falls outside the actual 8-bit destination. Decline the inversion or represent the discarded input bits as unconstrained. [Field inversion](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/invert/affine_bits.rs#L1387)

### P1. Reusing a scalar model can overwrite a newly solved array

Using one default solver, call `check_within` with `[A[0] == 1, y]`, then with `[A[0] == 2, y]` for an independent Boolean `y`. Both checks return `Sat`. Immediately after the second check, `Solver::value(A[0])` still returns 1.

The independent scalar query reuses its last model and contributes the entire old array model to the merge. Return only array assignments owned by that part of the query. A regression should also evaluate the original assertions against the assembled model. [Last-model reuse](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/solve.rs#L853)

### P2. Small-domain analysis retains obsolete infeasibility

Declare a one-bit symbol `x` to be zero, assume `x` is true, then relax the declaration to unknown. `analyze_small_domain(x)` under those assumptions returns `Infeasible`. Calling `Assumptions::refresh` first yields the correct `Constant(1)`. The analysis reads the cached contradiction before refreshing the assumptions against the context. [Small-domain analysis](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/prove/mod.rs#L4985)

### P2. Respell accepts assumption indices from another context

Calling public `prove::respell` on an expression in one context with assumptions from another can panic while collecting facts. The expression handle is validated, but the assumptions' node indices are then read against the target arena. Validate the assumptions' ownership before reading their facts and return the normal foreign-context error. [Public entry point](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/prove/mod.rs#L5019) · [Fact collection](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/prove/respelled.rs#L467)

### P2. Unsigned high-product inversion panics on an impossible target

The existing `multiplied_out::what_is_not_a_constant_is_not_proved_one` integration test panics in a checked build. When local search tries to invert an unsigned 64-bit high product with target `u64::MAX`, the inclusive upper bound computes `(target + 1) * 2^64` before subtracting one. The intermediate is `2^128` and overflows. Even `u64::MAX * u64::MAX` has high word `u64::MAX - 1`, so the inverse can immediately report that this target has no preimage. [High-product inversion](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/prove/prop.rs#L1524) · [Existing regression](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/tests/multiplied_out.rs#L296)

## RTL verification and interchange

### P1. An AIGER round trip can change Unsafe to Safe

A two-bit register `q` starts at zero and has an unconstrained next value. The bad signal `q == 1` is reachable at cycle 1. After `Aiger::from_transition_system` followed by `to_transition_system`, k-induction reports `Safe` at depth 1. Both independent next-value inputs receive the label `q.free`. The importer interns that label as one symbol, so the two bits always agree.

Use the AIGER variable identity to distinguish input symbols, including when a user label collides with a generated name, and give generated free bits distinct labels. [Exported free inputs](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/rtl/aiger.rs#L978) · [Imported symbols](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/rtl/aiger.rs#L675)

### P1. BTOR2 export drops cycle-zero constraints

Use a one-bit state `s` that holds its value, with initial constraint `!s` and bad signal `s`. K-induction reports `Safe`. After BTOR2 export and import the same check reports `Unsafe` at cycle 0. The exporter emits a node for `!s` but never asserts it. Encode first-cycle semantics or reject the unsupported export. [Collected initial constraints](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/rtl/btor2.rs#L664) · [Emitted constraints](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/rtl/btor2.rs#L892)

### P2. BMC loses unconstrained array values during trace replay

Initialize a one-bit-index, one-bit-element array to all zeros. Leave its next state unconstrained and use `A[0]` as the bad signal. Setting `A[0] = 1` at cycle 1 is a valid counterexample. BMC with depth 1 returns a contract error saying the simulation never triggered the bad signal.

The trace extractor reads the initial array but discards the array state in each subsequent frame. Preserve the per-cycle model values for arrays with unconstrained next state and use them during replay. [Trace extraction](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/rtl/verify.rs#L291)

## SMT-LIB and floating-point correctness

All four SMT-LIB queries below ran against the 0.32.42 CLI and Z3 4.15.4. The three Rust cases ran against the public API at the same revision.

### P1. A defined floating-point conversion becomes unconstrained

The following query returned `sat` in Bitwright and `unsat` in Z3. The operand is 3.5 in the five-bit format with two exponent bits and three significand bits. Rounding toward positive infinity gives the integer 4, which fits in eight bits. Bitwright tests for infinity after rounding in the source FP format. That intermediate overflows, and the importer substitutes an unconstrained value for the defined conversion. [Conversion guard](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/smtlib/import.rs#L2658)

```smt2
(assert (distinct ((_ fp.to_ubv 8) RTP (fp #b0 #b10 #b11)) #x04))
(check-sat)
```

### P1. A scoped array redeclaration can alias another live array

This query returned `unsat` in Bitwright and `sat` in Z3. The two live arrays have different names and can differ at any index. The earlier, popped declaration of `a` leaves its old sort in the Rust context. When the importer redeclares `a`, it tries the name `a!1` and accepts the already existing array because the sort matches. [Array redeclaration](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/smtlib/import.rs#L1352)

```smt2
(set-logic QF_ABV)
(declare-const a!1 (Array (_ BitVec 2) (_ BitVec 1)))
(push 1)
(declare-const a (Array (_ BitVec 1) (_ BitVec 1)))
(pop 1)
(declare-const a (Array (_ BitVec 2) (_ BitVec 1)))
(assert (distinct a a!1))
(check-sat)
```

### P1. An uninterpreted function result can capture a declared constant

This query returned `unsat` in Bitwright and `sat` in Z3. The constant `f!1` is independent of `f(#x00)`. The importer interns the first application of `f` under the string `f!1`, giving the constant and the application the same result node. [Function result allocation](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/smtlib/import.rs#L1241)

```smt2
(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))
(declare-const f!1 (_ BitVec 8))
(assert (distinct (f #x00) f!1))
(check-sat)
```

### P1. A user function can capture the unspecified result of a NaN conversion

This query returned `unsat` in Bitwright and `sat` in Z3. SMT-LIB permits the NaN conversion to return a different byte from the user function. Bitwright gives its internal function the same string name as the declared function, so the application cache reuses the result for the same NaN argument. [Internal function application](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/smtlib/import.rs#L2694)

```smt2
(declare-fun |!fp.to_ubv!rne!8.24!8| ((_ FloatingPoint 8 24)) (_ BitVec 8))
(assert (distinct (|!fp.to_ubv!rne!8.24!8| (_ NaN 8 24))
                  ((_ fp.to_ubv 8) RNE (_ NaN 8 24))))
(check-sat)
```

### P1. Backward propagation rejects a finite input whose rounded FP result is infinity

With `FpFormat::new(2, 3)`, create a symbolic `x` and `rnd = cx.fp(FpOp::RoundToIntegral(RoundingMode::Rtp), f, &[x])`. In a fresh `Assumptions` set, first constrain `rnd` to positive infinity, then constrain `x` to the five-bit encoding `0x0b` (3.5). `is_infeasible()` returns `true`. Direct evaluation of `f.round_to_integral(Rtp, 0x0b)` returns `0x0c`, exactly the required positive infinity. The inverse transfer computes the operand's lower bound as positive infinity minus one, excluding the finite witness. This case was reproduced through the Rust assumptions API. [Backward rounding transfer](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/facts/fp.rs#L1474)

### P2. Asymmetric FP8 quantization loses the integer zero point

Use `QuantScheme::asymmetric` with `F8_E4M3_IEEE`, unsigned eight-bit integers, a scale of 1, and round-to-nearest-even. With zero point 17, `quantize(0)` returns 16. The documented formula requires 17. With zero point 16, `dequantize(17)` returns floating-point zero, although the exact result 1 is representable (`0x38`). Both paths convert an integer to the low-precision FP format before applying the offset, at which point 17 has already rounded to 16. [Quantization](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/fp/ml.rs#L677) · [Dequantization](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/fp/ml.rs#L708)

### P2. The binary128 relative-error predicate rejects equality at its tolerance boundary

Call `fp::ml::within_rel_error` with `F128`, `SpecialPolicy::Strict`, expected value `0.5 + 2^-113`, actual value `expected / 4`, and tolerance `0.75`. All three inputs are exactly representable. The predicate returns `false` even though both sides of the documented inequality equal `0.75 × expected` exactly. For binary128 the implementation uses the source format for its intermediates. It rounds the difference upward and the tolerance product downward, separating two equal real values. [Working format selection](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/fp/ml.rs#L506) · [Directed product and comparison](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/fp/ml.rs#L542)

## Release checks

| Check | Result |
| --- | --- |
| 0.32.40 through 0.32.42 EA2 regression suite | All 9 tests passed, including constant XOR over an extract and 128-bit product and quotient extracts. |
| Next-wave features and regressions, domain improvements and bug regressions | All 30 tests passed. The unoptimized Windows test harness for the 512-bit lane case overflowed its default thread stack. Its suite passed with a 16 MiB test-thread stack. |
| Independent XOR and MBA checks on wide extracts | 4,590 comparisons passed across 102 source-width, result-width and offset combinations. Source widths were 65, 128, 257 and 512 bits. The expected low-word results were computed directly from the input limbs. |
| Feature-gate check | `cargo check --offline --locked -p bitwright --no-default-features --tests` passed. |
| Core library | 1,078 passed, 6 failed, 26 ignored. Five limb tests failed exact printed-form expectations. The knapsack test expected `Unknown` and received a valid counterexample. |
| Other default-member unit tests | All 85 passed across the reference evaluator, bindings, CLI and benchmark crates. |
| Default-member integration tests | 402 passed, 6 failed, 46 ignored. One failure reproduced the high-product inversion panic. One batch test received a correct constant where it expected `Unknown`. Three prover-budget tests obtained the expected verdict but credited a different proof stage. The Node trace used the equivalent built-in `core.bit_counts::ctz_bitrev` rule where the test expected the user rule. |
| Documentation tests | 136 passed and 1 failed. The deobfuscation example leaves a nested select in the result where the book expects the equivalent `trunc<8>(k) == 3`. |

The default workspace members had **1,701 passing, 13 failing, and 72 ignored tests** across unit, integration, and documentation runs. The 39 focused tests are included in those totals. The separate scalar comparisons are additional. CaDiCaL, the separate Python workspace and the ignored nightly suites were outside this run.

The five limb fixtures merit tracking as simplification regressions. Three retain carry logic that their expected expressions eliminate. Z3 confirmed equivalence for four actual/expected pairs. Splitting the fifth pair into 11-bit limbs gives the same 10-bit result algebraically. [Limb fixture](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/engine/pass/tests.rs#L7993) · [Knapsack test](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/bitwright/src/prove/tests/cases.rs#L241) · [Deobfuscation example](https://github.com/valeria-org/bitwright/blob/704c6971c0250a9251b29dccd4e8a53bcab0959d/book/src/deobfuscation.md#L421)
