# Word proofs and shared outputs after 0.35.0

This comparison uses [the implementation](https://github.com/valeria-org/bitwright/commit/da04ddf7c2000c19eac96b61b5c1c6c824293535) against [0.35.0](https://github.com/valeria-org/bitwright/releases/tag/v0.35.0). Both builds use the release profile and the same dependency lock. These are selected fixed-width questions. The results describe these inputs and budgets.

## Solver decisions

All tools received the same exported formulas, with no external simplification pass or fixed witness. Bitwright ran `solve` on files and `solve -` in persistent sessions. Neither requested certificates. The wall limit was one second per query. A decision needs at least two timely correct answers in three repetitions. Time is the sum of the per-query medians, with each timeout or unknown charged one second. A wrong answer fails the run. The drivers shuffle the cases and tool order with a fixed seed.

**Original 376 questions**

| Solver | Fresh decisions | Capped seconds | Persistent decisions | Capped seconds |
|---|---:|---:|---:|---:|
| Bitwright 0.35.0 | 375/376 | 7.645 | 375/376 | 4.419 |
| Candidate | 376/376 | 5.805 | 376/376 | 3.522 |
| Z3 5.1.0 | 297/376 | 112.775 | 289/376 | 109.836 |
| Bitwuzla 0.9.1 | 313/376 | 79.333 | 306/376 | 84.905 |

The [per-query results](word-extensions-original.tsv) show one gain. At 64 bits, `ctz(x*y)` equals `min(ctz(x)+ctz(y),64)` under modular multiplication. The candidate returned UNSAT on the disequality in all six trials. Median wall times were 4.055 ms fresh and 1.069 ms persistent. The previous version timed out six times.

The candidate answered **1,127 of 1,128** fresh trials and **all 1,128** persistent trials in time. One fresh run of `triangular_mask-64-unsat` timed out. On the 375 questions both Bitwright builds decided, fresh time fell from 6.645 to 5.801 seconds and persistent time rose from 3.419 to 3.521 seconds. On the 48 original near misses, both builds answered every trial in time.

Fresh processes include startup, parsing, solving, output and exit. Persistent sessions include the pipe exchange, parsing, push, check and pop. They exclude startup and warm-up. A timeout restarts that tool. Both modes ran on a shared Linux host with an Intel Core Ultra 7 265 and Rust 1.100.1. The fresh and persistent drivers used separate logical cores, 3 and 4. Scheduling can change individual timeouts and capped totals. We interleaved all four tools for these results after preliminary separate passes experienced different host load.

**Additional 345 questions**

The [input table](../bitwright-bench/src/word_extensions.tsv) adds a separate workload. It exercises three algebraic methods on both old and new examples. Timings use fresh processes with four concurrent cases on logical cores 8–11. The four tools run sequentially within each case. The [per-query results](word-extensions-results.tsv) give timely hits out of three and capped median times.

| Solver | Quadratics / 81 | Modular systems / 40 | Zero sets / 224 | Decided / 345 | Capped seconds |
|---|---:|---:|---:|---:|---:|
| Bitwright 0.35.0 | 30 | 20 | 192 | 242 | 112.064 |
| Candidate | 48 | 38 | 202 | **288** | **63.484** |
| Z3 5.1.0 | 28 | 10 | 185 | 223 | 146.016 |
| Bitwuzla 0.9.1 | 28 | 12 | 175 | 215 | 145.078 |

The candidate retained all 242 prior majority decisions. Of the 288 that met the threshold, 285 were answered in all three trials. The 57 below the threshold include 33 quadratic identities, two modular systems and 22 zero-set rows. The systems include 30 valid 64-bit implications and ten invalid 8-bit ones. The zero-set panel includes 128 directed implications, 88 equivalences and eight complement checks. Reverse directions and different spellings count as separate questions. Some have the same mathematical counterexamples. These counts measure coverage of this test matrix. They give no estimate of frequency in applications.

Of the 46 fresh-process additions over 0.35.0, 41 were unique to the candidate among all four solvers. Z3 answered six questions that the candidate missed. All six were zero-set comparisons at 96 or 127 bits. No tool reached a fresh-process majority on the other 51 cases.

The [persistent results](word-extensions-persistent.tsv) use four independent sets of sessions over disjoint subsets of the same queries. Each process receives a sequence of scoped questions until a timeout, restart or the end of the repetition.

| Solver | Quadratics / 81 | Modular systems / 40 | Zero sets / 224 | Decided / 345 | Capped seconds |
|---|---:|---:|---:|---:|---:|
| Bitwright 0.35.0 | 30 | 21 | 194 | 245 | 106.035 |
| Candidate | 48 | 38 | 202 | **288** | **59.763** |
| Z3 5.1.0 | 28 | 10 | 191 | 229 | 128.280 |
| Bitwuzla 0.9.1 | 28 | 12 | 182 | 222 | 134.116 |

The candidate decided the same 288 questions in both modes. Within persistent sessions it gained 45 and lost two relative to 0.35.0. On `inclusion-dense3-64-sat` the candidate answered zero of three in time. On `inclusion-prefix-127-unsat` it answered one of three. The previous version answered two of three on each. A tool that times out can have a different process history on later questions.

**Bundled obfuscated expressions**

| Solver | Fresh decisions | Capped seconds | Persistent decisions | Capped seconds |
|---|---:|---:|---:|---:|
| Bitwright 0.35.0 | 18/18 | 0.840 | 18/18 | 0.744 |
| Candidate | 18/18 | 0.739 | 18/18 | 0.618 |
| Z3 5.1.0 | 6/18 | 12.886 | 5/18 | 14.238 |
| Bitwuzla 0.9.1 | 6/18 | 12.073 | 6/18 | 12.086 |

The [bundled results](word-extensions-bundled.tsv) include 18 decision queries. Both Bitwright builds answered all 108 trials across modes. Most of the time difference came from `predicate_variable_rotation`. Each child process in this panel had a 4 GiB address-space limit.

All 23 native output expressions and termination statuses matched 0.35.0. Both versions reduced 8,150 native nodes to 1,144. Seventeen simplifications completed. Three stopped at the MBA limit and three at the pass-work limit. The separate proof calls established 13 predicates and refuted five. The five remaining expressions are word-valued and have no decision label.

## Shared output costs

Each of seven paired runs alternated which build ran first. For each configuration, the driver measured an initial request and an identical repeat in each of three fresh contexts. Half the configurations with retained intermediates preheated individual predicates before measurement. Each number below is a median of within-pair changes in **retired userspace instructions**, after summing per-configuration medians. The [driver](../bitwright-bench/src/word_batches.rs) times only `Engine::run`.

| Strategy | Retained, first | Retained, repeat | Retained, both | Independent multi-root misses, both | Single roots |
|---|---:|---:|---:|---:|---:|
| Standard | −49.17% | −71.39% | **−58.50%** | −51.36% | +0.55% |
| Linear + Compares | −59.87% | −93.80% | **−74.34%** | −21.80% | +1.74% |

All 5,208 matched pairs of calls retained their ordered output digests and sizes. The Standard retained total fell from 2,040.11 million instructions to 846.00 million. Linear + Compares fell from 537.48 million to 137.92 million. Both are below the [separately measured 0.34.5 totals](word-predicates.md#shared-outputs-and-cache-reuse) of 1,046.22 and 151.82 million. Standard retained thread CPU fell 54.32% and Linear + Compares fell 71.55% relative to 0.35.0.

Some individual regressions remain. The first call on 24 preheated linear predicates with the operands retained still takes 4.77 million instructions under Linear + Compares. The corresponding historical 0.34.5 result was 0.125 million, when final phase results served all 48 inputs with zero visits. Repeated independent misses under Linear + Compares used 1.52% more instructions than 0.35.0. Whole-batch reuse is deliberately conservative. It accounts for 6 of 42 retained Standard repeats and 36 of 42 Linear + Compares repeats by the zero-work counter signature.

A separate holdout used 570 calls per binary per pair on rotations, overlapping windows, views, sparse fields and mixed consumers at 31, 64 and 129 bits. The two builds agreed on all output digests and sizes. Across three pairs, total instructions fell 32.16% for Standard and 7.38% for Linear + Compares. In the latter profile, repeats, reordering and replacement of one slot cost 1.5–2.4% more.

## Nonmatches and simplification

The [control generator](../compare/examples/word_controls.rs) supplies 2,752 rows per simplification strategy (2,746 distinct width and expression pairs), including 1,280 near misses. A filtered subset of 375 rows also exercised the prover. No result or stopping condition changed. The [control results](word-extensions-controls.tsv) show median paired instruction changes across three runs. The p99 column is the 99th percentile of the per-input median percentage changes.

| Mode | All | Near misses | Near-miss p99 |
|---|---:|---:|---:|
| Standard | −0.130% | −1.563% | +0.177% |
| Compile | −0.592% | −2.123% | −0.107% |
| Deobfuscate | −0.144% | −0.128% | +1.008% |
| Compares only | −1.715% | −2.041% | +1.556% |
| Proof | −0.624% | −0.052% | +1.380% |

The proof sample includes 183 near misses. Both versions refuted 370 zero claims and left five unknown. Deobfuscate reached the MBA limit on 78 rows and the pass-work limit on six in each build. Independent nonmatches are distinct from the original 48 near misses in the solver comparison.

Native measurements use seven alternating pairs and include fresh contexts and parsing. Both versions decided all 376 original native questions and returned the same forms, totaling 2,038 nodes. Native simplification instructions fell 0.74% and proof instructions rose 0.79%. On the 23 bundled expressions, simplification instructions rose 0.24% and proof instructions rose 0.40%. The native proof input is the original question in a separate context.

| Term simplifier | Original nodes out of 19,496 | Time (ms) | Bundled nodes out of 8,238 | Time (ms) |
|---|---:|---:|---:|---:|
| 0.35.0 Deobfuscate | 7,096 | 263.73 | 981 | 1,243.85 |
| Candidate Deobfuscate | 7,096 | 275.42 | 981 | 1,071.70 |
| Candidate Standard | 7,180 | 149.75 | — | — |
| Candidate Linear, Shuffle, Compares (one round) | 7,400 | 72.09 | — | — |
| Z3 | 28,830 | 118.36 | 37,201 | 61.53 |
| Bitwuzla | 22,160 | 55.85 | 11,161 | 17.74 |

Bare terms omit the guards and the target. Each tool parses and simplifies the same term with a context already created. Each trial records the fastest of five wall times and uses the fifth result for size and a check on 64 assignments. Times above sum the per-input medians of three trials. The external tools' figures come from the candidate Deobfuscate trials. The driver imports each result into Bitwright for node counts and does not report completion status. These imported DAGs differ from the native ones.

## Proof conditions and limits

- **[Count recovery](../bitwright/src/prove/word/counts.rs).** A path in the selector tree restricts the rank of the first set bit to an interval. Each branch must partition that interval on the same word within a scan. Separate scans may use distinct words. Leaves must give the exact rank and the all-zero path must return the actual scanned length. This preserves clipped windows, leading versus trailing counts and narrow result widths. The trial checks both sides before emitting any expression. It accepts only complete, unconditional constant answers, charges the caller and falls back on a miss. A SAT answer still requires a model. Selectors inside a native count's payload do not themselves trigger recovery.
- **[Shared DAGs](../bitwright/src/engine/pass/siblings.rs).** Update counts for entering and departing output graphs, including alias multiplicities. Reuse complete reachability for view selection only within the prior traversal cap. A witness for nonconstancy permits skipping constant-only tests on certain rejected quadratics. For the supported form at two or more observed bits, the low views must preserve 0 and 2 modulo four on distinct free symbols. With an odd linear coefficient, inputs (0,0) give equal results and (2,0) give a difference of two modulo four. Sharing-sensitive rewrites stay provisional. The [whole-batch cache](../bitwright/src/engine/batch.rs) requires the identical ordered request and rejects a run that learned a new nonidentity Local, Linear or Casts alias. [Memoization rules](design.md#66-memo) cover changed proof policies.
- **[Directed zero sets](../bitwright/src/engine/pass/linear_mba/zero_set.rs).** For uniform linear mixed Boolean-arithmetic differences, remove each common power of two. If the premise has at least as many significant columns as the conclusion, compare the two corner tables only at the conclusion's precision. If no odd premise row can occur in these columns, the conclusion need only vanish on the even premise rows. Otherwise an odd pivot gives the modular slope check. Correlated cut expressions are safe for positive proofs. An abstract failure cannot refute the actual goal. The reader uses at most five cut atoms at widths 2–64.
- **[Affine quadratics](../bitwright/src/engine/pass/compares/word/quadratic.rs).** Divide out common factors of two while reducing the modulus. At two or more remaining bits, require an even `xy` coefficient and an odd linear coefficient after choosing the pivot `x`. Lift a root `t` of `F(t,0)=0` and seek an affine root `x = t + s*y`. A residual `A*y²+B*y` vanishes identically modulo a power of two exactly when `A+B=0` and `2*A=0`. This permits a top-bit slope correction. An odd leading coefficient can produce two branches of opposite parity. Only a unit slope permits swapping the sides. For example, `12*x*x+10*x == 12*y*y+10*y` over 64 bits means equality of the low 63 bits.
- **[Modular elimination](../bitwright/src/engine/pass/poly/eliminate.rs).** To rule out disequality or strict signed or unsigned order, reduce the tested difference using up to eight same-width equality premises. Every scaling of the remaining difference must be odd. In particular, `2*x=2*y` never licenses cancellation of 2 in a full-width equality. The original source indices identify the core. The trial retains its 512-unit cap and 16-clause input bound. In the additional workload, `chain_9` exceeded the supported chain and `negative_pivot` used a negated expression the reader treated as opaque.

Certificate requests keep the original circuit path. A separate check replayed 106 scoped four-bit quotient and remainder proofs through DRUP and LRAT on that path. The algebraic shortcuts themselves do not provide independent proof traces. On actual simplifier outputs, at least one external solver proved 150 of 220 original rewrites and 5 of 21 bundled rewrites within one second. Both tools timed out on the others. Neither found a counterexample. All 1,192 original and bundled exports matched the earlier release byte for byte. The previous [additional validation](word-predicates.md#validation-boundaries) therefore applies to the same expressions.

Separate algebraic and finite-state checkers verified the exported equivalence on those 70 original rewrite rows (67 byte-distinct files). They depend on restricted parsers and mathematical identities for those forms. For the other 16 bundled rewrites, 161,792 evaluations satisfying the input guards showed no difference. Finite sampling cannot establish general equivalence.

In separate model requests, Bitwright supplied complete assignments for all 327 SAT questions it decided by majority in fresh processes. These include 188 original, 134 additional and five bundled questions. We requested the original 188 models again in the other CLI mode. Both external solvers accepted all 515 assignments after substituting them into the original assertions. These checks used a separate five-second limit per call and do not affect the timed scores.

The 154 UNSAT decisions on the additional panel also passed independent algebraic checks on the exported formulas. The checks used coefficient and valuation identities on 48 quadratics, polynomial combinations of premises on 28 modular systems, and scalar congruences or complementary one-bit tests on 78 zero-set claims. These checks validate specific inputs and rely on the arithmetic of the checkers.

## Follow-up candidates

- **Wider zero sets.** Eighteen of the 22 remaining zero-set cases are valid claims at 96 or 127 bits. A wider corner-table implementation would need explicit work charges and validation at the precision boundary. Four false claims need concrete models. A one-coordinate modular root gives a candidate witness to verify against the complete inputs.
- **Quadratic products.** In 21 of the 33 remaining quadratic questions, the other side of the equivalence already gives the proposed factors as arguments of trailing-zero counts. Check the six coefficients of the product modulo the reduced width up to an odd unit. For a product of zero the sum of trailing-zero counts must be at least that width. For a product equal to the top bit it must be exactly one less. Verify the count widths, zero behavior and absence of overflow in the sum.
- **Rotation guards.** A variable rotation can agree with another count expression on the residues allowed by a guard. A future pass could compare all low count residues when the width is a power of two and each intervening operation preserves low bits. Measure the cost on unrelated selectors before enabling it.
- **Sharing.** Check high, sparse node IDs in a reused context. The ordered cache payload is at most 4,096 bytes of pairs, but alias counts in scratch storage can become dense independently of that bound.

These proposals do not contribute to any of the scores above.

## Reproduce

Use the repository root, Bash, Rust 1.100.1, the `v0.35.0` tag, Python 3, Z3 5.1.0 and Bitwuzla 0.9.1 on PATH. The solver comparison uses the [existing drivers](../compare/word_predicates.py). The commands below run the original and additional questions. For the full comparison including bundled inputs, native and term runs, controls and batch measurements, use the [0.35.0 procedure](word-predicates.md#reproduce-the-comparison) in a separate output directory. In that procedure substitute `v0.35.0` for `v0.34.5` and omit the three `cp` commands. Both revisions already contain the drivers. Choose available cores for affinity. Hardware instruction counts need Linux performance counter access.

~~~bash
set -euo pipefail
out=$(mktemp -d)
mkdir -p "$out/base"
git archive v0.35.0 | tar -x -C "$out/base"
for tree in "$out/base" "$PWD"; do
  cargo build --locked --release --manifest-path "$tree/Cargo.toml" \
      --target-dir "$tree/target" -p bitwright-cli -p bitwright-bench --bins
done
old="$out/base/target/release/bitwright"
new="$PWD/target/release/bitwright"
args=(--baseline "$old" --bitwright "$new" --timeout-ms 1000 --runs 3)
target/release/bitwright-bench --word-predicates "$out/inputs" >"$out/native.tsv"
python3 compare/word_predicates.py "$out/inputs" "$out/native.tsv" "${args[@]}" >"$out/cli.tsv"
python3 compare/word_predicates_persistent.py "$out/inputs" "$out/native.tsv" "${args[@]}" >"$out/persistent.tsv"
cargo run --locked --release --target-dir "$PWD/target" -p bitwright-bench --example word_extensions -- "$out/extra"
python3 compare/word_predicates.py "$out/extra/inputs" "$out/extra/manifest.tsv" \
    "${args[@]}" --jobs 4 >"$out/extra/cli.tsv"
python3 compare/word_extensions_report.py "$out/extra" --tsv "$out/extra/results.tsv"
~~~

The additional persistent run split the same manifest into four disjoint sets with 87, 86, 86 and 86 questions. Each set has independent solver processes and session histories. The driver shuffles once using seed `0xB17` before assigning every fourth question to a set. It then uses the original three-repeat protocol within each set. The following commands reproduce that split.

~~~bash
pids=()
for i in {0..3}; do
  taskset -c "$((8+i))" python3 compare/word_predicates_persistent.py \
      "$out/extra/inputs" "$out/extra/manifest.tsv" "${args[@]}" \
      --shard "$i" 4 >"$out/extra/log-$i.tsv" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
awk 'NR == 1 || FNR > 1' "$out/extra"/log-{0..3}.tsv >"$out/extra/persistent.tsv"
python3 compare/word_extensions_report.py "$out/extra" --persistent \
    --tsv "$out/extra/persistent-results.tsv"
~~~

The [supplemental exporter](../bitwright-bench/examples/word_extensions.rs) compares each quadratic source and proposed target, asserts the negation of each Boolean claim, and exports each modular premise and its contradictory goal as separate assertions. The labels come from the fixtures. They are never appended to the queries. The [report reader](../compare/word_extensions_report.py) checks for missing or duplicate trials, wrong verdicts, malformed rows and inconsistent time charges.
