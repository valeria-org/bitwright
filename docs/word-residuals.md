# Closing the 57 word-proof misses from 0.36.0

This report records the first follow-up. The [next comparison](word-variants.md)
uses its final solver as the baseline.

The [candidate](https://github.com/valeria-org/bitwright/commit/dad50dc3fac3d50acc2b1d070d3cffd42e13201d) decided all 345 additional queries in both modes. All 2,070 replies were timely and correct. This includes all 57 historical misses and every previous majority. The [release](https://github.com/valeria-org/bitwright/releases/tag/v0.36.0) is a separate build at `a6cef76`. Both binaries print 0.36.0.

## Same queries, four solvers

Each tool received the same [345 exported queries](../bitwright-bench/src/word_extensions.tsv), including 207 UNSAT and 138 SAT labels. Each mode used three repetitions, with a majority requiring two timely correct replies. For each query, the driver charges one second for a timeout or unknown, then takes the median of the three charges. The table sums these medians. A wrong answer fails the run. The totals include process startup for fresh queries and command exchange for persistent queries. A timeout restarts that solver. Later tools can therefore have different session histories. The cutoff is a scoring rule and elapsed wall time can exceed it.

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Bitwright 0.36.0 | 288/345 | 61.406 | 288/345 | 59.923 |
| Candidate | 345/345 | 2.144 | 345/345 | 1.067 |
| Z3 5.1.0 | 229/345 | 134.656 | 222/345 | 133.027 |
| Bitwuzla 0.9.1 | 221/345 | 138.317 | 222/345 | 135.639 |

The [fresh results](word-residuals-fresh.tsv) and [persistent results](word-residuals-persistent.tsv) record hits out of three and median nanoseconds. The candidate had 50 majorities unique to it in each mode. The release had 288 majorities in both columns with 287 in common. Its fresh set gained the 127-bit prefix case and lost `quadratic-even_target-64-unsat` relative to the original 288. The candidate retained both. On cases decided by all four tools, the candidate and release took 1.096 and 1.806 capped seconds fresh (211 questions), then 0.516 and 1.070 persistent (210 questions).

### The two persistent losses

| Query | 0.36.0 hits | Candidate hits | Candidate median | Z3 hits | Bitwuzla hits |
|---|---:|---:|---:|---:|---:|
| [Dense three-input SAT, W64](../bitwright-bench/src/word_extensions.tsv#L204) | 0/3 | 3/3 | 0.452 ms | 0/3 | 0/3 |
| [Prefix UNSAT, W127](../bitwright-bench/src/word_extensions.tsv#L215) | 1/3 | 3/3 | 0.806 ms | 0/3 | 0/3 |

For the first query, `x = z = 0` and `y = 0x048b5c9d89e00000` produce the two words 2⁶³ and 0, so exactly one equality holds. For the second, put `d = x ^ y`. The unshifted left side equals `7*(x & ~y) + 9*(y & ~x) + 2*(d & z)`. If d is nonzero, its first set bit occurs in exactly one of the first two terms, and the last term cannot cancel it. A shift left by 63 at width 127 retains just the low 64 input bits. Both zero tests therefore agree for every input.

### Original and bundled checks

An isolated rerun of the final candidate returned all 1,128 correct fresh and 1,128 correct persistent replies on the 376 original questions. The earlier interleaved comparison on [the initial build](https://github.com/valeria-org/bitwright/commit/4c5c9d51f13c20a1b0b7003faf907399586d4153), before the deadline and scheduling fixes, scored 376/376 in each mode for both Bitwright builds, 304 fresh and 298 persistent for Z3, and 317 and 312 for Bitwuzla. No isolated timings are mixed into a four-way comparison.

The following table covers the separate 18 bundled decision queries on the final candidate.

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Bitwright 0.36.0 | 18/18 | 0.841 | 18/18 | 0.461 |
| Candidate | 18/18 | 0.843 | 18/18 | 0.479 |
| Z3 5.1.0 | 6/18 | 13.136 | 6/18 | 14.064 |
| Bitwuzla 0.9.1 | 6/18 | 12.091 | 6/18 | 12.087 |

The final candidate answered all 108 bundled trials correctly. The initial candidate had 18 fresh and 17 persistent majorities. Its `predicate_variable_rotation` missed two one-second session deadlines. On a replay of the deciding round's exact predecessor sequence, the initial candidate retired 0.26% fewer user instructions than the release. The unchanged release improved from 2/3 to 3/3 on the rotation. The final candidate reached 3/3. The wall-only transcript cannot establish what caused the earlier timeout. Timings on this shared host vary substantially with scheduling.

## Cost outside the target set

Seven alternating pairs of native runs preserved all 376 output forms and verdicts (2,038 output nodes). The 23 bundled expressions, including five without a Boolean decision, kept their 1,144 output nodes. Median within-pair changes in retired user instructions were +0.159% for original simplification and −0.003% for proof, +0.091% for 23 bundled simplifications and +0.087% for 18 bundled proofs. The 5,208 paired shared-DAG observations preserved all output digests and sizes. Calls retaining intermediates cost 0.286% fewer instructions with Standard and 0.282% fewer with Linear + Compares.

For unrelated expressions we ran three alternating pairs per strategy on 2,752 controls, including 1,280 near misses. The proof subset has 375 cases including 183 near misses. The table reports median within-pair instruction changes. The counters cover context creation, parsing and simplification or proof, including construction of the proof goal. They exclude engine creation and output hashing.

| Strategy | All | Near misses |
|---|---:|---:|
| Standard | +0.125% | +0.051% |
| Compares | +0.061% | +0.024% |
| Compile | +0.076% | +0.078% |
| Deobfuscate | +0.044% | -0.010% |
| Proof | -0.003% | -0.018% |

The 2,752 controls do not cover the new 96- and 127-bit comparisons. On 16 SAT cases in the additional panel with names starting with `inclusion-early` or `inclusion-reverse` at those widths, summed fresh child-CPU medians rose from 90.604 to 98.862 ms (+9.11%). The initial build showed the same direction (+9.44%). This subset was identified after measurement.

### In-process term simplification

| Tool | Original nodes / 19,496 | Time (ms) | Bundled nodes / 8,238 | Time (ms) |
|---|---:|---:|---:|---:|
| 0.36.0 Deobfuscate | 7,096 | 281.44 | 981 | 1,266.34 |
| Candidate Deobfuscate | 7,096 | 282.33 | 981 | 1,272.63 |
| Z3 | 28,830 | 126.68 | 37,201 | 78.25 |
| Bitwuzla | 22,160 | 57.86 | 11,161 | 21.12 |

These 376 original and 23 bundled terms omit the target and guards. Each tool parses and simplifies with its context prepared. The driver reports the fastest of five calls, imports the fifth answer for DAG counting and checks it on 64 assignments. Times sum per-input medians over three repetitions. The original 376 rows contain 364 distinct term files by content. The node counts use imported expressions and differ from the native predicate measurements. Sample agreement is weaker than a proof.

## What changed

The [previous comparison](word-extensions.md) left 33 quadratic identities, two modular systems and 22 zero-set comparisons below the majority threshold. The two persistent losses are part of those 57. We kept the original inputs, labels, search limits and order generator.

- **Quadratic identities.** [The witness checker](../bitwright/src/engine/pass/compares/word/quadratic/identity.rs) reads the original polynomial in at most two common atoms. For a count sum it checks all six coefficients at the same remaining precision up to an odd multiplier, after dividing each polynomial by its own common power of two. Both trailing-zero counts must be full, including the zero sentinel, and their sum must fit. For affine roots it checks the substituted polynomial and the derivative or root separation at the observed precision. This covers 21 count products and seven root descriptions. Five other quadratics have no solution. After translation their values are either an odd multiple of a square or a homogeneous binary quadratic Q evaluated at shifted inputs. Here Q is odd on each pair with at least one odd coordinate. In either case every nonzero value has even valuation, which rules out the required residue.
- **Modular systems.** [Factor substitution](../bitwright/src/engine/pass/poly/eliminate/product.rs) replaces a pair of factors with its equal signed product and preserves multiplicity. Matching factors in a goal may be removed to prove a stronger statement. Premises are never divided by possibly even factors. The trial accepts up to 16 clauses and returns the original assertion and assumption indices. Ordinary polynomial search runs first unless a bounded check rules out a proof in its current representation. The searches share one eighth of remaining pass work, at most 512 units per invocation. Classification also costs CPU outside that counter.
- **Wide zero sets.** [The paired comparison](../bitwright/src/engine/pass/linear_mba/zero_set.rs) retains two limbs at widths 65 through 128 and aligns Boolean inputs by node identity. It reuses the five-atom bound. Standalone projection still stops at 64 bits. This accounts for 18 proofs.
- **Models.** [The coordinate probe](../bitwright/src/solve/coordinate.rs) samples the origin and one coordinate at a time for small comparisons of two equalities. An odd slope suggests a possible root. The SAT decision requires evaluating every original assertion in the slice with the complete assignment and checking its declared bits. In all four dense SAT cases, setting the inputs other than y to zero leaves two affine words with odd slopes whose roots differ only in the top bit. The probe uses remaining repair work and runs only when probing is enabled.

### What the checks establish

The [scoped CLI test](../bitwright-cli/tests/cli.rs) alternates 64-, 127- and 32-bit declarations and introduces a contradiction inside nested scopes. It checks status after each pop and SAT values after each inner pop. Separate replays reconstruct eight distinct live process histories covering all twelve occurrences of the two targets on the two earlier builds. The uninterrupted histories of a faster solver can differ because timeouts restart a process.

Targeted tests exercise high-bit counterexamples, narrow projections, insufficient fuel, signed decoys, original core indices, clock expiry and retry. A coordinate attempt that notices the clock has expired stops the check before generic sampling. The early-result helper in `Question::build` also checks an active deadline before publishing a proof or model. The CLI's optional cooperative deadline differs from the external wall limit used here. The timed commands do not request proof certificates. Tiny-width enumeration, counterexample evaluation and separate certificate tests add evidence for the rules. None of the scores estimates success on arbitrary SMT-LIB workloads.

## Remaining work

- Test an earlier contradiction check for translated quadratics before general simplification. Four of the five valuation cases hit at least one external deadline during separate constrained diagnostics.
- Six of 18 equivalent high-bit coefficient mutations stayed open under restricted replay. In these examples the normalized reference has the parity of x. Adding the top bit times x or xy vanishes for even x and leaves the value odd for odd x. A parity check could prove these identities.
- Dense products with several competing links sometimes need a better choice of substitutions. A separate trial counting the atoms required by mandatory rows recovered 12 generated chains, but its extra CPU cost still needs measurement. Keeping existing low-budget successes took priority over additional speculative substitutions.
- Wider paired comparisons, more than five independent atoms, truncated count encodings and systems of more than 16 assertions still rely on other solver paths.
- A separate debug-build limitation was reproduced on the released crate. A deeply nested selection in the demanded-bits walk can exhaust a small thread stack without optimization. The optimized builds passed the corresponding controls. A separate bounded or iterative traversal needs its own review.

## Additional validation

- All 53 UNSAT and four SAT residuals were decided with `--strict --no-quick --gates 1`, both with default conflicts and with `--conflicts 0`, under a 12-second outer safety limit. At one second on a busy core these diagnostic runs scored 56 and 55. They are separate from the default three-repetition comparison. Z3 and Bitwuzla accepted all four grounded SAT assignments.
- On 57 queries, 1,499 observed synthetic deadline expirations left no stored answers. The same solver succeeded on retry without the deadline. After 818 reduced-work misses and 57 deliberately starved calls, fresh default solvers in the same contexts recovered all answers. These are repeated checks on the same formulas.
- A separate 475-file stress set used one fresh call per input with strict mode, one main conflict, one quick conflict, a one-gate main limit, a 1,000 ms solver timeout and a four-second outer guard. The candidate decided 379 and the release 282. Three initial losses passed all three targeted repeats. The first-pass scores include those losses. These are designed variants, including multiple spellings of some claims, with no byte-identical overlap with the 345 measured files.

## Reproduction

Use the repository root, Bash, Rust 1.100.1, Python 3, Z3 5.1.0 and Bitwuzla 0.9.1 on PATH. The recorded Linux host used an Intel Core Ultra 7 265. Logical CPUs 8–11 ran four fresh workers and CPUs 12–15 ran four disjoint session partitions. The case and solver order are seeded with 0xB17. The commands below use the repository drivers. The recorded fresh workers each had a dedicated CPU. Here Linux schedules the four workers on the specified CPUs.

~~~bash
set -euo pipefail
export RUSTUP_TOOLCHAIN=1.100.1
out=$(mktemp -d)
mkdir -p "$out/base"
git archive v0.36.0 | tar -x -C "$out/base"
for tree in "$out/base" "$PWD"; do
  cargo build --locked --release --manifest-path "$tree/Cargo.toml" \
      --target-dir "$tree/target" -p bitwright-cli -p bitwright-bench --bins
done
old="$out/base/target/release/bitwright"
new="$PWD/target/release/bitwright"
extra="$out/extra"
cargo run --locked --release --target-dir "$PWD/target" \
    -p bitwright-bench --example word_extensions -- "$extra"
cp "$extra/manifest.tsv" "$out/"
args=("$extra/inputs" "$out/manifest.tsv" --baseline "$old" --bitwright "$new" --timeout-ms 1000 --runs 3)
taskset -c 8-11 python3 -B compare/word_predicates.py "${args[@]}" --jobs 4 > "$out/cli.tsv"
python3 -B compare/word_extensions_report.py "$out" --tsv "$out/fresh.tsv"
pids=()
for i in 0 1 2 3; do
  taskset -c "$((12+i))" python3 -B compare/word_predicates_persistent.py \
    "${args[@]}" --shard "$i" 4 > "$out/session-$i.tsv" &
  pids+=("$!")
done
for pid in "${pids[@]}"; do wait "$pid"; done
awk 'NR==1 || FNR>1' "$out"/session-{0..3}.tsv > "$out/persistent.tsv"
python3 -B compare/word_extensions_report.py "$out" --persistent --tsv "$out/sessions.tsv"
~~~

To reproduce the original, bundled, control, batch and term runs, follow [the comparison procedure](word-predicates.md#reproduce-the-comparison) using `v0.36.0` as the base and skipping copies of drivers already present. The original modes ran on cores 3 and 4 and the bundled modes on cores 5 and 6. Linux performance counters are needed for instruction measurements. For the [historical residuals](word-extensions-results.tsv), select the original `bitwright_hits < 2` rows by name. Counts in the new tables use the same labels and one-second charges.
