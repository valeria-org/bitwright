# Word predicates in Bitwright 0.35.0

Bitwright 0.35.0 decided **376 of 376** native queries at the same work
limits as 0.34.5, which decided 319. It proved 188 valid identities and
refuted 188 false conjectures. All 319 earlier decisions were retained.
Proof used **65.8% fewer instructions** and simplification used **15.8%
fewer**. The principal cost increase was in [batches that keep intermediate
results alive](#shared-outputs-and-cache-reuse).

This is a targeted bit-vector workload. The [fixture](../bitwright-bench/src/word_predicates.tsv)
pairs each of 47 identities with a related false conjecture at 8, 16, 32
and 64 bits. The first 42 templates are from the original audit. Five
supplementary templates vary spellings or guards. The [per-query data](word-predicate-results.tsv)
give both versions' simplified expressions, node counts and decisions,
plus native instruction and thread CPU medians, three-trial hit counts
and capped median times for each solver.
The [design](design.md#82-word-level-predicates) and [derivations](word-predicate-research.md)
explain the conditions on each reduction.

## What changed

The simplifier sees only the left-hand expression. The prover receives the
original equality in a separate context. A third check asks whether the
returned expression can differ from its input, even on rows with a false
conjecture. Thus a good simplification need not match a particular spelling
of the target, and proof timing includes the work of finding a reduction.

| Valid queries | Cases | Proved in 0.34.5 | Proved in 0.35.0 | Simplified nodes in 0.34.5 | Simplified nodes in 0.35.0 |
|---|---:|---:|---:|---:|---:|
| Quotient and remainder | 8 | 0 | 8 | 80 | 24 |
| Quadratic equality | 8 | 1 | 8 | 68 | 64 |
| Full population counts | 12 | 7 | 12 | 75 | 36 |
| Odd XOR of rotations | 4 | 2 | 4 | 28 | 12 |
| Homogeneous zero tests | 12 | 11 | 12 | 100 | 80 |
| Original five families | 44 | 21 | 44 | 351 | 216 |
| Supplementary cases | 20 | 7 | 20 | 196 | 84 |
| **All targeted identities** | **64** | **28** | **64** | **547** | **300** |

Of 376 simplifications, **118 returned smaller DAGs** than 0.34.5 and
four changed spelling at equal size. None grew. Total size fell from
2,511 to 2,038 nodes for 2,916 input nodes. Exact target matches rose
from 42 to 116. An exact match compares canonical expressions in one
context. Size includes symbols and constants and counts each reachable
node once per result.

The 57 new decisions comprise 36 more targeted identities, three
refutations and 18 identities beyond the initial five families. The
last 18 cover trailing zeros after translation or multiplication (3),
count parity (2), squared differences (3), division bounds and nested
operations (8), a mask on a rotation (1) and order across overflow (1).
The original 288 controls now include real matches. Of those rows, 239
kept both expression and verdict. All 48 original near misses are in
that unchanged set.

At 64 bits, `x*x + y*y + z*z == 0` becomes a zero test on the low 32
bits of `x | y | z`. The table need only rule out a primitive zero mod 4.
Changing the coefficient of a square to 3 can invalidate the reduction.
For example, `x*x + 3*y*y` vanishes at x = y = 2³¹, although their low
32 bits are nonzero. Sparse inputs help find these counterexamples. A
sample is only a candidate model and is checked against the original goal.

The audit also exposed an existing MBA error on scaled products. When a
factoring attempt failed, the old code could keep the scale in the product
and apply it again to the coefficient. At 64 bits, setting x = y = 1 and
z = q = 0 makes `((x<<63)*y) + ((z<<63)*q) == 0` false. The revised pass
commits the changed scale only after the group is successfully replaced.

## Native work and overhead

Seven alternating pairs of release builds ran on one logical performance
core of an Intel Core Ultra 7 265 with Rust 1.100.1 on Linux. We used
the same driver with the 0.34.5 library (`b630ade`) and the 0.35.0 library
(`1b70144`). Later report changes leave the library and CLI unchanged.
Each percentage is the median change across the seven pairs in the sum of
retired userspace instructions. The range covers all seven simplification
measurements. The absolute totals below are separate medians.

| Group | Cases | Simplification | Range | Proof |
|---|---:|---:|---:|---:|
| Targeted identities | 64 | −18.006% | −18.012% to −17.951% | −99.884% |
| Near misses | 48 | −0.014% | −0.112% to +0.071% | +0.312% |
| Other original controls | 240 | −16.918% | −17.040% to −16.888% | −55.346% |
| Refutable variants of targeted identities | 24 | −1.819% | −1.946% to −1.642% | −45.582% |
| **All cases** | **376** | **−15.814%** | **−15.910% to −15.786%** | **−65.802%** |

| Native operation | Instructions, millions, 0.34.5 → 0.35.0 | Thread CPU, ms, 0.34.5 → 0.35.0 |
|---|---:|---:|
| Simplify 64 targets | 198.35 → 162.65 | 28.44 → 22.23 |
| Prove 64 targets | 16,055.96 → 18.65 | 2,014.48 → 3.75 |
| Simplify all 376 | 1,120.48 → 943.01 | 155.22 → 120.77 |
| Decide all 376 | 38,827.86 → 13,278.75 | 4,594.98 → 1,477.93 |

The native prover has work limits. The following process comparison uses
wall-clock limits, the CLIs' own defaults and a portable encoding. CPU
and elapsed times vary on the shared host. Instruction counts are useful
for comparing like-for-like builds of Bitwright.

## End-to-end SMT-LIB decisions

Each solver received the same QF_BV files. A satisfiable query refutes
the conjecture. Unsatisfiability proves it. A majority of three correct
answers counts as a decision. A wrong answer fails the run. The drivers
charge one second for a timeout or unknown and sum the median charge for
each query. The common column sums just the queries decided by all four
tools in that mode. The capped totals include the cost of unresolved
queries, so they cannot be interpreted as speed ratios on solved cases.

| Solver | Fresh decisions | Capped s | Common s | Persistent decisions | Capped s | Common s |
|---|---:|---:|---:|---:|---:|---:|
| Bitwright 0.34.5 | 339/376 | 46.735 | 6.828 | 338/376 | 45.432 | 4.240 |
| Bitwright 0.35.0 | 375/376 | 5.521 | 2.519 | 375/376 | 3.368 | 1.381 |
| Z3 5.1.0 | 302/376 | 102.992 | 28.156 | 297/376 | 101.599 | 21.074 |
| Bitwuzla 0.9.1 | 317/376 | 73.934 | 11.719 | 311/376 | 78.553 | 10.100 |

All four solvers decided 300 cases in common with fresh processes
and 294 in persistent sessions. The common columns use those
respective sets.

On the 64 targeted identities, Bitwright 0.35.0 answered all 192 trials
in each mode. The table gives decisions and capped seconds by subset.
On the 48 near misses Bitwright's elapsed total increased 13.6% with
fresh processes and decreased 1.6% in persistent sessions.

| Solver | Targets fresh | Targets persistent | Near misses fresh | Near misses persistent |
|---|---:|---:|---:|---:|
| Bitwright 0.34.5 | 39/64 in 28.965 | 38/64 in 28.950 | 48/48 in 0.304 | 48/48 in 0.162 |
| Bitwright 0.35.0 | 64/64 in 0.206 | 64/64 in 0.034 | 48/48 in 0.345 | 48/48 in 0.159 |
| Z3 5.1.0 | 35/64 in 34.339 | 33/64 in 36.291 | 44/48 in 9.134 | 42/48 in 9.127 |
| Bitwuzla 0.9.1 | 38/64 in 31.247 | 34/64 in 34.251 | 48/48 in 1.297 | 48/48 in 1.337 |

Fresh processes include startup, parsing, solving, output and exit.
Persistent sessions exclude startup and warm-up. They include pipe I/O,
parsing, a push/pop scope and solving. After a timeout the driver starts
a new process. Both drivers use the same seeded case order. With the
baseline enabled, their within-case tool orders differ. No solver
returned an incorrect decision.

Bitwright 0.35.0 timed out on five of 1,128 fresh trials and six of
1,128 persistent trials. Only `ctz_product-64-unsat` missed a majority
in either mode. It hit the one-second cap in all six trials.
Portable SMT-LIB expands the three trailing-zero
operators in `ctz_product-64` into 192 extracts and 193 selects. Its
disequality grows from 11 native nodes to 456 imported nodes, with
1,420 unfolded occurrences. The native shortcut needs the trailing-zero
operators. An independent run with a five-second CPU limit on the same
file returned unsatisfiable in 1.674 seconds of wall time. This result is
excluded from the one-second totals.

## Simplification without the target

The [native comparison harness](../compare/src/bin/versus-smt.rs) sent
only the left-hand term to each tool's simplifier. It measured parsing
and simplification with fresh contexts. Context creation, formatting
and re-import are outside the timer. Each entry sums the per-term
median of three runs. Each run keeps the fastest of five times and
checks the fifth result at 64 inputs. For both external tools we use
the trials paired with the new Deobfuscate build. Re-import
uses Bitwright's canonical DAG representation. There are 19,496 imported
nodes across all inputs and 3,508 across the 64 targets. For example,
the 64-bit product's trailing-zero term expands from 4 native nodes to
196 imported nodes.

| Simplifier | Smaller, all 376 | Output nodes | Time, ms | Smaller, 64 targets | Target nodes | Target time, ms |
|---|---:|---:|---:|---:|---:|---:|
| 0.34.5 Deobfuscate | 178 | 7,504 | 317.03 | 36 | 552 | 26.13 |
| 0.35.0 Deobfuscate | 230 | 7,096 | 278.92 | 60 | 300 | 20.59 |
| 0.35.0 Standard | 212 | 7,180 | 136.39 | 60 | 300 | 9.48 |
| 0.35.0 one round | 184 | 7,400 | 70.74 | 60 | 300 | 4.21 |
| Z3 5.1.0 | 8 | 28,830 | 125.64 | 0 | 5,836 | 22.32 |
| Bitwuzla 0.9.1 | 16 | 22,160 | 58.11 | 4 | 4,532 | 10.54 |

The one-round strategy runs Linear, Shuffle and Compares on every
term. It isolates the work of the word passes. Deobfuscate invokes the
MBA service and produces the smallest cumulative output here. Z3 and
Bitwuzla simplified the full set faster than Deobfuscate while returning
larger DAGs. The 64-point checks cannot prove the rewrite.

## Bundled obfuscated expressions

The [23 expressions](../bitwright/tests/questions/obfuscated/) include
18 labeled predicates and five words. All [simplified forms](word-corpus-results.tsv)
and all verdicts were unchanged between releases. On both versions,
8,150 native nodes became 1,144. Seventeen calls completed and six
returned partial results, three at the MBA limit and three at the
pass-work limit. The separate native proof calls proved 13 predicates
and refuted five. Over seven pairs, simplification instructions changed
by +0.050% and proof instructions by +0.006%. Median total thread CPU
times were 953.1 → 954.7 ms and 428.3 → 435.0 ms.

| Solver | Fresh decisions | Fresh capped seconds | Persistent decisions | Persistent capped seconds |
|---|---:|---:|---:|---:|
| Bitwright 0.34.5 | 18/18 | 1.128 | 18/18 | 0.766 |
| Bitwright 0.35.0 | 18/18 | 1.137 | 18/18 | 0.919 |
| Z3 5.1.0 | 6/18 | 14.031 | 4/18 | 15.366 |
| Bitwuzla 0.9.1 | 6/18 | 12.122 | 6/18 | 12.218 |

These decision runs include guards and use a 4 GiB address-space limit
per process. Both Bitwright releases answered all 54
fresh trials and timed out once each on `predicate_variable_rotation` in
persistent sessions. The new build's capped total increased by 0.8% fresh
and 19.9% persistent. Four persistent cases account for most of the latter
increase. They are masked sum, variable rotation, masked terms and
selected sum. The small sample and variable timings limit inference.

For simplification of the 23 bare terms, guards were omitted. The 8,238
imported nodes fell to 981 with either Bitwright release. Deobfuscate
took 1,260.5 ms in 0.34.5 and 1,289.9 ms in 0.35.0. Z3 took 77.4 ms
and returned 37,201 nodes. Bitwuzla took 21.0 ms and returned 11,161.
These are the sums of per-term medians under the same best-of-five
protocol as the synthetic terms.

## Controls and shared expressions

### Additional controls

The [generator](../compare/examples/word_controls.rs) produces 2,752
expressions, including random DAGs, linear and nonlinear MBA terms,
ordinary comparisons, mixed operations and 1,280 near misses across the
five original families. Each arm ran in a fresh process for each strategy
in three alternating pairs. Each case got a fresh context. The proof
sample asks whether an input equals zero, including the first use of its
own simplification engines. The proof driver selects every seventh ID
except the largest random DAG group.

| Strategy | Instruction change, all | Unchanged subset | Near misses | Near-miss p99 | Thread CPU change, all |
|---|---:|---:|---:|---:|---:|
| Standard | +0.265% | +0.230% | +0.856% | +2.537% | +1.183% |
| Compile | +0.419% | +0.422% | +0.990% | +3.235% | +1.729% |
| Deobfuscate | +0.141% | +0.009% | +0.020% | +0.486% | +1.280% |
| Compares only, one round | +2.290% | +1.207% | +1.541% | +13.378% | +4.214% |
| Proof, 375 cases | −0.430% | −0.430% | +0.027% | +0.685% | +3.556% |

The [control results](word-controls-results.tsv) include paired ranges
and per-family breakdowns. We retained all 2,752 rows (2,746 distinct
width/input pairs). The unchanged subset contains 2,745 rows with the same
status and output digest in every strategy. All 1,280 near misses
retained both. The p99 column uses per-case median instruction changes.
The proof subset includes 183 near misses. Both versions refuted 370
of the 375 zero claims and left five unresolved.

Deobfuscate completed 2,668 calls in each release, with 78 MBA and six
pass-work stops. The other three simplification modes completed all calls.
Individual costs can be much larger than aggregate changes. On random
DAG 123, Compares alone spent 21.88 million extra instructions to save
one node. Standard's result on 164 grew from 41 to 42 nodes. On 511,
Deobfuscate spent 292.67 million extra instructions and returned 133 nodes
instead of 131.

### Shared outputs and cache reuse

A separate [64-bit benchmark](../bitwright-bench/src/word_batches.rs)
times `Engine::run` only. It excludes parsing and optional preheating,
which simplifies each group's first predicate in isolation. For each
configuration the benchmark discards one warm-up pair, then uses three
fresh contexts. Each context gets an initial request and a replay on
the same input handles. Counting those requests separately gives 248
cells and 744 measured calls per executable, or 10,416 calls in seven
alternating pairs.

| Strategy | Outputs | Cells | Instructions | Thread CPU | CPU sum, μs (0.34.5 → 0.35.0) | Result DAG nodes |
|---|---|---:|---:|---:|---:|---:|
| Standard | Single, mixed | 12 | +0.04% | +8.70% | 718 → 777 | 132 → 112 |
| Standard | Independent misses | 14 | +4.04% | +1.32% | 27,479 → 28,435 | 3,860 → 3,860 |
| Standard | Independent hits | 14 | +16.23% | +35.30% | 37,137 → 48,646 | 4,234 → 3,342 |
| Standard | Retained intermediates | 84 | +95.03% | +85.74% | 104,904 → 190,772 | 11,568 → 11,568 |
| Linear + Compares | Single, mixed | 12 | +16.95% | +21.67% | 179 → 213 | 134 → 114 |
| Linear + Compares | Independent misses | 14 | +7.67% | +5.36% | 4,495 → 4,530 | 3,984 → 3,984 |
| Linear + Compares | Independent hits | 14 | +52.50% | +52.09% | 6,715 → 10,039 | 4,294 → 3,402 |
| Linear + Compares | Retained intermediates | 84 | +254.07% | +230.72% | 14,483 → 46,572 | 12,960 → 12,960 |

Each run sums the per-cell medians over the three contexts. The table
reports the median of those sums and the median of the seven paired
percentage changes. These percentages can differ from ratios of the
displayed totals. CPU times vary with host load. These deliberately
shared expressions stress cache reuse. Their frequency in applications
is unknown.

A retained intermediate is an extra output that keeps a calculation
alive after a predicate could otherwise eliminate it. The solver must
recheck whether an earlier simplification still reduces the combined DAG.
The largest relative instruction increase came from Linear + Compares.
After simplifying 24 predicates separately, the first request for those
predicates alongside 24 intermediate results took 125,478 → 17,529,324
instructions (139.67×) and 11.58 → 1,448.16 μs of thread CPU. Visits went
from 0 to 72, with 289 output nodes in both versions. Standard's
largest relative increase was a preheated three-output replay, at 4.71×
instructions and 46.57 → 212.17 μs. Every retained-output digest matched
0.34.5. All 248 cells replayed with unchanged digests within each version.

## Validation boundaries

The 220 rows where 0.35.0 changed its input generated 212 byte-distinct
equivalence queries. These are checks of actual returned expressions,
including expressions from false conjectures. They differ from the 122
rows whose output changed between versions. Z3 and Bitwuzla both proved
143 rows within one second, Z3 alone proved two and Bitwuzla alone
proved six. Both timed out on 69 rows (66 distinct queries). Neither
solver found a counterexample. On the separate bundled set, both proved
five of 21 rewrites and the other 16 were inconclusive.

A separate C evaluator found no disagreement across 307,757,476 assignments.
It exhaustively checked 60 rows with at most 24 input bits, including all
56 eight-bit rows. Each of the remaining 160 rows received combinations
of selected boundary values and 16,384 fixed-seed pseudorandom trials.
The 0.35.0 exports matched the checked files byte for byte. Of the 69
double timeouts, one was exhaustive. Separate checkers used count
identities on 18 rows and arithmetic decompositions on six. These checks
trust the exporter, implementations and stated algebraic arguments. They
do not change the direct solver scores. Finite sampling cannot establish
general validity.

The [word](../bitwright/tests/word_predicates.rs), [count](../bitwright/tests/count_pairing.rs)
and [valuation](../bitwright/tests/valuation.rs) tests include independent
bit-serial evaluation, small-width enumeration, widths through 512 bits,
mixed signedness, high slices, aliasing, interrupted budgets, cache
retries and certificate requests. The algebraic shortcuts do not produce
DRUP or LRAT certificates. When certification is requested Bitwright
retains its circuit proof path. Further work and acceptance checks are
[recorded separately](word-predicate-research.md#deferred-work-and-acceptance-tests).

## Reproduce the comparison

Use Bash from a 0.35.0 checkout with the `v0.34.5` tag available. These
commands create a separate source directory for the baseline and copy
only the drivers and questions into it. Both use the same Rust toolchain.
Hardware instruction counters require Linux perf access. The measured
drivers were linked directly against the two release libraries. The
commands below build the same harnesses with Cargo. Code layout can
slightly change instruction counts.

```bash
set -euo pipefail
export CARGO_INCREMENTAL=0
out=$(mktemp -d)
base="$out/base"
mkdir -p "$base" "$out/paired" "$out/bundled/paired"
git archive v0.34.5 | tar -x -C "$base"
mkdir -p "$base/bitwright-bench/examples"
cp bitwright-bench/src/{main.rs,word_batches.rs,word_predicates.rs,word_predicates.tsv} "$base/bitwright-bench/src/"
cp bitwright-bench/examples/{word_corpus,word_control_bench}.rs "$base/bitwright-bench/examples/"
cp compare/src/bin/versus-smt.rs "$base/compare/src/bin/"
for tree in "$base" "$PWD"; do
  cargo build --locked --release --manifest-path "$tree/Cargo.toml" --target-dir "$tree/target" -p bitwright-cli -p bitwright-bench --bins
  cargo build --locked --release --manifest-path "$tree/Cargo.toml" --target-dir "$tree/target" -p bitwright-bench --examples
done
declare -A bin=([before]="$base/target/release" [ship]="$PWD/target/release")
"${bin[ship]}/bitwright-bench" --word-predicates "$out/inputs" > "$out/native.tsv"
"${bin[ship]}/examples/word_corpus" "$out/bundled/inputs" > "$out/bundled/native.tsv"
awk -F '\t' '$3 != "word"' "$out/bundled/native.tsv" > "$out/bundled/goals.tsv"
"${bin[before]}/bitwright-bench" --word-predicates "$out/base-inputs" > "$out/base.tsv"
for f in "$out"/inputs/*.{smt2,term}; do cmp "$f" "$out/base-inputs/${f##*/}"; done
```

The [native harness](../bitwright-bench/src/word_predicates.rs) makes a
fresh context and parses the input inside each timed path. Engine setup,
formatting and export are outside. It discards one complete warm-up and
constructs fresh engines for the measured pass. Simplification uses
Deobfuscate with the opaque sweep, ignored sharing, 200,000 fuel, no MBA
answer cache and no normal-form memo. Proof uses its own simplifiers,
5,000 conflicts, 320,000 propagations and 1,048,576 circuit nodes.
The synthetic harness fails on an incomplete simplification, unexpected
reliance, an exact match on a false conjecture or a contradictory decision.
The [bundled example](../bitwright-bench/examples/word_corpus.rs)
includes the recorded assumptions and retains partial results.

Select available logical CPUs for each set. We used 3 for the synthetic
native run, 9 for bundled, 4 and 6 for the two synthetic CLI runs, 10 for
both bundled CLI runs, 5 for in-process simplification, 8 for additional
controls and 14 for batches. Keep each pair on the same core.

```bash
for i in {1..7}; do
  versions=(before ship)
  if (( i % 2 == 0 )); then versions=(ship before); fi
  for v in "${versions[@]}"; do
    taskset -c 3 "${bin[$v]}/bitwright-bench" --word-predicates > "$out/paired/$i-$v.tsv"
    taskset -c 9 "${bin[$v]}/examples/word_corpus" > "$out/bundled/paired/$i-$v.tsv"
  done
done
```

### Solver processes

Use Z3 5.1.0 and Bitwuzla 0.9.1 on PATH. The export directory contains
376 distinct query files, 364 distinct input terms and equivalence
queries under `rewrites/`. The [fresh](../compare/word_predicates.py)
and [persistent](../compare/word_predicates_persistent.py) scripts
record every trial, including timeouts. The rewrite pass checks just the
rows where simplification changed the input and uses both external solvers.

```bash
for dir in "$out" "$out/bundled"; do
  manifest="$dir/native.tsv"
  cold=4
  warm=6
  if [[ $dir == "$out/bundled" ]]; then
    manifest="$dir/goals.tsv"
    cold=10
    warm=10
  fi
  args=("$dir/inputs" "$manifest" --baseline "${bin[before]}/bitwright" --bitwright "${bin[ship]}/bitwright" --runs 3 --timeout-ms 1000)
  (
    if [[ $dir == "$out/bundled" ]]; then ulimit -v 4194304; fi
    taskset -c "$cold" python3 compare/word_predicates.py "${args[@]}" > "$dir/cli.tsv"
    taskset -c "$warm" python3 compare/word_predicates_persistent.py "${args[@]}" > "$dir/persistent.tsv"
  )
  python3 compare/word_predicates.py "$dir/inputs" "$dir/native.tsv" --rewrites --runs 1 --timeout-ms 1000 > "$dir/rewrites.tsv"
done
```

### In-process simplification and reports

Export `Z3_DIR` and `BITWUZLA_DIR` as in the
[native setup](../compare/README.md#versus-smt-the-smt-solvers-simplifiers).
The [reporter](../compare/word_predicates_report.py) can also run without
`--terms` if you omit the in-process runs.

```bash
for tree in "$base" "$PWD"; do
  cargo build --locked --release --manifest-path "$tree/compare/Cargo.toml" --target-dir "$tree/compare/target" --features native-smt --bin versus-smt
done
prev="$base/compare/target/release/versus-smt"
curr="$PWD/compare/target/release/versus-smt"
for i in {1..3}; do
  modes=(stock deobf fast standard)
  if (( i == 2 )); then modes=(standard fast deobf stock); fi
  for mode in "${modes[@]}"; do
    case "$mode" in
      stock) cmd=("$prev" --deobfuscate --terms); v=before ;;
      deobf) cmd=("$curr" --deobfuscate --terms); v=ship ;;
      fast) cmd=("$curr" --word-terms); v= ;;
      standard) cmd=("$curr" --terms); v= ;;
    esac
    taskset -c 5 "${cmd[@]}" "$out/inputs" > "$out/paired/$i-$mode-terms.tsv"
    if [[ -n $v ]]; then
      taskset -c 5 "${cmd[@]}" "$out/bundled/inputs" > "$out/bundled/paired/$i-$v-terms.tsv"
    fi
  done
done
python3 compare/word_predicates_report.py "$out" --terms --tsv "$out/results.tsv"
python3 compare/word_predicates_report.py "$out/bundled" --bundled --terms --tsv "$out/bundled/results.tsv"
```

### Additional controls and batches

Run the full inventory in both versions before filtering. The
[control harness](../bitwright-bench/examples/word_control_bench.rs) sorts
by ID and uses a fixed shuffle. The [summarizer](../compare/word_controls_report.py)
checks matching inputs and stable results. The [batch summarizer](../compare/word_batches_report.py)
expects a directory containing only the 14 batch TSVs.

```bash
ctrl="$out/controls"
mkdir -p "$ctrl/before" "$out/batches"
cargo run --locked --release --manifest-path compare/Cargo.toml --example word_controls > "$ctrl/inputs.tsv"
for i in 0 1 2; do
  versions=(before ship)
  if (( i == 1 )); then versions=(ship before); fi
  for mode in compares standard compile mba proof; do
    for v in "${versions[@]}"; do
      dest="$ctrl"
      if [[ $v == before ]]; then dest="$ctrl/before"; fi
      taskset -c 8 nice -n 5 "${bin[$v]}/examples/word_control_bench" "$mode" "$ctrl/inputs.tsv" > "$dest/$i-$mode.tsv"
    done
  done
done
python3 compare/word_controls_report.py "$ctrl" > "$ctrl/summary.tsv"
for i in {1..7}; do
  versions=(before ship)
  if (( i % 2 == 0 )); then versions=(ship before); fi
  for v in "${versions[@]}"; do
    side=old
    if [[ $v == ship ]]; then side=new; fi
    taskset -c 14 nice -n 4 "${bin[$v]}/bitwright-bench" --word-batches > "$out/batches/$i-$side.tsv"
  done
done
python3 compare/word_batches_report.py "$out/batches"
```
