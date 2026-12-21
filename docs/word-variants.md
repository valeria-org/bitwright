# More word-level proofs and model proposals

The [post-0.37.0 comparison](word-followup.md) revisits the open cases and measurements below.

This comparison uses [the previous #59 implementation](https://github.com/valeria-org/bitwright/commit/39cf099d39f1569ddeb7bcae8ac078e89a86d6d6) as its baseline. Its solver is the final candidate in the [57-query follow-up](word-residuals.md). The [new solver](https://github.com/valeria-org/bitwright/commit/19b8a90d5011bf3c6081782190c403e43e637741) keeps the same search limits. Both binaries print 0.36.0. The published 0.36.0 crate predates both builds.

## Decision results

Each query ran three times per tool and mode with a one-second wall cutoff. A decision needs two timely correct replies. For each query an unknown or timeout costs one second, and the tables sum the three-trial medians. Wrong answers fail validation. Fresh runs include startup through exit. Persistent runs include command exchange, scoped assertions, check and pop. A timeout restarts that solver, so later process histories can differ.

### New paired cases

The [generator](../compare/word_variants.py) emits 40 QF_BV queries. Each of five families has a true claim and a close counterexample at widths 7, 19, 37 and 97. The cases differ byte-for-byte from all 739 earlier decision inputs. They exercise selected algebraic boundaries and do not estimate success rates on a general workload. The inputs have no supplied witness assignments. Both external solvers accepted all 20 SAT assignments when checked separately.

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Previous #59 | 27/40 | 14.025 | 27/40 | 13.917 |
| New Bitwright | 40/40 | 0.779 | 40/40 | 0.568 |
| Z3 5.1.0 | 21/40 | 21.102 | 21/40 | 20.642 |
| Bitwuzla 0.9.1 | 24/40 | 16.722 | 23/40 | 18.499 |

All 13 gains were unanimous in both modes. Four came from translated quadratics (two SAT, two UNSAT), four from powered goals, three from product scheduling and two from parity. Twelve of these questions timed out on all three other solvers every time. The exception was the 7-bit powered contradiction. The even-slope examples were already decidable at default limits. See the [fresh](word-variants-fresh.tsv) and [persistent](word-variants-persistent.tsv) hits and capped medians.

Timeout charges explain much of the difference. On the 20 cases decided by all four builds, summed medians were 0.293 → 0.271 s fresh and 0.243 → 0.186 s persistent for the two Bitwright builds. Some individual calls were slower. The 37-bit powered SAT case took 80.90 → 112.48 ms in persistent mode, with different session histories in all three trials.

A separate diagnostic with `solve --strict --no-quick --gates 1 --conflicts 0 --timeout 1000` decided 25 of 40 on the previous solver and 40 on the new one. The additional gains under these limits were the 19-bit parity contradiction and the 19-bit translated SAT case.

### Earlier queries

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Previous #59 | 345/345 | 1.845 | 345/345 | 0.984 |
| New Bitwright | 345/345 | 1.435 | 345/345 | 0.655 |
| Z3 5.1.0 | 231/345 | 130.091 | 228/345 | 127.993 |
| Bitwuzla 0.9.1 | 224/345 | 132.822 | 224/345 | 132.257 |

The table covers the [345 earlier word questions](../bitwright-bench/src/word_extensions.tsv), including the 57 historical misses. Both Bitwright builds answered all 2,070 trials apiece correctly. A separate candidate-only run on the 376 original and 18 bundled decision inputs answered all 2,364 trials correctly across both modes. All eight distinct process histories for the two previous session regressions replayed correctly. Including the 40 new questions, the candidate had 4,674 timely correct replies on 779 queries.

The 345-query sums fell 22.21% fresh and 33.37% persistent. Seven queries accounted for 338 of 410 ms saved fresh and 302 of 328 ms saved in sessions. All persistent histories matched across the two Bitwright builds on this panel. Two inclusion cases slowed down despite the matching histories. The 127-bit dense four-input contradiction rose from 11.66 to 31.13 ms and the 64-bit equal case from 46.16 to 62.86 ms. The two historical session losses, 64-bit dense three-input SAT and 127-bit prefix UNSAT, both scored 3/3 with medians of 0.428 and 0.782 ms respectively.

## Proof conditions

- **[Translated quadratics](../bitwright/src/engine/pass/compares/word/quadratic.rs).** Compare a bounded polynomial directly with its literal before circuit search. In `a*U² = t` with odd coefficient a, a nonzero t must have an even number k of trailing zeros. The odd part of t must agree with a through the low `min(3, W-k)` bits, since odd squares are 1 modulo 8. This test uses the precision W *after* stripping common factors. A residual `c*y²+e*y` is identically zero if `2*c = c+e = 0`. Under these conditions it equals `c*y*(y-1)`.
- **[Top-bit differences](../bitwright/src/engine/pass/compares/word/quadratic/identity.rs).** For full trailing-zero count sums at word width W ≥ 3, normalize both polynomials to the same precision of at least two bits and cross-multiply using an odd pivot. If all coefficient discrepancies occur only at the top bit, their contribution depends on the two input parities. Require exact agreement where the reference is even. Where it is odd, both forms are odd and neither can vanish. This proved the six previously open high-bit mutations. All 448 generated positive controls were proved. Concrete counterexamples verified rejection of their 448 negative neighbors.
- **[Product scheduling](../bitwright/src/engine/pass/poly/eliminate/product.rs).** For a single product goal with supported signed product pairs as same-width premises, every formal atom on just one side of the goal needs a supporting row. If only one row contains it, that row is mandatory for an ordinary polynomial proof. If the goal and mandatory rows exceed the 24-atom table and setup fits the allowance, skip ordinary polynomial search and try factor replacement. This recovered 12 generated chains. A proof must still close the goal using the original premise indices.
- **[Powered goals](../bitwright/src/engine/pass/poly/eliminate/power.rs).** After ordinary elimination misses, a proof of `t*(M-N) = 0` suffices for `t*(M^k-N^k) = 0` by multiplication by the geometric sum, for a common exponent k ≥ 2. The per-atom degree bound limits the implementation to k ≤ 6. Keep the target coefficient t, including when it is even. The converse is invalid. All polynomial searches share one eighth of remaining pass work, capped at 512 units per trial. For example, `a*x = p²` and `b*x = q²` imply `a*q² = b*p²`. Squaring gives the goal in `reused_row`. The restricted public `Question` charged 299 units. It proved the goal with 2,392 available units and returned unknown at 2,391.
- **[Even slopes](../bitwright/src/solve/coordinate.rs).** Sample a word at zero and at one on a single coordinate. If the inferred affine form is `f+a*x` and a has k trailing zeros, roots require f to be divisible by 2ᵏ. After division the odd slope determines the low W−k bits. At a shared root of distinct classes, toggle a bit free in the broader class and fixed in the narrower one. The earlier odd-slope proposal has priority when it separates the tests. A zero slope has all roots if f is zero and none otherwise. At most one inversion is needed per coordinate, with at most four coordinates. The solver accepts a model only after checking the original slice, including all declarations and assumptions.
- **[Translated models](../bitwright/src/solve/coordinate.rs).** For a failed word equality against a literal, reuse the quadratic translation to try its origin or one power-of-two step along an axis. The leaves must be symbols at the input width. Reserve room for a full check of the original assertions and declared bits within the existing repair budget. A miss is inconclusive. The 19-, 37- and 97-bit SAT queries gave `(32,109229)`, `(17,8171)` and `(2^89+2^44+9,0)` respectively. The 7-bit SAT case succeeded by other means.
- **[Wide comparisons](../bitwright/src/engine/pass/linear_mba/zero_set.rs).** For directed zero-set implications with opposite `Eq` and `Ne` polarities at one common width of 65–128 bits and at most five independent, unconstrained symbols, compare the raw linear signatures before running a full simplifier round. A nonconstant result skips that round without publishing a model. Opaque cuts, declared bits and incomplete analysis retain the ordinary fallback within the remaining budget and deadline.

## Cost and limits

Three alternating pairs per strategy measured 2,752 nonmatching inputs (2,746 distinct expressions), including 1,280 near misses. The proof subset has 375 inputs, including 183 near misses. All outputs and stopping states agreed, including 84 truncated Deobfuscate results and five unknown proof results. Counters include context setup, parsing and simplification or proof. Values are median within-pair changes in retired user instructions and thread CPU time. All near-miss CPU ranges crossed zero on this shared machine. One proof pair used 30.82% more CPU on near misses.

| Strategy | Instructions, all | Instructions, near | CPU, all | CPU, near |
|---|---:|---:|---:|---:|
| Standard | -0.121% | -0.102% | +0.138% | +0.535% |
| Compares | +0.002% | +0.000% | +0.735% | +1.063% |
| Compile | -0.154% | -0.170% | +0.993% | +1.496% |
| Deobfuscate | -0.024% | +0.000% | +0.324% | -0.380% |
| Proof | -0.016% | +0.008% | +0.314% | +0.817% |

Seven alternating pairs of native runs preserved all 376 outputs and verdicts (2,038 output nodes). The 23 bundled expressions retained their forms and termination states (1,144 nodes). Median paired changes in instructions were −0.027% for native simplification and −0.006% for proof. Both ranges crossed zero. Bundled changes were −0.066% and +0.040%. All 5,208 paired shared-DAG observations agreed in output digest and size. Retaining intermediates used 0.074% fewer instructions with Standard and 0.028% fewer with Linear + Compares. In one small memo-only call with 72 hits and no work or visits, the latter used 1,372 more instructions (+27%).

In a separate seven-pair CLI check on five historical valuation cases already solved by the previous #59 build, the median sum of retired user instructions fell from 2,737,967,502 to 5,182,055 (−99.81%). This reduction applies specifically to the five formulas now rejected before search.

The [previous comparison](word-residuals.md#cost-outside-the-target-set) found a 9.11% fresh child-CPU increase on 16 SAT controls at widths 96 and 127 (`inclusion-early` and `inclusion-reverse`). On those same controls in this run, summed per-query medians fell from 89.260 to 79.475 ms (−10.96%). All 48 aligned trials used less CPU. The two comparisons use different baselines and collection times.

To isolate the extra model trial, a separate diagnostic compared the [intermediate solver](https://github.com/valeria-org/bitwright/commit/e172ff8047397e66dd43027b3afe3f96ad2d663b) to the final one on prepared inputs with four probes, one gate and simplification disabled. Median instructions rose 0.39% on the 376 originals. On deliberately tiny misses they rose 17.33% for linear equations, 21.05% for products of distinct symbols and 27.55% for squares. A static check of all 1,089 imported assertion roots in the decision panels found just 23 word equalities against literals eligible for the new trial. This is a shape count. Runtime invocation depends on earlier stages.

## Boundaries and follow-up

In a restricted one-probe, one-gate sweep of masked affine expressions, the previous solver found 51,704 of the 60,860 satisfiable coefficient combinations at widths 2–4. The new solver found all 60,860. Of 9,028 equivalent controls, 449 were proved UNSAT and 8,579 remained unknown.

The following opportunities lie outside the measured implementation.

- On six translated queries from the new panel and 155 variants, adding the model trial to the intermediate solver raised strict decisions from 84 to 147 of 161. These checks used one probe, one gate, zero conflicts, 8,192 pass-work units and no quick attempt. The 11 open SAT cases have `7X²−3XY+13Y² = 17h²` at a translated origin, with h a power of two. Both coordinates must move. Either single axis has the wrong odd part modulo 8, whereas `X=Y=h` works. Three linked UNSAT cases with `y=x+1` reduce to contradictions modulo 8 or 2. A proposal can also miss when a declared bit rules out its chosen representative. Under tight limits, changing symbol names can change which axis is tried.
- A scaled premise such as `2p = 2q` can still imply `p² = q²` at widths of at least two bits. More generally, if `2t` is nonzero and `2t*(M-N) = 0`, then M and N have the same parity. The geometric sum for an even power is even, giving `t*(M^k-N^k) = 0`. Trying this extra scaled root would need metering. Scale four alone does not suffice for squares. At width 64, `p=1+2^62` and `q=1` satisfy `4p=4q` but their squares differ by `2^63`.
- For discrepancies confined to the two highest bits, a possible extension is to inspect all 16 pairs of residues modulo 4. It suffices for each class to have a vanishing cross-multiplied difference at full precision or two forms that are both nonzero modulo 4. The extra table needs its own cost and coverage measurements.

## Reproduce

Use the repository root, Bash, Rust 1.100.1, Python 3, Z3 5.1.0 and Bitwuzla 0.9.1 on PATH. The recorded Linux host used an Intel Core Ultra 7 265 and Python 3.14.4. Four fresh workers ran on CPUs 8–11. The four persistent partitions ran on CPUs 12–15. The commands below use the same seed, solver order, queries and limits. They let Linux schedule the four fresh workers within the CPU set. The measured run pinned each worker individually and ran the two modes concurrently.

~~~bash
set -euo pipefail
export RUSTUP_TOOLCHAIN=1.100.1 CARGO_INCREMENTAL=0
out=$(mktemp -d)
mkdir -p "$out/base"
git archive 39cf099d39f1569ddeb7bcae8ac078e89a86d6d6 | tar -x -C "$out/base"
for tree in "$out/base" "$PWD"; do
  cargo build --locked --release --manifest-path "$tree/Cargo.toml" \
      --target-dir "$tree/target" -p bitwright-cli -p bitwright-bench --bins
done
old="$out/base/target/release/bitwright"
new="$PWD/target/release/bitwright"
python3 -B compare/word_variants.py "$out/variants"
cargo run --locked --release --target-dir "$PWD/target" \
    -p bitwright-bench --example word_extensions -- "$out/extra"
for panel in variants extra; do
  dir="$out/$panel"
  report=()
  if [[ $panel == variants ]]; then report=(--variants); fi
  args=("$dir/inputs" "$dir/manifest.tsv" --baseline "$old" --bitwright "$new" --timeout-ms 1000 --runs 3)
  taskset -c 8-11 python3 -B compare/word_predicates.py "${args[@]}" --jobs 4 > "$dir/cli.tsv"
  pids=()
  for i in 0 1 2 3; do
    taskset -c "$((12+i))" python3 -B compare/word_predicates_persistent.py \
      "${args[@]}" --shard "$i" 4 > "$dir/session-$i.tsv" &
    pids+=("$!")
  done
  for pid in "${pids[@]}"; do wait "$pid"; done
  awk 'NR==1 || FNR>1' "$dir"/session-{0..3}.tsv > "$dir/persistent.tsv"
  python3 -B compare/word_extensions_report.py "$dir" "${report[@]}" --tsv "$dir/fresh.tsv"
  python3 -B compare/word_extensions_report.py "$dir" "${report[@]}" --persistent --tsv "$dir/sessions.tsv"
done
~~~

For native runs and instruction counters use [the original measurement procedure](word-predicates.md#reproduce-the-comparison) with the same baseline commit and the drivers already present in both revisions.
