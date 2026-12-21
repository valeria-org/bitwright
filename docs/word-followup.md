# Word proofs and model repair after 0.37.0

The [implementation](https://github.com/valeria-org/bitwright/commit/e69304554aa9c93d89189177500cce9ba4e3e2e1) follows [Bitwright 0.37.0](https://github.com/valeria-org/bitwright/releases/tag/v0.37.0). Both CLIs print 0.37.0. Their SHA-256 prefixes are `946cc7f8` for the candidate and `63ae29f7` for the release.

## What changed under restricted search

The [475 development questions](../compare/word_holdouts.py) exercise a strict profile with one gate in the main circuit, one main conflict and one quick conflict. The quick circuit retains its 50,000-node limit. Each process had a 20-second external limit and no internal timeout. Both passes returned the same answer and deciding stage for every question. The cases were used to develop the rules. They measure coverage on these particular families.

| Result | 0.37.0 | Candidate |
|---|---:|---:|
| SAT | 214 | 245 |
| UNSAT | 172 | 230 |
| Unknown | 89 | 0 |

The new contradictions were 52 mixed product chains, five 129-bit zero-set comparisons and one 16-link signed chain. The new models covered 15 trailing-count comparisons, 11 quadratic questions, four prefix tests and one wide masked comparison. Each of the 89 gains used the simplifier or a checked probe. Of the 230 contradictions overall, the simplifier decided 220 and search decided ten.

The [label checker](../compare/word_holdout_labels.py) evaluates supplied SAT witnesses and reconstructs the family-specific UNSAT arguments independently of solver answers. A separate replay obtained all 490 SAT models, including repeats. Two integer evaluators sharing a parser checked 5,710 declared values and 2,004 assertions. These checks do not provide circuit certificates. The certificate path remains separate.

## New paired inputs

The [generator](../compare/word_variants.py) creates 16 SAT/UNSAT pairs at widths 8, 23, 48 and 113. Each solver received the same original questions without witness assignments. Every SAT label was checked by substitution with both external solvers. At width eight an independent enumeration covered both input words or, for powered products, all reachable pairs of endpoints.

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Bitwright 0.37.0 | 20/32 | 12.618 | 20/32 | 12.411 |
| Candidate | 32/32 | 0.158 | 32/32 | 0.079 |
| Z3 5.1.0 | 11/32 | 21.537 | 11/32 | 21.503 |
| Bitwuzla 0.9.1 | 17/32 | 16.167 | 15/32 | 18.046 |

All 192 candidate replies were timely and correct. The 12 new decisions in both modes comprise five SAT and seven UNSAT questions. The 48- and 113-bit linked SAT cases took 2.721 and 2.697 ms fresh, then 0.258 and 0.298 ms persistent. The [fresh](word-followup-fresh.tsv) and [persistent](word-followup-persistent.tsv) tables give every hit count and median in nanoseconds.

On the 20 cases both Bitwright builds decided, summed medians fell from 617.581 to 123.830 ms fresh and 410.502 to 72.972 ms persistent. Individual medians fell on 15 of those 20 fresh and 13 persistent. Ten of the 12 new decisions were unique to the candidate in both modes.

### Scoring

The default CLI comparisons used three repetitions, with a majority requiring two correct replies within one second each. A wrong answer fails the run. Capped time sums the three-trial median for each question, charging one second for a timeout or unknown. Fresh time includes startup through exit. Persistent time includes scoped requests through the final echo. A timeout restarts that process. Only 31 of 96 persistent trials on the new inputs had matching preceding query histories across the two Bitwright builds. The one-second charges dominate many totals.

### All 417 four-way comparisons

The four-way results include the new 32, the [earlier 40](word-variants.md#new-paired-cases) and [345 earlier queries](word-variants.md#earlier-queries). All four solvers ran on these questions in interleaved groups.

| Solver | Fresh | Capped s | Persistent | Capped s |
|---|---:|---:|---:|---:|
| Bitwright 0.37.0 | 405/417 | 14.767 | 405/417 | 13.509 |
| Candidate | 417/417 | 2.264 | 417/417 | 1.143 |
| Z3 5.1.0 | 263/417 | 171.410 | 261/417 | 168.315 |
| Bitwuzla 0.9.1 | 267/417 | 164.599 | 263/417 | 167.899 |

On the 405 common Bitwright decisions, summed medians fell from 2.767 to 2.229 s fresh and 1.509 to 1.137 s persistent. Restricting that comparison to the 385 earlier queries gives 2.149 to 2.105 s fresh and 1.099 to 1.064 s persistent. Both builds answered every repetition on the earlier queries. Individual families varied. In the 345-query group, the 81 quadratic questions took 1.306 ms more in persistent mode (+3.87%). On the 16 `inclusion-early` and `inclusion-reverse` SAT controls at widths 96 and 127, summed median fresh child CPU fell from 76.225 to 75.178 ms, while persistent wall time rose from 69.167 to 69.706 ms.

A separate run on the candidate alone covered 394 original and bundled inputs. Together the candidate answered **811/811** in both modes, with **4,866/4,866** timely correct replies. The inputs target word-level identities and related counterexamples. These counts do not estimate success on general SMT workloads.

## Why the rules hold

- **[Scaled powers](../bitwright/src/engine/pass/poly/eliminate/power.rs).** A consequence `c*(M-N) = 0` with c nonzero gives agreement through the low h = W−ctz(c) bits. An odd power preserves that agreement. Each squaring gains at least one bit because the two inputs have the same parity. When h = 1 and the exponent k is even and at least four, one more bit is available. Odd squares agree modulo eight, and even k-th powers vanish modulo 2ᵏ. For a goal `t*(M^k-N^k) = 0` the bound must reach W−ctz(t). The old exact tests run first. The extra retry skips odd divisors whenever an even divisor exists.
- **[Opaque factors](../bitwright/src/engine/pass/poly/eliminate/product/mixed.rs).** Replace pairs as whole products with their signs and multiplicity. For example, `a*m = b*m` permits replacing both factors together. Cancelling m would discard the solutions with m = 0. The mixed path requires a visibly negated product on one side of the goal. Separate counts retain a shared factor even if it appears on both sides of the goal. The trial uses each selected link at most once and returns original premise indices. A [separate goal slot](../bitwright/src/engine/pass/poly/eliminate/product.rs) allows 16 signed symbol pairs and one goal while keeping the 16-bit premise mask. Mixed and powered trials accept 16 assertions total. The 67-bit 16-link check charged 483 of 512 units with 4,096 pass-work units available. The first observed success was at 3,864 available units. At 3,863 the result was unknown.
- **[Two high bits](../bitwright/src/engine/pass/compares/word/quadratic/identity.rs).** Use odd pivots at the same normalized precision m. When the coefficient discrepancies are multiples of 2^(m−2), the cross difference is fixed on each class modulo four. Where it vanishes the zero tests agree. In all other classes the prover must exclude zero for both forms. For a quadratic F, `F(z+4h) = F(z) + 4∇F(z)·h` modulo 16. This gives up to two more fixed bits, capped by m. Separately, a normalized polynomial with a constant odd low bit cannot vanish.
- **[Wide zero sets](../bitwright/src/engine/pass/linear_mba/zero_set.rs).** Above 128 bits, build the paired tables at full width. The union still has at most five atoms. Larger rows consume more of the existing 4,096-unit allowance. The native 64- and 128-bit implementations handle the smaller widths.

## How models are checked

The [repair path](../bitwright/src/solve/coordinate.rs) can try diagonal steps from a translated origin, move along either pivot, and handle a contiguous field with one or two unobserved low bits. In the 113-bit diagonal example, translating to `X=x+23`, `Y=y−41` and removing a common factor of 2⁹ gives `5X² + 7XY + 11Y² = 9·2¹⁰⁰` modulo 2¹⁰⁴. On either axis the odd part is 5 or 3 modulo eight, while the target requires 1. Taking `X = 2⁵⁰` and `Y = −X` works.

For a direct link `y = ±x + t`, substitution can introduce another common power of two. Normalize the resulting one-variable polynomial again, lift its proposed root, fit the declared bits of x and rebuild y at the original width. In the 48-bit example, `y = 4-x` needs the full borrow. The accepted point was `(262133, 281474976448527)`.

The ordinary point keeps priority. A linked point requires room for a second replay and up to 88 units inside the same 353-unit construction cap. Both points can be computed before the first replay. This matters when an additional assertion or a declaration excludes only one of the proposed roots. For `x²+y² = 4`, `y = x−2` and `x+y = 2`, the point `(2,0)` satisfies all three assertions. A different lift can satisfy the first two but violate the third.

For [lowered trailing-zero counts](../bitwright/src/solve/coordinate/counts.rs), sample the two words at the origin and the two unit vectors. An odd determinant lets the probe target `(1 << k, 1)` or its reverse for a cut k ≤ W. A shift by W yields zero. A skipped bit at position one suggests k = 1. If an r-bit sum could wrap at 2W, the probe instead targets two zero words. Otherwise a single odd slope can place one word at zero while testing two parities of the free input. For a low p-bit field tested against zero, a separate bounded inverse walk can set bit p−1 and clear the lower bits. The solver fits all declared bits and replays the original assertions and active assumptions, even when the input only resembles a count or an affine expression. Failure to find a model proves nothing.

## Cost outside the new panel

The table shows median changes within three alternating pairs, relative to 0.37.0. Standard, Compares, Compile and Deobfuscate ran on 2,752 controls including 1,280 near misses. Proof ran on 375, including 183 near misses. All outputs and stop states agreed. The counters cover context setup, parsing and simplification or proof.

| Strategy | Instructions, all | Instructions, near | Thread CPU, all | Thread CPU, near |
|---|---:|---:|---:|---:|
| Standard | −1.199% | −1.692% | −1.369% | −1.277% |
| Compares | −1.609% | −1.297% | −0.659% | −0.683% |
| Compile | −1.457% | −1.595% | −0.699% | −0.420% |
| Deobfuscate | −1.306% | −0.324% | −2.811% | −2.630% |
| Proof | −1.563% | −0.244% | +2.502% | +2.431% |

Despite lower instruction counts, proof CPU increased in each pair (+1.904% to +4.185% overall). The CPU ranges for the other strategies crossed zero. These timings include system variation.

Seven alternating pairs preserved all 376 native outputs and verdicts (2,038 nodes) and the 23 bundled results (1,144 nodes). Median instruction changes were −1.881% for native simplification and −0.313% for proof. Bundled changes were −1.250% and −1.343% respectively. All 5,208 paired shared-DAG observations agreed in output digests, node counts, work, visits, memo hits and changes. Retained intermediates took 1.467% fewer instructions with Standard and 1.297% fewer with Linear + Compares. Native and retained-intermediate CPU ranges crossed zero. The measurements do not establish which binary-level changes explain the instruction counts.

## Remaining limits

- The product search is greedy. At width eight, let `L=x*c`, `R=c*y`, and assume `-L=R` and `p*q=t*u`. The comparison `-(L*R*p*q) <u L*L*t*u` is impossible, but the solver can return unknown with `--strict --no-quick --gates 1 --conflicts 0`. Replacing the two right-hand L factors by R factors makes the contradiction accessible. The order of matching occurrences can affect coverage.
- On a separate generated sample through 512 bits, the direct comparison pass proved 92 of 120 true cases and preserved all 96 nonconstant controls. One four-atom 512-bit table needs 5,506 units, beyond the cap. In two-assertion link examples at widths 48 and 113, 21 reader operations cost 347 of 353 units. A 22nd would require 355 units.
- With only the top bit of y fixed, the restricted linked probe found eight of 60 SAT cases for `y = ±x + t`. Solving the equation for x while keeping the declaration on y gave 60 of 60. A declared bit can block a particular proposal even though a different representative works. Extra clock checks can also return a deadline earlier under synthetic cutoffs.
- The synthetic clocks compare against the [pre-bump #59 solver](https://github.com/valeria-org/bitwright/commit/19b8a90d5011bf3c6081782190c403e43e637741). Its solver sources match the 0.37.0 crate. Across the 161- and 448-scenario diagnostics, 144 of 19,931 matched records went from a decision to a deadline. The new build needed one extra clock read in 118 of them and two in 26. Every retry recovered the original decision. Another 260 cutoffs went from a deadline to SAT. The independent scope checks test for empty stores on observed expiry in a fresh solver and for stale models when declarations or assumptions change.

## Experiments for later work

These proposals have no integrated benchmark scores. Keep the existing work limits and require negative controls before adopting a rule.

- **Declared high bits.** For a linked root at normalized precision m ≥ 2 with even linear coefficient, changing x by a multiple of 2^(m−1) preserves both the square and the linear term modulo 2ᵐ. When only y is constrained, fit its high bits while preserving that prefix, then recover x from the full-width link. An arithmetic check found witnesses for all 60 cases above. Test both signs, incompatible fixed bits and sibling assertions with the original replay.
- **Product ties.** When both sides contain a source pair, look for a factor that only this row can change. If only a right-side substitution balances its multiplicity, try that direction. Exercise both orientations and the satisfiable neighbor obtained by dropping the leading minus in the eight-bit example.
- **Dense tables.** For an implication between equal-precision tables, derive a one-limb multiplier from an odd pivot and verify the resulting congruences at full required precision on every row. Decline if the high bits disagree. Compare the work against the existing determinant check on the 512-bit example.
- **Residue refinement.** On a small number of unresolved classes modulo four, split into all four children modulo eight. Recheck both polynomials with the derivative bound on each child. At width six, `x²+16` has no zero, while `x²−16` has a zero at x = 4. Checking only the first child can miss it.
- **Scaled powers and diagonal models.** For nonzero c in `cM+eN=0`, a positive `ctz(c+e)−ctz(c)` gives a lower bound on matching bits. Even powers also permit replacing N by −N. Separately, try steps `(h,±2h)` and their reversals only after the current directions miss. For `X²+XY+Y²=7h²`, the point `(h,2h)` works.
- **Costs.** Collect user-mode cycles alongside thread CPU and retired instructions for the proof controls. For each persistent quadratic, compare a first request after warm-up with a request following its exact recorded history. Alternate build order and measure CPU around just that request. The present session records contain only wall time.

## Reproduce

Build the release and candidate CLIs from the repository root with Bash, Rust 1.100.1, Python 3.10 or later, Z3 5.1.0 and Bitwuzla 0.9.1. The Linux measurements used an Intel Core Ultra 7 265. The pinning commands require Linux CPUs 8–15. Substitute available CPU IDs or omit the `taskset` prefixes. Timings depend on the host. Keep the 475 strict cases separate from the timed groups.

~~~bash
set -euo pipefail
export RUSTUP_TOOLCHAIN=1.100.1 CARGO_INCREMENTAL=0
out=$(mktemp -d)
mkdir -p "$out/base"
git archive v0.37.0 | tar -x -C "$out/base"
for tree in "$out/base" "$PWD"; do
  cargo build --release --locked --manifest-path "$tree/Cargo.toml" \
      --target-dir "$tree/target" -p bitwright-cli -p bitwright-bench --bins
done
old="$out/base/target/release/bitwright"
new="$PWD/target/release/bitwright"
python3 -B compare/word_holdouts.py --validate-labels "$out/strict"
python3 -B compare/run_word_holdouts.py "$out/strict" "$old" "$out/base.tsv"
python3 -B compare/run_word_holdouts.py "$out/strict" "$new" "$out/candidate.tsv"
python3 -B compare/word_variants.py --bridges "$out/pairs"
dir="$out/pairs"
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
python3 -B compare/word_extensions_report.py "$dir" --bridges --tsv "$dir/fresh.tsv"
python3 -B compare/word_extensions_report.py "$dir" --bridges --persistent --tsv "$dir/sessions.tsv"
~~~

The measured run pinned each fresh worker separately and ran both modes concurrently. Use the same binaries with the [earlier 345 and 40 queries](word-variants.md#reproduce) and [native, control and shared-DAG drivers](word-predicates.md#reproduce-the-comparison).
