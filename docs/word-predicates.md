# Word predicates in Bitwright 0.34.6

The [five reductions](design.md#82-word-level-predicates) added **39 decisions**
on a 376-query workload at the same native search limits. All 319 decisions
from 0.34.5 were retained. All 288 nonmatches retained their simplified
expressions and verdicts. The main gain was avoiding circuit construction on
predicates whose truth follows from the word operations.

The [fixture](../bitwright-bench/src/word_predicates.tsv) contains 47
templates, each with a proposed identity and a related false conjecture at
8, 16, 32 and 64 bits. The first 42 templates are the original audit. Five
supplementary templates exercise other spellings and guards, including a
reordered quotient/remainder pair. This is a targeted workload. Its success
rate is specific to these expressions.

## What changed

The simplifier sees only the left-hand expression. The prover receives the
original equality in a separate context. A third check asks whether the
returned expression can differ from its input, even on rows with a false
conjecture. Thus a good simplification need not match a particular spelling
of the target, and proof timing includes the work of finding a reduction.

| Valid queries | Cases | Proved in 0.34.5 | Proved in 0.34.6 | Simplified nodes in 0.34.5 | Simplified nodes in 0.34.6 |
|---|---:|---:|---:|---:|---:|
| Quotient and remainder | 8 | 0 | 8 | 80 | 24 |
| Quadratic equality | 8 | 1 | 8 | 68 | 64 |
| Full population counts | 12 | 7 | 12 | 75 | 36 |
| Odd XOR of rotations | 4 | 2 | 4 | 28 | 12 |
| Homogeneous zero tests | 12 | 11 | 12 | 100 | 80 |
| Original five families | 44 | 21 | 44 | 351 | 216 |
| Supplementary cases | 20 | 7 | 20 | 196 | 84 |
| **All targeted identities** | **64** | **28** | **64** | **547** | **300** |

Across all 376 rows, proofs of valid identities rose from 134 to 170 of 188.
Refutations rose from 185 to 188 of 188. The 18 undecided conjectures were
all valid identities. The count of exact target DAGs rose from 42 to 85,
including 44 of the 64 targeted identities. An exact DAG match compares
canonical expressions in one context. DAG sizes include symbols and
constants and count each reachable node once per result.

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

Seven alternating release-build pairs ran on the same logical performance
core of an Intel Core Ultra 7 265 with Rust 1.100.1 on Linux. The reference
was 0.34.5 (`b630ade`). Both versions used the same benchmark code. The
candidate was built immediately before the release version bump. Each
percentage is the median of seven changes in summed userspace instructions
retired. The range covers the seven paired changes for simplification.

| Group | Cases | Simplification | Range | Proof |
|---|---:|---:|---:|---:|
| Targeted identities | 64 | −18.451% | −18.507% to −18.445% | −99.887% |
| Near misses | 48 | +1.612% | +1.410% to +1.757% | +0.232% |
| Other controls | 240 | −0.111% | −0.174% to +0.004% | −4.190% |
| **Combined nonmatches** | **288** | **−0.012%** | **−0.063% to +0.088%** | **−3.071%** |
| Refutable variants | 24 | −2.437% | −2.813% to −2.385% | −46.228% |
| All cases | 376 | −3.355% | −3.399% to −3.285% | −46.336% |

The 24 refutable variants can trigger an actual reduction or directed
counterexample. They are excluded from the nonmatch group. Unchanged
results are a useful control, though intermediate work can still differ.
Individual misses can cost more than the aggregate suggests, especially
when proving inclusion of two sets of bits. Repeated multi-output calls
can also spend more time rechecking sharing after an earlier rewrite.

On the 64 targeted identities, the median sum of thread CPU times fell
from 28.51 to 21.69 ms for simplification and from 2,037.62 to 3.78 ms for
proof. On all 376 rows it fell from 158.22 to 140.44 ms for simplification
and from 4,608.90 to 2,331.49 ms for proof. CPU and elapsed times vary on
the shared host. The native figures use solver work limits and are separate
from the timed SMT-LIB process comparison.

## Reproduce the comparison

Run from the repository root. Choose a fresh export directory for each
input set. The optional directory argument writes each original query as
`.smt2`, the left side alone as `.term`, and the input against its actual
result under `rewrites/`. There are 376 distinct query files and 364
distinct input terms. A no-export run measures the same calls.

```sh
cargo build --locked --release -p bitwright-cli -p bitwright-bench --bins
out=target/words
mkdir -p "$out"
target/release/bitwright-bench --word-predicates "$out/inputs" > "$out/native.tsv"
```

The [native harness](../bitwright-bench/src/word_predicates.rs) makes a
fresh context and parses the input inside each timed path. Engine setup,
formatting and export are outside. It discards one complete warm-up and
constructs fresh engines for the measured pass. Simplification uses
Deobfuscate with the opaque sweep, ignored sharing, 200,000 fuel, no MBA
answer cache and no normal-form memo. Proof uses its own simplifiers,
5,000 conflicts, 320,000 propagations and 1,048,576 circuit nodes.
The benchmark fails on an incomplete simplification, unexpected reliance,
an exact match on a false conjecture or a contradictory decision.

To reproduce the baseline in a separate 0.34.5 checkout, take just
`bitwright-bench/src/{main.rs,word_predicates.rs,word_predicates.tsv}` and
`compare/src/bin/versus-smt.rs` from 0.34.6. Build both revisions with
the same toolchain and flags. Alternate the order of the two executables.
Verify that their top-level exported input files are byte-identical.

### Fresh solver processes

Use Z3 5.1.0 and Bitwuzla 0.9.1 on PATH. The optional `--baseline` is the
0.34.5 CLI. Each solver reads the same original QF_BV query, including
the lowered forms of rotations and counts. A satisfying assignment
refutes the conjecture. Unsatisfiability proves it.

```sh
python3 compare/word_predicates.py "$out/inputs" "$out/native.tsv" \
  --baseline /path/to/0.34.5/bitwright --runs 3 --timeout-ms 1000 > "$out/cli.tsv"
python3 compare/word_predicates.py "$out/inputs" "$out/native.tsv" \
  --rewrites --runs 1 --timeout-ms 1000 > "$out/rewrites.tsv"
```

The [driver](../compare/word_predicates.py) randomizes the case order and
tool order deterministically and runs one solver at a time by default.
Timing includes startup, input, parsing, solving, output and exit. Count
a case as decided when at least two of three answers agree with its label.
For each query take the median elapsed time, charging the full cap for an
unknown or timeout. Sum these medians over all queries and separately over
the intersection decided by every solver. This separates time spent on
shared successes from the effect of solving more queries.

### In-process simplification

Set `Z3_DIR` and `BITWUZLA_DIR` as in the
[native comparison setup](../compare/README.md#versus-smt-the-smt-solvers-simplifiers).
Repeat each invocation three times for a median of per-case results.

```sh
cargo build --locked --release --manifest-path compare/Cargo.toml \
  --features native-smt --bin versus-smt
compare/target/release/versus-smt --terms "$out/inputs" > "$out/standard.tsv"
compare/target/release/versus-smt --deobfuscate --terms "$out/inputs" > "$out/mba.tsv"
compare/target/release/versus-smt --word-terms "$out/inputs" > "$out/words.tsv"
```

Each solver parses the input term and simplifies it without access to the
target. The timer excludes engine and context creation, printing and
re-import. The harness keeps the fastest of five trials with fresh
contexts and checks each result at 64 inputs. Standard and Deobfuscate
are the ordinary strategies. `--word-terms` applies one round of Linear,
Shuffle and Compares to every input to isolate its cost. The prover uses
this round selectively. Node counts are in Bitwright's canonical form on
re-import. A smaller answer need not have been faster to compute.

## Validation boundaries

Of the 177 changed outputs, both external solvers proved 101 equivalent to
their inputs within one second. One solver proved a further 12. Both timed
out on 64. No solver returned a counterexample to a rewrite. These are
173 distinct changed obligations because four repeat another row.
The exporter and constructors are shared with Bitwright. Solver timeouts
remain inconclusive, and finite sampling cannot establish general validity.

The [regression tests](../bitwright/tests/word_predicates.rs) use a separate
bit-serial evaluator, small-width exhaustive enumeration, widths through
512 bits, mixed signedness, high slices, aliasing, interrupted budgets,
cache reuse and certificate checks. The new algebraic shortcuts do not
produce DRUP or LRAT certificates. When certification is requested,
Bitwright retains its circuit proof path.
