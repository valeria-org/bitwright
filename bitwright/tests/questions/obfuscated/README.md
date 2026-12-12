# Obfuscated expression regressions

The [integration suite](../../obfuscated_corpus.rs) ships 18 predicates and five
64-bit expressions. Cases cover split products, mixed widths, rotates, division,
carry and borrow flags, and repeated inputs. Two predicates include branch facts.
The default tests use only the files in this directory.

The suite compares the native evaluator with the independent bit-serial
`bitwright-ref` evaluator. It checks the original and simplified expressions on
boundary values and deterministic random inputs. A rewrite must agree whenever
the assumptions it reports are true. Each case must also reach its sample quota
with **all** assumptions true.

With the default features, the prover must prove 13 predicates and refute five
under fixed budgets. The reference evaluator replays each counterexample.
There is also a separately checked proof certificate for the extended borrow.
The variable rotation case also checks all 64 low-bit values with two upper
words independently of its universal proof.

## Replaying the tests

From the repository root, run the normal tests and then the extended sample of
128 inputs per bundled case.

```powershell
cargo test --release --locked -p bitwright --test obfuscated_corpus
cargo test --release --locked -p bitwright --test obfuscated_corpus -- --ignored --nocapture
python -B -m unittest discover -s tools -p test_import_expression_corpus.py
```

## Importing local questions

The [importer](../../../../tools/import_expression_corpus.py) accepts a parent
directory or an individual folder or tar archive beginning with `bitwright` or
`bw`. It reads regular text files in folders and `.tar`, `.tar.gz` and `.tgz`
archives. It leaves the originals in place. Use a fresh output directory to avoid
mixing snapshots.

The ignored `batched_corpus` test runs each question in its own context,
replays the batch in reverse order in the same session and checks the
answers with the bit-serial evaluator. The reported first and repeat times
cover only the two calls to `Session::run_contexts`. The timer excludes
parsing, file reads and reference evaluation.

```powershell
python -B tools/import_expression_corpus.py (Join-Path $HOME Downloads) target/expr-import/corpus
$env:BITWRIGHT_EXPRESSION_CORPUS = (Resolve-Path target/expr-import/corpus).Path
try {
    cargo test --release --locked -p bitwright --test obfuscated_corpus -- --ignored --nocapture
} finally {
    Remove-Item Env:BITWRIGHT_EXPRESSION_CORPUS
}
```

The importer retains each root and its Boolean assumptions. It drops prior
answers, comments, filenames, timings and source labels. Within a question,
numbered inputs become `x0`, `x1`, etc. in first-use order, shared across
the root and its assumptions. A digest of the normalized text identifies exact
duplicates. Expressions with address-like literals are excluded as whole cases
to preserve the arithmetic. This heuristic can exclude ordinary constants or
miss a distinctive value. Review any new fixtures before including them here.

## Selective retries in 0.34.0

The ignored `batched_predicates` test uses the two stages in
[the solving guide](../../../../book/src/solving.md#retrying-complex-batches).
The first stage keeps the adaptive limits from 0.33.0. The second uses
uniform refinement with 65,536 fuel, 400,000 circuit nodes, 8,000 conflicts
and 1,600,000 propagations. Both use six workers, shared normalization,
four refinement rounds and proof feedback. Splitting and escalation are off.
Only search and size limits trigger a retry. Each attempt starts with the
original question and constraints.

| Validity check on 923 predicates | Proved | Refuted | Unknown |
| --- | ---: | ---: | ---: |
| 0.33.0 including selective retry | 788 | 127 | 8 |
| 0.34.0 first stage | 788 | 115 | 20 |
| 0.34.0 portfolio including 20 retries | 796 | 127 | 0 |

All 915 earlier verdicts agreed. Of the eight previously undecided predicates,
four now reduce to true during adaptive simplification and four need the
second proof stage. The reference evaluator checked all 127 witnesses on
the original predicates and guards. One and six workers gave the same
verdict on every predicate. Other inputs can still reach a limit and return
an unknown.

| Batch | Single node | Total nodes | First call | Repeat |
| --- | ---: | ---: | ---: | ---: |
| 0.33.0 adaptive simplification, 964 questions | 784 | 45,466 | 718.2 ms | 14.0 ms |
| 0.34.0 adaptive simplification, 964 questions | 788 | 44,263 | 711.7 ms | 14.0 ms |
| 0.34.0 portfolio validity, 923 predicates | — | — | 1,920.9 ms | 11.0 ms |

These are medians of five runs under the Linux setup described below.
Each measured call used fresh contexts. The repeat reused the sessions.
The simplification timings overlap across builds. Four results shrank
relative to 0.33.0 and none grew. Compared with the original inputs, 951
shrank and none grew. The reference evaluator sampled 12 satisfying
assignments per question. This corpus informed the settings, so check the
tradeoff with a separate batch before adopting them for other workloads.

For a batch of validity queries, we also tried increasing the first stage
to 600,000 propagations and limiting the retry to two refinement rounds.
In a separate five-run comparison, this reduced the median from 1,915.0
to 1,743.5 ms, with a 10.3 ms repeat. Just 15 questions needed a retry.
At 800,000 propagations, 13 needed a retry and the median was 1,745.0 ms.
Both settings kept every verdict and passed counterexample replay. These
are optional changes to the example in the guide, applied only to proofs.

```rust
let proofs = Portfolio::new(first.with_prove(first.prove.with_max_propagations(600_000)))
    .with_retry(retry.with_refinement(2));
```

## Adaptive batches in 0.33.0

The 0.33.0 simplification test used one session, six workers,
and the original ordered constraints. The batch settings are in
[the solving guide](../../../../book/src/solving.md#retrying-complex-batches).
The simplifier starts with 16,384 fuel and 131,072 pass-work units per pass.
It can stop early or retry on smaller results. A proof attempt gets at most
200,000 circuit nodes, 2,000 conflicts and 400,000 propagations, with escalation
off. A counterexample alone never makes a predicate simplify to false.

These are the same 964 anonymized questions as in the 0.32.50 comparison
below. We used them to choose the thresholds. Measure on representative new
batches before choosing a policy for a different workload. The unchanged
settings preserve the old single pass. Uniform retries use the same settings
as adaptive with `with_adaptive(false)`.

| Batch simplification | Single node | Total nodes | First call | Repeat |
| --- | ---: | ---: | ---: | ---: |
| 0.32.50 | 709 | 90,582 | 938.8 ms | 54.3 ms |
| 0.33.0, unchanged settings | 717 | 72,133 | 891.8 ms | 16.7 ms |
| 0.33.0, adaptive | 784 | 45,466 | 718.0 ms | 14.0 ms |
| 0.33.0, uniform retries | 789 | 35,770 | 1,843.2 ms | 13.1 ms |

The machine ran Linux on a Ryzen 9 7950X3D. Both revisions used Rust 1.100.0
and standard release builds, with six workers pinned to the same six physical
cores. We alternated the order of the old and adaptive configurations.
Each timed call used freshly parsed contexts. The repeat call used the
same session. Times are medians of five runs of each build, excluding
parsing, file access and independent evaluation. Explicit validity queries are a
separate workload. The ignored test also exercises a reverse-order repeat
in the original contexts.

All 709 previous single-node answers stayed single. The adaptive policy
reduced 951 original inputs and grew none. Compared with 0.32.50, 108
results were smaller and 94 were larger. The latter include 37 of the 41
word expressions. Their total rose from 7,599 to 8,720 nodes.
Disable adaptive limits when the size of the remaining
word expressions matters more than throughput. Uniform retries reduced the
word total to 7,333 nodes. Across the 964 questions they left
nine larger results than 0.32.50, all word expressions.

| Validity check | Proved | Refuted | Unknown |
| --- | ---: | ---: | ---: |
| Adaptive | 784 | 115 | 24 |
| Including selective retry | 788 | 127 | 8 |
| Uniform retries | 789 | 122 | 12 |

The second row retries only the 24 adaptive unknowns, with 65,536 fuel, 400,000
nodes, 8,000 conflicts and 1,600,000 propagations. It recovered all six
0.32.50 refutations missed on the first attempt. The independent evaluator
checked each counterexample on its original predicate and guards. It also
compared original and simplified values on 12 satisfying assignments per
question. Samples can detect mistakes but cannot prove equivalence.

## Local measurements for 0.32.50

The importer read 3,891 records including copies. The literal filter excluded
2,725, and 202 of the remaining records were duplicates. This left 923
predicates and 41 words. The measurements below use the same questions and
assumptions on Windows with Rust 1.100.1, release defaults and six logical
cores on an Intel Core i5-9600KF. Timings are local observations. The baseline
was the working tree captured in `c3fd8e9`, which already included changes
since 0.32.49.

| Simplification at 16,384 fuel | Smaller | Larger | Single node | Total output nodes |
| --- | ---: | ---: | ---: | ---: |
| Baseline direct engine | 932 | 30 | 533 | 197,634 |
| Direct engine | 932 | 30 | 599 | 180,940 |
| Batch session | 959 | 0 | 709 | 90,582 |

The 964 roots contained 410,384 reachable nodes, counting shared nodes once per
question. The direct path uses `Engine::deobfuscate`. The session uses the prover’s
simplifier with its sweep for opaque constants, so the two paths can produce
different results at equal fuel. Four of the original 533 one-node
results took more than one node in the direct engine and seven did in the
session. Both paths passed a comparison with the bit-serial evaluator
on 12 satisfying assignments per question. Sampling
can expose an error but cannot establish universal equivalence.

The direct engine used 82,697,805 pass-work units, down from 151,012,973.
With six workers sharing an engine and handling one context per question,
the median of three fresh runs went from 4.35 s to 2.23 s. This includes
parsing and hashing outputs, with input text already in memory.

With `Split::none()`, the session scheduled 952 distinct tasks across
964 contexts. The median first call across three six-worker runs took
2.23 s. A second call with new contexts and the same questions and assumptions
took 85 ms at the median. These times exclude parsing and checking. Reusing
the session is useful when questions recur.
Changing an assumption creates a different request. Monitor
`Session::stats()` and bound retention with `Config::store_nodes`.

In 0.32.50 the ignored `batched_predicates` test started with 16,384 fuel,
200,000 nodes, 2,000 conflicts and 200,000 propagations, with escalation off.
It replayed every counterexample against the original question and its guards.
It retried only undecided predicates in a fresh session with 32,768 fuel,
keeping the other limits fixed.

| Predicate checks | Proved | Refuted | Unknown |
| --- | ---: | ---: | ---: |
| Baseline direct prover | 722 | 67 | 134 |
| Direct prover | 723 | 73 | 127 |
| Batch session | 727 | 86 | 110 |
| Batch including one selective retry | 739 | 87 | 97 |

The first batch retained all 789 original verdicts. Treat remaining unknowns
as undecided. The retry trades additional time for coverage and is optional.
Run ignored tests with `--test-threads=1` for timing so the two batches do
not compete for CPU time.
