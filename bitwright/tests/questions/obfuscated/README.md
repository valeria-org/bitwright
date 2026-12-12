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

The ignored `batched_predicates` test starts with 16,384 simplification fuel,
200,000 nodes, 2,000 conflicts and 200,000 propagations, with escalation off.
It replays every counterexample against the original question and its guards.
It retries only undecided predicates in a fresh session with 32,768 fuel,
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
