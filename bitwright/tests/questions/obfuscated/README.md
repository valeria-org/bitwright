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

The initial local import read 3,891 records including copies. The literal filter
excluded 2,725, and 202 of the remaining records were duplicates. The 964
distinct questions included 923 predicates and 41 words. With 16,384 units of
simplification fuel per question, the release replay passed 12 inputs per
question. Of the resulting expression graphs, 932 shrank, 30 grew, and two
kept their size. 533 results had one node. These counts describe the local
snapshot and can change with the engine.
