# bitwright

[![CI](https://github.com/valeria-org/bitwright/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/valeria-org/bitwright/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/bitwright.svg)](https://crates.io/crates/bitwright)
[![docs.rs](https://img.shields.io/docsrs/bitwright)](https://docs.rs/bitwright)
[![book](https://img.shields.io/badge/book-read%20online-blue)](https://valeria-org.github.io/bitwright/)
[![MSRV](https://img.shields.io/badge/rustc-1.100+-orange.svg)](#stability)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)

A solver and simplifier for fixed-width bit-vector expressions, in Rust.

bitwright is built for tools that reason about machine integers: binary analyzers, deobfuscators,
decompilers, lifters, and compilers. It works at the word level first—using bit-level facts,
normal forms, and decision procedures for obfuscated arithmetic—and falls back to bit-blasting
and CDCL SAT search for the rest. It never guesses: a rewrite preserves the value of the
expression at every input, or it does not happen.

[Quick start](#quick-start) · [Capabilities](#capabilities) · [Installation](#installation) · [Command line](#command-line) · [Other languages](#c-c-python-and-javascript) · [Benchmarks](#benchmarks) · [Documentation](#documentation) · [Development](#development)

## Quick start

Add the library with `cargo add bitwright` (or install the [CLI](#command-line) for shell use).

### Deobfuscate lifted LLVM IR (Rust)

Lift an obfuscated LLVM IR function—here an OLLVM-style opaque predicate (`x * (x + 1)` is always
even, hiding a decoy path) guarding a nonlinear MBA—and prove it down to its real expression:

```rust
use bitwright::engine::{Engine, Strategy};
use bitwright::lift::llvm;
use bitwright::Context;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // Lifted VM handler: an opaque predicate guards a nonlinear MBA for `x * y`.
    let ir = r#"
        define i64 @handler(i64 %x, i64 %y) {
          %x1 = add i64 %x, 1
          %even = mul i64 %x, %x1
          %bit = and i64 %even, 1
          %opaque = icmp eq i64 %bit, 0

          %and = and i64 %x, %y
          %or = or i64 %x, %y
          %p1 = mul i64 %and, %or
          %nx = xor i64 %x, -1
          %ny = xor i64 %y, -1
          %a2 = and i64 %x, %ny
          %a3 = and i64 %nx, %y
          %p2 = mul i64 %a2, %a3
          %mba = add i64 %p1, %p2

          %decoy = xor i64 %x, %y
          %res = select i1 %opaque, i64 %mba, i64 %decoy
          ret i64 %res
        }
    "#;

    let mut cx = Context::new();
    let block = llvm(&mut cx, ir, None)?;
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate().with_mba(Default::default()))
        .build()?;

    let out = engine.simplify(&mut cx, block.register("ret").unwrap())?;
    let result = cx.display(out.expr).to_string();
    println!("{result}");
    assert_eq!(result, "x * y");
    Ok(())
}
```

Output:

```text
x * y
```

### Simplify and solve SMT-LIB 2 (Rust)

Import `QF_BV` terms directly from SMT-LIB 2 to simplify obfuscated branch checks, or run a full
incremental solver script with models and unsatisfiable cores
([solving](https://valeria-org.github.io/bitwright/solving.html),
[SMT-LIB](https://valeria-org.github.io/bitwright/smtlib.html)):

```rust
use bitwright::engine::Engine;
use bitwright::solve::Config;
use bitwright::{Context, smtlib};

fn main() -> Result<(), bitwright::Error> {
    let mut cx = Context::new();

    // 1. Import an SMT-LIB 2 comparison through a keyed hash mixer and invert it.
    let imported = smtlib::import(
        &mut cx,
        "(declare-const x (_ BitVec 64))
         (define-fun guard () Bool
           (let ((m (bvmul (bvxor x #xd3220fb78e33751f) #xd3220fb78e33751f)))
             (= (bvmul (bvxor m (bvlshr (bvlshr m #x0000000000000020)
                                        (bvlshr m #x000000000000003c)))
                       #xd3220fb78e33751f)
                #x0000000000000000)))",
    )?;
    let simplified = Engine::standard().simplify(&mut cx, imported.definition("guard").unwrap())?;
    println!("{}", cx.display(simplified.expr));
    assert_eq!(cx.display(simplified.expr).to_string(), "x == 0xd3220fb78e33751f");

    // 2. Run an incremental SMT-LIB 2 script: recover a keyed input, then prove a range unsat.
    let mut out = String::new();
    let script = "
        (declare-const input (_ BitVec 32))
        (assert (= (bvmul (bvxor input #x5bd1e995) #x9e3779b1) #xdeadbeef))
        (check-sat)
        (get-value (input))
        (push)
        (assert (! (bvult input #x00001000) :named small_input))
        (check-sat)
        (get-unsat-core)
        (pop)";
    let summary = smtlib::run(&mut cx, script, &Config::default(), &mut out)?;
    print!("{out}");
    assert_eq!((summary.sat, summary.unsat), (1, 1));
    assert_eq!(out, "sat\n((input #x431da30a))\nunsat\n(small_input)\n");
    Ok(())
}
```

Output:

```text
x == 0xd3220fb78e33751f
sat
((input #x431da30a))
unsat
(small_input)
```

### Solve linear constraints (CLI)

Choose the arithmetic logic before declaring variables. Bitwright uses
exact rational arithmetic, and exact roots of polynomials in models of
nonlinear real problems. Limits on numbers and search
can produce `unknown`. The [arithmetic session guide](https://valeria-org.github.io/bitwright/smtlib.html#arithmetic-sessions)
describes the supported fragments.

```sh
bitwright solve - <<'EOF'
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (= (+ (* 2 x) (* 3 y)) 11))
(assert (>= x 0))
(assert (>= y 0))
(assert (= (mod x 2) 0))
(check-sat)
(get-value (x y))
EOF
# sat
# ((x 4) (y 1))
```

### Deobfuscate and solve (CLI)

`bitwright simplify` runs the deobfuscation strategy with the MBA solver.
`bitwright solve` runs SMT-LIB 2 scripts. In the prover's simplifier,
`solve --strict` skips the limb-arithmetic pass and `solve --proved-words`
requires proofs for its rewrites. For a fresh check under either policy,
omit custom `--rules` and previously saved `--answers`.

```text
$ bitwright simplify '(x & y) * (x | y) + (x & ~y) * (~x & y)'
x * y

$ bitwright simplify 'x * k == y * k' --assume '(k & 1) == 1'
x == y    # relies on 0

$ bitwright solve - <<'EOF'
(declare-const input (_ BitVec 32))
(assert (= (bvmul (bvxor input #x5bd1e995) #x9e3779b1) #xdeadbeef))
(check-sat)
(get-value (input))
(assert (bvult input #x00001000))
(check-sat)
EOF
sat
((input #x431da30a))
unsat
```

## Capabilities

### Core guarantees

- **Sound by construction.** Every operator has total SMT-LIB `QF_BV` semantics (including
  division by zero and oversized shifts) across 1 to 512 bits, checked against an independent
  bit-serial reference evaluator. Built-in and user rules pass mandatory soundness checks with
  proof ledgers and exportable SMT obligations. Unsupported input is left unchanged or refused,
  never silently ignored.
- **Deterministic and bounded.** No global state and no environment-dependent behavior—the same
  input always yields the same output. Termination is guaranteed by construction, and every run
  respects caller-supplied budgets.
- **Lightweight pure Rust.** One required dependency (`hashbrown`), with `#![forbid(unsafe_code)]`.

### What's included

#### Representation & analysis

| Area | Summary | Guide |
|-|-|-|
| **Expressions** | Hash-consed arena (`Context`) with canonical construction, exact evaluation, substitution, and a text syntax | [Getting started](https://valeria-org.github.io/bitwright/getting-started.html), [Semantics](https://valeria-org.github.io/bitwright/semantics.html) |
| **Floating point** | Software IEEE 754 in any format (`binary16`–`binary256`, `bfloat16`, x87 80-bit) and all five rounding modes | [Floating point](https://valeria-org.github.io/bitwright/floating-point.html) |
| **Facts & constraints** | Known bits, unsigned strided intervals, and signed ranges per node; path assumptions with dependency tracking | [Facts](https://valeria-org.github.io/bitwright/facts.html), [Constraints](https://valeria-org.github.io/bitwright/constraints.html) |
| **Compilers & lifters** | SSA compile strategy with pooled `Scratch`, host-IR callbacks, memory ops (`merge`/`memset`/`memcpy`), and p-code / VEX / LLVM IR import | [In a compiler](https://valeria-org.github.io/bitwright/compilers.html), [Lifted code](https://valeria-org.github.io/bitwright/lifting.html), [Memory](https://valeria-org.github.io/bitwright/memory.html) |

#### Simplification & deobfuscation

| Area | Summary | Guide |
|-|-|-|
| **Simplifier** | Normal-form passes (linear arithmetic, XOR forms, truth tables, comparison lattices, demanded bits, bit shuffles, constant divisions) plus a verified rule corpus | [Simplifying](https://valeria-org.github.io/bitwright/simplifying.html) |
| **Deobfuscation & MBA** | Linear, semi-linear, and polynomial MBA with a native, self-proving solver; opaque predicates; flag recovery; magic-multiplier division recovery | [Deobfuscation](https://valeria-org.github.io/bitwright/deobfuscation.html) |
| **Invertibility** | Proofs of injectivity, bijectivity (mixers, xorshifts, T-functions), and monotonicity to cancel equalities and orderings | [Invertibility](https://valeria-org.github.io/bitwright/invertibility.html) |
| **Equality saturation** | Bounded e-graph search (including mixed-width `1..=512`-bit mode with `Facts` and custom cost models) | [Equality saturation](https://valeria-org.github.io/bitwright/eqsat.html) |

#### Solving, verification & tooling

| Area | Summary | Guide |
|-|-|-|
| **Solver** | Incremental bit-vector search, word orders, finite domains, congruence closure, direct Boolean clauses, array alias and ordering proofs, models, unsatisfiable cores and bit-vector optimization | [Solving](https://valeria-org.github.io/bitwright/solving.html) |
| **SMT-LIB 2** | Export, import and solver sessions. [Any mixture](https://valeria-org.github.io/bitwright/smtlib.html#any-mixture-of-theories) of integers and reals of any size, strings, datatypes, arrays, functions, bit-vectors and floating point works under `ALL`, with [quantifiers](https://valeria-org.github.io/bitwright/smtlib.html#quantifiers) and [recursive functions](https://valeria-org.github.io/bitwright/smtlib.html#recursive-functions). Single theories have engines of their own: bit-vectors, floating point, uninterpreted functions and arrays. Sessions also support integer and real differences and linear arithmetic (`QF_IDL`, `QF_RDL`, `QF_LIA`, `QF_LRA`, mixed `QF_LIRA`), including combinations with functions and abstract sorts (`QF_UFIDL`, `QF_UFLIA`, `QF_UFLRA`, `QF_UFLIRA`) and integer arrays (`QF_ALIA`, `QF_AUFLIA`). Sessions also handle products and symbolic divisors over integers (`QF_NIA`, `QF_UFNIA`) and reals (`QF_NRA`, `QF_UFNRA`). Nonlinear search is incomplete. Sessions also support [free datatypes](https://valeria-org.github.io/bitwright/smtlib.html#free-datatypes) (`QF_DT`, `QF_UFDT`) and [strings](https://valeria-org.github.io/bitwright/smtlib.html#string-sessions) (`QF_S`, `QF_SLIA`) | [SMT-LIB](https://valeria-org.github.io/bitwright/smtlib.html) |
| **Compiler verification** | Alive-syntax peephole proofs and LLVM IR translation validation under poison/UB/FP semantics, with counterexamples, precondition inference, and DRUP certificates | [Transformations](https://valeria-org.github.io/bitwright/transformations.html) |
| **Custom rules & traces** | `.bwr` rule language (linted, verified, exported to SMT or Lean 4) and JSONL rewrite traces with a visual viewer | [Rules](https://valeria-org.github.io/bitwright/rules.html), [Checking](https://valeria-org.github.io/bitwright/checking.html), [workbench](workbench/README.md) |

## Installation

```sh
cargo add bitwright
```

bitwright requires **Rust 1.100+** and has one required dependency (`hashbrown`). All features are
enabled by default; set `default-features = false` for the core only (expressions, facts, the
engine, and its rules).

| Feature | Adds |
|-|-|
| `check` | Rule soundness checker, evidence, and proof ledgers (enables `prove`) |
| `prove` | Native prover (bit-blasting, CDCL SAT solver, DRUP certificates), `bitwright::solve`, and compiler transformation verifier |
| `smtlib` | SMT-LIB 2 export/import, solver sessions, and rule obligations for external SMT solvers |
| `mba` | MBA service: lowering, native solvers, solver/prover traits, and evidence gate |
| `eqsat` | Bounded equality-saturation search |

## Command line

```sh
cargo install --git https://github.com/valeria-org/bitwright bitwright-cli
```

Add `--features cadical` to enable the optional CaDiCaL C++ SAT backend (`bitwright solve --cadical`)
for long SAT searches.

```sh
# Simplify, deobfuscate, and lift
bitwright simplify '(x & y) * (x | y) + (x & ~y) * (~x & y)'  # nonlinear MBA, proved
bitwright simplify 'x * k == y * k' --assume '(k & 1) == 1'   # conditional rewrite
bitwright simplify --file exprs.txt --jobs 8                  # batch mode across 8 threads
bitwright simplify '...' --trace run.jsonl                    # JSONL trace for the workbench
bitwright lift block.vex                                      # deobfuscate VEX, p-code, or LLVM IR

# Solve and verify
bitwright solve script.smt2                                   # run SMT-LIB 2 script (`-` for stdin)
bitwright prove opt.txt                                       # verify Alive-syntax LLVM peepholes
bitwright tv before.ll after.ll                               # LLVM IR translation validation

# Rules and diagnostics
bitwright check rules.bwr --ledger rules.bwr.proof            # soundness check + proof ledger
bitwright lint rules.bwr                                      # lint custom rules
bitwright smt rules.bwr | z3 -in                              # export rule obligations to z3/Bitwuzla
bitwright lean rules.bwr --at 8 > rules.lean                  # export rules as Lean 4 theorems
bitwright catalog > RULES.md                                  # dump built-in rules as Markdown
bitwright explain BW0302                                      # explain a diagnostic code
```

See the [command-line chapter](https://valeria-org.github.io/bitwright/cli.html) for all commands
and options.

## C, C++, Python and JavaScript

The same engine and results are available from four other languages:

| Language | Package | Entry point |
|-|-|-|
| C | `bitwright-ffi` (shared and static library) | [`bitwright.h`](bitwright-ffi/include/bitwright.h) |
| C++17 | Header-only wrapper over the C API | [`bitwright.hpp`](bitwright-ffi/include/bitwright.hpp) |
| Python | `bitwright-py` (built with maturin) | `pip install ./bitwright-py` |
| JavaScript | `bitwright-wasm` (WebAssembly + JS wrapper) | [`bitwright-wasm/js`](bitwright-wasm/js) |

```python
import bitwright as bw  # pip install ./bitwright-py

cx = bw.Context()
x, y = cx.symbols("x y", 64)
print(((x & y) + (x | y)).simplify())                        # x + y
print(bw.simplify("(x & y) * (x | y) + (x & ~y) * (~x & y)"))  # x * y
```

All bindings expose expression construction, parsing, evaluation, simplification, facts, proofs,
assumptions, custom rules, SMT-LIB, lifted code, transformation verification, and compiler
integration hooks (compile strategy, host callbacks, lowering/raising). See the
[bindings guide](https://valeria-org.github.io/bitwright/bindings.html) for details, and
[`tools/plugins/`](tools/plugins/) for experimental integration scripts for Ghidra, Binary Ninja,
and IDA.

## Benchmarks

### Word-level decisions

The [0.37.0 solver comparison](docs/word-variants.md) covers 779 selected bit-vector
questions in fresh and persistent CLI sessions. Bitwright gave the expected answer
in all 4,674 trials with a one-second cutoff. The report includes comparisons
with Z3 and Bitwuzla on 385 of the questions, per-query results, overhead on
unrelated expressions and [the 57 misses from 0.36.0](docs/word-residuals.md).

### Earlier simplification measurements

Snapshot measured on **bitwright 0.30.2** (one performance core of an Intel Core Ultra 7 265,
Linux, Rust 1.98). In every comparison, each tool's output is parsed into bitwright, measured in
canonical DAG nodes (shared subterms counted once), and checked against the input at 64 points—no
tool produced a wrong answer. See [`compare/`](compare/README.md) and
[docs/benchmarking.md](docs/benchmarking.md) to reproduce or inspect full results.

### Engine microbenchmarks

Fastest of 7 runs via `cargo run --release -p bitwright-bench` ([all rows](docs/benchmarking.md#reference-numbers)):

| Operation | CPU time |
|-|-:|
| 64-bit value operation (`add`, `mul`, `udiv`, `shl`) | 7–8 ns |
| Build a node (hash-consing + canonicalization) | 44 ns |
| Evaluate one DAG node | 2 ns |
| Node facts, computed / cached | 0.11 µs / 28 ns |
| Simplify in a fresh 3-node context | 4.4 µs |
| Simplify a random 40-node expression | 0.24 ms |
| Deobfuscate a linear / nonlinear MBA expression | 0.43 ms / 0.11 ms |
| 200-instruction SSA function (`Strategy::compile()` / memoized) | 0.59 ms / 27 µs |

### Simplification vs. z3 and Bitwuzla

200 random DAGs per row from identical SMT-LIB text, timed in-process including parsing
(`Engine::standard()`, z3 5.1.0 `simplify`, Bitwuzla 0.9.1 `simplify_term`, default settings).
Cells report total canonical DAG nodes after simplification and median time per DAG:

| Random DAGs | Before | bitwright | z3 | Bitwuzla |
|-|-:|-:|-:|-:|
| 40 nodes, 8 bits | 10,933 | **9,168**, 0.24 ms | 64,240, 0.44 ms | 14,981, 0.17 ms |
| 40 nodes, 64 bits | 11,137 | **9,439**, 0.25 ms | 572,271, 2.2 ms | 15,330, 0.18 ms |
| 40 nodes, 64 bits (div + var shifts) | 11,041 | **9,293**, 0.23 ms | 412,472, 1.4 ms | 16,005, 0.18 ms |
| 400 nodes, 64 bits | 59,877 | **51,819**, 3.1 ms | 3,766,878, 13 ms | 90,232, 0.67 ms |
| 40 floats, `binary32` | 10,677 | **10,253**, 0.17 ms | 10,698, 0.20 ms | 11,650, 0.15 ms |
| 40 floats, `binary64` | 10,686 | **10,272**, 0.17 ms | 10,707, 0.20 ms | 11,659, 0.15 ms |

- **Size:** bitwright produces the smallest DAG on all 800 bit-vector cases and 362/400 float
  cases. SMT solvers rewrite toward SAT-solving rather than compact expressions, so their outputs
  are typically larger than the input.
- **Speed:** Bitwuzla is 1.1–4.7× faster; bitwright is faster than z3 in every row.

### Textbook identities vs. z3 and Bitwuzla

651 identities across 7 sets ([`compare/facts/`](compare/facts)), run at 8/64 bits (`binary32`/`binary64`
for floats) over plain variables and compound terms (2,604 cases total):

| Fact set | Cases | bitwright | bitwright `simplify` | z3 | Bitwuzla |
|-|-:|-:|-:|-:|-:|
| Bit-vector algebra | 1,508 | 1,446 | **1,500** | 780 | 636 |
| Number theory | 220 | 172 | **210** | 94 | 68 |
| Orders | 220 | **218** | **218** | 36 | 52 |
| Bit slices | 132 | 118 | **128** | 84 | 58 |
| Bit tricks | 140 | 124 | **140** | 31 | 15 |
| Canonical forms | 100 | 74 | **86** | 84 | 42 |
| Floating point | 284 | **260** | **260** | 180 | 208 |
| **All** | **2,604** | 2,412 (92.6 %) | **2,542 (97.6 %)** | 1,289 (49.5 %) | 1,079 (41.4 %) |
| Median time / case | | **12 µs** | 20 µs | 99 µs | 72 µs |

<details>
<summary>Breakdown of the 62 cases missed by <code>bitwright simplify</code></summary>

- **24** floating-point identities that hold only on values, not NaN bit patterns (opt-in via
  `--float-values` or `Strategy::with_float_values`).
- **14** canonical forms of long sums and products.
- **24** cases of shifts, division, parity, squares, extension, and monotone operations.

Run `versus-smt --facts` to print every group and each tool's unsolved cases.

</details>

### MBA deobfuscation vs. CoBRA

75,737 valid expressions from the [CoBRA](https://github.com/trailofbits/CoBRA) benchmark collection
(SiMBA, GAMBA, NeuReduce, MBA-Obfuscator, MBA-Solver, QSynth, Loki, OSES, and others), timed from
text input to proved output:

| Tool | Solved | Exact ground truth | Median | 95th percentile |
|-|-:|-:|-:|-:|
| bitwright 0.30.2 | **75,665 (99.9 %)** | **50,543** | **0.09 ms** | **1.6 ms** |
| CoBRA (C++, `af44b8a`)* | 64,396 (85.0 %) | 47,797 | 1.4 ms | 171 ms |

<sub>*CoBRA's row is from an earlier measurement on a different machine.</sub>

<details>
<summary>Details on MBA scoring and solver configuration</summary>

- bitwright runs `NormalFormSolver` (the CLI `simplify` default) and proves every answer at every
  input.
- Of the 75,737 scored expressions, 21,564 simplify smaller than ground truth, 50,543 match ground
  truth exactly, and 72 are larger (42 by one node). None is wrong and none failed.
- Without the MBA service, the deobfuscation strategy solves 87.8 % (median 0.07 ms) and the
  standard strategy solves 31.8 % (median 0.09 ms).

</details>

## Documentation

- **[The bitwright book](https://valeria-org.github.io/bitwright/)** — complete guide (all examples
  are compiled and tested as part of the test suite; source in [`book/src/`](book/src/)).
- **[API reference](https://docs.rs/bitwright)** — rustdoc for the latest release on docs.rs.
- **[Design reference](docs/design.md)** — principles, semantics, contracts, and validation.
- **[Changelog](CHANGELOG.md)** — release notes and behavior changes.

## Stability

bitwright is `0.x`. Minor releases may change the API and simplification results (every result
change is listed under *Behavior changes* in the [changelog](CHANGELOG.md)); patch releases change
results only to fix unsoundness. The minimum supported Rust version is **1.100**. See the
[stability chapter](https://valeria-org.github.io/bitwright/stability.html) for the full contract.

## Development

```sh
cargo test --workspace                                                  # all tests, including book & README examples
cargo test --workspace --release -- --ignored --skip write_corpus_ledger  # long suites (needs z3 & bitwuzla on PATH)
mdbook serve book                                                       # serve the book at http://localhost:3000
cargo run --release -p bitwright-bench                                  # microbenchmarks (instructions retired)
pip install ./bitwright-py pytest && pytest bitwright-py/tests          # Python bindings
```

- **Fuzzing:** targets live in [`fuzz/`](fuzz) (e.g. `cargo +nightly fuzz run simplify_dag`;
  `fp_dag` checks floating point against the independent reference).
- **Benchmarking & comparisons:** see [`docs/benchmarking.md`](docs/benchmarking.md) for baseline
  comparisons and [`compare/`](compare) for external engine benchmarks (egg, CoBRA, Triton, SMT
  solvers).

## License

[MIT](LICENSE). Copyright (c) 2026 Valeria Labs.
