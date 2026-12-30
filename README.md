# bitwright

[![CI](https://github.com/valeria-org/bitwright/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/valeria-org/bitwright/actions/workflows/ci.yml)
[![crates.io](https://img.shields.io/crates/v/bitwright.svg)](https://crates.io/crates/bitwright)
[![docs.rs](https://img.shields.io/docsrs/bitwright)](https://docs.rs/bitwright)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)][license]

An SMT solver and an expression simplifier, written in Rust.

- **The solver** reads SMT-LIB 2. It decides bit-vectors, floating point, arrays, functions,
  integers, reals, strings and datatypes, alone or mixed in one formula, with quantifiers and
  recursive functions.
- **The simplifier** turns obfuscated or lifted machine code back into short expressions, such as
  `(x & y) * (x | y) + (x & ~y) * (~x & y)` into `x * y`.

Both are deterministic, keep to limits that you set, and contain no `unsafe` code. The library
needs one other crate, `hashbrown`.

[Command line](#command-line) · [Rust](#rust) · [Other languages](#other-languages) ·
[Solver](#the-solver) · [Simplifier](#the-simplifier) · [Results](#results) ·
[Documentation](#documentation)

## Command line

```sh
cargo install --git https://github.com/valeria-org/bitwright bitwright-cli
```

Solve a script that mixes arrays, datatypes, products of integers, bit-vectors and strings:

```sh
bitwright solve - <<'EOF'
(set-logic ALL)
(declare-datatypes ((Order 0)) (((order (price Int) (count (_ BitVec 8)) (note String)))))
(declare-const orders (Array Int Order))
(define-fun cost ((o Order)) Int (* (price o) (bv2nat (count o))))
(assert (= 1001 (+ (cost (select orders 0)) (cost (select orders 1)))))
(assert (> (price (select orders 0)) (price (select orders 1)) 1))
(assert (str.prefixof "gift" (note (select orders 0))))
(check-sat)
(get-value ((select orders 0) (select orders 1)))
EOF
# sat
# (((select orders 0) (order 3 #xcf "giftb")) ((select orders 1) (order 2 #xbe "a")))
```

Prove that reversing a list twice gives the same list. The solver finds the induction and the
lemma it needs:

```sh
bitwright solve - <<'EOF'
(set-logic ALL)
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(define-funs-rec ((app ((x List) (y List)) List) (rev ((x List)) List))
  ((match x ((nil y) ((cons h t) (cons h (app t y)))))
   (match x ((nil nil) ((cons h t) (app (rev t) (cons h nil)))))))
(assert (not (forall ((x List)) (= (rev (rev x)) x))))
(check-sat)
EOF
# unsat
```

Simplify expressions, also under assumptions:

```sh
bitwright simplify '(x & y) * (x | y) + (x & ~y) * (~x & y)'
# x * y
bitwright simplify 'x * k == y * k' --assume '(k & 1) == 1'
# x == y    # relies on 0
```

More commands:

```sh
bitwright solve script.smt2 --timeout 10000   # `unknown` after ten seconds
bitwright simplify --file exprs.txt --jobs 8  # one expression per line
bitwright lift block.ll                       # simplify LLVM IR, VEX or p-code
bitwright prove opt.txt                       # check LLVM peephole rules in Alive syntax
bitwright tv before.ll after.ll               # check that a compiler kept the meaning
bitwright check rules.bwr                     # check your own rewrite rules
```

[All commands][cli]

## Rust

```sh
cargo add bitwright
```

Bitwright needs Rust 1.100 or later.

```rust
use bitwright::engine::{Engine, Strategy};
use bitwright::solve::{Solver, Status};
use bitwright::{Context, ParseOptions, Width};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);

    // Simplify.
    let engine = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate().with_mba(Default::default()))
        .build()?;
    let mba = cx.parse("(x & y) * (x | y) + (x & ~y) * (~x & y)", &o)?;
    let short = engine.simplify(&mut cx, mba)?.expr;
    assert_eq!(cx.display(short).to_string(), "x * y");

    // Solve.
    let mut solver = Solver::default();
    let check = cx.parse("(x ^ 0x5bd1e995) * 0x9e3779b1 == 0xdeadbeef", &o)?;
    solver.assert(&cx, check)?;
    assert_eq!(solver.check(&mut cx)?, Status::Sat);
    let x = cx.parse("x", &o)?;
    println!("x = {}", solver.value(&mut cx, x)?.unwrap());
    Ok(())
}
```

Scripts in SMT-LIB run from Rust as well:

```rust
use bitwright::{Context, smtlib, solve::Config};

fn main() -> Result<(), bitwright::Error> {
    let script = "
        (set-logic QF_LIA)
        (declare-const x Int) (declare-const y Int)
        (assert (= (+ (* 2 x) (* 3 y)) 11)) (assert (> x y 0))
        (check-sat) (get-value (x y))";
    let mut out = String::new();
    smtlib::run(&mut Context::new(), script, &Config::default(), &mut out)?;
    assert_eq!(out, "sat\n((x 4) (y 1))\n");
    Ok(())
}
```

All features are on by default. With `default-features = false` you get expressions, facts and the
simplifier with its rules.

| Feature | Adds |
|-|-|
| `smtlib` | SMT-LIB import, export and sessions |
| `prove` | the solver and the checker for compiler transformations |
| `mba` | mixed Boolean-arithmetic |
| `check` | the checker for your own rules (turns on `prove`) |
| `eqsat` | equality saturation |

## Other languages

| Language | Package |
|-|-|
| Python | [`bitwright-py`][py], built with `pip install ./bitwright-py` |
| C and C++17 | [`bitwright.h`][h] and [`bitwright.hpp`][hpp], from `bitwright-ffi` |
| JavaScript | [`bitwright-wasm`][js], as WebAssembly |

```python
import bitwright as bw

cx = bw.Context()
x, y = cx.symbols("x y", 64)
print(((x & y) + (x | y)).simplify())  # x + y
```

The results are the same in every language. See the [guide to the bindings][bindings]. There are
experimental [plugins][plugins] for Ghidra, Binary Ninja and IDA.

## The solver

| Theory | What it covers |
|-|-|
| Bit-vectors | up to 512 bits, all operators of SMT-LIB, minimum and maximum of a term |
| Floating point | any format, all rounding modes |
| Integers and reals | numbers of any size, linear and nonlinear, `div` and `mod`, irrational solutions |
| Strings | regular expressions, conversions, replacements |
| Arrays and functions | any index, element and argument sorts, nested as you like |
| Datatypes | recursive, mutually recursive and with parameters, `match` |
| Quantifiers | over every sort, in proofs and in models |
| Recursive functions | `define-fun-rec`, proofs by induction with lemmas found on the way |

Sessions have `push` and `pop`, assumptions, models, values and unsatisfiable cores. Answers about
bit-vectors can come with a DRUP certificate.

- `sat` means that the assertions were evaluated in the model and are true.
- `unknown` means that a limit was reached or that the solver does not know. No program can decide
  everything in the table: products of integers and quantifiers have no complete procedure. Set a
  limit for such scripts.
- Proofs for other theories than bit-vectors, and optimization of numbers, are not supported.

More: [SMT-LIB][smtlib], [solving from Rust][solving].

## The simplifier

- **Deobfuscation:** mixed Boolean-arithmetic, linear and polynomial, opaque predicates, flags,
  and divisions that a compiler wrote as multiplications. [Guide][deobfuscation]
- **Lifted code:** reads LLVM IR, VEX and p-code. [Guide][lifting]
- **Facts:** known bits and ranges of every expression, also under path conditions, with the
  conditions each result rests on. [Guide][facts]
- **Compilers:** a fast strategy for SSA code, and a checker for transformations of LLVM IR that
  knows poison and undefined behavior. [Guide][compilers]
- **Your own rules:** a small language whose rules are checked before they can be used.
  [Guide][rules]

A rewrite keeps the value of an expression for every input. Each operator has a value for every
input too, such as a division by zero, as in SMT-LIB.

## Results

Files solved out of random samples of the SMT-LIB benchmarks:

| Sample | Files | Limit | Bitwright 0.64.0 | Z3 5.1.0 | cvc5 1.5.0 | Bitwuzla 0.9.1 |
|-|-:|-:|-:|-:|-:|-:|
| Bit-vectors, arrays, floating point | 1,350 | 10 s | **1,149** | | | 1,083 |
| Mixed theories without quantifiers | 358 | 20 s | **316** | 261 | 286 | |
| All 44 logics with quantifiers | 2,205 | 20 s | **1,786** | 1,546 | 1,406 | |
| Nonlinear reals, `UFNIA` | 1,621 | 20 s | **1,427** | 1,199 | 1,197 | |
| `UFNIA`, second sample | 511 | 20 s | **398** | 276 | 281 | |

Claims about recursive functions, from [TIP](https://github.com/tip-org/benchmarks):

| Solver | Solved of 223 in 10 s |
|-|-:|
| Bitwright 0.64.0 | **145** |
| cvc5 1.5.0 with `--quant-ind --conjecture-gen` | 96 |
| Z3 5.1.0 | 23 |

- Limits are CPU time for each file, on one core of an Intel Core Ultra 7 265.
- The first four samples have served as regression tests since an earlier version, so they favor
  Bitwright somewhat. The last one and the TIP claims played no part in the work on 0.64.0.
- The other solvers run with their default settings unless the table says otherwise.
- No answer of Bitwright contradicts another solver in these runs.
- Z3 is still ahead on some verification conditions, such as those of `spec_sharp` in `UFNIA`.

The [release notes][releases] have the numbers by logic and what was checked. How the simplifier
compares with Z3, Bitwuzla and CoBRA is in [Benchmarking][benchmarking].

## Documentation

- [The book][book] has a chapter for each topic. Its examples run as tests.
- [API reference](https://docs.rs/bitwright)
- [Changelog][changelog]
- [Design][design]

Bitwright is `0.x`: a minor release can change the API and results. The changelog lists both.
[What stays stable][stability]

## Development

```sh
cargo test --workspace                          # includes the examples of this page and the book
cargo run --release -p bitwright-bench          # measure single operations
pytest bitwright-py/tests                       # after `pip install ./bitwright-py pytest`
```

Fuzz targets are in [`fuzz/`][fuzz], comparisons with other tools in [`compare/`][compare].

## License

[MIT][license]. Copyright (c) 2026 Valeria Labs.

[bindings]: https://github.com/valeria-org/bitwright/blob/main/book/src/bindings.md
[benchmarking]: https://github.com/valeria-org/bitwright/blob/main/docs/benchmarking.md#comparing-with-other-engines
[book]: https://github.com/valeria-org/bitwright/blob/main/book/src/SUMMARY.md
[changelog]: https://github.com/valeria-org/bitwright/blob/main/CHANGELOG.md
[cli]: https://github.com/valeria-org/bitwright/blob/main/book/src/cli.md
[compare]: https://github.com/valeria-org/bitwright/tree/main/compare
[compilers]: https://github.com/valeria-org/bitwright/blob/main/book/src/compilers.md
[deobfuscation]: https://github.com/valeria-org/bitwright/blob/main/book/src/deobfuscation.md
[design]: https://github.com/valeria-org/bitwright/blob/main/docs/design.md
[facts]: https://github.com/valeria-org/bitwright/blob/main/book/src/facts.md
[fuzz]: https://github.com/valeria-org/bitwright/tree/main/fuzz
[h]: https://github.com/valeria-org/bitwright/blob/main/bitwright-ffi/include/bitwright.h
[hpp]: https://github.com/valeria-org/bitwright/blob/main/bitwright-ffi/include/bitwright.hpp
[js]: https://github.com/valeria-org/bitwright/tree/main/bitwright-wasm/js
[license]: https://github.com/valeria-org/bitwright/blob/main/LICENSE
[lifting]: https://github.com/valeria-org/bitwright/blob/main/book/src/lifting.md
[plugins]: https://github.com/valeria-org/bitwright/tree/main/tools/plugins
[py]: https://github.com/valeria-org/bitwright/tree/main/bitwright-py
[releases]: https://github.com/valeria-org/bitwright/releases
[rules]: https://github.com/valeria-org/bitwright/blob/main/book/src/rules.md
[smtlib]: https://github.com/valeria-org/bitwright/blob/main/book/src/smtlib.md
[solving]: https://github.com/valeria-org/bitwright/blob/main/book/src/solving.md
[stability]: https://github.com/valeria-org/bitwright/blob/main/book/src/stability.md
