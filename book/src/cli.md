# The command line

`bitwright-cli` builds a `bitwright` binary: `simplify` for anyone with an expression to read,
and the other commands for rule authors. Reports go to standard output
(also when a check fails); errors, including a rule file's compile diagnostics, go to standard
error. A command exits with 0 on success, 1 when a check fails (or `lint` finds errors), and 2
on bad usage or unreadable input. `--` ends the options, for an expression starting with `-`.

`bitwright solve` continues after a rejected SMT-LIB command and prints its
`(error …)` response in order. A later `sat` answer applies only to the
accepted assertions. The process exits with status 1 if any command failed,
including in a session read from standard input. A valid `unknown` answer
alone leaves the status at 0.

| Command | What it does |
|-|-|
| `bitwright check rules.bwr` | Checks every rule's soundness and examples; exits 1 unless every rule is sound and every example holds. `--thorough` checks more widths and bits exhaustively; `--prove` also proves each rule with the native prover at widths too wide to enumerate (8, 32 and 64; binary16, 32 and 64); `--ledger out.proof` writes the proof ledger; `--against rules.bwr.proof` compares with an existing ledger. |
| `bitwright lint rules.bwr` | Prints every diagnostic, rendered with its position. |
| `bitwright solve script.smt2` | Runs an SMT-LIB 2 script (`-` reads standard input). Each `check-sat` returns `sat`, `unsat` or `unknown`. The script can also request models, values and unsatisfiable cores. The main search defaults to 1,000,000 conflicts (`--conflicts`) and 4,000,000 gates (`--gates`). The quick search has its own budget (`--quick-conflicts`, default 1,000). `--no-quick` skips that search. `--no-simplify` disables the prover's simplifier but still allows model probes. `--proved-words` requires proofs for limb-arithmetic rewrites in the prover's simplifier. Custom `--rules` and saved `--answers` operate separately. See [SMT-LIB](smtlib.md#solving). |
| `bitwright smt rules.bwr` | Prints each rule's soundness obligation as SMT-LIB, separated by `(reset)`, at every admitted assignment of the widths 8, 32 and 64. If none apply, it selects up to three from common widths, falling back to the compiler sample when necessary. It includes all rounding modes for each choice. `--widths 13` (one width per width variable) and `--rule group::name` narrow it. A rule with no obligation prints a line the solver echoes (`SKIPPED …`) and the command exits 1. |
| `bitwright catalog [rules.bwr]` | A Markdown catalog of the rules: the built-in rules without a file. |
| `bitwright lean [rules.bwr] [--at 8]` | The rules as Lean 4 theorems over `BitVec`: for every width with `sorry` proofs, or with `--at` at fixed widths proved by `bv_decide` (see [Checking rules](checking.md#rules-as-lean-theorems)). |
| `bitwright prove opt.txt` | Verifies compiler transformations in the Alive syntax (`Pre:`, source, `=>`, target): each target must refine its source under LLVM's semantics of poison, undefined behavior and floating point, at every width left open; a counterexample shows small inputs and each side's values as LLVM IR constants. `--widths 8,32` and `--conflicts` narrow it. Exits 1 unless every transformation is valid. See [Verifying compiler transformations](transformations.md). |
| `bitwright infer opt.txt` | Infers each transformation's precondition over its symbolic constants and verifies it. |
| `bitwright lift block.vex` | Reads lifted code (Ghidra p-code, VEX as pyvex prints it, an LLVM IR function; `--from pcode|vex|llvm` when the extension does not say) and prints each register it writes, each store and each exit, deobfuscated; `--synth` also searches for smaller equal expressions, with `--synth-conflicts` and `--synth-propagations` as for `simplify`. See [Lifted code](lifting.md). |
| `bitwright tv before.ll after.ll` | Translation validation: each function of the second file must refine the function of the same name in the first (or `@tgt` refine `@src` of one file), for a subset of LLVM IR. |
| `bitwright explain BW0302` | What a diagnostic code means and how to fix it. |
| `bitwright simplify '<expr>'` | Simplifies an expression (`--width 32`), deobfuscating: the rules, the normal-form passes and the MBA service with the native normal-form solver, every answer proved by bitwright itself; `--standard` runs only the rules and the standard passes. Each `--assume '<predicate>'` adds a 1-bit constraint; a result that relies on constraints is followed by `# relies on 0, 2` (their positions among the `--assume` options). Each `--rules my.bwr` adds a rule file's rules after the built-in ones, vouched for by the ledger `my.bwr.proof` next to it if there is one, else checked first (the command exits 1 unless every rule is sound). `--file exprs.txt` simplifies each line of a file on its own, on `--jobs` threads. `--synth` then searches for a smaller equal expression (see [Synthesis](#synthesis)). `--trace run.bwt` writes the run as a trace (below). |

## Simplifying from the shell

```text
$ bitwright simplify --width 64 -- '(x & y) * (x | y) + (x & ~y) * (~x & y)'
x * y
$ bitwright simplify --width 8 -- '(x ^ 0xa5) * 0x3d * 0xf5'
(x ^ -91) * 97
$ bitwright simplify --width 32 -- '((a - b) >>u 31) ^ (((a ^ b) & (a ^ (a - b))) >>u 31)'
zext<32>(a <s b)
$ bitwright simplify --width 32 --assume 'x <u 16' --assume 'y == 3' -- '(x & 0xf0) + y * x'
x * 3    # relies on 0, 1
$ bitwright simplify --width 64 -- 'fp.div.rne.f64(x, 0x4010000000000000)'
fp.mul.rne.f64(x, 0x3fd0000000000000)
```

The expression is in the [text syntax](getting-started.md), floating-point operations
included; symbols have the `--width` (64 by default) unless they say otherwise (`b:8`).

`--file` simplifies a file of expressions, one per line (`-` reads standard input), each on its
own and on up to `--jobs` threads (all the machine runs at once by default). It prints one line
per line read, blank lines and `#` comments as they are:

```text
$ cat exprs.txt
# from the obfuscated function
(x ^ y) + 2 * (x & y)
(x | y) - (x & ~y)
$ bitwright simplify --width 32 --file exprs.txt --jobs 8
# from the obfuscated function
x + y
y
```

Rules of your own join the built-in ones with `--rules`; `bitwright check my.bwr --ledger
my.bwr.proof` once saves checking them on every call:

```text
$ cat my.bwr
bitwright 1;
group mine {
    /// Every bit is set in x or in ~x.
    #[example("popcnt(p:8) + popcnt(~p:8)" => "8:8")]
    rule popcnt_complement<W>(x: W) { popcnt(x) + popcnt(~x) => W }
}
$ bitwright simplify --width 32 --rules my.bwr -- 'popcnt(x) + popcnt(~x)'
32:32
```

`--trace <out>` writes the engine's run as a trace: JSON Lines with the strategy's phases, the
rules and nodes the run names, every event in order (each phase's begin and end with the work it
spent, each rule tried and how it ended, each rewrite with the pass's reasoning and the
assumptions it relies on, each candidate dropped as not smaller) and the result. With `--file`,
each line runs alone and its trace follows the one before. The same run writes the same file, so
traces diff cleanly. See [Tracing a run](simplifying.md#tracing-a-run) for the format; the
Workbench in the repository's `workbench/` shows them.

```text
$ bitwright simplify --width 32 --trace run.bwt -- '((x ^ 0x5a) + 3 - 3) ^ 0x5a'
x
$ grep '"ev":"applied"' run.bwt
{"ev":"applied","pass":"linear","before":6,"after":2}
{"ev":"applied","pass":"xor","before":8,"after":0}
```

## Synthesis

Both `simplify` and `lift` accept three synthesis modes. Each runs after simplification and
requires a proof before replacing the result.

| Option | Search |
|---|---|
| `--synth` | Find a smaller DAG over the result's inputs and constants. |
| `--synth-mixed` | Also try operations at intermediate widths, including inside casts. |
| `--synth-bit-work` | Search across widths and accept a lower [bit-work score](eqsat.md), even with more nodes. |

For example, `bitwright simplify --standard --synth-bit-work 'sext<64>(x:8) * sext<64>(y:8)'`
finds a signed 16-bit product and extends the result to 64 bits. Use
`bitwright saturate --extended --bit-work` to apply the same weights during equality saturation.

Synthesis supports widths from 1 to 512 bits and up to four variables by default.
`--synth-max-size` sets the enumerated tree size (default 7). The native prover has a
budget of SAT conflicts (`--synth-conflicts`, 200000 by default) and propagations
(`--synth-propagations`, unlimited by default). If synthesis changes a result under
assumptions, `simplify` lists all of them as possible dependencies. If the proof remains
undecided, standard error names the candidate and the command keeps the simplifier's result
and exit code.

For example, shifting one factor before multiplication gives the same low byte as
shifting the product. The solver can prove this directly. In the example below, the
second shift count changes only when both results are zero. Checking this extra
condition requires search.

```text
$ bitwright simplify --width 8 --synth -- '((x << z) * y) ^ ((x * y) << (z | (z >>u 3)))'
0:8
$ bitwright simplify --width 8 --synth --synth-conflicts 1 -- '((x << z) * y) ^ ((x * y) << (z | (z >>u 3)))'
note: synthesis left `0:8` unproved: its proof ran out of the budget (conflicts: 1, propagations: 151); a larger --synth-conflicts or --synth-propagations may prove it
(x << z) * y ^ x * y << (z >>u 3 | z)
```

On a large input, where each proof is a large circuit, `--synth-propagations` (in the tens of
millions, say) keeps the search to seconds and says which candidate more budget may prove.

## Rule files

A typical workflow for a rule file:

```text
bitwright lint my.bwr
bitwright check my.bwr --ledger my.bwr.proof
bitwright smt my.bwr | z3 -in | sort | uniq -c      # every line should be `unsat` (or `| bitwuzla`)
```

and in continuous integration:

```text
bitwright check my.bwr --against my.bwr.proof
```

which fails when a rule changed without its ledger being regenerated, when a rule is not sound,
or when an example stopped holding.
