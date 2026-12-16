//! `bitwright`: check, lint, prove and catalog rule files; simplify expressions.

use std::fmt::{Display, Write as _};
use std::process::ExitCode;

use bitwright::check::{CheckConfig, PreemptionKind, Verdict, check_program, preempted};
use std::sync::Arc;

use bitwright::engine::{Each, Engine, Phase, Run, Strategy, Trace};
use bitwright::mba::{MbaConfig, MbaTrust, NormalFormSolver};
use bitwright::prove::Unknown;
use bitwright::rules::{Ledger, Level, Rule, RuleKind, RuleProgram, builtin_sources, explain};
use bitwright::{Assumptions, Context, Expr, ParseOptions, Reliance, Width, smtlib};

const USAGE: &str = "\
usage: bitwright <command> [options]

commands:
  check <file.bwr> [--thorough] [--prove] [--ledger <out>] [--against <ledger>]
        check every rule's soundness and examples; exit 1 unless every rule is sound and every
        example holds. `--ledger` writes the proof ledger; `--against` compares with an
        existing one. `--prove` also proves each rule with the native prover at widths too wide
        to enumerate (8, 32 and 64; binary16, binary32 and binary64 for floating-point rules;
        every assignment of a rule over fixed widths), so a rule with none small enough to
        enumerate can be proved sound. Also warns of each rule the engine preempts: an
        instance of its pattern where another rule or a pass rewrites a part first, so the
        rule never fires there (write the pattern in the form the engine keeps), and of each
        rule that never fires at all because another rule or a pass always gets there first.
  lint <file.bwr>
        compile and print every diagnostic; exit 1 on errors.
  solve <file.smt2 | -> [--timeout <ms>] [--conflicts <n>] [--gates <n>] [--quick-conflicts <n>]
        [--no-simplify] [--no-quick] [--strict] [--proved-words] [--cadical] [--answers <file>]
        [--rules <file.bwr>]... [--no-halves] [--no-hensel] [--no-incremental] [--no-equations]
        [--no-slice] [--local-search <n>] [--abstraction] [--algebra-work <n>]
        [--no-opaque-checks] [--no-sweeping]
        run an SMT-LIB 2 script as a solver (`-`: from standard input, each command answered
        as it arrives, so a program may drive it through a pipe): `sat`,
        `unsat` or `unknown` for each check-sat, models, values and unsatisfiable cores as
        the script asks, `(error ...)` for a command that fails. --conflicts sets the main
        search budget (default 1,000,000) and --gates limits its circuit (default 4,000,000).
        --no-simplify disables the prover's simplifier. Model probes can still answer.
        --no-quick disables the preliminary search. --quick-conflicts sets that search's
        budget (default 1,000). --timeout answers `unknown` for a check
        still searching after that many milliseconds. --cadical gives the long searches
        to CaDiCaL (in a build with the `cadical` feature). --strict simplifies without the
        limb-arithmetic pass, the one that commits what it derived without a proof, and
        --proved-words with that pass writing only what a circuit and a search prove. --answers keeps what the
        checks answered in <file> (read at the start if it is there, written at the end): a
        question answered in one run is answered from it in the next. --rules links a rule
        file's rules into solving (vouched for as for `simplify`): a simplifier with them
        runs on what a check has left before the prover is asked.
  lean-rules <file.lean> [--verify]
        Lean 4 theorems about BitVec as a rule file: each `theorem`, `lemma` or `example`
        whose statement is an equation of bit-vector terms (under hypotheses that are
        comparisons) becomes a rule, and each one not read, or whose proof is `sorry`, a
        comment saying why. --verify runs `lean` on the file first and stops unless it
        checks without error or `sorry`. Check the result as any rule file (`bitwright
        check`), then use it with `simplify --rules` or `solve --rules`.
  smt <file.bwr> [--rule <group::name>] [--widths <w,...>]
        print each rule's soundness obligation as SMT-LIB 2.6, separated by (reset), for
        example `bitwright smt rules.bwr | z3 -in` or `| bitwuzla`: every answer must be
        `unsat`. --widths gives one width per width variable of the rules; without it, every
        admitted assignment of 8, 32 and 64 (or, for a rule admitted at none of those, three
        other admitted ones).
        A rule with no obligation prints a SKIPPED line a solver echoes, and exits 1.
  catalog [<file.bwr>]
        a Markdown catalog of the rules (the built-in rules without a file).
  lean [<file.bwr>] [--at <n>]
        the rules (the built-in ones without a file) as Lean 4 theorems over BitVec, for every
        width, their proofs left as `sorry`; with `--at`, at the widest widths up to <n> each
        rule admits, proved by `bv_decide` (`lean rules.lean` checks them).
  prove <file.opt> [--widths <w,...>] [--conflicts <n>] [--max-types <n>] [--certify] [--smt]
        verify compiler transformations written as in the Alive paper (`Pre:`, source,
        `=>`, target): that each target refines its source under LLVM's semantics of
        poison, undefined behavior and floating point, at each width (1 to 8, 16, 32, 64,
        or --widths) and format left open, at most --max-types assignments (128; with more,
        the verdict is unknown); valid is valid at those, not at every width. A
        counterexample shows the inputs and each side's values as LLVM IR constants.
        --certify accepts a proof only with a DRUP certificate an independent checker
        verifies; --smt prints each assignment's final question as SMT-LIB instead (pipe it
        to `z3 -in`: every answer of a valid transformation is unsat). Exit 1 unless every
        transformation is valid.
  infer <file.opt> [--widths <w,...>] [--conflicts <n>] [--max-types <n>] [--certify]
        infer a precondition over each transformation's symbolic constants (its own `Pre:` is
        ignored): the values where it is valid are learned as a formula over predicates
        (isPowerOf2(C), (C1 & C2) == 0, C u< width(C), …), which is then verified as `prove`
        verifies. Exit 1 unless every transformation gets a verified precondition (or needs
        none).
  lift <file> [--from pcode|vex|llvm] [--function <name>] [--standard | --decompile]
       [--synth | --synth-mixed | --synth-bit-work] [synthesis options as for simplify]
        read lifted code (Ghidra p-code, pyvex's VEX IR, or an LLVM IR function; guessed from
        the file's extension, .pcode, .vex, .ll, without --from) and print each register it
        writes, each store and each exit, deobfuscated as `simplify` does.
  tv <src.ll> [<tgt.ll>] [--conflicts <n>] [--max-types <n>] [--certify] [--smt]
        translation validation: that each function of the second file refines the function of
        the same name in the first (or @tgt refines @src of one file), for a subset of LLVM
        IR (integers, floating point, acyclic control flow, the intrinsics bitwright knows),
        each function with its own attributes. A function outside the subset (pointers,
        memory, calls, attributes or metadata of the target it does not model) is reported
        unsupported; the others are still checked.
        Exit 1 unless every pair is valid.
  explain <code>
        what a diagnostic code means, e.g. `bitwright explain BW0302`.
  simplify <expr> [--width <n>] [--standard | --decompile | --compile] [--classes]
           [--no-context-push] [--assume <predicate>]... [--rules <file.bwr>]...
           [--float-values] [--synth | --synth-mixed | --synth-bit-work]
           [--synth-max-size <n>] [--synth-rotations] [--synth-bitops] [--synth-extended]
           [--synth-conflicts <n>] [--synth-propagations <n>]
           [--trace <out>]
  simplify --file <path> [--jobs <n>] [options as above]
        simplify an expression (symbols default to --width, 64 if not given), assuming each
        1-bit predicate holds; prints the constraints a result relies on (`# relies on 0, 2`).
        `--file` simplifies each line of a file (`-`: standard input) on its own, on up to
        `--jobs` threads (all the machine runs at once by default), and prints one line per
        line read (blank lines and `#` comments as they are).
        Deobfuscates: the rules, the normal-form passes and the MBA service with the native
        normal-form solver, whose every answer bitwright proves itself. `--standard` runs only
        the rules and the standard passes, `--decompile` those plus the passes for what
        compilers emit (divisions by constants, byte swaps and shuffles, carry networks and bit
        counts) without the MBA ones, and `--compile` uses the fast compiler preset
        (`--deobfuscate`, the default, is accepted). `--classes` enables the post-round semantic
        classes pass and `--no-context-push` disables guarded-branch specialization.
        `--rules` adds a rule file's rules after the built-in ones, vouched for by the ledger
        `<file.bwr>.proof` if there is one (as `check --ledger` writes it), else checked now:
        exit 1 unless every rule is sound. `--float-values` also applies the rules that hold
        for floats as values, every NaN one value (`x · 1` is `x`): the result may then differ
        from the input in a NaN's payload or sign. `--synth` searches for a smaller equivalent
        expression over the result's variables and constants. `--synth-mixed` also searches
        across intermediate widths. `--synth-bit-work` enables that search and accepts lower
        estimated bit work even with more nodes. Each mode proves its answers and accepts
        `--synth-max-size` (default 7 nodes, 1..=512 bits and up to 4 variables),
        `--synth-conflicts` (200000 SAT conflicts per proof by default) and
        `--synth-propagations` (unlimited by default). `--synth-rotations`, `--synth-bitops`
        and `--synth-extended` extend the grammar. A synthesis result under assumptions lists
        all of them as possible dependencies. When synthesis finds no answer, a note on stderr
        names any candidate that matched every sample but remained unproved.
        `--trace` writes the engine's run as a trace to <out>: JSON Lines with the
        strategy's phases, the rules and nodes the run names, every event in order (each phase's
        begin and end with the work it spent, each rule tried and how it ended, each rewrite
        with the pass's reasoning and the assumptions it relies on, each candidate dropped as
        not smaller) and the result. Synthesis runs after the trace. With `--file` each
        line runs alone, one after the other, and its trace follows the one before (each
        begins with its header line).
  saturate <expr> [--width <n>] [--dag | --latency | --bit-work] [--extended] [--iterations <n>]
           [--groups <g1,g2,...>] [--assume <predicate>]...
        run equality saturation over the built-in equations and print the best candidate (or the
        original expression if unchanged). `--bit-work` estimates work by operator and width,
        counting shared nodes once.
  cases <expr> [--width <n>] [--standard | --decompile | --compile] [--assume <predicate>]...
        [--max-depth <n>] [--max-leaves <n>]
        decompose an expression into guarded cases and print each path and leaf.
  version | --version | -V
        print the bitwright version.

`--` ends the options: `bitwright simplify -- '-x + x'`.
";

/// Why a command did not succeed.
enum Fail {
    /// An error, with its exit code (1 for a failed lint, 2 for bad usage or input), for stderr.
    Err(u8, String),
    /// A complete report whose result is a failure (exit 1), for stdout like a passing one.
    Report(String),
}

fn usage(msg: impl Into<String>) -> Fail {
    Fail::Err(2, format!("{}\n\n{USAGE}", msg.into()))
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(out) => {
            print!("{out}");
            ExitCode::SUCCESS
        }
        Err(Fail::Report(out)) => {
            print!("{out}");
            ExitCode::from(1)
        }
        Err(Fail::Err(code, msg)) => {
            eprint!("{msg}");
            if !msg.ends_with('\n') {
                eprintln!();
            }
            ExitCode::from(code)
        }
    }
}

/// Splits `args` into positionals and `--flag [value]` options; `flags` lists the options that
/// take no value.
struct Args {
    pos: Vec<String>,
    opts: Vec<(String, Option<String>)>,
}

impl Args {
    /// Keep the synthesis options identical for `simplify` and `lift`.
    fn parse_with_synthesis(
        args: &[String],
        values: &[&str],
        flags: &[&str],
    ) -> Result<Args, Fail> {
        let flags = [
            flags,
            &[
                "synth",
                "synth-mixed",
                "synth-bit-work",
                "synth-rotations",
                "synth-bitops",
                "synth-extended",
            ],
        ]
        .concat();
        let known = [
            values,
            &flags,
            &["synth-max-size", "synth-conflicts", "synth-propagations"],
        ]
        .concat();
        Self::parse(args, &known, &flags)
    }

    fn parse(args: &[String], known: &[&str], flags: &[&str]) -> Result<Args, Fail> {
        let mut pos = Vec::new();
        let mut opts = Vec::new();
        let mut it = args.iter();
        while let Some(a) = it.next() {
            if a == "--" {
                pos.extend(it.by_ref().cloned());
                break;
            }
            if let Some(name) = a.strip_prefix("--") {
                if !known.contains(&name) {
                    return Err(usage(format!("unknown option --{name}")));
                }
                if flags.contains(&name) {
                    opts.push((name.to_string(), None));
                } else {
                    let v = it
                        .next()
                        .ok_or_else(|| usage(format!("--{name} needs a value")))?;
                    opts.push((name.to_string(), Some(v.clone())));
                }
            } else {
                pos.push(a.clone());
            }
        }
        Ok(Args { pos, opts })
    }

    fn flag(&self, name: &str) -> bool {
        self.opts.iter().any(|(n, _)| n == name)
    }

    fn value(&self, name: &str) -> Option<&str> {
        self.opts
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .and_then(|(_, v)| v.as_deref())
    }

    fn values<'s>(&'s self, name: &'s str) -> impl Iterator<Item = &'s str> + 's {
        self.opts
            .iter()
            .filter(move |(n, _)| n == name)
            .filter_map(|(_, v)| v.as_deref())
    }

    fn one(&self, what: &str) -> Result<&str, Fail> {
        match self.pos.as_slice() {
            [p] => Ok(p),
            [] => Err(usage(format!("missing {what}"))),
            _ => Err(usage(format!("expected one {what}"))),
        }
    }
}

fn run(args: &[String]) -> Result<String, Fail> {
    let Some((cmd, rest)) = args.split_first() else {
        return Err(usage("missing command"));
    };
    match cmd.as_str() {
        "check" => check(rest),
        "lint" => lint(rest),
        "smt" => smt(rest),
        "solve" => solve(rest),
        "lean-rules" => lean_rules(rest),
        "catalog" => catalog(rest),
        "lean" => lean(rest),
        "prove" => prove(rest),
        "tv" => tv(rest),
        "infer" => infer(rest),
        "lift" => lift(rest),
        "explain" => {
            let a = Args::parse(rest, &[], &[])?;
            let code = a.one("diagnostic code")?;
            explain(code)
                .map(|e| format!("{}: {e}\n", code.to_ascii_uppercase()))
                .ok_or_else(|| Fail::Err(2, format!("unknown diagnostic code {code}")))
        }
        "simplify" => simplify(rest),
        "saturate" => saturate_cmd(rest),
        "cases" => cases_cmd(rest),
        "version" | "--version" | "-V" => Ok(format!("bitwright {}\n", env!("CARGO_PKG_VERSION"))),
        "help" | "--help" | "-h" => Ok(USAGE.to_string()),
        other => Err(usage(format!("unknown command {other}"))),
    }
}

fn read(path: &str) -> Result<String, Fail> {
    std::fs::read_to_string(path).map_err(|e| Fail::Err(2, format!("{path}: {e}")))
}

/// Compiles `src`; on errors, every diagnostic rendered.
fn compile(path: &str, src: &str) -> Result<RuleProgram, Fail> {
    RuleProgram::compile(src).map_err(|e| Fail::Err(2, e.render(path, src)))
}

fn check(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(
        rest,
        &["thorough", "prove", "ledger", "against"],
        &["thorough", "prove"],
    )?;
    let path = a.one("rule file")?;
    let src = read(path)?;
    let program = compile(path, &src)?;
    let mut cfg = if a.flag("thorough") {
        CheckConfig::thorough()
    } else {
        CheckConfig::default()
    };
    if a.flag("prove") {
        cfg = cfg.with_proofs(3);
    }
    let checks = check_program(&program, &cfg);
    let mut out = String::new();
    let (mut sound, mut unsound, mut inconclusive, mut bad_examples) = (0, 0, 0, 0);
    for c in &checks {
        let e = &c.evidence;
        match &c.verdict {
            Verdict::Sound => {
                sound += 1;
                let proved = if e.proved_instances + e.unproved_instances > 0 {
                    format!(
                        "; proved at {} of {} wide assignments",
                        e.proved_instances,
                        e.proved_instances + e.unproved_instances
                    )
                } else {
                    String::new()
                };
                writeln!(
                    out,
                    "sound         {}  ({} exhaustive cases to W = {}{}, {} sampled; guard held {} times{proved})",
                    c.name,
                    e.exhaustive_cases,
                    e.exhaustive_max_width,
                    if e.complete { ", complete" } else { "" },
                    e.sampled_cases,
                    e.guard_true_cases()
                )
                .ok();
            }
            Verdict::Unsound(cx) => {
                unsound += 1;
                writeln!(out, "UNSOUND       {}  {cx}", c.name).ok();
            }
            Verdict::Inconclusive(why) => {
                inconclusive += 1;
                writeln!(out, "inconclusive  {}  ({why})", c.name).ok();
            }
            _ => {
                inconclusive += 1;
                writeln!(out, "inconclusive  {}  (an unknown verdict)", c.name).ok();
            }
        }
        for f in &c.examples {
            bad_examples += 1;
            writeln!(out, "  example: {f}").ok();
        }
    }
    // Rules the engine would take elsewhere first, linked as `simplify --rules` links them (a
    // file that redefines the built-in groups, the corpus itself, alone).
    let groups: Vec<&str> = program.groups().iter().map(|g| g.name.as_str()).collect();
    let engine = Engine::builder()
        .builtin()
        .unproven_program(program.clone())
        .allow_unproven(true)
        .strategy(Strategy::standard().with_rule_groups(&groups))
        .build()
        .or_else(|_| {
            Engine::builder()
                .unproven_program(program.clone())
                .allow_unproven(true)
                .strategy(Strategy::standard())
                .build()
        });
    let lost = match &engine {
        Ok(engine) => preempted(engine, &program),
        Err(_) => Vec::new(),
    };
    let shadowed = lost
        .iter()
        .filter(|p| p.kind == PreemptionKind::Shadowed)
        .count();
    for p in &lost {
        let label = match p.kind {
            PreemptionKind::Shadowed => "shadowed ",
            _ => "preempted",
        };
        writeln!(out, "{label}     {p}").ok();
    }
    let mut warnings = String::new();
    if lost.len() > shadowed {
        write!(
            warnings,
            ", {} preempted (warning: write those patterns in the form the engine keeps)",
            lost.len() - shadowed
        )
        .ok();
    }
    if shadowed > 0 {
        write!(
            warnings,
            ", {shadowed} shadowed (warning: those rules never fire; remove them or write them \
             for what the engine misses)"
        )
        .ok();
    }
    writeln!(
        out,
        "\n{sound} sound, {unsound} unsound, {inconclusive} inconclusive, {bad_examples} failed examples{warnings}",
    )
    .ok();
    let ledger = Ledger::from_checks(&checks);
    if let Some(p) = a.value("ledger") {
        std::fs::write(p, ledger.render()).map_err(|e| Fail::Err(2, format!("{p}: {e}")))?;
        writeln!(out, "wrote {p}").ok();
    }
    let mut ok = unsound == 0 && inconclusive == 0 && bad_examples == 0;
    if let Some(p) = a.value("against") {
        let old = Ledger::parse(&read(p)?).map_err(|e| Fail::Err(2, format!("{p}: {e}")))?;
        let diff = old.diff(&ledger);
        if diff.is_empty() {
            writeln!(out, "{p} is up to date").ok();
        } else {
            ok = false;
            writeln!(out, "{p} differs:").ok();
            for d in diff {
                writeln!(out, "  {d}").ok();
            }
        }
    }
    if ok { Ok(out) } else { Err(Fail::Report(out)) }
}

fn lint(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(rest, &[], &[])?;
    let path = a.one("rule file")?;
    let src = read(path)?;
    // A program with errors fails the lint.
    let program = compile(path, &src).map_err(|f| match f {
        Fail::Err(_, m) => Fail::Err(1, m),
        r => r,
    })?;
    let mut out = String::new();
    for d in program.diagnostics() {
        out.push_str(&d.render(path, &src));
    }
    let warnings = program
        .diagnostics()
        .iter()
        .filter(|d| d.level == Level::Warning)
        .count();
    let notes = program.diagnostics().len() - warnings;
    writeln!(
        out,
        "{}: {} rules, {warnings} warnings, {notes} notes",
        path,
        program.rules().len()
    )
    .ok();
    Ok(out)
}

/// `widths` followed by each assignment of the rule's rounding-mode variables (an index in
/// `RoundingMode::ALL` each).
fn with_modes(rule: &Rule, widths: &[u16]) -> Vec<Vec<u16>> {
    let mut out = vec![widths.to_vec()];
    for _ in &rule.modes {
        out = out
            .into_iter()
            .flat_map(|ws| {
                (0..bitwright::fp::RoundingMode::ALL.len() as u16).map(move |m| {
                    let mut v = ws.clone();
                    v.push(m);
                    v
                })
            })
            .collect();
    }
    out
}

/// Every assignment of `domain` to the rule's width variables that the rule admits (each with
/// every rounding mode of its mode variables), in order, at most `cap` width assignments.
fn admitted_over(rule: &Rule, domain: &[u16], cap: usize) -> Vec<Vec<u16>> {
    let n = rule.width_vars.len();
    let mut out = Vec::new();
    let mut found = 0;
    let mut idx = vec![0usize; n];
    loop {
        let ws: Vec<u16> = idx.iter().map(|&i| domain[i]).collect();
        let admitted: Vec<Vec<u16>> = with_modes(rule, &ws)
            .into_iter()
            .filter(|w| rule.admits(w))
            .collect();
        if !admitted.is_empty() {
            out.extend(admitted);
            found += 1;
            if found >= cap {
                return out;
            }
        }
        let mut k = 0;
        loop {
            if k == n {
                return out;
            }
            idx[k] += 1;
            if idx[k] < domain.len() {
                break;
            }
            idx[k] = 0;
            k += 1;
        }
    }
}

/// The width assignments to prove `rule` at: the given one, or every admitted assignment of
/// 8, 32 and 64, or (for a rule admitted at none of those) the first three admitted ones over
/// widths 1..=16 and a few wide ones.
fn assignments(rule: &Rule, given: Option<&[u16]>) -> Vec<Vec<u16>> {
    if let Some(g) = given {
        return with_modes(rule, g)
            .into_iter()
            .filter(|w| rule.admits(w))
            .collect();
    }
    let usual = admitted_over(rule, &[8, 32, 64], usize::MAX);
    if !usual.is_empty() {
        return usual;
    }
    let mut domain: Vec<u16> = (1..=16).collect();
    domain.extend([24, 32, 48, 64, 128, 256, 512]);
    admitted_over(rule, &domain, 3)
}

fn solve(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(
        rest,
        &[
            "conflicts",
            "quick-conflicts",
            "timeout",
            "no-simplify",
            "no-quick",
            "cadical",
            "answers",
            "rules",
            "strict",
            "proved-words",
            "gates",
            "no-halves",
            "no-hensel",
            "no-incremental",
            "no-equations",
            "no-slice",
            "local-search",
            "abstraction",
            "algebra-work",
            "no-opaque-checks",
            "no-sweeping",
        ],
        &[
            "no-simplify",
            "no-quick",
            "cadical",
            "strict",
            "proved-words",
            "no-halves",
            "no-hensel",
            "no-incremental",
            "no-equations",
            "no-slice",
            "abstraction",
            "no-opaque-checks",
            "no-sweeping",
        ],
    )?;
    let path = a.one("script")?;
    let mut prover = bitwright::prove::Config::default()
        .with_simplify(!a.flag("no-simplify"))
        .with_strict(a.flag("strict"))
        .with_proved_words(a.flag("proved-words"))
        .with_opaque_checks(!a.flag("no-opaque-checks"))
        .with_sweeping(!a.flag("no-sweeping"));
    if let Some(n) = a.value("conflicts") {
        let n = n
            .parse::<u64>()
            .map_err(|_| usage(format!("bad --conflicts {n}")))?;
        prover = prover.with_max_conflicts(n);
    }
    if let Some(n) = a.value("gates") {
        let n = n
            .parse::<usize>()
            .map_err(|_| usage(format!("bad --gates {n}")))?;
        prover = prover.with_max_nodes(n);
    }
    if let Some(n) = a.value("algebra-work") {
        let n = n
            .parse::<u64>()
            .map_err(|_| usage(format!("bad --algebra-work {n}")))?;
        prover = prover.with_algebra_work(n);
    }
    let mut cfg = bitwright::solve::Config::default()
        .with_prove(prover)
        .with_halves(!a.flag("no-halves"))
        .with_hensel(!a.flag("no-hensel"))
        .with_incremental(!a.flag("no-incremental"))
        .with_solve_equations(!a.flag("no-equations"))
        .with_slice(!a.flag("no-slice"))
        .with_abstraction(a.flag("abstraction"));
    if let Some(n) = a.value("local-search") {
        let n = n
            .parse::<u32>()
            .map_err(|_| usage(format!("bad --local-search {n}")))?;
        cfg = cfg.with_local_search(n);
    }
    if a.flag("no-quick") {
        cfg = cfg.with_quick(None);
    } else if let Some(n) = a.value("quick-conflicts") {
        let n = n
            .parse::<u64>()
            .map_err(|_| usage(format!("bad --quick-conflicts {n}")))?;
        let quick = bitwright::solve::Config::quick_default().with_max_conflicts(n);
        cfg = cfg.with_quick(Some(quick));
    }
    /// Milliseconds since the command started.
    struct Elapsed(std::time::Instant);
    impl bitwright::engine::Clock for Elapsed {
        fn now_ticks(&self) -> u64 {
            self.0.elapsed().as_millis() as u64
        }
    }
    // Rule files (the host's, or theorems from Lean: `bitwright lean-rules`) take part in
    // solving: a simplifier with them runs before the prover.
    let mut programs = Vec::new();
    for file in a.values("rules") {
        programs.push(vouched_rules(file)?);
    }
    if !programs.is_empty() {
        // (Only then: linking the built-in rules is most of what a small script costs.)
        let mut linked = Engine::builder().builtin();
        let mut groups = Vec::new();
        for (program, ledger) in programs {
            groups.extend(program.groups().iter().map(|g| g.name.clone()));
            linked = linked.program(program, &ledger);
        }
        let groups: Vec<&str> = groups.iter().map(String::as_str).collect();
        let engine = linked
            .strategy(Strategy::deobfuscate().with_rule_groups(&groups))
            .build()
            .map_err(|e| Fail::Err(2, format!("{e}")))?;
        cfg = cfg.with_simplifier(Some(engine));
    }
    if a.flag("cadical") {
        #[cfg(feature = "cadical")]
        {
            cfg = cfg.with_backend(Some(bitwright_cadical::backend()));
        }
        #[cfg(not(feature = "cadical"))]
        return Err(Fail::Err(
            2,
            "--cadical needs a build with the `cadical` feature".into(),
        ));
    }
    let limit = (a.value("timeout"))
        .map(|ms| {
            ms.parse::<u64>()
                .map_err(|_| usage(format!("bad --timeout {ms}")))
        })
        .transpose()?;
    let clock = Elapsed(std::time::Instant::now());
    let mut cx = bitwright::Context::new();
    let mut session = bitwright::smtlib::Session::new(&mut cx, &cfg);
    if let Some(ms) = limit {
        session = session.with_time_limit(&clock, ms);
    }
    let fail = |e: bitwright::Error| Fail::Err(2, format!("{path}: {e}"));
    // Answers kept in a file between runs: read if it is there, written back at the end.
    let store = a.value("answers");
    if let Some(file) = store {
        let known = match std::fs::read_to_string(file) {
            Ok(text) => bitwright::solve::Answers::from_text(&text)
                .map_err(|e| Fail::Err(2, format!("{file}: {e}")))?,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => bitwright::solve::Answers::new(),
            Err(e) => return Err(Fail::Err(2, format!("{file}: {e}"))),
        };
        session = session.with_answers(known);
    }
    let save = |session: &bitwright::smtlib::Session<'_>| -> Result<(), Fail> {
        if let (Some(file), Some(answers)) = (store, session.answers()) {
            std::fs::write(file, answers.to_text())
                .map_err(|e| Fail::Err(2, format!("{file}: {e}")))?;
        }
        Ok(())
    };
    if path != "-" {
        // A file: checked whole before any command runs.
        let src = read(path)?;
        let mut out = String::new();
        session.script(&src, &mut out).map_err(fail)?;
        save(&session)?;
        return Ok(out);
    }
    // Standard input: each command answered as it arrives, for a program on the other end
    // of a pipe that reads an answer before it writes the next command.
    use std::io::{BufRead, Write};
    let (stdin, stdout) = (std::io::stdin(), std::io::stdout());
    let mut line = String::new();
    let mut out = String::new();
    loop {
        line.clear();
        let n = (stdin.lock().read_line(&mut line)).map_err(|e| Fail::Err(2, format!("-: {e}")))?;
        if n == 0 {
            break;
        }
        session.feed(&line, &mut out).map_err(fail)?;
        if !out.is_empty() {
            let mut o = stdout.lock();
            (o.write_all(out.as_bytes()).and_then(|()| o.flush()))
                .map_err(|e| Fail::Err(2, format!("-: {e}")))?;
            out.clear();
        }
        if session.exited() {
            break;
        }
    }
    save(&session)?;
    if session.pending() {
        return Err(Fail::Err(2, "-: the input ends inside a command".into()));
    }
    Ok(String::new())
}

fn lean_rules(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(rest, &["verify"], &["verify"])?;
    let path = a.one("Lean file")?;
    let src = read(path)?;
    if a.flag("verify") {
        // Lean itself: the statements are theorems only if the file checks.
        let run = std::process::Command::new("lean")
            .arg(path)
            .output()
            .map_err(|e| Fail::Err(2, format!("lean: {e}")))?;
        let said = format!(
            "{}{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
        if !run.status.success() || said.contains("sorry") || said.contains("error") {
            return Err(Fail::Err(
                1,
                format!("{path}: Lean does not accept every proof:\n{said}"),
            ));
        }
    }
    Ok(bitwright::rules::lean_import::to_bwr(&src))
}

fn smt(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(rest, &["rule", "widths"], &[])?;
    let path = a.one("rule file")?;
    let src = read(path)?;
    let program = compile(path, &src)?;
    let widths: Option<Vec<u16>> = a
        .value("widths")
        .map(|w| {
            w.split(',')
                .map(|x| x.trim().parse::<u16>())
                .collect::<Result<_, _>>()
                .map_err(|_| usage(format!("bad --widths {w}")))
        })
        .transpose()?;
    let rules: Vec<&Rule> = match a.value("rule") {
        Some(name) => vec![
            program
                .rule(name)
                .ok_or_else(|| Fail::Err(2, format!("no rule {name} in {path}")))?,
        ],
        None => program.rules().iter().collect(),
    };
    if let Some(ws) = &widths {
        // One width per width variable, each 1..=512.
        if ws.iter().any(|&w| w == 0 || w > 512) {
            return Err(usage("--widths are 1..=512"));
        }
        if let Some(r) = rules.iter().find(|r| r.width_vars.len() != ws.len()) {
            return Err(usage(format!(
                "--widths gives {} widths, but {} has {} width variables ({}); \
                 select rules with --rule",
                ws.len(),
                r.name,
                r.width_vars.len(),
                r.width_vars.join(", ")
            )));
        }
    }
    let mut out = String::new();
    let mut count = 0;
    let mut skipped = Vec::new();
    for rule in rules {
        let ws = assignments(rule, widths.as_deref());
        if ws.is_empty() {
            // A solver echoes this instead of answering, so a pipeline that expects only
            // `unsat` sees it.
            writeln!(
                out,
                "(echo \"SKIPPED {}: not admitted at these widths\")\n(reset)",
                rule.name
            )
            .ok();
            skipped.push(rule.name.clone());
        }
        for w in ws {
            let script =
                smtlib::rule_obligation(rule, &w).map_err(|e| Fail::Err(2, e.to_string()))?;
            out.push_str(&script);
            out.push_str("\n(reset)\n");
            count += 1;
        }
    }
    writeln!(out, "; {count} obligations").ok();
    if skipped.is_empty() {
        Ok(out)
    } else {
        writeln!(out, "; {} rules skipped", skipped.len()).ok();
        Err(Fail::Report(out))
    }
}

/// The verifier's configuration from `--widths`, `--conflicts`, `--max-types` and
/// `--certify`.
fn transform_config(a: &Args) -> Result<bitwright::transform::Config, Fail> {
    let mut cfg = bitwright::transform::Config::default();
    if let Some(m) = a.value("max-types") {
        let n = m
            .parse::<usize>()
            .ok()
            .filter(|&n| n > 0)
            .ok_or_else(|| usage(format!("--max-types: {m} is not a positive number")))?;
        cfg = cfg.with_max_types(n);
    }
    if a.flag("certify") {
        cfg = cfg.with_certify(true);
    }
    if let Some(ws) = a.value("widths") {
        let widths = ws
            .split(',')
            .map(|w| w.trim().parse::<u16>().ok().filter(|&w| w > 0))
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| usage(format!("--widths: {ws} is not a list of widths")))?;
        cfg = cfg.with_widths(widths);
    }
    if let Some(c) = a.value("conflicts") {
        let n = c
            .parse::<u64>()
            .map_err(|_| usage(format!("--conflicts: {c} is not a number")))?;
        cfg = cfg.with_conflicts(n);
    }
    Ok(cfg)
}

fn reports(reports: Vec<bitwright::transform::Report>) -> Result<String, Fail> {
    use bitwright::transform::Verdict;
    let mut out = String::new();
    let (mut valid, mut invalid, mut open) = (0, 0, 0);
    for r in &reports {
        out.push_str(&r.to_string());
        match r.verdict() {
            Verdict::Valid => valid += 1,
            Verdict::Invalid(_) => invalid += 1,
            _ => open += 1,
        }
    }
    writeln!(
        out,
        "\n{valid} valid, {invalid} invalid, {open} not decided"
    )
    .ok();
    if invalid == 0 && open == 0 {
        Ok(out)
    } else {
        Err(Fail::Report(out))
    }
}

fn prove(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(
        rest,
        &["widths", "conflicts", "max-types", "certify", "smt"],
        &["certify", "smt"],
    )?;
    let path = a.one("transformation file")?;
    let src = read(path)?;
    let cfg = transform_config(&a)?;
    let ts = bitwright::transform::parse_transforms(&src)
        .map_err(|e| Fail::Err(2, format!("{path}: {e}")))?;
    if a.flag("smt") {
        return smt_scripts(&ts, &cfg, String::new());
    }
    reports(
        ts.iter()
            .map(|t| bitwright::transform::verify(t, &cfg))
            .collect(),
    )
}

/// Each transformation's final questions as SMT-LIB, one script per type assignment,
/// separated by `(reset)`, after `out` (echoes already written). A transformation without
/// them is echoed, so that a pipeline that expects only `unsat` sees it.
fn smt_scripts(
    ts: &[bitwright::transform::ir::Transform],
    cfg: &bitwright::transform::Config,
    mut out: String,
) -> Result<String, Fail> {
    let mut missing = usize::from(!out.is_empty());
    let mut count = 0;
    for t in ts {
        match bitwright::transform::smt(t, cfg) {
            Ok(scripts) => {
                for (label, script) in scripts {
                    let quoted = label.replace('"', "'");
                    match script {
                        Ok(script) => {
                            writeln!(out, "(echo \"{quoted}\")").ok();
                            out.push_str(&script);
                            out.push_str("(reset)\n");
                            count += 1;
                        }
                        Err(why) => {
                            let why = why.replace('"', "'");
                            writeln!(out, "(echo \"NO QUESTION {quoted}: {why}\")\n(reset)").ok();
                            missing += 1;
                        }
                    }
                }
            }
            Err(why) => {
                let quoted = format!("{}: {why}", t.name).replace('"', "'");
                writeln!(out, "(echo \"NO QUESTION {quoted}\")\n(reset)").ok();
                missing += 1;
            }
        }
    }
    writeln!(out, "; {count} questions").ok();
    if missing == 0 {
        Ok(out)
    } else {
        writeln!(out, "; some transformations have no questions").ok();
        Err(Fail::Report(out))
    }
}

fn lift(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse_with_synthesis(rest, &["from", "function"], &["standard", "decompile"])?;
    if a.flag("standard") && a.flag("decompile") {
        return Err(usage("--standard and --decompile exclude each other"));
    }
    let synth = synth_config(&a)?;
    let path = a.one("file")?;
    let text = read(path)?;
    let from = match a.value("from") {
        Some(f) => f.to_string(),
        None => match std::path::Path::new(path)
            .extension()
            .and_then(|e| e.to_str())
        {
            Some("ll") => "llvm".into(),
            Some("vex") => "vex".into(),
            Some("pcode" | "p-code") => "pcode".into(),
            _ => {
                return Err(usage(
                    "--from pcode, vex or llvm (the extension says nothing)",
                ));
            }
        },
    };
    let mut cx = Context::new();
    let block = match from.as_str() {
        "pcode" => bitwright::lift::pcode(&mut cx, &text),
        "vex" => bitwright::lift::vex(&mut cx, &text),
        "llvm" => bitwright::lift::llvm(&mut cx, &text, a.value("function")),
        f => return Err(usage(format!("--from {f}: pcode, vex or llvm"))),
    }
    .map_err(|e| Fail::Err(2, format!("{path}: {e}")))?;
    let mut builder = Engine::builder().builtin();
    let strategy = if a.flag("standard") {
        Strategy::standard()
    } else if a.flag("decompile") {
        Strategy::decompile()
    } else {
        let trust = MbaTrust::default().with_backend_certificates(false);
        builder = builder.mba_solver(Arc::new(NormalFormSolver::default()));
        Strategy::deobfuscate().with_mba(MbaConfig::default().with_trust(trust))
    };
    let engine = builder
        .strategy(strategy)
        .build()
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    // `at`: what the expression is, for a note.
    let simplify = |cx: &mut Context, e, at: &dyn Display| -> Result<String, Fail> {
        let mut r = engine
            .simplify(cx, e)
            .map_err(|e| Fail::Err(2, format!("{e}")))?
            .expr;
        if let Some(cfg) = &synth {
            r = synthesized(
                cx,
                r,
                cfg,
                &Assumptions::new(),
                &format_args!("{path}: {at}: "),
            )?;
        }
        Ok(cx.display(r).to_string())
    };
    let mut out = String::new();
    for (name, e) in &block.outputs {
        let s = simplify(&mut cx, *e, name)?;
        writeln!(out, "{name} = {s}").ok();
    }
    for (k, (addr, v)) in block.stores.iter().enumerate() {
        let sa = simplify(&mut cx, *addr, &format_args!("store {} address", k + 1))?;
        let sv = simplify(&mut cx, *v, &format_args!("store {} value", k + 1))?;
        writeln!(out, "store [{sa}] = {sv}").ok();
    }
    for (k, (c, t)) in block.exits.iter().enumerate() {
        let sc = simplify(&mut cx, *c, &format_args!("exit {} condition", k + 1))?;
        let st = simplify(&mut cx, *t, &format_args!("exit {} target", k + 1))?;
        writeln!(out, "exit to {st} if {sc}").ok();
    }
    if let Some(n) = block.next {
        let s = simplify(&mut cx, n, &"next")?;
        writeln!(out, "next = {s}").ok();
    }
    Ok(out)
}

fn infer(rest: &[String]) -> Result<String, Fail> {
    use bitwright::transform::Verdict;
    let a = Args::parse(
        rest,
        &["widths", "conflicts", "max-types", "certify"],
        &["certify"],
    )?;
    let path = a.one("transformation file")?;
    let src = read(path)?;
    let cfg = transform_config(&a)?;
    let ts = bitwright::transform::parse_transforms(&src)
        .map_err(|e| Fail::Err(2, format!("{path}: {e}")))?;
    let mut out = String::new();
    let mut ok = true;
    for t in &ts {
        let i = bitwright::transform::infer(t, &cfg)
            .map_err(|e| Fail::Err(2, format!("{}: {e}", t.name)))?;
        let verdict = i.report.as_ref().map(|r| r.verdict());
        let (pos, neg) = i.examples;
        match (&i.pre, verdict) {
            (_, None) => {
                ok = false;
                writeln!(
                    out,
                    "none         {}  (no symbolic constants, or no valid value)",
                    t.name
                )
                .ok();
            }
            (None, Some(Verdict::Valid)) => {
                writeln!(out, "not needed   {}  (valid as it is)", t.name).ok();
            }
            (Some(p), Some(Verdict::Valid)) => {
                let how = if i.weakest {
                    "weakest found"
                } else {
                    "some valid values excluded"
                };
                writeln!(
                    out,
                    "Pre: {p}\n             {}  ({how}; {pos} valid and {neg} invalid examples)",
                    t.name
                )
                .ok();
            }
            (p, Some(v)) => {
                ok = false;
                let what = match v {
                    Verdict::Invalid(cx) => format!("still invalid:\n{cx}"),
                    Verdict::Unknown(w) | Verdict::Unsupported(w) => format!("not decided: {w}"),
                    Verdict::Valid => unreachable!("handled"),
                };
                writeln!(
                    out,
                    "Pre: {}\n             {}  {what}",
                    p.as_deref().unwrap_or("(none)"),
                    t.name
                )
                .ok();
            }
        }
    }
    if ok { Ok(out) } else { Err(Fail::Report(out)) }
}

fn tv(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(
        rest,
        &["conflicts", "max-types", "certify", "smt"],
        &["certify", "smt"],
    )?;
    let (first, second) = match a.pos.as_slice() {
        [p] => (read(p)?, None),
        [p, q] => (read(p)?, Some(read(q)?)),
        _ => return Err(usage("expected one or two LLVM IR files")),
    };
    let cfg = transform_config(&a)?;
    if a.flag("smt") {
        // Each pair that reads; one that does not is echoed with its error.
        let pairs = bitwright::transform::pairs_each(&first, second.as_deref())
            .map_err(|e| Fail::Err(2, e.to_string()))?;
        let mut ts = Vec::new();
        let mut echoed = String::new();
        for (name, t) in pairs {
            match t {
                Ok(t) => ts.push(t),
                Err(e) => {
                    let quoted = format!("{name}: {e}").replace('"', "'");
                    writeln!(echoed, "(echo \"NO QUESTION {quoted}\")\n(reset)").ok();
                }
            }
        }
        return smt_scripts(&ts, &cfg, echoed);
    }
    let checked = bitwright::transform::validate(&first, second.as_deref(), &cfg)
        .map_err(|e| Fail::Err(2, e.to_string()))?;
    reports(checked)
}

fn lean(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(rest, &["at"], &[])?;
    let at = match a.value("at") {
        Some(v) => Some(
            v.parse::<u16>()
                .ok()
                .filter(|&w| w > 0)
                .ok_or_else(|| usage(format!("--at: {v} is not a width")))?,
        ),
        None => None,
    };
    let files: Vec<(String, String)> = match a.pos.as_slice() {
        [] => builtin_sources()
            .iter()
            .map(|(n, s, _)| (n.to_string(), s.to_string()))
            .collect(),
        [p] => vec![(p.clone(), read(p)?)],
        _ => return Err(usage("expected at most one rule file")),
    };
    let programs = files
        .iter()
        .map(|(path, src)| compile(path, src))
        .collect::<Result<Vec<_>, _>>()?;
    let refs: Vec<&RuleProgram> = programs.iter().collect();
    Ok(bitwright::rules::lean::lean(&refs, at))
}

fn catalog(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(rest, &[], &[])?;
    let files: Vec<(String, String)> = match a.pos.as_slice() {
        [] => builtin_sources()
            .iter()
            .map(|(n, s, _)| (n.to_string(), s.to_string()))
            .collect(),
        [p] => vec![(p.clone(), read(p)?)],
        _ => return Err(usage("expected at most one rule file")),
    };
    let mut out = String::from(
        "# Rule catalog\n\n<!-- Generated by `bitwright catalog`; do not edit. -->\n\n",
    );
    if a.pos.is_empty() {
        out.push_str(
            "The built-in rules: `core.bwr`, the local rules the engine links by default, and \
             `eqsat.bwr`, the equations of the equality-saturation search. Every rule is \
             checked (and recorded in the file's proof ledger) and every example holds.\n\n",
        );
    }
    for (path, src) in &files {
        let program = compile(path, src)?;
        writeln!(out, "## `{path}`\n").ok();
        for g in program.groups() {
            writeln!(out, "### {}\n", g.name).ok();
            for &i in &g.rules {
                let r = &program.rules()[i];
                let short = r.name.rsplit("::").next().unwrap_or(&r.name);
                let kind = match (r.kind, r.is_directed()) {
                    (RuleKind::Rewrite, _) if r.float_values => {
                        "rule (`#[float_values]`: equal as floats, applied only on request)"
                    }
                    (RuleKind::Rewrite, _) => "rule",
                    (RuleKind::Identity, true) => "identity (directed and search)",
                    (RuleKind::Identity, false) => "identity (search only)",
                    _ => "equation",
                };
                writeln!(out, "#### `{short}` — {kind}\n").ok();
                for line in r.doc.lines() {
                    writeln!(out, "{}", line.trim()).ok();
                }
                if !r.doc.is_empty() {
                    out.push('\n');
                }
                let text = src.get(r.span.0..r.span.1).unwrap_or("");
                // The rule's own text, without its doc comment and attributes.
                let body: Vec<&str> = text
                    .lines()
                    .map(str::trim_end)
                    .filter(|l| {
                        let t = l.trim_start();
                        !t.starts_with("///") && !t.starts_with("#[")
                    })
                    .collect();
                writeln!(out, "```text\n{}\n```\n", dedent(&body)).ok();
                for (i, o) in &r.examples {
                    writeln!(out, "- `{i}` → `{o}`").ok();
                }
                if !r.examples.is_empty() {
                    out.push('\n');
                }
            }
        }
    }
    Ok(out)
}

fn dedent(lines: &[&str]) -> String {
    let indent = lines
        .iter()
        .filter(|l| !l.trim().is_empty())
        .map(|l| l.len() - l.trim_start().len())
        .min()
        .unwrap_or(0);
    lines
        .iter()
        .map(|l| l.get(indent..).unwrap_or(l.trim_start()))
        .collect::<Vec<_>>()
        .join("\n")
}

fn simplify(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse_with_synthesis(
        rest,
        &["width", "assume", "rules", "file", "jobs", "trace"],
        &[
            "deobfuscate",
            "standard",
            "decompile",
            "compile",
            "classes",
            "no-context-push",
            "float-values",
        ],
    )?;
    let synth = synth_config(&a)?;
    if [
        a.flag("standard"),
        a.flag("deobfuscate"),
        a.flag("decompile"),
        a.flag("compile"),
    ]
    .iter()
    .filter(|&&f| f)
    .count()
        > 1
    {
        return Err(usage(
            "--standard, --decompile, --compile and --deobfuscate exclude each other",
        ));
    }
    // One expression, or a file of them (one per line; blank lines and `#` comments kept).
    let file = a.value("file");
    let trace = a.value("trace");
    let lines: Vec<String> = match file {
        Some(path) => {
            if !a.pos.is_empty() {
                return Err(usage("--file replaces the expression"));
            }
            let text = if path == "-" {
                std::io::read_to_string(std::io::stdin())
                    .map_err(|e| Fail::Err(2, format!("stdin: {e}")))?
            } else {
                read(path)?
            };
            text.lines().map(str::to_string).collect()
        }
        None => {
            if a.value("jobs").is_some() {
                return Err(usage("--jobs goes with --file"));
            }
            vec![a.one("expression")?.to_string()]
        }
    };
    let jobs: usize = match a.value("jobs") {
        Some(j) => j.parse().map_err(|_| usage(format!("bad --jobs {j}")))?,
        None => 0,
    };
    let w: u16 = match a.value("width") {
        Some(w) => w.parse().map_err(|_| usage(format!("bad --width {w}")))?,
        None => 64,
    };
    let width = Width::new(w).map_err(|_| usage("the width must be 1..=512"))?;
    let mut cx = Context::new();
    let o = ParseOptions::width(width);
    let expression =
        |l: &str| file.is_none() || (!l.trim().is_empty() && !l.trim_start().starts_with('#'));
    let mut exprs = Vec::new();
    for (k, l) in lines.iter().enumerate() {
        if expression(l) {
            let e = cx.parse(l, &o).map_err(|e| match file {
                Some(path) => Fail::Err(2, format!("{path}:{}: {e}", k + 1)),
                None => Fail::Err(2, format!("{e}")),
            })?;
            exprs.push(e);
        }
    }
    let mut assumptions = Assumptions::new();
    for p in a.values("assume") {
        let p = cx
            .parse(p, &o)
            .map_err(|e| Fail::Err(2, format!("--assume {p}: {e}")))?;
        assumptions
            .assume_true(&mut cx, p)
            .map_err(|e| Fail::Err(2, format!("--assume: {e} (a predicate is 1 bit wide)")))?;
    }
    if let Some(c) = assumptions.conflict() {
        return Err(Fail::Err(
            1,
            format!(
                "the assumptions contradict each other ({})",
                constraint_ids(c)
            ),
        ));
    }
    let mut builder = Engine::builder().builtin();
    let mut strategy = if a.flag("standard") {
        Strategy::standard()
    } else if a.flag("decompile") {
        Strategy::decompile()
    } else if a.flag("compile") {
        Strategy::compile()
    } else {
        // The MBA service with the native solver, on bitwright's own evidence only.
        let trust = MbaTrust::default().with_backend_certificates(false);
        builder = builder.mba_solver(Arc::new(NormalFormSolver::default()));
        Strategy::deobfuscate().with_mba(MbaConfig::default().with_trust(trust))
    };
    if a.flag("classes") && !strategy.phases.iter().any(|p| matches!(p, Phase::Classes)) {
        strategy.phases.push(Phase::Classes);
    }
    if a.flag("no-context-push") {
        strategy = strategy.with_context_push(false);
    }
    let mut groups = Vec::new();
    // The rule files' text and ledgers, for a trace's rule cards.
    let mut sources: Vec<(String, Ledger)> = Vec::new();
    for path in a.values("rules") {
        let (program, ledger) = vouched_rules(path)?;
        groups.extend(program.groups().iter().map(|g| g.name.clone()));
        builder = builder.program(program, &ledger);
        if trace.is_some() {
            sources.push((read(path)?, ledger));
        }
    }
    if !groups.is_empty() {
        let groups: Vec<&str> = groups.iter().map(String::as_str).collect();
        strategy = strategy.with_rule_groups(&groups);
    }
    strategy = strategy.with_float_values(a.flag("float-values"));
    let engine = builder
        .strategy(strategy)
        .build()
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    // A file's expressions each on its own, on threads; one expression as before, recorded
    // with `--trace`.
    // A file's expressions each on its own, on threads; one expression as before. With
    // `--trace`, each runs alone in a context of its own, one after the other, recorded.
    let outs = match trace {
        Some(path) => {
            let mut text = String::new();
            let mut outs = Vec::with_capacity(exprs.len());
            for &e in &exprs {
                let (out, t) = traced(&engine, &mut cx, e, &assumptions, &sources)
                    .map_err(|e| Fail::Err(2, format!("{e}")))?;
                outs.push(out);
                text.push_str(&t);
            }
            std::fs::write(path, text).map_err(|e| Fail::Err(2, format!("{path}: {e}")))?;
            outs
        }
        None => {
            match file {
                Some(_) => engine.run_each(
                    &mut cx,
                    &exprs,
                    Each::default()
                        .with_threads(jobs)
                        .with_assumptions(&assumptions),
                ),
                None => engine.run(
                    &mut cx,
                    &exprs,
                    Run::default().with_assumptions(&assumptions),
                ),
            }
            .map_err(|e| Fail::Err(2, format!("{e}")))?
            .roots
        }
    };
    let mut outs = outs.into_iter();
    let mut report = String::new();
    for (k, l) in lines.iter().enumerate() {
        if !expression(l) {
            writeln!(report, "{l}").unwrap_or(());
            continue;
        }
        let Some(out) = outs.next() else {
            break;
        };
        // Then, on request, a proved improvement under the selected synthesis objective.
        let mut result = out.expr;
        if let Some(cfg) = &synth {
            result = match file {
                Some(path) => synthesized(
                    &mut cx,
                    result,
                    cfg,
                    &assumptions,
                    &format_args!("{path}:{}: ", k + 1),
                )?,
                None => synthesized(&mut cx, result, cfg, &assumptions, &"")?,
            };
        }
        let mut text = format!("{}", cx.display(result));
        if file.is_some() {
            // One line per line read (`let` bindings end in `;`).
            text = text.replace('\n', " ");
        }
        if result != out.expr && !assumptions.is_empty() {
            // Synthesis proves under the whole set and does not report a smaller proof core.
            let ids = assumptions
                .constraints()
                .map(|(id, _, _)| id.index().to_string())
                .collect::<Vec<_>>();
            text.push_str(&format!("    # relies on {}", ids.join(", ")));
        } else if !out.relies_on.is_none() {
            text.push_str(&format!(
                "    # relies on {}",
                constraint_ids(out.relies_on)
            ));
        }
        writeln!(report, "{text}").unwrap_or(());
    }
    Ok(report)
}

/// Runs `engine` on `e` alone, in a context of its own (with the assumptions carried over), and
/// records the run: the outcome, its expression back in `cx`, and the trace (with the passes'
/// reasoning and the facts of the nodes it names).
fn traced(
    engine: &Engine,
    cx: &mut Context,
    e: Expr,
    assumptions: &Assumptions,
    sources: &[(String, Ledger)],
) -> Result<(bitwright::engine::RootOutcome, String), bitwright::Error> {
    let mut own = Context::new();
    let x = own.import(cx, &[e])?[0];
    let mut a = Assumptions::new();
    for (_, c, facts) in assumptions.constraints() {
        let c = own.import(cx, &[c])?[0];
        a.assume(&mut own, c, facts)?;
    }
    let mut t = Trace::new(engine).with_explanations(true).with_facts(true);
    for (src, ledger) in sources {
        t = t.with_source(src, Some(ledger));
    }
    t.with_assumptions(&mut own, &a)?;
    let outcome = engine.run(
        &mut own,
        &[x],
        Run::default().with_assumptions(&a).with_observer(&mut t),
    )?;
    let text = t.to_jsonl(&mut own, &[x], &outcome)?;
    let mut out = outcome.roots[0];
    out.expr = cx.import(&own, &[out.expr])?[0];
    Ok((out, text))
}

/// The synthesis configuration, or `None` without a synthesis mode.
fn synth_config(a: &Args) -> Result<Option<bitwright::synth::Config>, Fail> {
    let enabled = a.flag("synth") || a.flag("synth-mixed") || a.flag("synth-bit-work");
    let needs_mode = |name: &str| {
        usage(format!(
            "--{name} goes with --synth, --synth-mixed or --synth-bit-work"
        ))
    };
    let budget = |name: &str| -> Result<Option<u64>, Fail> {
        let Some(v) = a.value(name) else {
            return Ok(None);
        };
        if !enabled {
            return Err(needs_mode(name));
        }
        v.parse()
            .map(Some)
            .map_err(|_| usage(format!("--{name}: {v} is not a number")))
    };
    let (conflicts, propagations, max_size) = (
        budget("synth-conflicts")?,
        budget("synth-propagations")?,
        budget("synth-max-size")?,
    );
    for flag in ["synth-rotations", "synth-bitops", "synth-extended"] {
        if a.flag(flag) && !enabled {
            return Err(needs_mode(flag));
        }
    }
    if !enabled {
        return Ok(None);
    }
    let mut cfg = if a.flag("synth-extended") {
        bitwright::synth::Config::extended()
    } else {
        bitwright::synth::Config::default()
    };
    if a.flag("synth-bit-work") {
        cfg = cfg.with_bit_work();
    } else if a.flag("synth-mixed") {
        cfg = cfg.with_mixed_widths(true);
    }
    if let Some(n) = max_size {
        let n = u8::try_from(n).map_err(|_| usage(format!("bad --synth-max-size {n}")))?;
        cfg = cfg.with_max_size(n);
    }
    if a.flag("synth-rotations") {
        cfg = cfg.with_rotations(true);
    }
    if a.flag("synth-bitops") {
        cfg = cfg.with_bitops(true);
    }
    if let Some(n) = conflicts {
        cfg = cfg.with_conflicts(n);
    }
    if let Some(n) = propagations {
        cfg = cfg.with_propagations(n);
    }
    Ok(Some(cfg))
}

fn saturate_cmd(rest: &[String]) -> Result<String, Fail> {
    use bitwright::eqsat::{CostModel, ExtractionMode, SaturateConfig, Saturator, SearchRun};
    const CORE_GROUPS: &[&str] = &[
        "eqsat.assoc",
        "eqsat.distrib",
        "eqsat.distrib_and",
        "eqsat.distrib_or",
        "eqsat.negation",
        "eqsat.cancel",
    ];
    const EXTENDED_GROUPS: &[&str] = &[
        "eqsat.casts",
        "eqsat.shifts",
        "eqsat.select",
        "eqsat.cmp",
        "eqsat.bitops",
        "eqsat.facts",
    ];
    let a = Args::parse(
        rest,
        &[
            "width",
            "dag",
            "latency",
            "bit-work",
            "extended",
            "iterations",
            "groups",
            "assume",
        ],
        &["dag", "latency", "bit-work", "extended"],
    )?;
    if ["dag", "latency", "bit-work"]
        .iter()
        .filter(|name| a.flag(name))
        .count()
        > 1
    {
        return Err(usage("--dag, --latency and --bit-work exclude each other"));
    }
    let expr_text = a.one("expression")?;
    let w: u16 = match a.value("width") {
        Some(w) => w.parse().map_err(|_| usage(format!("bad --width {w}")))?,
        None => 64,
    };
    let width = Width::new(w).map_err(|_| usage("the width must be 1..=512"))?;
    let mut cx = Context::new();
    let o = ParseOptions::width(width);
    let root = cx
        .parse(expr_text, &o)
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    let mut assumptions = Assumptions::new();
    for p in a.values("assume") {
        let pe = cx
            .parse(p, &o)
            .map_err(|e| Fail::Err(2, format!("--assume {p}: {e}")))?;
        assumptions
            .assume_true(&mut cx, pe)
            .map_err(|e| Fail::Err(2, format!("--assume: {e}")))?;
    }
    let groups: Vec<String> = if let Some(g) = a.value("groups") {
        g.split(',')
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(ToString::to_string)
            .collect()
    } else if a.flag("extended") {
        CORE_GROUPS
            .iter()
            .chain(EXTENDED_GROUPS.iter())
            .map(|s| (*s).to_string())
            .collect()
    } else {
        CORE_GROUPS.iter().map(|s| (*s).to_string()).collect()
    };
    let mut needs_extended = a.flag("extended");
    for name in &groups {
        if EXTENDED_GROUPS.contains(&name.as_str()) {
            needs_extended = true;
        } else if !CORE_GROUPS.contains(&name.as_str()) {
            return Err(Fail::Err(2, format!("unknown eqsat group `{name}`")));
        }
    }
    let refs: Vec<&str> = groups.iter().map(String::as_str).collect();
    let mut cfg = if needs_extended {
        SaturateConfig::extended()
    } else {
        SaturateConfig::default()
    };
    if let Some(n) = a.value("iterations") {
        let n: u8 = n
            .parse()
            .map_err(|_| usage(format!("bad --iterations {n}")))?;
        cfg = cfg.with_iterations(n);
    }
    let (mut sat, _) = Saturator::builtin_groups(&refs, cfg);
    let model = if a.flag("dag") {
        CostModel::dag_size()
    } else if a.flag("latency") {
        CostModel::latency()
    } else if a.flag("bit-work") {
        CostModel::bit_work()
    } else {
        CostModel::ast_size().with_mode(ExtractionMode::Tree)
    };
    sat = sat.with_cost_model(model);
    let mut run = SearchRun::default();
    if !assumptions.is_empty() {
        run = run.with_assumptions(&assumptions);
    }
    let rep = sat
        .search(&mut cx, &[root], run)
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    let out = rep.roots[0].candidate.unwrap_or(root);
    Ok(format!("{}\n", cx.display(out)))
}

fn cases_cmd(rest: &[String]) -> Result<String, Fail> {
    let a = Args::parse(
        rest,
        &[
            "width",
            "standard",
            "decompile",
            "compile",
            "deobfuscate",
            "assume",
            "max-depth",
            "max-leaves",
        ],
        &["standard", "decompile", "compile", "deobfuscate"],
    )?;
    if [
        a.flag("standard"),
        a.flag("decompile"),
        a.flag("compile"),
        a.flag("deobfuscate"),
    ]
    .iter()
    .filter(|&&f| f)
    .count()
        > 1
    {
        return Err(usage(
            "--standard, --decompile, --compile and --deobfuscate exclude each other",
        ));
    }
    let expr_text = a.one("expression")?;
    let w: u16 = match a.value("width") {
        Some(w) => w.parse().map_err(|_| usage(format!("bad --width {w}")))?,
        None => 64,
    };
    let width = Width::new(w).map_err(|_| usage("the width must be 1..=512"))?;
    let mut cx = Context::new();
    let o = ParseOptions::width(width);
    let root = cx
        .parse(expr_text, &o)
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    let mut assumptions = Assumptions::new();
    for p in a.values("assume") {
        let pe = cx
            .parse(p, &o)
            .map_err(|e| Fail::Err(2, format!("--assume {p}: {e}")))?;
        assumptions
            .assume_true(&mut cx, pe)
            .map_err(|e| Fail::Err(2, format!("--assume: {e}")))?;
    }
    if let Some(c) = assumptions.conflict() {
        return Err(Fail::Err(
            1,
            format!(
                "the assumptions contradict each other ({})",
                constraint_ids(c)
            ),
        ));
    }
    let mut cfg = bitwright::cases::Config::default();
    if let Some(d) = a.value("max-depth") {
        let d: u8 = d
            .parse()
            .map_err(|_| usage(format!("bad --max-depth {d}")))?;
        cfg = cfg.with_max_depth(d);
    }
    if let Some(l) = a.value("max-leaves") {
        let l: usize = l
            .parse()
            .map_err(|_| usage(format!("bad --max-leaves {l}")))?;
        cfg = cfg.with_max_leaves(l);
    }
    let mut builder = Engine::builder().builtin();
    let strategy = if a.flag("standard") {
        Strategy::standard()
    } else if a.flag("decompile") {
        Strategy::decompile()
    } else if a.flag("compile") {
        Strategy::compile()
    } else {
        let trust = MbaTrust::default().with_backend_certificates(false);
        builder = builder.mba_solver(Arc::new(NormalFormSolver::default()));
        Strategy::deobfuscate().with_mba(MbaConfig::default().with_trust(trust))
    };
    let engine = builder
        .strategy(strategy)
        .build()
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    let assump = (!assumptions.is_empty()).then_some(&assumptions);
    let dec = bitwright::cases::decompose(&mut cx, &engine, root, assump, &cfg)
        .map_err(|e| Fail::Err(2, format!("{e}")))?;
    // Each case on one line, its path one expression (the conjunction of its guards, as the
    // printer writes it: shared parts in `let`s, operands parenthesized as they parse).
    let one_line = |cx: &Context, e: Expr| cx.display(e).to_string().replace('\n', " ");
    let mut out = String::new();
    for (path, leaf) in dec.cases.leaves() {
        let mut cond: Option<Expr> = None;
        for (g, holds) in path {
            let c = if holds {
                g
            } else {
                cx.not(g).map_err(|e| Fail::Err(2, format!("{e}")))?
            };
            cond = Some(match cond {
                None => c,
                Some(p) => cx.and(p, c).map_err(|e| Fail::Err(2, format!("{e}")))?,
            });
        }
        match cond {
            None => writeln!(out, "{}", one_line(&cx, leaf)).ok(),
            Some(c) => writeln!(out, "when {} => {}", one_line(&cx, c), one_line(&cx, leaf)).ok(),
        };
    }
    Ok(out)
}

/// The proved improvement synthesis finds for `e`, else `e`. When it finds none
/// and a candidate equal at every sample was left unproved, a note on stderr names it (`at`:
/// where `e` comes from, as a prefix).
fn synthesized(
    cx: &mut Context,
    e: Expr,
    cfg: &bitwright::synth::Config,
    assumptions: &Assumptions,
    at: &dyn Display,
) -> Result<Expr, Fail> {
    let report = if assumptions.is_empty() {
        bitwright::synth::synthesize_report(cx, e, cfg)
    } else {
        bitwright::synth::synthesize_report_with(cx, e, cfg, assumptions)
    }
    .map_err(|e| Fail::Err(2, format!("{e}")))?;
    if let Some(s) = report.found {
        return Ok(s);
    }
    let Some((c, why)) = report.unproved else {
        return Ok(e);
    };
    let mut note = format!(
        "{at}note: synthesis left `{}` unproved",
        cx.display(c).to_string().replace('\n', " ")
    );
    match why.reason() {
        Unknown::Budget {
            conflicts,
            propagations,
        } => write!(
            note,
            ": its proof ran out of the budget (conflicts: {conflicts}, propagations: \
             {propagations}); a larger --synth-conflicts or --synth-propagations may prove it"
        ),
        _ => write!(note, ": {why}"),
    }
    .ok();
    eprintln!("{note}");
    Ok(e)
}

/// A rule file for `simplify --rules`, with the ledger vouching for it: `<path>.proof` if it
/// exists, else the checker's, which must find every rule sound.
fn vouched_rules(path: &str) -> Result<(RuleProgram, Ledger), Fail> {
    let src = read(path)?;
    let program = compile(path, &src)?;
    let proof = format!("{path}.proof");
    if std::path::Path::new(&proof).exists() {
        let ledger =
            Ledger::parse(&read(&proof)?).map_err(|e| Fail::Err(2, format!("{proof}: {e}")))?;
        if let Some(r) = program
            .rules()
            .iter()
            .find(|r| !ledger.vouches_for(&r.name, r.id))
        {
            return Err(Fail::Err(
                1,
                format!(
                    "{proof} does not vouch for {} (changed since it was written? run `bitwright check {path} --ledger {proof}`)",
                    r.name
                ),
            ));
        }
        return Ok((program, ledger));
    }
    let checks = check_program(&program, &CheckConfig::default());
    let mut bad = String::new();
    for c in &checks {
        match &c.verdict {
            Verdict::Sound => {}
            Verdict::Unsound(cx) => writeln!(bad, "UNSOUND       {}  {cx}", c.name).unwrap_or(()),
            Verdict::Inconclusive(why) => {
                writeln!(bad, "inconclusive  {}  ({why})", c.name).unwrap_or(())
            }
            _ => writeln!(bad, "inconclusive  {}", c.name).unwrap_or(()),
        }
    }
    if !bad.is_empty() {
        return Err(Fail::Err(
            1,
            format!("{path}: not every rule is sound\n{bad}"),
        ));
    }
    Ok((program, Ledger::from_checks(&checks)))
}

/// The indices of the `--assume` options (from 0) a reliance names.
fn constraint_ids(r: Reliance) -> String {
    let (ids, rest) = r.indices();
    let mut ids: Vec<String> = ids.map(|i| i.to_string()).collect();
    if rest {
        ids.push("63 and later".into());
    }
    ids.join(", ")
}
