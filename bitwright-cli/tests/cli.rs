//! The `bitwright` binary, end to end.

use std::path::PathBuf;
use std::process::Command;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_bitwright"))
}

/// Runs `bitwright args…`: (exit code, stdout, stderr).
fn run(args: &[&str]) -> (i32, String, String) {
    let o = bin().args(args).output().unwrap();
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

fn file(name: &str, text: &str) -> String {
    let p: PathBuf = [env!("CARGO_TARGET_TMPDIR"), name].iter().collect();
    std::fs::write(&p, text).unwrap();
    p.to_string_lossy().into_owned()
}

const SOUND: &str = "bitwright 1;
group demo {
    /// Absorption.
    #[example(\"p & (p | q)\" => \"p\")]
    rule absorb<W>(x: W, y: W) { x & (x | y) => x }
    #[allow(BW0407)]
    rule mask<W>(x: W, c: const W) { x & c => x if zero_bits(x, ~c) }
}
";

const UNSOUND: &str = "bitwright 1;
group bad {
    #[allow(BW0407)]
    rule add_is_or<W>(x: W, y: W) { x + y => x | y }
}
";

#[test]
fn usage_errors_exit_2() {
    let (code, _, err) = run(&[]);
    assert_eq!(code, 2);
    assert!(err.contains("usage: bitwright"));
    assert_eq!(run(&["frobnicate"]).0, 2);
    assert_eq!(run(&["check"]).0, 2);
    assert_eq!(run(&["check", "--bogus", "x"]).0, 2);
    assert_eq!(run(&["check", "/nonexistent/rules.bwr"]).0, 2);
    let (code, out, _) = run(&["help"]);
    assert_eq!(code, 0);
    assert!(out.contains("commands:"));
}

#[test]
fn explain_prints_the_code() {
    let (code, out, _) = run(&["explain", "bw0106"]);
    assert_eq!(code, 0);
    assert!(out.starts_with("BW0106: "), "{out}");
    assert_eq!(run(&["explain", "BW9999"]).0, 2);
}

#[test]
fn check_reports_verdicts_and_ledgers() {
    let good = file("good.bwr", SOUND);
    let (code, out, err) = run(&["check", &good]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("sound         demo::absorb"), "{out}");
    assert!(
        out.contains("2 sound, 0 unsound, 0 inconclusive, 0 failed examples"),
        "{out}"
    );
    // Write a ledger, then compare against it.
    let ledger: PathBuf = [env!("CARGO_TARGET_TMPDIR"), "good.bwr.proof"]
        .iter()
        .collect();
    let ledger = ledger.to_string_lossy().into_owned();
    assert_eq!(run(&["check", &good, "--ledger", &ledger]).0, 0);
    let (code, out, _) = run(&["check", &good, "--against", &ledger]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("is up to date"));
    // A changed rule no longer matches the ledger.
    let changed = file(
        "changed.bwr",
        &SOUND.replace("x & (x | y) => x", "x | (x & y) => x"),
    );
    let (code, out, _) = run(&["check", &changed, "--against", &ledger]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("differs"), "{out}");
    // A wrong example fails the check.
    let wrong = file(
        "wrong_example.bwr",
        &SOUND.replace("\"p & (p | q)\" => \"p\"", "\"p & (p | q)\" => \"q\""),
    );
    let (code, out, _) = run(&["check", &wrong]);
    assert_eq!(code, 1, "{out}");
    assert!(
        out.contains("example: `p & (p | q)` gave `p`, expected `q`"),
        "{out}"
    );
    // An unsound rule fails with a counterexample.
    let bad = file("bad.bwr", UNSOUND);
    let (code, out, _) = run(&["check", &bad]);
    assert_eq!(code, 1);
    assert!(out.contains("UNSOUND       bad::add_is_or"), "{out}");
}

#[test]
fn lint_renders_diagnostics() {
    let broken = file(
        "broken.bwr",
        "bitwright 1;\ngroup g {\n    rule r<W>(x: W) { x => x + x }\n}\n",
    );
    let (code, _, err) = run(&["lint", &broken]);
    assert_eq!(code, 1);
    assert!(err.contains("error[BW0302]"), "{err}");
    assert!(err.contains("broken.bwr:3:"), "{err}");
    let noted = file(
        "noted.bwr",
        "bitwright 1;\ngroup g {\n    rule r<W>(x: W) { x & x => x }\n}\n",
    );
    let (code, out, _) = run(&["lint", &noted]);
    assert_eq!(code, 0);
    assert!(out.contains("BW0407") && out.contains("1 rules"), "{out}");
}

#[test]
fn smt_prints_one_obligation_per_admitted_assignment() {
    let good = file("smt.bwr", SOUND);
    let (code, out, _) = run(&["smt", &good]);
    assert_eq!(code, 0);
    assert_eq!(out.matches("(check-sat)").count(), 6, "{out}");
    assert!(out.ends_with("; 6 obligations\n"));
    let (code, out, _) = run(&["smt", &good, "--rule", "demo::mask", "--widths", "13"]);
    assert_eq!(code, 0);
    assert_eq!(out.matches("(check-sat)").count(), 1);
    assert!(out.contains("(_ BitVec 13)"));
    assert_eq!(run(&["smt", &good, "--rule", "demo::nope"]).0, 2);
    assert_eq!(run(&["smt", &good, "--widths", "x"]).0, 2);
}

#[test]
fn catalog_lists_the_built_in_rules() {
    let (code, out, _) = run(&["catalog"]);
    assert_eq!(code, 0);
    assert!(out.contains("## `core.bwr`") && out.contains("## `eqsat.bwr`"));
    assert!(out.contains("#### `and_absorb_or` — rule"), "{out}");
    assert!(out.contains("- `(q | p) & p` → `p`"), "{out}");
    assert!(out.contains("rule and_absorb_or<W>(x: W, y: W) { x & (x | y) => x }"));
}

#[test]
fn simplify_under_assumptions_reports_what_it_relied_on() {
    let (code, out, _) = run(&[
        "simplify",
        "(p & 7) + zext<8>(x <=u n)",
        "--width",
        "8",
        "--assume",
        "x <u n",
        "--assume",
        "(p & 7) == 0",
    ]);
    assert_eq!(code, 0);
    assert_eq!(out, "1:8    # relies on 0, 1\n");
    let (code, out, _) = run(&["simplify", "x & 0xff", "--width", "8", "--assume", "y == 1"]);
    assert_eq!((code, out.as_str()), (0, "x\n"));
    let (code, _, err) = run(&[
        "simplify", "x", "--width", "8", "--assume", "x == 1", "--assume", "x == 2",
    ]);
    assert_eq!(code, 1);
    assert!(err.contains("contradict each other (0, 1)"), "{err}");
    assert_eq!(run(&["simplify", "x", "--assume", "x"]).0, 2);
}

#[test]
fn simplify_runs_the_engine() {
    let (code, out, _) = run(&["simplify", "(x - 5) + 5 + (y & ~y)", "--width", "16"]);
    assert_eq!(code, 0);
    assert_eq!(out.trim(), "x");
    let (code, out, _) = run(&["simplify", "(x ^ y) + 2 * (x & y)", "--deobfuscate"]);
    assert_eq!(code, 0);
    assert_eq!(out.trim(), "x + y");
    // The standard strategy has no linear-MBA pass.
    let mba = "2 * (x | y) - (x & ~y) - (~x & y)";
    let (code, out, _) = run(&["simplify", mba, "--standard"]);
    assert_eq!(
        (code, out.trim()),
        (0, "((x | y) << 1) - (~y & x) - (~x & y)")
    );
    let (code, out, _) = run(&["simplify", mba, "--deobfuscate"]);
    assert_eq!((code, out.trim()), (0, "x + y"));
    assert_eq!(run(&["simplify", "x", "--standard", "--deobfuscate"]).0, 2);
    assert_eq!(run(&["simplify", "x +", "--width", "8"]).0, 2);
    assert_eq!(run(&["simplify", "x", "--width", "0"]).0, 2);
}

#[test]
fn simplify_writes_a_trace() {
    let path = file("trace.bwt", "");
    let (code, out, _) = run(&[
        "simplify",
        "((x ^ 0x5a) + 3 - 3) ^ 0x5a",
        "--width",
        "32",
        "--assume",
        "x <u 1000",
        "--trace",
        &path,
    ]);
    assert_eq!((code, out.trim()), (0, "x"));
    let trace = std::fs::read_to_string(&path).unwrap();
    let lines: Vec<&str> = trace.lines().collect();
    assert!(lines[0].starts_with(r#"{"trace":"bitwright","format":1,"#));
    assert!(lines[0].contains(r#""strategy":"deobfuscate""#));
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with(r#"{"ev":"root","index":0,"#))
    );
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with(r#"{"ev":"applied","pass":"linear","#))
    );
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with(r#"{"ev":"phase_end","round":0,"phase":0,"#))
    );
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with(r#"{"result":0,"#) && l.contains(r#""end":"completed""#))
    );
    assert!(lines.last().unwrap().starts_with(r#"{"stats":"#));
    // A pass's reasoning and the facts of the nodes it names.
    assert!(
        lines
            .iter()
            .any(|l| l.starts_with(r#"{"ev":"explain","pass":"linear","#))
    );
    assert!(lines.iter().any(|l| l.contains(r#""facts":{"zero":"#)));
    assert!(lines.iter().any(|l| l.starts_with(r#"{"assume":0,"#)));
    // A file's lines each alone: one trace after the other, each with its header.
    let exprs = file("trace-lines.txt", "x + 0\n# a comment\n(x & y) + (x | y)\n");
    let corpus = file("trace-corpus.bwt", "");
    let (code, out, _) = run(&[
        "simplify", "--file", &exprs, "--width", "8", "--trace", &corpus,
    ]);
    assert_eq!((code, out.as_str()), (0, "x\n# a comment\nx + y\n"));
    let text = std::fs::read_to_string(&corpus).unwrap();
    assert_eq!(text.matches(r#"{"trace":"bitwright""#).count(), 2);
    // Somewhere it can be written.
    assert_eq!(
        run(&["simplify", "x", "--trace", "/nonexistent/dir/t.bwt"]).0,
        2
    );
}

#[test]
fn simplify_recovers_divisions_by_constants() {
    for (src, want) in [
        ("umulhi(x, 0xaaaaaaab) >>u 1", "udiv(x, 3)"),
        (
            "x - 7 * ((umulhi(x, 0x24924925) + ((x - umulhi(x, 0x24924925)) >>u 1)) >>u 2)",
            "urem(x, 7)",
        ),
        ("trunc<32>((zext<64>(x) * 0xaaaaaaab) >>u 33)", "udiv(x, 3)"),
        (
            "((smulhi(x, 0x92492493) + x) >>s 2) + (x >>u 31)",
            "sdiv(x, 7)",
        ),
        (
            "x - 5 * (trunc<32>((sext<64>(x) * 0x66666667) >>s 33) - (x >>s 31))",
            "srem(x, 5)",
        ),
        ("x - udiv(x, 7) * 7", "urem(x, 7)"),
    ] {
        let (code, out, _) = run(&["simplify", src, "--width", "32"]);
        assert_eq!((code, out.trim()), (0, want), "{src}");
    }
    let (code, out, _) = run(&[
        "simplify",
        "x - 10 * (extract<64, 64>(zext<128>(x) * 0xcccccccccccccccd) >>u 3)",
        "--width",
        "64",
    ]);
    assert_eq!((code, out.trim()), (0, "urem(x, 10)"));
    // The standard strategy keeps a compiler's strength reduction.
    let src = "umulhi(x, 0xaaaaaaab) >>u 1";
    let (code, out, _) = run(&["simplify", src, "--width", "32", "--standard"]);
    assert_eq!((code, out.trim()), (0, src));
}

#[test]
fn simplify_a_file_line_by_line() {
    let f = file(
        "exprs.txt",
        "# MBA\n(x ^ y) + 2 * (x & y)\n\n2 * (x | y) - (x & ~y) - (~x & y)\nx & 15\n",
    );
    for jobs in ["1", "3"] {
        let (code, out, _) = run(&[
            "simplify", "--file", &f, "--jobs", jobs, "--width", "8", "--assume", "x <u 16",
        ]);
        assert_eq!(code, 0);
        assert_eq!(out, "# MBA\nx + y\n\nx + y\nx    # relies on 0\n");
    }
    // A result with bindings stays on its line.
    let f = file("shared.txt", "(x | y) * (x | y)\n");
    let (code, out, _) = run(&["simplify", "--file", &f, "--standard"]);
    assert_eq!(code, 0);
    assert_eq!(out.lines().next(), Some("let %0 = x | y; %0 * %0"));
    let bad = file("bad.txt", "x\nx +\n");
    let (code, _, err) = run(&["simplify", "--file", &bad]);
    assert_eq!(code, 2);
    assert!(err.contains("bad.txt:2:"), "{err}");
    assert_eq!(run(&["simplify", "x", "--jobs", "2"]).0, 2);
    assert_eq!(run(&["simplify", "x", "--file", &f]).0, 2);
}

#[test]
fn shift_product_proof_fits_a_small_search_budget() {
    let (code, out, err) = run(&[
        "simplify",
        "--width",
        "8",
        "--synth",
        "--synth-conflicts",
        "1",
        "--synth-propagations",
        "100",
        "--",
        "((x << z) * y) ^ ((x * y) << z)",
    ]);
    assert_eq!((code, out.as_str(), err.as_str()), (0, "0:8\n", ""));
}

// For z < 8 the second count equals z. Otherwise both shifts
// yield zero. Proving this stronger identity requires SAT work.
const SHIFTED_PRODUCTS: &str = "((x << z) * y) ^ ((x * y) << (z | (z >>u 3)))";
const SHIFTED_PRODUCTS_KEPT: &str = "(x << z) * y ^ x * y << (z >>u 3 | z)";
const BUDGET_NOTE: &str = "note: synthesis left `0:8` unproved: its proof ran out of the budget";

#[test]
fn simplify_synth_says_which_proof_ran_out_of_its_budget() {
    let e = SHIFTED_PRODUCTS;
    let (code, out, err) = run(&["simplify", "--width", "8", "--synth", "--", e]);
    assert_eq!((code, out.as_str(), err.as_str()), (0, "0:8\n", ""));
    for budget in [["--synth-conflicts", "1"], ["--synth-propagations", "100"]] {
        let (code, out, err) = run(&[
            "simplify", "--width", "8", "--synth", budget[0], budget[1], "--", e,
        ]);
        assert_eq!(
            (code, out.trim()),
            (0, SHIFTED_PRODUCTS_KEPT),
            "{budget:?}: {err}"
        );
        assert!(err.starts_with(BUDGET_NOTE), "{budget:?}: {err}");
        assert!(err.contains("--synth-propagations may prove it"), "{err}");
        assert_eq!(err.lines().count(), 1, "{err}");
    }
    // A file: a note for each line it concerns, named by the line.
    let f = file("synth.txt", &format!("# products\n{e}\nx + y\n"));
    let (code, out, err) = run(&[
        "simplify",
        "--width",
        "8",
        "--file",
        &f,
        "--synth",
        "--synth-conflicts",
        "1",
    ]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, format!("# products\n{SHIFTED_PRODUCTS_KEPT}\nx + y\n"));
    assert!(err.starts_with(&format!("{f}:2: {BUDGET_NOTE}")), "{err}");
    assert_eq!(err.lines().count(), 1, "{err}");
}

#[test]
fn lift_synth_says_which_proof_ran_out_of_its_budget() {
    let f = file(
        "synth.ll",
        "define i8 @f(i8 %x, i8 %y, i8 %z) {\n  %a = shl i8 %x, %z\n  %b = mul i8 %a, %y\n  \
         %c = mul i8 %x, %y\n  %count = lshr i8 %z, 3\n  %more = or i8 %z, %count\n  \
         %d = shl i8 %c, %more\n  %r = xor i8 %b, %d\n  ret i8 %r\n}\n",
    );
    let (code, out, err) = run(&["lift", &f, "--synth"]);
    assert_eq!((code, out.as_str(), err.as_str()), (0, "ret = 0:8\n", ""));
    let (code, out, err) = run(&["lift", &f, "--synth", "--synth-propagations", "100"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out, format!("ret = {SHIFTED_PRODUCTS_KEPT}\n"));
    assert!(
        err.starts_with(&format!("{f}: ret: {BUDGET_NOTE}")),
        "{err}"
    );
}

#[test]
fn synthesis_modes_enable_search_and_preserve_assumption_dependencies() {
    // The target vanishes for exactly the permitted inputs. The proof uses the path.
    let (code, out, err) = run(&[
        "simplify",
        "--standard",
        "--width",
        "8",
        "--assume",
        "(x == 0) | (x == -1)",
        "--synth-mixed",
        "--synth-extended",
        "--synth-max-size",
        "1",
        "x * x + x",
    ]);
    assert_eq!((code, out.trim()), (0, "0:8    # relies on 0"), "{err}");

    // A six-node DAG beats the five-node input only with width-aware costs.
    let (code, out, err) = run(&[
        "simplify",
        "--standard",
        "--synth-bit-work",
        "zext<64>(x:4) * zext<64>(y:4)",
    ]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.starts_with("zext<64>(") && out.matches("zext<8>(").count() == 2,
        "{out}"
    );

    let f = file(
        "synth-mixed.ll",
        "define i64 @f(i4 %x, i4 %y) {\n  %a = zext i4 %x to i64\n  %b = zext i4 %y to i64\n  \
         %r = mul i64 %a, %b\n  ret i64 %r\n}\n",
    );
    let (code, lifted, err) = run(&[
        "lift",
        &f,
        "--standard",
        "--synth-mixed",
        "--synth-bit-work",
        "--synth-conflicts",
        "200000",
    ]);
    assert_eq!((code, lifted), (0, format!("ret = {out}")), "{err}");
}

#[test]
fn saturate_bit_work_is_an_exclusive_cost_model() {
    let (code, out, err) = run(&["saturate", "--bit-work", "a * b + a * c"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("b + c"), "{out}");
    for other in ["--dag", "--latency"] {
        let (code, _, err) = run(&["saturate", "--bit-work", other, "x"]);
        assert_eq!(code, 2);
        assert!(err.contains("exclude each other"), "{err}");
    }
}

#[test]
fn synth_budgets_go_with_synth() {
    for (args, why) in [
        (
            &["simplify", "--synth-conflicts", "1", "x"][..],
            "--synth-conflicts goes with --synth",
        ),
        (
            &["lift", "f.ll", "--synth-propagations", "1"],
            "--synth-propagations goes with --synth",
        ),
        (
            &["simplify", "--synth", "--synth-conflicts", "many", "x"],
            "--synth-conflicts: many is not a number",
        ),
    ] {
        let (code, out, err) = run(args);
        assert_eq!((code, out.as_str()), (2, ""), "{args:?}");
        assert!(
            err.starts_with(why) && err.contains("usage: bitwright"),
            "{err}"
        );
    }
}

/// `--rules` adds a rule file's rules: checked now, or vouched for by `<file>.proof`.
#[test]
fn simplify_with_rules_of_your_own() {
    let src = "bitwright 1;
group mine {
    /// Inclusion and exclusion: a bit set in both is counted in both.
    #[example(\"popcnt(p:8 & q:8) + popcnt(p:8 | q:8)\" => \"popcnt(p:8) + popcnt(q:8)\")]
    rule popcnt_and_or<W>(x: W, y: W) { popcnt(x & y) + popcnt(x | y) => popcnt(x) + popcnt(y) }
}
";
    let expr = "popcnt(x | y) + popcnt(x & y)";
    let (code, out, _) = run(&["simplify", expr, "--width", "16"]);
    assert_eq!((code, out.trim()), (0, expr));
    let path = file("mine.bwr", src);
    let proof = format!("{path}.proof");
    let _ = std::fs::remove_file(&proof);
    for standard in [false, true] {
        let mut args = vec!["simplify", expr, "--width", "16", "--rules", &path];
        if standard {
            args.push("--standard");
        }
        let (code, out, err) = run(&args);
        assert_eq!((code, out.trim()), (0, "popcnt(x) + popcnt(y)"), "{err}");
    }
    // With the ledger `check` writes next to it.
    assert_eq!(run(&["check", &path, "--ledger", &proof]).0, 0);
    let (code, out, err) = run(&["simplify", expr, "--width", "32", "--rules", &path]);
    assert_eq!((code, out.trim()), (0, "popcnt(x) + popcnt(y)"), "{err}");
    // A stale ledger is refused.
    let changed = file(
        "mine2.bwr",
        &src.replace(
            "popcnt(x & y) + popcnt(x | y) =>",
            "popcnt(x | y) + popcnt(x & y) =>",
        ),
    );
    std::fs::copy(&proof, format!("{changed}.proof")).unwrap();
    let (code, _, err) = run(&["simplify", expr, "--rules", &changed]);
    assert_eq!(code, 1);
    assert!(
        err.contains("does not vouch for mine::popcnt_and_or"),
        "{err}"
    );
    // Unsound rules are refused, with the counterexample.
    let bad = file("bad-rules.bwr", UNSOUND);
    let (code, _, err) = run(&["simplify", "x + y", "--rules", &bad]);
    assert_eq!(code, 1);
    assert!(err.contains("UNSOUND       bad::add_is_or"), "{err}");
    assert_eq!(run(&["simplify", "x", "--rules", "/nonexistent.bwr"]).0, 2);
}

/// `--float-values` applies the rules that hold for floats as values.
#[test]
fn simplify_float_values() {
    let e = "fp.mul.rne.f32(x:32, 0x3f800000)";
    let (code, out, _) = run(&["simplify", e]);
    assert_eq!((code, out.trim()), (0, "fp.mul.rne.f32(x, 0x3f800000)"));
    let (code, out, _) = run(&["simplify", e, "--float-values"]);
    assert_eq!((code, out.trim()), (0, "x"));
}

/// Nonlinear MBA simplifies by default (the MBA service with the native solver).
#[test]
fn simplify_deobfuscates_nonlinear_mba() {
    for (input, simplified) in [
        (
            "-8*~y*(x&y)-8*~y*(x&~y)+10*~y*x+3*~y*~(x|y)+8*(x^y)*(x&y)+8*(x^y)*(x&~y)\
             -10*(x^y)*x-3*(x^y)*~(x|y)-3*~y*(x|~y)-1*~y*~x+3*(x^y)*(x|~y)+1*(x^y)*~x",
            "(~x ^ y) - y",
        ),
        ("(x & y) * (x | y) + (x & ~y) * (~x & y)", "x * y"),
    ] {
        let (code, out, err) = run(&["simplify", input]);
        assert_eq!(code, 0, "{err}");
        assert_eq!(out.trim(), simplified, "{input}");
    }
}

/// The book's catalog page is the output of `bitwright catalog`.
#[test]
fn the_book_catalog_is_fresh() {
    let (code, out, _) = run(&["catalog"]);
    assert_eq!(code, 0);
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../book/src/catalog.md");
    // As checked in: a checkout may have turned its line ends into CRLF.
    let page = std::fs::read_to_string(path)
        .unwrap_or_default()
        .replace("\r\n", "\n");
    assert!(
        page == out,
        "book/src/catalog.md is stale; regenerate it with \
         `cargo run -p bitwright-cli -- catalog > book/src/catalog.md`"
    );
}

#[test]
fn smt_never_checks_nothing_quietly() {
    // A rule admitted only below 8 bits gets obligations at widths it admits.
    let small = file(
        "small.bwr",
        "bitwright 1;\ngroup g {\n    #[allow(BW0407)]\n    rule wrong<W>(x: W) where W <= 4 { x * 3 => x }\n}\n",
    );
    let (code, out, _) = run(&["smt", &small]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.matches("(check-sat)").count(), 3, "{out}");
    assert!(
        out.contains("(_ BitVec 2)") && !out.contains("(_ BitVec 8)"),
        "{out}"
    );
    // --widths gives one width per width variable.
    let good = file("smt2.bwr", SOUND);
    assert_eq!(run(&["smt", &good, "--widths", "8,16"]).0, 2);
    assert_eq!(run(&["smt", &good, "--widths", "0"]).0, 2);
    assert_eq!(run(&["smt", &good, "--widths", "513"]).0, 2);
    // A rule not admitted at the given widths is reported where a solver shows it.
    let bytes = file(
        "bytes.bwr",
        "bitwright 1;\ngroup g {\n    #[allow(BW0407)]\n    rule r<W>(x: W) where W % 8 == 0 { bswap(bswap(x)) => x }\n}\n",
    );
    let (code, out, _) = run(&["smt", &bytes, "--widths", "13"]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("(echo \"SKIPPED g::r"), "{out}");
}

#[test]
fn smt_falls_back_to_compiler_widths_only_without_explicit_widths() {
    let path = file(
        "sparse.bwr",
        "bitwright 1;\ngroup g {\n    rule r<W>(x: W) where W == 37 { x | 0 => x }\n}\n",
    );
    let (code, out, err) = run(&["smt", &path]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("; g::r at W = 37"), "{out}");
    assert_eq!(out.matches("(check-sat)").count(), 1);
    let (code, explicit, _) = run(&["smt", &path, "--widths", "37"]);
    assert_eq!(code, 0);
    assert_eq!(explicit, out);
    let (code, skipped, _) = run(&["smt", &path, "--widths", "32"]);
    assert_eq!(code, 1);
    assert!(skipped.contains("SKIPPED g::r"), "{skipped}");
}

#[test]
fn a_double_dash_ends_the_options() {
    let (code, out, err) = run(&["simplify", "--width", "8", "--", "--x"]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(out.trim(), "x");
}

#[test]
fn tv_checks_each_function_with_its_own_attributes() {
    let src = file(
        "tv-src.ll",
        "define i8 @a(i8 %x) {\n  ret i8 %x\n}\n\ndefine i8 @b(i8 %x) {\n  ret i8 %x\n}\n\n\
         define i8 @c(i8 %x) {\n  ret i8 %x\n}\n",
    );
    let tgt = file(
        "tv-tgt.ll",
        "define i8 @a(i8 noundef %x) {\n  ret i8 %x\n}\n\n\
         define i8 @b(i8 %x) {\n  %y = frob i8 %x\n  ret i8 %y\n}\n\n\
         define i8 @c(i8 %x) {\n  %y = or i8 %x, 0\n  ret i8 %y\n}\n",
    );
    let (code, out, _) = run(&["tv", &src, &tgt]);
    assert_eq!(code, 1, "{out}");
    // The parameter the target makes `noundef`: undefined behavior on poison.
    assert!(out.contains("INVALID      a"), "{out}");
    // A function outside the subset does not stop the others.
    assert!(out.contains("unsupported  b"), "{out}");
    assert!(out.contains("valid        c"), "{out}");
    assert!(out.contains("1 valid, 1 invalid, 1 not decided"), "{out}");
}

#[test]
fn prove_writes_smtlib_questions_and_reports_unchecked_types() {
    let opt = file(
        "smt.opt",
        "Name: not plus one\n%a = xor i8 %x, -1\n%r = add %a, 1\n  =>\n%r = sub 0, %x\n",
    );
    let (code, out, _) = run(&["prove", "--smt", &opt]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.matches("(check-sat)").count(), 1, "{out}");
    assert!(
        out.contains("expect unsat") && out.ends_with("; 1 questions\n"),
        "{out}"
    );
    // More type assignments than the most checked: unknown, not valid.
    let cast = file("cast.opt", "%a = zext %x\n%r = trunc %a\n  =>\n%r = %x\n");
    let (code, out, _) = run(&["prove", "--max-types", "10", &cast]);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("unknown") && out.contains("10 type assignments checked of 55"));
    let (code, out, _) = run(&["prove", "--certify", "--widths", "1,2,8", &cast]);
    assert_eq!(code, 0, "{out}");
    assert_eq!(run(&["prove", "--max-types", "0", &cast]).0, 2);
}

#[test]
fn track7_cli_saturate_cases_version_and_flags() {
    // version / --version / -V
    for flag in ["version", "--version", "-V"] {
        let (code, out, err) = run(&[flag]);
        assert_eq!(code, 0, "{flag}: {err}");
        assert!(out.starts_with("bitwright 0."), "{out}");
    }

    // simplify --compile, --classes, --no-context-push, --synth-rotations / --synth-max-size
    let (code, out, err) = run(&[
        "simplify",
        "--compile",
        "--width",
        "32",
        "(x ^ y) + 2 * (x & y)",
    ]);
    assert_eq!((code, out.trim()), (0, "x + y"), "{err}");
    let (code, out, err) = run(&[
        "simplify",
        "--classes",
        "--no-context-push",
        "--width",
        "32",
        "(x ^ y) + 2 * (x & y)",
    ]);
    assert_eq!((code, out.trim()), (0, "x + y"), "{err}");
    let (code, out, err) = run(&[
        "simplify",
        "--standard",
        "--width",
        "32",
        "--synth",
        "--synth-max-size",
        "5",
        "--synth-rotations",
        "(r << 5) | (r >>u 27)",
    ]);
    assert_eq!((code, out.trim()), (0, "rotl(r, 5)"), "{err}");
    assert_eq!(run(&["simplify", "--synth-rotations", "x"]).0, 2);

    // saturate (--dag, --latency, --extended, --groups)
    let (code, out, err) = run(&["saturate", "--width", "32", "--dag", "a * b + a * c"]);
    assert_eq!(code, 0, "{err}");
    assert!(out.contains("b + c"), "{out}");
    let (code, out, err) = run(&[
        "saturate",
        "--width",
        "32",
        "--latency",
        "--groups",
        "eqsat.assoc",
        "((a + b) + c) + d",
    ]);
    assert_eq!(code, 0, "{err}");
    assert!(!out.trim().is_empty());

    // cases subcommand
    let (code, out, err) = run(&["cases", "--width", "32", "select(a <u 10, 1:32, 2:32)"]);
    assert_eq!(code, 0, "{err}");
    assert!(
        out.contains("when ") && out.contains("=> 1") && out.contains("=> 2"),
        "{out}"
    );

    // solve strategy flags
    let smt = file(
        "track7-solve.smt2",
        "(set-logic QF_BV)(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x05))(check-sat)\n",
    );
    let (code, out, err) = run(&[
        "solve",
        &smt,
        "--no-halves",
        "--no-hensel",
        "--no-incremental",
        "--no-equations",
        "--no-slice",
        "--local-search",
        "16",
        "--abstraction",
        "--no-abstraction",
        "--algebra-work",
        "0",
        "--no-opaque-checks",
        "--no-sweeping",
    ]);
    assert_eq!((code, out.trim()), (0, "sat"), "{err}");
}

#[test]
fn scoped_zero_tests_replay_with_one_gate() {
    use bitwright::{Context, ParseOptions, Width, smtlib};
    use std::io::Write;
    use std::process::Stdio;

    // Export the original predicates without pinning a counterexample.
    fn definitions(name: &str) -> String {
        let row = include_str!("../../bitwright-bench/src/word_extensions.tsv")
            .lines()
            .find(|row| row.split_once('\t').is_some_and(|(key, _)| key == name))
            .unwrap();
        let fields = row.split('\t').collect::<Vec<_>>();
        let [_, "inclusion", bits, _, text] = fields.as_slice() else {
            panic!("bad inclusion row for {name}");
        };
        let mut cx = Context::new();
        let width = Width::new(bits.parse().unwrap()).unwrap();
        let root = cx.parse(text, &ParseOptions::width(width)).unwrap();
        smtlib::export(&mut cx, &[root]).unwrap()
    }

    let mut script = String::from("(set-logic QF_BV)\n");
    let mut expected = String::new();
    // Reuse the same names at three widths. A popped contradiction must
    // restore both the SAT answer and a model of the original assertion.
    for _ in 0..2 {
        for (case, sat) in [
            ("inclusion-dense3-64-sat", true),
            ("inclusion-prefix-127-unsat", false),
            ("inclusion-dense4-32-sat", true),
        ] {
            script.push_str("(push 1)\n");
            script.push_str(&definitions(case));
            script.push_str("\n(assert (= root0 #b0))\n(check-sat)\n");
            if sat {
                script.push_str("(push 1)\n(assert false)\n(check-sat)\n(pop 1)\n");
                script.push_str("(check-sat)\n(get-value (root0))\n");
                expected.push_str("sat\nunsat\nsat\n((root0 #b0))\n");
            } else {
                expected.push_str("unsat\n");
            }
            script.push_str("(pop 1)\n(check-sat)\n");
            expected.push_str("sat\n");
        }
    }

    // The incremental quick attempt has its own search budget.
    let mut child = bin()
        .args([
            "solve",
            "-",
            "--no-quick",
            "--strict",
            "--gates",
            "1",
            "--conflicts",
            "1",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap(), expected);
}

#[test]
fn solve_continues_after_an_error_and_reports_failure_at_the_end() {
    use std::io::Write;
    use std::process::Stdio;

    let script = "(get-info :error-behavior)\n(assert missing)\n(reset)\n(check-sat)\n(exit)\n";
    let (code, transcript, diagnostics) = run(&["solve", &file("continued.smt2", script)]);
    assert_eq!(code, 1);
    assert!(diagnostics.is_empty());
    assert!(transcript.starts_with("(:error-behavior continued-execution)\n(error "));
    assert!(transcript.ends_with("\nsat\n"));

    let mut child = bin()
        .args(["solve", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(script.as_bytes())
        .unwrap();
    let result = child.wait_with_output().unwrap();
    assert_eq!(result.status.code(), Some(1));
    // File spans are relative to the file, streaming spans to the command.
    let streamed = String::from_utf8(result.stdout).unwrap();
    assert!(
        streamed.starts_with("(:error-behavior continued-execution)\n(error \"undeclared symbol")
    );
    assert!(streamed.ends_with("\nsat\n"));

    // Printed text is not an error and commands after exit are ignored.
    let harmless = "(echo \"(error fake)\") (check-sat) (exit) (assert missing)";
    assert_eq!(run(&["solve", &file("echo-error.smt2", harmless)]).0, 0);
}
