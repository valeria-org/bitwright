//! Exercise the full solve command on an exported count identity.
use bitwright::{Context, ParseOptions, Width, smtlib};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn stdout(out: Output) -> String {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn the_exported_product_is_decided_before_search() {
    let mut cx = Context::new();
    let opts = ParseOptions::width(Width::W64);
    let a = cx.parse("ctz(x*y)", &opts).unwrap();
    let b = cx.parse("umin(ctz(x)+ctz(y),64)", &opts).unwrap();
    let mut script = smtlib::equivalence_query(&mut cx, a, b).unwrap();
    script.push_str("(get-info :tier)\n");
    let bin = env!("CARGO_BIN_EXE_bitwright");
    let limits = ["--strict", "--conflicts", "0", "--gates", "1"];
    let proved = "unsat\n(:tier \"simplifier\")\n";

    // A one-shot file exercises the normal incremental quick-search path.
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("ctz-product.smt2");
    std::fs::write(&path, &script).unwrap();
    let out = Command::new(bin)
        .arg("solve")
        .arg(path)
        .args(limits)
        .args(["--quick-conflicts", "1"])
        .output()
        .unwrap();
    assert_eq!(stdout(out), proved);

    // The streamed case goes directly to the prover. Only simplification
    // can decide the identity under these limits.
    for simplify in [true, false] {
        let mut cmd = Command::new(bin);
        cmd.args(["solve", "-", "--no-quick"]).args(limits);
        if !simplify {
            cmd.arg("--no-simplify");
        }
        let mut child = cmd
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
        let out = stdout(child.wait_with_output().unwrap());
        assert_eq!(
            out,
            if simplify {
                proved
            } else {
                "unknown\n(:tier \"\")\n"
            }
        );
    }
}
