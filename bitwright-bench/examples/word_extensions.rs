//! Export the three additional families as their original QF_BV questions.
//! Keep the zero-set claims free of witness assignments and the elimination
//! premises separate so incremental solvers can identify conflicting subsets.
use bitwright::{Context, ParseOptions, Width, smtlib};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .ok_or("expected output directory")?,
    );
    let inputs = dir.join("inputs");
    fs::create_dir_all(&inputs)?;
    let mut keys = BTreeSet::new();
    let mut manifest = String::from("case\tgroup\texpected\n");
    for row in include_str!("../src/word_extensions.tsv").lines().skip(1) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [name, group, w, expected, terms @ ..] = fields.as_slice() else {
            return Err(format!("invalid input {row}").into());
        };
        assert!(keys.insert(*name));
        assert!(
            name.bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
        );
        assert!(matches!(*expected, "sat" | "unsat"));
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(w.parse()?)?);
        let roots = terms
            .iter()
            .map(|term| cx.parse(term, &opts))
            .collect::<Result<Vec<_>, _>>()?;
        for &root in &roots {
            assert_eq!(cx.width(root)?, Width::W1);
        }
        let script = match (*group, roots.as_slice()) {
            ("quadratic", [source, target]) => {
                smtlib::equivalence_query(&mut cx, *source, *target)?
            }
            ("inclusion", [_]) => {
                let defs = smtlib::export(&mut cx, &roots)?;
                format!("(set-logic QF_BV)\n{defs}\n(assert (= root0 #b0))\n(check-sat)\n")
            }
            ("elimination", [_, _, ..]) => {
                let defs = smtlib::export(&mut cx, &roots)?;
                let mut script = format!("(set-logic QF_BV)\n{defs}");
                for i in 0..roots.len() {
                    writeln!(script, "(assert (= root{i} #b1))")?;
                }
                script.push_str("(check-sat)\n");
                assert_eq!(smtlib::import(&mut cx, &script)?.assertions, roots);
                script
            }
            _ => return Err(format!("unexpected expression count in {name}").into()),
        };
        fs::write(inputs.join(format!("{name}.smt2")), script)?;
        writeln!(manifest, "{name}\t{group}\t{expected}")?;
    }
    fs::write(dir.join("manifest.tsv"), manifest)?;
    Ok(())
}
