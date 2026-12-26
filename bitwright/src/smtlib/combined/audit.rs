//! Tests of every step instead of the last answer: with a model of the assertions at hand,
//! no root, definition, lemma or clause that the engine comes to may be false in it.

use super::engine::Engine;
use super::model::{Evaluator, Model};
use crate::prove::sat::Lit;
use crate::testutil::Rng;
use crate::{Context, Expr};
use std::cell::RefCell;
use std::fmt::Write;

#[derive(Default)]
enum Audit {
    #[default]
    Off,
    /// The next check has to agree with the last model.
    Armed,
    On(Box<Model>, Vec<String>),
}

thread_local! {
    static AUDIT: RefCell<Audit> = RefCell::default();
}

/// A check begins, and `last` is the model of the one before.
pub(super) fn begin(last: &mut Option<Box<Model>>) {
    AUDIT.with_borrow_mut(|a| {
        if let Audit::Armed = a {
            *a = Audit::On(last.take().expect("a model"), Vec::new());
        }
    });
}

impl Engine<'_, '_> {
    /// The value of a formula in the model, if that says.
    fn planted(&self, e: Expr) -> Option<bool> {
        AUDIT.with_borrow(|a| {
            let Audit::On(model, _) = a else { return None };
            let mut eval = Evaluator::new(self.cx, self.store, self.sorts, model);
            eval.declared_only = true;
            Some(!eval.expr(e).ok()?.is_zero())
        })
    }

    pub(super) fn audit(&self, what: &str, any: &[Expr], clause: &[Lit]) {
        let on = AUDIT.with_borrow(|a| matches!(a, Audit::On(..)));
        if !on || any.iter().any(|&e| self.planted(e) != Some(false)) {
            return;
        }
        let known: Vec<(Expr, Lit)> = (self.bits_of())
            .filter(|&e| self.cx.wid(e) == 1)
            .filter_map(|e| Some((self.cx.handle(e), self.known_literal(e)?)))
            .collect();
        let mut text = format!("{what}:");
        for &l in clause {
            let value = known.iter().find_map(|&(e, k)| {
                let not = k == !l;
                (not || k == l)
                    .then(|| self.planted(e))?
                    .map(|v| (v != not, e, not))
            });
            let Some((false, e, not)) = value else { return };
            let _ = write!(
                text,
                " {}{}",
                if not { "~" } else { "" },
                self.cx.display(e)
            );
        }
        for &e in any {
            let _ = write!(text, " {}", self.cx.display(e));
        }
        AUDIT.with_borrow_mut(|a| {
            if let Audit::On(_, found) = a {
                found.push(text);
            }
        });
    }
}

const SORTS: [&str; 9] = [
    "Int",
    "Real",
    "Bool",
    "(_ BitVec 3)",
    "(Array Int Real)",
    "D",
    "String",
    "U",
    "(_ FloatingPoint 3 5)",
];

fn value(r: &mut Rng, sort: usize) -> String {
    let small = |r: &mut Rng| match r.below(7) as i64 - 3 {
        k if k < 0 => format!("(- {})", -k),
        k => k.to_string(),
    };
    match sort {
        0 => small(r),
        1 => format!("(/ {} {})", small(r), 1 + r.below(3)),
        2 => (r.below(2) == 0).to_string(),
        3 => format!("#b{:03b}", r.below(8)),
        4 => format!(
            "(store ((as const (Array Int Real)) {}) {} {})",
            value(r, 1),
            value(r, 0),
            value(r, 1)
        ),
        5 if r.below(3) == 0 => "none".into(),
        5 => format!("(some {} {})", value(r, 0), value(r, 1)),
        6 => format!("\"{}\"", &"ab1a"[..r.below(5) as usize]),
        7 => format!("u{}", r.below(3)),
        _ => format!("(fp #b{} #b{:03b} #b0000)", r.below(2), 2 + r.below(4)),
    }
}

fn term(r: &mut Rng, sort: usize, depth: u32) -> String {
    if depth == 0 || r.below(6) == 0 {
        let variable = |r: &mut Rng| format!("v{sort}_{}", r.below(2));
        return if r.below(4) == 0 {
            value(r, sort)
        } else {
            variable(r)
        };
    }
    let pick = r.below(8);
    let mut t = |sort| term(r, sort, depth - 1);
    match (sort, pick) {
        (0, 0) => format!("(+ {} {})", t(0), t(0)),
        (0, 1 | 2) => format!("(* {} {})", t(0), t(0)),
        (0, 3) => format!("(div {} {})", t(0), t(0)),
        (0, 4) => format!("(to_int {})", t(1)),
        (0, 5) => format!("(str.len {})", t(6)),
        (0, 6) => format!("(count {})", t(5)),
        (0, _) => format!("(bv2nat {})", t(3)),
        (1, 0) => format!("(- {} {})", t(1), t(1)),
        (1, 1) => format!("(* {} {})", t(1), t(1)),
        (1, 2) => format!("(* {} (to_real {}))", t(1), t(0)),
        (1, 3) => format!("(/ {} {})", t(1), t(1)),
        (1, 4) => format!("(select {} {})", t(4), t(0)),
        (1, 5) => format!("(size {})", t(5)),
        (1, 6) => format!("(g {} {})", t(0), t(7)),
        (1, _) => format!("(fp.to_real {})", t(8)),
        (2, 0) => format!("(<= {} {})", t(0), t(0)),
        (2, 1) => format!("(< {} {})", t(1), t(1)),
        (2, 2) => format!("(= {} {})", t(4), t(4)),
        (2, 3) => format!("(= {} {})", t(5), t(5)),
        (2, 4) => format!("(and {} {})", t(2), t(2)),
        (2, 5) => format!("(= {} {})", t(7), t(7)),
        (2, 6) => format!("(str.prefixof {} {})", t(6), t(6)),
        (2, _) => format!("(= {} {})", t(0), t(0)),
        (3, 0) => format!("((_ int2bv 3) {})", t(0)),
        (3, 1) => format!("(bvmul {} {})", t(3), t(3)),
        (4, 0..=4) => format!("(store {} {} {})", t(4), t(0), t(1)),
        (5, 0..=4) => format!("(some {} {})", t(0), t(1)),
        (6, 0..=2) => format!("(str.++ {} {})", t(6), t(6)),
        (6, 3) => format!("(str.at {} {})", t(6), t(0)),
        (7, 0..=3) => format!("(h {})", t(1)),
        (8, 0) => format!("((_ to_fp 3 5) RTZ {})", t(1)),
        (8, 1) => format!("(fp.add RNE {} {})", t(8), t(8)),
        _ => format!("(ite {} {} {})", t(2), t(sort), t(sort)),
    }
}

/// Wrong steps seldom change the answer to a random script, but each one is wrong by itself.
#[test]
fn nothing_derived_is_false_in_a_model() {
    let limited = crate::prove::Config::default().with_max_propagations(200_000);
    let cfg = crate::solve::Config::default().with_prove(limited);
    let mut r = Rng(0x59_0002);
    let mut decided = 0;
    for round in 0..rounds() {
        let mut cx = Context::new();
        let mut s = crate::smtlib::Session::new(&mut cx, &cfg);
        let mut feed = |text: &str| {
            let mut out = String::new();
            s.feed(text, &mut out).unwrap();
            assert!(!out.contains("error"), "{text}: {out}");
            out
        };
        let mut script = String::from(
            "(set-logic ALL) (declare-sort U 0) (declare-datatypes ((D 0))
             (((none) (some (count Int) (size Real))))) (declare-fun g (Int U) Real)
             (declare-fun h (Real) U) (declare-const u0 U) (declare-const u1 U)
             (declare-const u2 U)",
        );
        let mut given = String::from("(push) (assert (distinct u0 u1 u2))");
        for (i, sort) in SORTS.iter().enumerate() {
            for k in 0..2 {
                let _ = write!(script, "(declare-const v{i}_{k} {sort})");
                let _ = write!(given, "(assert (= v{i}_{k} {}))", value(&mut r, i));
            }
        }
        // Numbers alone, half of the time, and few of them: that is where most is derived.
        let numbers = r.below(2) == 0;
        let formulas: Vec<String> = (0..3 + r.below(10))
            .map(|_| {
                if numbers {
                    let sort = r.below(2) as usize;
                    let (a, b) = (term(&mut r, sort, 2), term(&mut r, 1, 2));
                    format!("({} {a} {b})", ["<=", "<", "="][r.below(3) as usize])
                } else {
                    term(&mut r, 2, 3)
                }
            })
            .collect();
        feed(&script);
        assert_eq!(feed(&format!("{given} (check-sat)")).trim(), "sat");
        for f in &formulas {
            let holds = feed(&format!("(get-value ({f}))"))
                .trim()
                .ends_with("true))");
            let _ = write!(
                script,
                "(assert {})",
                if holds {
                    f.clone()
                } else {
                    format!("(not {f})")
                }
            );
        }
        let asserted = script[script.find("(assert").unwrap()..].to_owned();
        // The model is that of the last check, which `pop` forgets but the theory does not.
        AUDIT.set(Audit::Armed);
        let answer = feed(&format!("(pop) {asserted} (check-sat)"));
        let Audit::On(_, found) = AUDIT.take() else {
            panic!("no audit of round {round}")
        };
        assert!(found.is_empty(), "round {round}: {found:#?}\n{script}");
        assert_ne!(answer.trim(), "unsat", "round {round}\n{script}");
        decided += usize::from(answer.trim() == "sat");
    }
    assert!(decided * 2 > rounds() as usize, "{decided} decided");
}

fn rounds() -> u32 {
    let more = std::env::var("BITWRIGHT_AUDIT_ROUNDS");
    more.ok().and_then(|n| n.parse().ok()).unwrap_or(200)
}
