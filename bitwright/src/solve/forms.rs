//! One question searched in two forms, by turns.
//!
//! A question and what the simplifier leaves of it have the same answers and different
//! circuits. The one with the smaller circuit is mostly the better one to search, but where
//! they are about as large nothing read off them tells: a partial sum that every comparison
//! shares is gone once each sum is written as short as it can be, or the same variables are
//! only numbered in another order, and a search that chose badly can take a hundred times as
//! long. So a search that has gone on for a while is joined by one of the other form. Each
//! goes on from where it stopped, in turns that double, and the other form's are much the
//! shorter ones: what the first search answers takes little longer, and what the second one
//! has near at hand is not missed.
//!
//! The turns are counted in conflicts and propagations, never in time, and what both searches
//! do is counted against the caller's limits together.

use super::{
    Context, Deadline, Error, Expr, Limits, Outcome, Question, Satisfied, Unknown, prove,
    satisfy_question,
};

/// The first turn of each search. Most of what the first one will answer, it has answered by
/// then. The other's is about a tenth as long.
pub(super) const TURNS: [Limits; 2] = [
    Limits {
        conflicts: 80_000,
        propagations: 1 << 25,
    },
    Limits {
        conflicts: 20_000,
        propagations: 1 << 22,
    },
];

/// The most gates of a question that is searched in both forms. The circuit of a larger one
/// takes longer to build than the first turn it would get.
const MOST_GATES: usize = 1 << 20;

/// Whether `q` can be refuted, searched within `cfg`'s limits: in the form its circuit is of,
/// and after the first of its `turns` in its other one too, for which `build` makes the
/// question.
pub(super) fn search(
    cx: &mut Context,
    q: &mut Question,
    cfg: &prove::Config,
    turns: [Limits; 2],
    deadline: Option<Deadline<'_>>,
    build: impl FnOnce(&mut Context, Expr, &prove::Config) -> Result<Question, Error>,
) -> Result<Satisfied, Error> {
    let total = cfg.limits();
    let [mut turn, mut second] = turns;
    // The gates a second circuit may have: two are to fit where the caller allows one.
    let room = |q: &Question| {
        let gates = q.stats().nodes;
        let room = cfg.max_nodes.saturating_sub(gates);
        (gates <= room.min(MOST_GATES)).then_some(room)
    };
    if total.conflicts <= 2 * turn.conflicts
        || total.propagations <= 2 * turn.propagations
        || room(q).is_none()
    {
        return satisfy_question(cx, q, total, deadline);
    }
    let answer = satisfy_question(cx, q, turn, deadline)?;
    if !paused(&answer, q) {
        return Ok(answer);
    }
    // (Asked again: what the search was told of its products has made its circuit larger.)
    let Some(room) = room(q) else {
        return satisfy_question(cx, q, total, deadline);
    };
    let Some(p) = q.other_form(cx)? else {
        return satisfy_question(cx, q, total, deadline);
    };
    // The samples and the sweep the first circuit had tell little more of the second.
    let plain = cfg
        .with_simplify(false)
        .with_samples(0)
        .with_sweeping(false)
        .with_max_nodes(room);
    let mut other = build(cx, p, &plain)?;
    loop {
        // The other form's turn, of at most half of what is left.
        let (done, left) = (other.stats(), rest(total, [q, &other]));
        let until = Limits {
            conflicts: (second.conflicts).min(done.conflicts + left.conflicts / 2),
            propagations: (second.propagations).min(done.propagations + left.propagations / 2),
        };
        let answer = satisfy_question(cx, &mut other, until, deadline)?;
        let open = paused(&answer, &other);
        match answer {
            // (Checked against this form, whatever the other one's circuit said.)
            Ok(Some((model, arrays))) => {
                match q.refuted_by(cx, model, arrays.as_deref().unwrap_or(&[]), deadline)? {
                    Some(Outcome::Refuted(model)) => {
                        q.answered_by(&other);
                        return Ok(Ok(Some((model, arrays))));
                    }
                    Some(Outcome::Unknown(why)) => return Ok(Err(why)),
                    _ => {}
                }
            }
            Ok(None) => {
                q.answered_by(&other);
                return Ok(Ok(None));
            }
            Err(Unknown::Deadline) => return Ok(Err(Unknown::Deadline)),
            Err(_) => {}
        }
        // This form's: the rest, where the other one has ended without an answer.
        let spent = other.stats();
        let share = Limits {
            conflicts: total.conflicts.saturating_sub(spent.conflicts),
            propagations: total.propagations.saturating_sub(spent.propagations),
        };
        q.share(share);
        [turn, second] = [turn, second].map(|t| Limits {
            conflicts: t.conflicts.saturating_mul(2),
            propagations: t.propagations.saturating_mul(2),
        });
        let last =
            !open || turn.conflicts >= share.conflicts || turn.propagations >= share.propagations;
        let answer = satisfy_question(cx, q, if last { share } else { turn }, deadline)?;
        if last || !paused(&answer, q) {
            return Ok(answer);
        }
    }
}

/// Whether `answer` is only that `q`'s turn has ended.
fn paused(answer: &Satisfied, q: &Question) -> bool {
    matches!(answer, Err(why) if matches!(why.reason(), Unknown::Budget { .. }))
        && q.outcome().is_none()
}

/// What both searches have left of `total`.
fn rest(total: Limits, searches: [&Question; 2]) -> Limits {
    searches.iter().fold(total, |left, q| {
        let done = q.stats();
        Limits {
            conflicts: left.conflicts.saturating_sub(done.conflicts),
            propagations: left.propagations.saturating_sub(done.propagations),
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::conjunction;
    use crate::{ParseOptions, UnOp, Width};

    /// Turns so short that both forms get several.
    const SHORT: [Limits; 2] = [
        Limits {
            conflicts: 20,
            propagations: 2_000,
        },
        Limits {
            conflicts: 10,
            propagations: 1_000,
        },
    ];

    /// The answer to `ps` in turns from [`SHORT`] on, the question as it ends, and how often
    /// its other form was made.
    fn ask(cx: &mut Context, ps: &[&str], limits: Limits) -> (Satisfied, Question, u32) {
        ask_within(cx, ps, limits, 1 << 20)
    }

    /// The same with circuits of at most `gates` together.
    fn ask_within(
        cx: &mut Context,
        ps: &[&str],
        limits: Limits,
        gates: usize,
    ) -> (Satisfied, Question, u32) {
        let cfg = prove::Config::default()
            .with_max_nodes(gates)
            .with_samples(0)
            .with_enumeration_work(0)
            .with_early_enumeration_bits(0)
            .with_max_conflicts(limits.conflicts)
            .with_max_propagations(limits.propagations);
        let opts = ParseOptions::width(Width::W32);
        let ps: Vec<Expr> = ps.iter().map(|p| cx.parse(p, &opts).unwrap()).collect();
        let p = conjunction(cx, &ps).unwrap();
        let np = cx.un(UnOp::Not, p).unwrap();
        let mut q = Question::valid(cx, np, &cfg).unwrap();
        assert!(q.outcome().is_none());
        let first = q.stats().nodes;
        let mut made = 0;
        let answer = search(cx, &mut q, &cfg, SHORT, None, |cx, p, cfg| {
            made += 1;
            assert!(first + cfg.max_nodes <= gates);
            Question::valid(cx, p, cfg)
        })
        .unwrap();
        if let Ok(Some((model, _))) = &answer {
            assert!(crate::solve::holds(cx, &[p], model).unwrap());
        }
        (answer, q, made)
    }

    /// The factors of a product of two primes, which takes either search longer than its first
    /// turn. There are none where `x` may be neither prime.
    const PRODUCT: [&str; 3] = ["x * y == 2003 * 1999", "x <u 2048", "y <u 2048"];
    const NEITHER: &str = "(x != 2003) & (x != 1999)";

    #[test]
    fn both_forms_get_turns_and_answer_the_question_asked() {
        let mut cx = Context::new();
        let all = Limits::conflicts(1_000_000);
        let (answer, _, made) = ask(&mut cx, &PRODUCT, all);
        assert!(matches!(answer, Ok(Some(_))), "{answer:?}");
        assert_eq!(made, 1);
        let none = [&PRODUCT[..], &[NEITHER]].concat();
        let (answer, _, made) = ask(&mut cx, &none, all);
        assert!(matches!(answer, Ok(None)), "{answer:?}");
        assert_eq!(made, 1);
    }

    #[test]
    fn the_two_searches_share_the_limits_and_the_first_one_recovers() {
        let mut cx = Context::new();
        let none = [&PRODUCT[..], &[NEITHER]].concat();
        let limits = Limits::conflicts(150);
        let (answer, q, made) = ask(&mut cx, &none, limits);
        assert!(answer.is_err(), "{answer:?}");
        assert_eq!(made, 1);
        let done = q.stats();
        assert!(
            done.conflicts < limits.conflicts && done.escalated,
            "{done:?}"
        );
        // Limits of no more than two turns are one search's.
        let (_, q, made) = ask(&mut cx, &none, Limits::conflicts(2 * SHORT[0].conflicts));
        assert_eq!((made, q.stats().conflicts), (0, 2 * SHORT[0].conflicts));
    }
    #[test]
    fn a_second_circuit_has_to_fit_beside_the_first() {
        let mut cx = Context::new();
        let limits = Limits::conflicts(400);
        let (_, q, _) = ask(&mut cx, &PRODUCT, limits);
        let gates = q.stats().nodes;
        let (_, _, made) = ask_within(&mut cx, &PRODUCT, limits, 2 * gates - 1);
        assert_eq!(made, 0);
        let (_, _, made) = ask_within(&mut cx, &PRODUCT, limits, 2 * gates);
        assert_eq!(made, 1);
    }
}
