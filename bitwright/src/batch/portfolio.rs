//! A bounded sequence of sessions. Retrying at the batch boundary lets
//! each stage share work across all the questions that reached it.

use super::{Answer, Ask, Config, Context, Error, Helpers, Reply, Session, Source, Unknown};

/// An ordered set of batch configurations. Each stage has its own persistent
/// [`Session`]. Only answers limited by search or circuit size advance.
/// The original questions, including all their assumptions, are asked again.
///
/// Each configuration sets its own limits. Stages run sequentially, with
/// parallelism within a stage. Each session checks [`Config::store_nodes`] at
/// the start of its next call. A stage can retain more nodes than its
/// threshold until it is used again or [`Self::forget`] is called.
///
/// ```
/// use bitwright::{Context, ParseOptions};
/// use bitwright::batch::{Answer, Ask, Config, Portfolio, Split};
///
/// let fast = Config::default().with_threads(6).with_split(Split::none());
/// let thorough = fast.with_shared_normalization(true)
///     .with_refinement(4).with_proof_feedback(true);
/// let portfolio = Portfolio::new(fast).with_retry(thorough);
/// let mut cx = Context::new();
/// let p = cx.parse("x:32 == x:32", &ParseOptions::default())?;
/// let replies = portfolio.run(&mut cx, &[Ask::valid(p)])?;
/// assert_eq!(replies[0].answer, Answer::Proved);
/// assert_eq!(portfolio.stages()[1].stats().asks, 0);
/// # Ok::<(), bitwright::Error>(())
/// ```
#[derive(Debug)]
pub struct Portfolio {
    stages: Vec<Session>,
}

impl Portfolio {
    /// Start with the configuration used for every question.
    pub fn new(first: Config) -> Self {
        Self {
            stages: vec![Session::new(first)],
        }
    }

    /// Append a session for previously undecided questions. Its budget
    /// applies independently to each attempt, as in [`Session::new`].
    #[must_use]
    pub fn with_retry(mut self, next: Config) -> Self {
        let helpers = self.stages[0].helpers.clone();
        self.stages.push(Session {
            helpers,
            ..Session::new(next)
        });
        self
    }

    /// Gets the helpers of every stage, those added later included, from
    /// `helpers`, as in [`Session::with_helpers`].
    #[must_use]
    pub fn with_helpers(mut self, helpers: std::sync::Arc<dyn Helpers>) -> Self {
        for stage in &mut self.stages {
            stage.helpers = Some(helpers.clone());
        }
        self
    }

    /// Sessions in execution order, for inspecting settings and statistics.
    pub fn stages(&self) -> &[Session] {
        &self.stages
    }

    /// Empty the stores of every stage.
    pub fn forget(&self) {
        for stage in &self.stages {
            stage.forget();
        }
    }

    /// Like [`Self::run_contexts`] for a single context.
    pub fn run(&self, cx: &mut Context, asks: &[Ask<'_>]) -> Result<Vec<Reply>, Error> {
        Ok(self.run_contexts(&mut [(cx, asks)])?.remove(0))
    }

    /// Answer in the same order as [`Session::run_contexts`]. Retry only
    /// [`Unknown::Budget`] and [`Unknown::TooLarge`], including guarded ones.
    /// A simplification, even a partial one, is an answer. Neither an
    /// [`Answer::Cancelled`] nor an unsupported result is retried. As in
    /// [`Session::run_contexts`], a cancelled request may get a shared result.
    ///
    /// [`Reply::cost`] sums all attempts. [`Source::Stored`] means that
    /// every attempted stage had the answer in its store. For repeated
    /// budget or size limits, keep the last reason unless it would discard a guard
    /// or weaken an exact guard established by an earlier stage.
    pub fn run_contexts(
        &self,
        groups: &mut [(&mut Context, &[Ask<'_>])],
    ) -> Result<Vec<Vec<Reply>>, Error> {
        let mut replies = self.stages[0].run_contexts(groups)?;
        for stage in &self.stages[1..] {
            let mut selected = Vec::new();
            let mut positions = Vec::new();
            for (i, ((cx, originals), answers)) in groups.iter_mut().zip(&replies).enumerate() {
                let mut pending = Vec::new();
                for (j, answer) in answers.iter().enumerate() {
                    if retryable(&answer.answer) {
                        pending.push(originals[j].clone());
                        positions.push((i, j));
                    }
                }
                if !pending.is_empty() {
                    selected.push((&mut **cx, pending));
                }
            }
            if selected.is_empty() {
                break;
            }
            let mut retry: Vec<_> = selected
                .iter_mut()
                .map(|(cx, batch)| (&mut **cx, batch.as_slice()))
                .collect();
            let results = stage.run_contexts(&mut retry)?;
            for ((i, j), next) in positions.into_iter().zip(results.into_iter().flatten()) {
                let old = &mut replies[i][j];
                old.cost.add(&next.cost);
                if next.source == Source::Solved {
                    old.source = Source::Solved;
                }
                if !retryable(&next.answer)
                    || guard_strength(&next.answer) >= guard_strength(&old.answer)
                {
                    old.answer = next.answer;
                }
            }
        }
        Ok(replies)
    }
}

fn retryable(answer: &Answer) -> bool {
    matches!(answer, Answer::Unknown(why) if matches!(why.reason(), Unknown::Budget { .. } | Unknown::TooLarge { .. }))
}

fn guard_strength(answer: &Answer) -> u8 {
    match answer {
        Answer::Unknown(Unknown::Guarded { exact: true, .. }) => 2,
        Answer::Unknown(Unknown::Guarded { .. }) => 1,
        _ => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_budget_and_size_limits_advance_even_with_a_guard() {
        let mut cx = Context::new();
        let unless = cx.bool(true).unwrap();
        for (why, retry) in [
            (
                Unknown::Budget {
                    conflicts: 1,
                    propagations: 2,
                },
                true,
            ),
            (Unknown::TooLarge { nodes: 1 }, true),
            (Unknown::Opaque, false),
            (Unknown::Unsupported(String::from("host operation")), false),
            (Unknown::Deadline, false),
        ] {
            let plain = Answer::Unknown(why.clone());
            assert_eq!(retryable(&plain), retry);
            let guarded = |exact| {
                Answer::Unknown(Unknown::Guarded {
                    unless,
                    exact,
                    why: Box::new(why.clone()),
                })
            };
            assert_eq!(retryable(&guarded(true)), retry);
            assert_eq!(retryable(&guarded(false)), retry);
            assert!(guard_strength(&guarded(true)) > guard_strength(&guarded(false)));
            assert!(guard_strength(&guarded(false)) > guard_strength(&plain));
        }
    }
}
