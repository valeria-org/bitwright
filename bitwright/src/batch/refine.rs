//! Bounded retries. A continuation depends only on ordinary, independently
//! cached leaves. A hit from a different root saves work but cannot change
//! which candidates are considered or what their logical cost is.
use super::{
    Cost, End, Error, Key, OpCode, Plan, Res, Session, State, Store, Unknown, What, factor,
};

/// A pair of sufficient proofs for the two values of a shared factor.
/// Keep the result local to this question, including when exactly one case
/// closes. Failed proof attempts say nothing about the original question.
#[derive(Clone, Copy, Debug)]
pub(super) enum Stage {
    Start,
    Waiting(factor::Split),
    Joined(u32),
}

impl Stage {
    pub(super) fn cost(self, st: &Store, root: u32) -> Cost {
        let mut cost = Cost::default();
        if matches!(self, Self::Joined(_)) {
            let n = st.sizes[&root] as u64;
            cost.simplify.node_visits = n;
            cost.simplify.pass_work = 32 * n;
            cost.simplify.new_nodes = 5 * n;
            cost.simplify.rewrites = n;
        }
        cost
    }
}

impl Store {
    /// Count only reachable symbols. A different question in the same arena
    /// must not change this one's strategy or logical cost.
    pub(super) fn shape(&mut self, root: u32) -> (usize, usize) {
        let inputs = *self.fan_in.entry(root).or_insert_with(|| {
            let order = self.cx.post_order_ids(&[root]);
            self.sizes.insert(root, order.len());
            order
                .iter()
                .filter(|&&id| self.cx.node(id).op == OpCode::Sym)
                .count()
        });
        (self.sizes[&root], inputs)
    }
}

impl Session {
    pub(super) fn simplification(&self) -> What {
        if self.config.refinement > 0
            || self.config.proof_feedback
            || self.config.shared_normalization
            || self.config.adaptive
        {
            What::RefineSimplify
        } else {
            What::LeafSimplify
        }
    }

    /// Reconstruct the small frontier from completed dependencies. Cancellation
    /// can discard every continuation simply by truncating the dependency list.
    pub(super) fn refine(&self, st: &mut Store, j: usize, key: &Key) -> Result<Option<Res>, Error> {
        let proving = key.what == What::RefineValid;
        let word = st.cx.wid(key.root) != 1;
        let mut single = false;
        let mut light = false;
        if self.config.adaptive {
            let (nodes, fan_in) = st.shape(key.root);
            single = word || fan_in >= 32;
            light = single || nodes <= 1024;
        }
        let mut feedback = self.config.proof_feedback && !word && !single;
        let mut current = key.root;
        let mut factored = false;
        match st.graph.jobs[j].plan {
            Plan::Refine(Stage::Start)
                if feedback
                    && light
                    && st.graph.jobs[j].deps.is_empty()
                    && key.assume.is_empty() =>
            {
                let b = self.config.prove.simplify_budget;
                let n = st.sizes[&current] as u64;
                if b.node_visits >= n
                    && b.pass_work >= 32 * n
                    && b.new_nodes >= 5 * n
                    && b.rewrites >= n
                    && let Some(split) = factor::split(&mut st.cx, current)?
                {
                    st.graph.jobs[j].plan = Plan::Refine(Stage::Waiting(split));
                    for p in split.proofs {
                        self.leaf(st, j, What::FactorValid, p, key.assume.clone(), None);
                    }
                    return Ok(None);
                }
            }
            Plan::Refine(Stage::Waiting(split)) => {
                let proved = [0,1].map(|i| {
                    let dep = st.graph.jobs[j].deps[i];
                    matches!(&st.graph.jobs[dep].state, State::Done(e) if matches!(e.res, Res::Proved))
                });
                if let Some(y) = factor::residual(&mut st.cx, split, proved)?
                    && Store::size(&mut st.cx, &mut st.sizes, y) < st.sizes[&key.root]
                {
                    current = y;
                }
                st.graph.jobs[j].plan = Plan::Refine(Stage::Joined(current));
                factored = true;
            }
            Plan::Refine(Stage::Joined(root)) => {
                current = root;
                factored = true;
            }
            _ => {}
        }
        if factored && !proving {
            // Reserve any further proof search for explicit validity requests.
            single = true;
            feedback = false;
        }
        let mut end = End::Completed;
        let mut passes = 0usize;
        let mut last_unknown = None;
        let mut stalled = false;
        let mut normalized = false;
        let mut checked = Vec::new();
        let mut size = |id| Store::size(&mut st.cx, &mut st.sizes, id);
        for &d in &st.graph.jobs[j].deps {
            let dep = &st.graph.jobs[d];
            let State::Done(e) = &dep.state else {
                return Err(Error::Contract("refinement before its dependencies".into()));
            };
            if dep.key.what == What::FactorValid {
                continue;
            }
            match &e.res {
                Res::Simplified { expr, end: stop } => {
                    let improved = *expr != current && size(*expr) < size(current);
                    if improved {
                        current = *expr;
                    }
                    if dep.key.what == What::Normalize {
                        normalized = true;
                    } else {
                        passes += 1;
                        end = *stop;
                        stalled = !improved;
                    }
                }
                Res::Proved if !proving => {
                    let expr = st.cx.mk_const_u64(1, 1)?;
                    return Ok(Some(Res::Simplified {
                        expr,
                        end: End::Completed,
                    }));
                }
                Res::Unknown(_) | Res::Refuted(_) if !proving => {
                    return Ok(Some(Res::Simplified { expr: current, end }));
                }
                Res::Unknown(why)
                    if matches!(
                        why.reason(),
                        Unknown::Budget { .. } | Unknown::TooLarge { .. }
                    ) =>
                {
                    checked.push(dep.key.root);
                    last_unknown = Some(why.clone());
                }
                _ => return Ok(Some(e.res.clone())),
            }
        }
        let limit = if single {
            1
        } else {
            let retries = if light {
                self.config.refinement.min(1)
            } else {
                self.config.refinement
            };
            usize::from(retries) + usize::from(!proving || feedback)
        };
        let constant = st.cx.is_const(current);
        let what = if proving && st.cx.const_val(current).is_some_and(|v| !v.is_zero()) {
            return Ok(Some(Res::Proved));
        } else if proving && !feedback && checked.last() != Some(&current) {
            What::LeafValid
        } else if !stalled && passes < limit && !constant {
            if !normalized && self.config.shared_normalization {
                self.leaf(
                    st,
                    j,
                    What::Normalize,
                    current,
                    std::sync::Arc::from([]),
                    None,
                );
                return Ok(None);
            }
            if light {
                What::LightSimplify
            } else {
                What::LeafSimplify
            }
        } else if feedback && (proving || !constant) && !checked.contains(&current) {
            What::LeafValid
        } else if let Some(why) = last_unknown {
            // Different shapes can have very different proof costs. If the
            // reduced form exhausted its budget, retain the original chance.
            if feedback && !checked.contains(&key.root) {
                current = key.root;
                What::LeafValid
            } else {
                return Ok(Some(Res::Unknown(why)));
            }
        } else {
            return Ok(Some(Res::Simplified { expr: current, end }));
        };
        self.leaf(st, j, what, current, key.assume.clone(), None);
        Ok(None)
    }
}
