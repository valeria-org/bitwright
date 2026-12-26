//! Datatypes. The equality graph already knows that constructors are injective and
//! distinct. What is left is to give terms a constructor where that matters, and to
//! refuse values that contain themselves.

use super::Stop;
use super::engine::{Engine, Relevant, Round};
use super::graph::Symbol;
use super::terms::{Atom, Sort};
use crate::hash::{IdMap, IdSet};

/// A sort with at most this many values could run out of them.
const FEW: u64 = 4096;

impl Engine<'_, '_> {
    pub(super) fn data(&mut self, relevant: &Relevant, round: &mut Round) -> Result<(), Stop> {
        let mut classes: Vec<u32> = Vec::new();
        let mut seen = IdSet::default();
        for &t in &relevant.terms {
            if let (Sort::Data(_), Some(n)) = (self.store.sort(t), self.node(t))
                && seen.insert(self.graph.root(n))
            {
                classes.push(n);
            }
        }
        if let Some(pairs) = self.cycle(&classes)? {
            let unless = self.graph.explain(&pairs);
            round.lemmas.push(super::engine::Lemma {
                any: Vec::new(),
                unless,
            });
            return Ok(());
        }
        for n in classes {
            if self.graph.value(n).is_some() {
                continue;
            }
            let read = (self.graph.parents(n).iter())
                .find(|&&p| matches!(self.graph.symbol(p), Symbol::Field(..) | Symbol::Test(_)));
            // Prefer a term a field is read from: the constructor then settles that field.
            let node = read.map_or(n, |&p| self.graph.args(p)[0]);
            let t = self.term(node);
            let sort = self.store.sort(t);
            let Sort::Data(d) = sort else {
                unreachable!("a datatype")
            };
            if read.is_none() && self.sorts.count(sort).is_none_or(|n| n > FEW) {
                continue;
            }
            let all = self.sorts.data[d as usize].constructors.clone();
            if all.len() == 1 {
                let e = self.rebuilt(all.start, t)?;
                round.lemma(vec![e]);
                continue;
            }
            let any = all
                .map(|c| self.store.atom(self.cx, Atom::Test(c, t)))
                .collect::<Result<_, _>>()?;
            round.lemma(any);
        }
        Ok(())
    }

    /// Equal pairs of nodes that would put a value inside itself.
    fn cycle(&mut self, classes: &[u32]) -> Result<Option<Vec<(u32, u32)>>, Stop> {
        // 1 while a class is being visited, 2 afterwards.
        let mut state: IdMap<u32, u8> = IdMap::default();
        for &start in classes {
            // Each entry: a constructor application, and the next of its arguments.
            let mut stack: Vec<(u32, usize)> = Vec::new();
            let mut enter = Some(start);
            loop {
                if let Some(n) = enter.take() {
                    let root = self.graph.root(n);
                    match (state.get(&root), self.graph.value(n)) {
                        (Some(1), Some(c)) => {
                            // From the first visit of this class around to here.
                            let first = (stack.iter())
                                .position(|&(d, _)| self.graph.root(d) == root)
                                .expect("open");
                            let mut pairs = Vec::new();
                            for (k, &(d, i)) in stack[first..].iter().enumerate() {
                                let arg = self.graph.args(d)[i - 1];
                                let next = stack.get(first + k + 1).map_or(c, |s| s.0);
                                pairs.push((arg, next));
                            }
                            return Ok(Some(pairs));
                        }
                        (None, Some(c)) if matches!(self.graph.symbol(c), Symbol::Construct(_)) => {
                            state.insert(root, 1);
                            stack.push((c, 0));
                        }
                        (None, _) => {
                            state.insert(root, 2);
                        }
                        _ => {}
                    }
                }
                self.budget.charge(1)?;
                let Some((c, i)) = stack.last_mut() else {
                    break;
                };
                let args = self.graph.args(*c);
                if let Some(&a) = args.get(*i) {
                    *i += 1;
                    if matches!(self.store.sort(self.terms[a as usize]), Sort::Data(_)) {
                        enter = Some(a);
                    }
                } else {
                    state.insert(self.graph.root(*c), 2);
                    stack.pop();
                }
            }
        }
        Ok(None)
    }
}
