//! Functions the assertions define. Where `f(x) = t` holds for all `x` and `t` has no `f` in
//! it, every application of `f` is `t` with its arguments put in, and the assertion says
//! nothing else. Constants are the case without arguments ([`super::simplify`]).

use super::quantifier::reach;
use super::read::Parts;
use super::simplify::Item;
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::{Error, Expr, UnOp};

/// How deep quantifiers may be inside one another for their bodies to be built again.
const DEPTH: u32 = 32;

/// What a function is for arguments the variables stand for.
#[derive(Clone)]
pub(super) struct Body {
    pub(super) vars: Box<[Id]>,
    pub(super) value: Id,
}

/// Functions with a definition each, none of which leads back to its function.
#[derive(Default)]
pub(super) struct Functions {
    pub(super) bodies: IdMap<u32, Body>,
    /// The quantified terms that say so.
    pub(super) by: IdSet<Id>,
}

/// A formula read as an equation for a function: the variables are in the order of its
/// arguments.
struct Equation {
    function: u32,
    body: Body,
}

impl Parts<'_> {
    /// The functions that the assertions define. Those that other quantifiers speak of are left
    /// out unless `all` are wanted: there their applications tell which instances are of
    /// interest.
    pub(super) fn functions(
        &mut self,
        hard: &[Expr],
        soft: &[Expr],
        all: bool,
    ) -> Result<Functions, Error> {
        let mut out = Functions::default();
        if self.t.store.quantifiers.is_empty() {
            return Ok(out);
        }
        let mut speak: IdMap<u32, u32> = IdMap::default();
        let mut seen: IdSet<u32> = IdSet::default();
        for i in reach(self, hard.iter().chain(soft).map(|e| Item::Expr(e.index()))) {
            if let Item::Term(t) = i
                && let Op::Forall(q) = self.t.store.get(t).op
                && seen.insert(q)
            {
                let q = &self.t.store.quantifiers[q as usize];
                if q.depth > DEPTH {
                    return Ok(out);
                }
                q.functions
                    .iter()
                    .for_each(|&f| *speak.entry(f).or_default() += 1);
            }
        }
        // Functions the definitions of others mention.
        let mut uses: IdMap<u32, IdSet<u32>> = IdMap::default();
        for &e in hard {
            let Some(&Leaf::Atom(a)) = self.t.store.leaves.get(&e.index()) else {
                continue;
            };
            let Atom::Truth(t) = self.t.store.atoms[a as usize].0 else {
                continue;
            };
            let Op::Forall(q) = self.t.store.get(t).op else {
                continue;
            };
            let quantifier = &self.t.store.quantifiers[q as usize];
            let (vars, body) = (quantifier.vars.clone(), quantifier.body);
            if self.equations(body, &vars, false)?.is_empty() {
                continue;
            }
            let (vars, body) = self.body_of(t)?;
            for Equation { function: f, body } in self.equations(body, &vars, false)? {
                if !all && speak[&f] > 1 || out.bodies.contains_key(&f) {
                    continue;
                }
                let mentioned = self.functions_in(body.value);
                let mut stack: Vec<u32> = mentioned.iter().copied().collect();
                let mut seen: IdSet<u32> = IdSet::default();
                let mut cyclic = false;
                while let Some(g) = stack.pop() {
                    cyclic |= g == f;
                    if seen.insert(g)
                        && let Some(more) = uses.get(&g)
                    {
                        stack.extend(more);
                    }
                }
                if cyclic {
                    continue;
                }
                uses.insert(f, mentioned);
                out.bodies.insert(f, body);
                out.by.insert(t);
                break;
            }
        }
        Ok(out)
    }

    /// Functions of these variables that a formula gives a value, with that. Other arguments
    /// than these mention none of them.
    pub(super) fn heads(&mut self, e: Expr, vars: &[Id]) -> Result<Vec<(u32, Body)>, Error> {
        let all = self.equations(e, vars, true)?;
        Ok(all.into_iter().map(|e| (e.function, e.body)).collect())
    }

    /// The functions a term mentions, in quantifiers as well.
    fn functions_in(&self, t: Id) -> IdSet<u32> {
        let mut out: IdSet<u32> = IdSet::default();
        for i in reach(self, [Item::Term(t)]) {
            let Item::Term(t) = i else { continue };
            match self.t.store.get(t).op {
                Op::Apply(f) => {
                    out.insert(f);
                }
                Op::Forall(q) => out.extend(&self.t.store.quantifiers[q as usize].functions),
                _ => {}
            }
        }
        out
    }

    /// Ways to read a formula as an equation for a function of the variables, and of nothing
    /// else or of `more`.
    fn equations(&mut self, e: Expr, vars: &[Id], more: bool) -> Result<Vec<Equation>, Error> {
        let (atom, positive) = self.literal(e);
        let i = atom.index();
        let atoms = &self.t.store.atoms;
        let sides = match self.t.store.leaves.get(&i) {
            Some(&Leaf::Atom(a)) => match atoms[a as usize].0 {
                Atom::Truth(t) => {
                    let value = self.t.store.truths[usize::from(!positive)];
                    vec![(t, value)]
                }
                Atom::Same(x, y) if positive => vec![(x, y), (y, x)],
                _ => Vec::new(),
            },
            Some(Leaf::Term(_)) => Vec::new(),
            None => match self.t.store.sides.get(&i).copied() {
                Some((x, y)) if positive => {
                    self.solutions(x, y, |p, t| p.head(t, vars, more).is_some())
                }
                Some(_) => Vec::new(),
                None => {
                    let n = self.cx.node(i);
                    let (op, a, b) = (n.op, n.a, n.b);
                    match op {
                        OpCode::Eq if positive && self.cx.wid(a) > 1 => self.words(i)?,
                        OpCode::Eq | OpCode::Ne | OpCode::Xor if self.cx.wid(a) == 1 => {
                            let same = (op == OpCode::Eq) == positive;
                            let mut out = Vec::new();
                            for (x, y) in [(a, b), (b, a)] {
                                let (x, mut y) = (self.cx.handle(x), self.cx.handle(y));
                                let x = self.t.store.word(x, Sort::Bool);
                                if self.head(x, vars, more).is_some() {
                                    if !same {
                                        y = self.cx.un(UnOp::Not, y)?;
                                    }
                                    out.push((x, self.t.store.word(y, Sort::Bool)));
                                }
                            }
                            out
                        }
                        _ => Vec::new(),
                    }
                }
            },
        };
        let known = |(x, value)| {
            let (function, vars) = self.head(x, vars, more)?;
            let body = Body { vars, value };
            Some(Equation { function, body })
        };
        Ok(sides.into_iter().filter_map(known).collect())
    }

    /// A declared function of the variables, each of them once, and of nothing else or of `more`
    /// that does not mention them.
    fn head(&self, t: Id, vars: &[Id], more: bool) -> Option<(u32, Box<[Id]>)> {
        let term = self.t.store.get(t);
        let Op::Apply(f) = term.op else { return None };
        let args = &term.args;
        let few = if more {
            args.len() >= vars.len()
        } else {
            args.len() == vars.len()
        };
        let once = |v: &Id| args.iter().filter(|a| *a == v).count() == 1;
        if !few || !self.t.store.functions[f as usize].declared || !vars.iter().all(once) {
            return None;
        }
        let others = args.iter().filter(|a| !vars.contains(a));
        let all = reach(self, others.map(|&a| Item::Term(a)));
        let open = |i: &Item| matches!(i, Item::Term(t) if vars.contains(t));
        (!all.iter().any(open)).then(|| (f, args.clone()))
    }
}
