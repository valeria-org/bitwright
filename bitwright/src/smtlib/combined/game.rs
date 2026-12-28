//! Linear arithmetic with quantifiers, as a game between two players.
//!
//! With its quantifiers in front a formula is a game: whoever has the `exists` variables wants
//! what is behind them true, the other wants it false, and they choose values in turn. Each
//! player ([`Player`]) looks for a move under what the comparisons say of the moves before it.
//! One that has none learns why: of those comparisons, the few that beat it, rid of the
//! variables the other player answered with ([`super::project`]). It never lets that happen
//! again, at the last move of its own that could avoid it. (Bjørner and Janota, Playing with
//! quantified satisfaction, 2015.)
//!
//! Every clause a player learns holds in all of its solutions, so both answers are proofs. There
//! are finitely many projections, so the game ends.

use super::big::Rat;
use super::engine::Outcome;
use super::model::{Evaluator, Model, Value};
use super::player::Player;
use super::quantifier::reach;
use super::read::Parts;
use super::simplify::{Definitions, Item, Rewriter, code, parts_of};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use super::{Budget, Stop};
use crate::expr::OpCode;
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use crate::prove::sat::Lit;
use crate::{BinOp, BitVec, Error, Expr, UnOp};
use std::collections::HashMap;

/// Formulas that moving the quantifiers in front may make.
const FORMULAS: usize = 1 << 16;

/// A comparison or Boolean symbol, with its truth in the position.
#[derive(Clone, Copy)]
struct Fact {
    e: Expr,
    truth: bool,
}

pub(super) struct Game<'a, 'b, 'w> {
    pub(super) p: Parts<'a>,
    pub(super) budget: &'b mut Budget<'w>,
    conflicts: &'b mut u64,
    /// Who wants the formula true, and who false.
    players: [Player; 2],
    /// By the last move they depend on.
    facts: Vec<Vec<Fact>>,
    known: IdSet<u32>,
    /// The clauses each player has learned, with the truth of a comparison that satisfies them.
    learned: [Vec<Vec<(Expr, bool)>>; 2],
    /// The move that settles the value of a term or formula. Constants need none.
    pub(super) levels: IdMap<u64, u32>,
    last: u32,
    /// Values for everything, as the last player to move would have them.
    pub(super) position: Model,
    /// Applications of functions, with the constant that stands for each.
    applied: Vec<Applied>,
}

struct Applied {
    function: u32,
    args: Box<[Id]>,
    name: Id,
}

/// The moves of `exists` have odd numbers, those of `forall` even ones.
fn mover(level: u32) -> usize {
    usize::from(level.is_multiple_of(2))
}

/// What the variables of a game are.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Numbers {
    Fractions,
    Integers,
    /// With products of variables.
    Roots,
}

/// Decides formulas over linear arithmetic with quantifiers, as [`fits`] says they are.
pub(super) fn play(
    p: Parts<'_>,
    hard: &[Expr],
    soft: &[Expr],
    budget: &mut Budget<'_>,
    conflicts: &mut u64,
) -> Result<Outcome, Stop> {
    let mut game = Game::empty(p, budget, conflicts);
    let mut whole = game.p.cx.bool(true)?;
    for &e in hard {
        whole = game.p.cx.bin(BinOp::And, whole, e)?;
    }
    // What is only assumed has a switch, which the first move has on.
    let mut switches = Vec::with_capacity(soft.len());
    for &e in soft {
        let t = game.p.t.store.witness(Sort::Bool);
        let switch = game.p.t.store.expr(game.p.cx, t)?;
        let off = game.p.cx.un(UnOp::Not, switch)?;
        let e = game.p.cx.bin(BinOp::Or, off, e)?;
        whole = game.p.cx.bin(BinOp::And, whole, e)?;
        switches.push(switch);
    }
    let Some(whole) = game.in_front(whole)? else {
        return Err(Stop(Unknown::Unsupported(
            "quantifiers that cannot be put in front".into(),
        )));
    };
    let whole = game.name_applications(whole)?;
    game.run(whole, &switches)
}

/// Whether there is nothing in the formulas, also inside their quantifiers, that a game does
/// not know, and what its numbers are.
pub(super) fn fits(p: &Parts<'_>, roots: &[Expr]) -> Option<Numbers> {
    let store = &*p.t.store;
    let (mut integers, mut products) = (false, false);
    let mut roots: Vec<Item> = roots.iter().map(|e| Item::Expr(e.index())).collect();
    let mut seen: IdSet<u64> = IdSet::default();
    let mut inside: IdSet<u32> = IdSet::default();
    let mut parts = Vec::new();
    while let Some(i) = roots.pop() {
        if !seen.insert(code(i)) {
            continue;
        }
        let fine = match i {
            Item::Term(t) => {
                let term = store.get(t);
                integers |= term.sort == Sort::Int;
                products |= matches!(term.op, Op::Product | Op::Divide);
                match term.op {
                    Op::Forall(q) => {
                        let q = &store.quantifiers[q as usize];
                        if inside.insert(q.body.index()) {
                            roots.push(Item::Expr(q.body.index()));
                        }
                        let plain =
                            |&v: &Id| matches!(store.sort(v), Sort::Int | Sort::Real | Sort::Bool);
                        q.vars.iter().all(plain)
                    }
                    Op::Variable(_) | Op::Witness(_) | Op::Bound(_) => {
                        matches!(term.sort, Sort::Int | Sort::Real | Sort::Bool)
                    }
                    Op::Number(_) | Op::Sum(..) => true,
                    Op::If(_) => term.sort.is_number(),
                    Op::Quotient => (store.as_number(term.args[1]))
                        .is_some_and(|k| k.is_int() && !k.is_zero() && !k.is_negative()),
                    Op::Floor | Op::Product | Op::Divide => true,
                    Op::Word(_) => term.sort == Sort::Bool,
                    // (Only where the first move settles the arguments, which is not known yet.)
                    Op::Apply(_) => {
                        let mut args = term.args.iter().map(|&a| store.sort(a));
                        term.sort.is_number() && args.all(Sort::is_number)
                    }
                    _ => false,
                }
            }
            Item::Expr(e) => match store.leaves.get(&e) {
                Some(&Leaf::Atom(a)) => matches!(
                    store.atoms[a as usize].0,
                    Atom::Below { .. } | Atom::Truth(_)
                ),
                Some(Leaf::Term(_)) => false,
                None => {
                    p.cx.wid(e) == 1
                        && matches!(
                            p.cx.node(e).op,
                            OpCode::Const
                                | OpCode::Sym
                                | OpCode::Not
                                | OpCode::And
                                | OpCode::Or
                                | OpCode::Xor
                                | OpCode::Eq
                                | OpCode::Ne
                                | OpCode::Select
                        )
                }
            },
        };
        if !fine {
            return None;
        }
        parts.clear();
        parts_of(p.cx, store, i, &mut parts);
        roots.extend(&parts);
    }
    match (integers, products) {
        (false, false) => Some(Numbers::Fractions),
        (true, false) => Some(Numbers::Integers),
        (false, true) => Some(Numbers::Roots),
        (true, true) => None,
    }
}

impl<'a, 'b, 'w> Game<'a, 'b, 'w> {
    /// A game about nothing yet.
    pub(super) fn empty(p: Parts<'a>, budget: &'b mut Budget<'w>, conflicts: &'b mut u64) -> Self {
        Self {
            p,
            budget,
            conflicts,
            players: [Player::new(), Player::new()],
            facts: vec![Vec::new(); 2],
            known: IdSet::default(),
            learned: Default::default(),
            levels: IdMap::default(),
            last: 1,
            position: Model::default(),
            applied: Vec::new(),
        }
    }

    /// The formula of a quantified atom.
    fn quantified(&self, e: u32) -> Option<Id> {
        let &Leaf::Atom(a) = self.p.t.store.leaves.get(&e)? else {
            return None;
        };
        match self.p.t.store.atoms[a as usize].0 {
            Atom::Truth(t) if matches!(self.p.t.store.get(t).op, Op::Forall(_)) => Some(t),
            _ => None,
        }
    }

    /// Puts all quantifiers in front: a symbol stands for each variable, with the number of the
    /// move that chooses it. `None` if there would be too many, or one is where it cannot be
    /// taken from.
    fn in_front(&mut self, whole: Expr) -> Result<Option<Expr>, Stop> {
        // Where a formula is: it itself, whether truth of it helps the whole to be true, and the
        // move the variables around it belong to.
        type Place = (u32, bool, u32);
        let mut done: HashMap<Place, Expr> = HashMap::new();
        // What is behind the quantifiers there, with symbols for the variables.
        let mut bodies: HashMap<Place, Expr> = HashMap::new();
        // Formulas with a quantifier in them.
        let mut has: IdMap<u32, bool> = IdMap::default();
        let goal = (whole.index(), true, 1);
        let mut stack = vec![goal];
        while let Some(&place) = stack.last() {
            if done.contains_key(&place) {
                stack.pop();
                continue;
            }
            self.budget.charge(1)?;
            if done.len() > FORMULAS {
                return Ok(None);
            }
            let (e, good, level) = place;
            let handle = self.p.cx.handle(e);
            if !self.has_quantifier(e, &mut has) {
                done.insert(place, handle);
                continue;
            }
            if let Some(t) = self.quantified(e) {
                let level = if mover(level) == usize::from(good) {
                    level
                } else {
                    level + 1
                };
                let key = (e, good, level);
                let body = match bodies.get(&key) {
                    Some(&body) => body,
                    None => {
                        let opened = self.p.opened(t, &[])?;
                        let mut pairs = Vec::with_capacity(opened.vars.len());
                        for &v in &opened.vars {
                            let sort = self.p.t.store.sort(v);
                            let name = self.p.t.store.witness(sort);
                            self.set_level(name, level)?;
                            pairs.push((v, name));
                        }
                        self.last = self.last.max(level);
                        let none = Definitions::default();
                        let body = Rewriter::substitution(self.p.again(), &none, None, &pairs)?
                            .expr(opened.body)?;
                        bodies.insert(key, body);
                        body
                    }
                };
                let inner = (body.index(), good, level);
                match done.get(&inner) {
                    Some(&new) => {
                        done.insert(place, new);
                    }
                    None => stack.push(inner),
                }
                continue;
            }
            let n = self.p.cx.node(e);
            // Both polarities where the operator needs them.
            let both = matches!(n.op, OpCode::Xor | OpCode::Eq | OpCode::Ne);
            let mut wanted: Vec<Place> = Vec::new();
            match n.op {
                OpCode::Not => wanted.push((n.a, !good, level)),
                OpCode::And | OpCode::Or => {
                    wanted.extend([(n.a, good, level), (n.b, good, level)]);
                }
                _ if both => {
                    wanted.extend([(n.a, good, level), (n.b, good, level)]);
                    wanted.extend([(n.a, !good, level), (n.b, !good, level)]);
                }
                OpCode::Select => {
                    wanted.extend([(n.a, good, level), (n.a, !good, level)]);
                    wanted.extend([(n.b, good, level), (n.c, good, level)]);
                }
                _ => return Ok(None),
            }
            let before = stack.len();
            stack.extend(wanted.iter().filter(|p| !done.contains_key(p)));
            if stack.len() > before {
                continue;
            }
            let x: Vec<Expr> = wanted.iter().map(|p| done[p]).collect();
            let cx = &mut *self.p.cx;
            let new = match n.op {
                OpCode::Not => cx.un(UnOp::Not, x[0])?,
                OpCode::And => cx.bin(BinOp::And, x[0], x[1])?,
                OpCode::Or => cx.bin(BinOp::Or, x[0], x[1])?,
                OpCode::Eq => {
                    let all = cx.bin(BinOp::And, x[0], x[1])?;
                    let any = cx.bin(BinOp::Or, x[2], x[3])?;
                    let none = cx.un(UnOp::Not, any)?;
                    cx.bin(BinOp::Or, all, none)?
                }
                OpCode::Select => {
                    let not = cx.un(UnOp::Not, x[1])?;
                    let first = cx.bin(BinOp::Or, not, x[2])?;
                    let second = cx.bin(BinOp::Or, x[0], x[3])?;
                    cx.bin(BinOp::And, first, second)?
                }
                _ => {
                    let any = cx.bin(BinOp::Or, x[0], x[1])?;
                    let all = cx.bin(BinOp::And, x[2], x[3])?;
                    let not = cx.un(UnOp::Not, all)?;
                    cx.bin(BinOp::And, any, not)?
                }
            };
            done.insert(place, new);
        }
        // Quantifiers in the condition of a choice between numbers stay where they are.
        let new = done[&goal];
        let left = reach(&self.p, [Item::Expr(new.index())]);
        let quantified = |i: &Item| matches!(i, Item::Term(t) if matches!(self.p.t.store.get(*t).op, Op::Forall(_)));
        Ok((!left.iter().any(quantified)).then_some(new))
    }

    /// Takes a constant for each application of a function to what the first move settles.
    /// Where the arguments are the same, so are the constants.
    fn name_applications(&mut self, whole: Expr) -> Result<Expr, Stop> {
        let mut whole = whole;
        loop {
            // (Arguments come before what they are in.)
            let all = reach(&self.p, [Item::Expr(whole.index())]);
            let store = &*self.p.t.store;
            let next = all.into_iter().find_map(|i| match i {
                Item::Term(t) => match store.get(t).op {
                    Op::Apply(f) => Some((t, f)),
                    _ => None,
                },
                Item::Expr(_) => None,
            });
            let Some((t, function)) = next else { break };
            let args = store.get(t).args.clone();
            for &a in &args {
                if self.level(Item::Term(a))? > 1 {
                    return Err(Stop(Unknown::Unsupported(
                        "a function of a quantified variable in a game".into(),
                    )));
                }
            }
            let name = self.p.t.store.witness(self.p.t.store.sort(t));
            self.set_level(name, 1)?;
            let none = Definitions::default();
            whole =
                Rewriter::substitution(self.p.again(), &none, None, &[(t, name)])?.expr(whole)?;
            self.applied.push(Applied {
                function,
                args,
                name,
            });
        }
        for (i, x) in self.applied.iter().enumerate() {
            for y in self.applied[..i]
                .iter()
                .filter(|y| y.function == x.function)
            {
                self.budget.charge(x.args.len() + 1)?;
                let (cx, store) = (&mut *self.p.cx, &mut *self.p.t.store);
                let mut any = store.plainly_same(cx, x.name, y.name)?;
                for (&a, &b) in x.args.iter().zip(&y.args) {
                    let same = store.plainly_same(cx, a, b)?;
                    let apart = cx.un(UnOp::Not, same)?;
                    any = cx.bin(BinOp::Or, any, apart)?;
                }
                whole = cx.bin(BinOp::And, whole, any)?;
            }
        }
        Ok(whole)
    }

    fn has_quantifier(&self, e: u32, has: &mut IdMap<u32, bool>) -> bool {
        let mut stack = vec![e];
        while let Some(&e) = stack.last() {
            if has.contains_key(&e) {
                stack.pop();
                continue;
            }
            let leaf = self.p.t.store.leaves.contains_key(&e);
            let found = if leaf {
                Some(self.quantified(e).is_some())
            } else {
                let n = self.p.cx.node(e);
                let open = stack.len();
                stack.extend(n.children().filter(|c| !has.contains_key(c)));
                (stack.len() == open).then(|| n.children().any(|c| has[&c]))
            };
            if let Some(found) = found {
                has.insert(e, found);
                stack.pop();
            }
        }
        has[&e]
    }

    pub(super) fn set_level(&mut self, name: Id, level: u32) -> Result<(), Stop> {
        self.levels.insert(code(Item::Term(name)), level);
        if self.p.t.store.sort(name) == Sort::Bool {
            let e = self.p.t.store.expr(self.p.cx, name)?;
            self.levels.insert(code(Item::Expr(e.index())), level);
        }
        Ok(())
    }

    /// The last move that something depends on.
    pub(super) fn level(&mut self, i: Item) -> Result<u32, Stop> {
        if let Some(&l) = self.levels.get(&code(i)) {
            return Ok(l);
        }
        let all = reach(&self.p, [i]);
        self.budget.charge(all.len())?;
        let mut parts = Vec::new();
        for &i in &all {
            if self.levels.contains_key(&code(i)) {
                continue;
            }
            parts.clear();
            parts_of(self.p.cx, self.p.t.store, i, &mut parts);
            let below = parts.iter().map(|&p| self.levels[&code(p)]).max();
            // What has no parts is a number, or a constant of the script: the first to move
            // chooses that.
            let level = below.unwrap_or(match i {
                Item::Term(t) => match self.p.t.store.get(t).op {
                    Op::Number(_) => 0,
                    _ => 1,
                },
                Item::Expr(e) => u32::from(self.p.cx.const_val(e).is_none()),
            });
            self.levels.insert(code(i), level);
        }
        Ok(self.levels[&code(i)])
    }

    /// Notes the comparisons and symbols of a formula, and what its terms mean.
    fn note(&mut self, e: Expr) -> Result<(), Stop> {
        let mut todo = vec![e];
        while let Some(e) = todo.pop() {
            self.level(Item::Expr(e.index()))?;
            for i in reach(&self.p, [Item::Expr(e.index())]) {
                match i {
                    Item::Expr(e) => {
                        let leaf = self.p.t.store.leaves.contains_key(&e);
                        let symbol = leaf || self.p.cx.node(e).op == OpCode::Sym;
                        if symbol && self.known.insert(e) {
                            let level = self.levels[&code(i)];
                            let e = self.p.cx.handle(e);
                            let truth = self.truth(e)?;
                            self.facts[level as usize].push(Fact { e, truth });
                        }
                    }
                    Item::Term(t) => {
                        // (Terms and formulas have different numbers here.)
                        let new = matches!(
                            self.p.t.store.get(t).op,
                            Op::If(_) | Op::Quotient | Op::Floor | Op::Divide
                        );
                        if new && self.known.insert(!t) {
                            let meaning = self.meaning(t)?;
                            for player in 0..2 {
                                self.tell(player, &[(meaning, true)]);
                            }
                            todo.push(meaning);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// What says which number a term is.
    fn meaning(&mut self, t: Id) -> Result<Expr, Stop> {
        let term = self.p.t.store.get(t).clone();
        let (cx, store) = (&mut *self.p.cx, &mut *self.p.t.store);
        if let Op::If(c) = term.op {
            let x = store.plainly_same(cx, t, term.args[0])?;
            let y = store.plainly_same(cx, t, term.args[1])?;
            return Ok(cx.select(c, x, y)?);
        }
        if term.op == Op::Divide {
            let (x, y) = (term.args[0], term.args[1]);
            let zero = store.number(Rat::ZERO, Sort::Real);
            let p = store.product(y, t, Sort::Real);
            let (open, e) = (store.same(cx, y, zero)?, store.same(cx, p, x)?);
            return Ok(cx.bin(BinOp::Or, open, e)?);
        }
        // 0 <= x - size * t < size
        let size = match term.op {
            Op::Quotient => store.as_number(term.args[1]).expect("a number").clone(),
            _ => Rat::ONE,
        };
        let items = [(term.args[0], Rat::ONE), (t, size.neg())];
        let rest = store.sum(&items, Rat::ZERO, Sort::Real);
        let less = store.negative(cx, rest, true)?;
        let least = cx.un(UnOp::Not, less)?;
        let over = store.sum(&[(rest, Rat::ONE)], size.neg(), Sort::Real);
        let most = store.negative(cx, over, true)?;
        Ok(cx.bin(BinOp::And, least, most)?)
    }

    /// Adds that one of these formulas has this truth. `false` if the player cannot win.
    fn tell(&mut self, player: usize, any: &[(Expr, bool)]) -> bool {
        let (cx, store) = (&*self.p.cx, &*self.p.t.store);
        let player = &mut self.players[player];
        let clause: Vec<Lit> = (any.iter())
            .map(|&(e, truth)| {
                player.want(cx, store, e.index(), truth);
                let l = player.literal(cx, store, e.index());
                if truth { l } else { !l }
            })
            .collect();
        player.add(&clause)
    }

    /// The value of a formula in the position.
    pub(super) fn truth(&self, e: Expr) -> Result<bool, Stop> {
        let store = &*self.p.t.store;
        let mut eval = Evaluator::new(self.p.cx, store, self.p.t.sorts, &self.position);
        Ok(!eval.expr(e)?.is_zero())
    }

    /// The value of a term in the position.
    pub(super) fn value(&self, t: Id) -> Result<Value, Stop> {
        let store = &*self.p.t.store;
        let mut eval = Evaluator::new(self.p.cx, store, self.p.t.sorts, &self.position);
        Ok(eval.term(t)?)
    }

    /// The number a term is in the position.
    pub(super) fn number(&self, t: Id) -> Result<Rat, Stop> {
        let store = &*self.p.t.store;
        let mut eval = Evaluator::new(self.p.cx, store, self.p.t.sorts, &self.position);
        let v = eval.term(t)?;
        Ok(v.number().expect("a number").clone())
    }

    /// Takes over the values a player found.
    fn moved(&mut self, player: usize) -> Result<(), Stop> {
        for (t, v) in self.players[player].numbers() {
            if matches!(self.p.t.store.get(t).op, Op::Variable(_) | Op::Witness(_)) {
                self.position.set(t, v);
            }
        }
        for level in 0..self.facts.len() {
            self.budget.charge(self.facts[level].len())?;
            for k in 0..self.facts[level].len() {
                let e = self.facts[level][k].e;
                let Some(truth) = self.players[player].holds(e.index()) else {
                    continue;
                };
                self.facts[level][k].truth = truth;
                let v = BitVec::from_bool(truth);
                match self.p.t.store.leaves.get(&e.index()) {
                    Some(&Leaf::Atom(a)) => {
                        if let Atom::Truth(t) = self.p.t.store.atoms[a as usize].0 {
                            self.position.set(t, Value::word(&v));
                        }
                    }
                    _ => self.position.set_word(e, v),
                }
            }
        }
        // The others follow from the values.
        for level in 0..self.facts.len() {
            for k in 0..self.facts[level].len() {
                let e = self.facts[level][k].e;
                if self.players[player].holds(e.index()).is_none() {
                    self.facts[level][k].truth = self.truth(e)?;
                }
            }
        }
        Ok(())
    }

    fn run(&mut self, whole: Expr, switches: &[Expr]) -> Result<Outcome, Stop> {
        self.facts.resize(self.last as usize + 1, Vec::new());
        self.note(whole)?;
        for &e in switches {
            self.note(e)?;
        }
        for player in 0..2 {
            if !self.tell(player, &[(whole, player == 0)]) {
                return self.end(player, Vec::new());
            }
        }
        let mut level = 1;
        loop {
            let player = mover(level);
            // Nobody is to turn an assertion off, at no move.
            let mut asked: Vec<(Expr, bool)> = switches.iter().map(|&e| (e, true)).collect();
            self.resting(whole, 1 - player, level, &mut asked)?;
            let assumed: Vec<Lit> = (asked.iter())
                .map(|&(e, truth)| {
                    let l = self.players[player].literal(self.p.cx, self.p.t.store, e.index());
                    if truth { l } else { !l }
                })
                .collect();
            let store = &*self.p.t.store;
            let sat = self.players[player].check(store, &assumed, self.conflicts, self.budget)?;
            if sat {
                if level > self.last {
                    // With everything settled only one of them can be right.
                    return Err(super::counterexample::unsure());
                }
                self.moved(player)?;
                level += 1;
                continue;
            }
            let failed = self.shrunk(player, &assumed)?;
            let beaten: Vec<(Expr, bool)> = (asked.iter().zip(&assumed))
                .filter(|(_, l)| failed.contains(&l.0))
                .map(|(&a, _)| a)
                .collect();
            if level == 1 {
                let named = |e: &Expr| beaten.iter().any(|b| b.0 == *e);
                let core = (0..switches.len()).filter(|&i| named(&switches[i]));
                return self.end(0, core.collect());
            }
            let mut why = Vec::with_capacity(beaten.len());
            for (e, truth) in beaten {
                why.push(if truth {
                    e
                } else {
                    self.p.cx.un(UnOp::Not, e)?
                });
            }
            // Down to a move of this player that could have avoided it.
            let back = loop {
                let mut last = 0;
                for e in &why {
                    last = last.max(self.level(Item::Expr(e.index()))?);
                }
                if last == 0 || mover(last) == player || last == 1 {
                    break last;
                }
                why = self.project(why, last)?;
            };
            // (What needs an assertion with a switch has that among the comparisons.)
            if back == 0 || mover(back) != player {
                return self.end(player, Vec::new());
            }
            let mut clause = Vec::with_capacity(why.len());
            for e in why {
                self.note(e)?;
                let (atom, holds) = self.p.literal(e);
                clause.push((atom, !holds));
            }
            if !self.tell(player, &clause) {
                return self.end(player, Vec::new());
            }
            self.learned[player].push(clause);
            level = back;
        }
    }

    /// Which of the assumptions beat a player: those of one refutation are enough for another,
    /// which may need even fewer.
    fn shrunk(&mut self, player: usize, assumed: &[Lit]) -> Result<IdSet<u32>, Stop> {
        let player = &mut self.players[player];
        let failed = |player: &Player| player.failed().iter().map(|l| l.0).collect();
        let mut core: IdSet<u32> = failed(player);
        loop {
            let fewer: Vec<Lit> = (assumed.iter().copied())
                .filter(|l| core.contains(&l.0))
                .collect();
            if player.check(self.p.t.store, &fewer, self.conflicts, self.budget)? {
                return Err(super::counterexample::unsure());
            }
            let new: IdSet<u32> = failed(player);
            if new.len() >= core.len() {
                return Ok(core);
            }
            core = new;
        }
    }

    /// What the other player needs of the moves before `level` for its formulas to be as it
    /// wants them. Nothing else of these moves has to stay: that would only hide which part of
    /// the position decides.
    fn resting(
        &mut self,
        whole: Expr,
        player: usize,
        level: u32,
        out: &mut Vec<(Expr, bool)>,
    ) -> Result<(), Stop> {
        // The truth of each formula, and the last move that has to do with it.
        let mut known: IdMap<u32, (bool, u32)> = IdMap::default();
        for (l, facts) in (0..).zip(&self.facts) {
            known.extend(facts.iter().map(|f| (f.e.index(), (f.truth, l))));
        }
        let leaf = |e: Expr| self.known.contains(&e.index());
        let order = (self.p.cx).post_order_ids_pruned(&[whole.index()], leaf);
        let cx = &*self.p.cx;
        for e in order {
            let n = cx.node(e);
            let holds = |c: u32| known[&c].0;
            let truth = match n.op {
                OpCode::Const => cx.const_val(e).is_some_and(|v| !v.is_zero()),
                OpCode::Not => !holds(n.a),
                OpCode::And => holds(n.a) && holds(n.b),
                OpCode::Or => holds(n.a) || holds(n.b),
                OpCode::Eq => holds(n.a) == holds(n.b),
                OpCode::Select => holds(if holds(n.a) { n.b } else { n.c }),
                _ => holds(n.a) != holds(n.b),
            };
            let last = n.children().map(|c| known[&c].1).max().unwrap_or(0);
            known.insert(e, (truth, last));
        }
        self.budget.charge(known.len())?;
        let mut picked: Vec<(u32, Expr, bool)> = Vec::new();
        let mut seen: IdSet<u32> = IdSet::default();
        let mut stack = vec![whole.index()];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            let (truth, last) = known[&e];
            if self.known.contains(&e) {
                picked.push((last, cx.handle(e), truth));
                continue;
            }
            let n = cx.node(e);
            match n.op {
                // One side is enough: the one that was settled first.
                OpCode::And | OpCode::Or if truth != (n.op == OpCode::And) => {
                    let sides = [n.a, n.b].into_iter().filter(|c| known[c].0 == truth);
                    stack.extend(sides.min_by_key(|c| (!seen.contains(c), known[c].1)));
                }
                OpCode::Select => {
                    stack.extend([n.a, if known[&n.a].0 { n.b } else { n.c }]);
                }
                _ => stack.extend(n.children()),
            }
        }
        for clause in &self.learned[player] {
            let truths = clause.iter().filter_map(|&(e, wanted)| {
                let (truth, last) = known[&e.index()];
                (truth == wanted).then_some((last, e, truth))
            });
            picked.extend(truths.min_by_key(|p| (!seen.contains(&p.1.index()), p.0)));
        }
        picked.retain(|&(last, e, _)| last < level && self.known.contains(&e.index()));
        // Early moves first: a refutation that can do with those goes back further.
        picked.sort_by_key(|&(last, e, _)| (last, e.index()));
        picked.dedup_by_key(|p| p.1);
        let new = |p: &(u32, Expr, bool)| !out.iter().any(|o| o.0 == p.1);
        picked.retain(new);
        out.extend(picked.into_iter().map(|(_, e, truth)| (e, truth)));
        Ok(())
    }

    /// The answer once a player has lost.
    fn end(&mut self, loser: usize, core: Vec<usize>) -> Result<Outcome, Stop> {
        if loser == 0 {
            return Ok(Outcome::Unsat(core));
        }
        for x in &self.applied {
            let args: Result<Vec<Value>, Stop> = x.args.iter().map(|&a| self.value(a)).collect();
            let v = self.value(x.name)?;
            self.position.set_function(x.function, args?, v);
        }
        Ok(Outcome::Sat(Box::new(std::mem::take(&mut self.position))))
    }
}

/// Whether a function is applied in a formula, also inside of its quantifiers.
fn has_function(p: &Parts<'_>, e: Expr) -> bool {
    let store = &*p.t.store;
    let mut bodies: IdSet<u32> = IdSet::default();
    let mut todo = vec![e];
    while let Some(e) = todo.pop() {
        for i in reach(p, [Item::Expr(e.index())]) {
            let Item::Term(t) = i else { continue };
            match store.get(t).op {
                Op::Apply(_) => return true,
                Op::Forall(q) => {
                    let body = store.quantifiers[q as usize].body;
                    if bodies.insert(body.index()) {
                        todo.push(body);
                    }
                }
                _ => {}
            }
        }
    }
    false
}

/// Gives the quantified formulas that the truth of `roots` can depend on theirs in a model.
pub(super) fn settle(
    mut p: Parts<'_>,
    roots: &[Expr],
    model: &mut Model,
    budget: &mut Budget<'_>,
    conflicts: &mut u64,
) -> Result<(), Stop> {
    // What has to hold for all of the roots to.
    let mut certain: IdMap<u32, bool> = IdMap::default();
    let mut stack: Vec<Expr> = roots.to_vec();
    let mut seen: IdSet<u32> = IdSet::default();
    while let Some(e) = stack.pop() {
        if !seen.insert(e.index()) {
            continue;
        }
        let (atom, positive) = p.literal(e);
        let n = p.cx.node(atom.index());
        let parts = [n.a, n.b].map(|c| p.cx.handle(c));
        match n.op {
            OpCode::And if positive => stack.extend(parts),
            OpCode::Or if !positive => {
                for c in parts {
                    stack.push(p.cx.un(UnOp::Not, c)?);
                }
            }
            _ => {
                certain.insert(atom.index(), positive);
            }
        }
    }
    let mut formulas: Vec<Id> = Vec::new();
    for i in reach(&p, roots.iter().map(|e| Item::Expr(e.index()))) {
        if let Item::Term(t) = i
            && matches!(p.t.store.get(t).op, Op::Forall(_))
        {
            formulas.push(t);
        }
    }
    for t in formulas {
        let e = p.t.store.expr(p.cx, t)?;
        let args = p.t.store.get(t).args.clone();
        let mut values = Vec::with_capacity(args.len());
        {
            let mut eval = Evaluator::new(p.cx, p.t.store, p.t.sorts, model);
            for &a in &args {
                values.push(eval.term(a)?);
            }
        }
        let truth = if let Some(&v) = certain.get(&e.index()) {
            v
        } else {
            // It says something by itself once its arguments have their values.
            let mut pairs = Vec::with_capacity(args.len());
            for (&a, v) in args.iter().zip(&values) {
                let sort = p.t.store.sort(a);
                let none = &mut |_: &mut super::terms::Store, _, _| {
                    Err(Error::Unsupported("an element among numbers".into()))
                };
                pairs.push((a, p.written(v, sort, none)?));
            }
            // (A game would choose its own values for functions.)
            if has_function(&p, e) {
                return Err(super::counterexample::unsure());
            }
            let none = Definitions::default();
            let closed = Rewriter::substitution(p.again(), &none, None, &pairs)?.expr(e)?;
            let outcome = play(p.again(), &[closed], &[], budget, conflicts)?;
            matches!(outcome, Outcome::Sat(_))
        };
        let Op::Forall(q) = p.t.store.get(t).op else {
            unreachable!("a quantified formula")
        };
        model.set_formulas(vec![((q, values), truth)]);
    }
    Ok(())
}
