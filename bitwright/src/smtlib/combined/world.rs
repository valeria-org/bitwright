//! What a complete assignment says about terms, as a partial model: every relevant term has a
//! value, and functions are known where they are applied. Terms are looked for in it, equal if
//! their values are, and clauses about them are true in it, false, or open.

use super::arrays::Shapes;
use super::big::Rat;
use super::engine::{Engine, Relevant, SELECT, STORE, symbol_of};
use super::graph::{FALSE, NONE, Symbol, TRUE};
use super::model::Key;
use super::quantifier::{Known, Look, Part, Trigger};
use super::read::{integer, residue};
use super::simplify::{Item, code, parts_of};
use super::terms::{Atom, Id, Leaf, Op, Sort};
use crate::BitVec;
use crate::expr::OpCode;
use crate::hash::{IdBuild, IdMap, IdSet};
use std::collections::HashMap;
use std::rc::Rc;

/// The value of what the assignment says nothing about.
pub(super) const OPEN: u32 = u32::MAX;
pub(super) const YES: u32 = 0;
pub(super) const NO: u32 = 1;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum V {
    /// The members of a class of equal terms, and nothing else.
    Class(u32),
    Number(Rat),
    Word(BitVec),
    /// A constructor with the values of its fields.
    Made(u32, Box<[u32]>),
}

/// An application with a known value.
struct App {
    first: u32,
    count: u32,
    /// How many instances led to it.
    age: u32,
}

#[derive(Default)]
pub(super) struct World {
    values: Vec<V>,
    index: HashMap<V, u32, IdBuild>,
    classes: IdMap<u32, u32>,
    apps: Vec<App>,
    /// Value and term of each argument.
    args: Vec<(u32, Id)>,
    table: HashMap<(Symbol, Box<[u32]>), u32, IdBuild>,
    /// Applications of a symbol, and those of one value. Reading arrays of two sorts is one
    /// symbol, so the sort of the first argument counts.
    of: HashMap<(Symbol, Sort), Rc<Vec<u32>>, IdBuild>,
    with: HashMap<(Symbol, Sort, u32), Rc<Vec<u32>>, IdBuild>,
    /// What an array has wherever nothing else is known.
    rests: IdMap<u32, u32>,
    closed: IdMap<u64, u32>,
    /// A term for each value of a sort.
    pub(super) by_sort: HashMap<Sort, Vec<(u32, Id)>, IdBuild>,
}

/// A term for a variable: one there is, or a sum that has to be made.
#[derive(Clone, Debug)]
pub(super) enum Source {
    Term(Id),
    Sum(Rc<(Vec<(Id, Rat)>, Rat)>),
}

/// Values and terms for the variables of a clause.
pub(super) struct Match {
    /// The greatest age of the applications found.
    pub(super) age: u32,
    pub(super) values: Box<[u32]>,
    pub(super) terms: Box<[Source]>,
}

impl World {
    fn intern(&mut self, v: V) -> u32 {
        if let Some(&i) = self.index.get(&v) {
            return i;
        }
        let i = self.values.len() as u32;
        self.values.push(v.clone());
        self.index.insert(v, i);
        i
    }

    fn number(&self, v: u32) -> Option<&Rat> {
        match self.values.get(v as usize)? {
            V::Number(x) => Some(x),
            _ => None,
        }
    }

    fn word(&self, v: u32) -> Option<&BitVec> {
        match self.values.get(v as usize)? {
            V::Word(x) => Some(x),
            _ => None,
        }
    }

    fn truth(v: bool) -> u32 {
        if v { YES } else { NO }
    }

    fn add(&mut self, symbol: Symbol, on: Sort, args: &[(u32, Id)], value: u32, age: u32) {
        let key: Box<[u32]> = args.iter().map(|a| a.0).collect();
        if let std::collections::hash_map::Entry::Vacant(at) = self.table.entry((symbol, key)) {
            at.insert(value);
            let id = self.apps.len() as u32;
            self.apps.push(App {
                first: self.args.len() as u32,
                count: args.len() as u32,
                age,
            });
            self.args.extend_from_slice(args);
            Rc::make_mut(self.of.entry((symbol, on)).or_default()).push(id);
            Rc::make_mut(self.with.entry((symbol, on, value)).or_default()).push(id);
        }
    }

    /// The value of an operation from those of its parts, in their order.
    fn compute(&mut self, e: &Engine<'_, '_>, item: Item, symbol: Symbol, of: &[u32]) -> u32 {
        match item {
            Item::Term(t) => self.compute_term(e, t, symbol, of),
            Item::Expr(x) => self.compute_expr(e, x, of),
        }
    }

    fn numbers(&self, of: &[u32]) -> Option<Vec<&Rat>> {
        of.iter().map(|&v| self.number(v)).collect()
    }

    fn compute_term(&mut self, e: &Engine<'_, '_>, t: Id, symbol: Symbol, of: &[u32]) -> u32 {
        let term = e.store.get(t);
        let value = match &term.op {
            Op::Word(_) => return of[0],
            Op::If(_) => {
                return match of[2] {
                    YES => of[0],
                    NO => of[1],
                    _ if of[0] == of[1] => of[0],
                    _ => OPEN,
                };
            }
            Op::Number(x) => Some(x.clone()),
            Op::Sum(factors, constant) => self.numbers(of).map(|xs| {
                let terms = xs.iter().zip(factors.iter());
                terms.fold(constant.clone(), |sum, (x, k)| sum.add(&x.mul(k)))
            }),
            Op::Product => {
                let zero = |&v: &u32| self.number(v).is_some_and(Rat::is_zero);
                if of.iter().any(zero) {
                    Some(Rat::ZERO)
                } else {
                    (self.numbers(of)).and_then(|xs| Rat::product(xs.iter().copied()))
                }
            }
            Op::Quotient | Op::Divide => self.numbers(of).map(|xs| {
                // A divisor of zero has another function around it.
                if xs[1].is_zero() {
                    Rat::ZERO
                } else if term.op == Op::Divide {
                    xs[0].div(xs[1])
                } else {
                    xs[0].num().euclid(xs[1].num()).0.into()
                }
            }),
            Op::Floor => self.number(of[0]).map(|x| x.floor().into()),
            Op::FromWord(signed) => self.word(of[0]).map(|v| integer(v, *signed).into()),
            Op::ToWord => {
                let w = term.sort.width().expect("a word sort");
                let Some(x) = self.number(of[0]) else {
                    return OPEN;
                };
                let v = residue(x.num(), w);
                return self.intern(V::Word(v));
            }
            Op::Construct(c) => {
                return if of.contains(&OPEN) {
                    OPEN
                } else {
                    self.intern(V::Made(*c, of.into()))
                };
            }
            Op::Field(c, i) => {
                if let Some(V::Made(d, args)) = self.values.get(of[0] as usize)
                    && c == d
                {
                    return args[*i as usize];
                }
                return self.look_up(symbol, of);
            }
            _ if symbol == Symbol::Leaf || of.is_empty() => return OPEN,
            _ => return self.look_up(symbol, of),
        };
        value.map_or(OPEN, |x| self.intern(V::Number(x)))
    }

    fn look_up(&self, symbol: Symbol, of: &[u32]) -> u32 {
        if of.contains(&OPEN) {
            return OPEN;
        }
        if let Some(&v) = self.table.get(&(symbol, of.into())) {
            return v;
        }
        if symbol == SELECT {
            return self.rests.get(&of[0]).copied().unwrap_or(OPEN);
        }
        OPEN
    }

    fn compute_expr(&mut self, e: &Engine<'_, '_>, x: u32, of: &[u32]) -> u32 {
        match e.store.leaves.get(&x) {
            Some(Leaf::Term(_)) => return of[0],
            Some(&Leaf::Atom(a)) => {
                return match &e.store.atoms[a as usize].0 {
                    Atom::Below { row, bound, strict } => {
                        let Some(xs) = self.numbers(of) else {
                            return OPEN;
                        };
                        let row = &e.store.rows[*row as usize].terms;
                        let sum = (xs.iter().zip(row.iter()))
                            .fold(Rat::ZERO, |sum, (x, (_, k))| sum.add(&x.mul(k)));
                        Self::truth(if *strict { sum < *bound } else { sum <= *bound })
                    }
                    Atom::Same(..) => match (of[0], of[1]) {
                        (OPEN, _) | (_, OPEN) => OPEN,
                        (a, b) => Self::truth(a == b),
                    },
                    Atom::Test(c, _) => match self.values.get(of[0] as usize) {
                        Some(V::Made(d, _)) => Self::truth(c == d),
                        _ => self.look_up(Symbol::Test(*c), of),
                    },
                    Atom::Truth(_) => of[0],
                };
            }
            None => {}
        }
        let n = e.cx.node(x);
        let logical = |v: u32| matches!(v, YES | NO);
        let one = e.cx.wid(x) == 1;
        match n.op {
            OpCode::Not if one => match of[0] {
                YES => NO,
                NO => YES,
                _ => OPEN,
            },
            OpCode::And | OpCode::Or if one => {
                let (end, other) = if n.op == OpCode::And {
                    (NO, YES)
                } else {
                    (YES, NO)
                };
                if of.contains(&end) {
                    end
                } else if of.iter().all(|&v| v == other) {
                    other
                } else {
                    OPEN
                }
            }
            OpCode::Select => match of[0] {
                YES => of[1],
                NO => of[2],
                _ if of[1] == of[2] => of[1],
                _ => OPEN,
            },
            OpCode::Eq | OpCode::Ne | OpCode::Xor if one && e.cx.wid(n.a) == 1 => {
                if !logical(of[0]) || !logical(of[1]) {
                    return OPEN;
                }
                Self::truth((of[0] == of[1]) == (n.op == OpCode::Eq))
            }
            OpCode::Sym => OPEN,
            _ => {
                let kids: Vec<u32> = n.children().collect();
                let known: Option<Vec<BitVec>> =
                    of.iter().map(|&v| self.word(v).copied()).collect();
                let Some(known) = known else { return OPEN };
                let get = |c: u32| known[kids.iter().position(|&k| k == c).expect("a child")];
                match e.cx.eval_node(x, get, |_, _| None) {
                    Ok(v) => self.intern(V::Word(v)),
                    Err(_) => OPEN,
                }
            }
        }
    }

    /// Looks for terms as the trigger says. `false` if there are more matches than asked for.
    pub(super) fn find(
        &mut self,
        e: &Engine<'_, '_>,
        trigger: &Trigger,
        vars: &[Id],
        most: usize,
        work: &mut usize,
        out: &mut Vec<Match>,
    ) -> bool {
        let steps = &trigger.steps;
        let mut registers = vec![(OPEN, 0); usize::from(trigger.registers)];
        let mut bound: Vec<(u32, Source)> = Vec::new();
        // The steps with a choice, with the applications to choose from and the next of them.
        let mut choices: Vec<(usize, Rc<Vec<u32>>, usize)> = Vec::new();
        let mut at = 0;
        let start = out.len();
        let mut good = true;
        loop {
            // (A real term can be where an integer is looked for, below `to_real`.)
            let whole = |(&v, b): (&Id, &(u32, Source))| {
                e.store.sort(v) != Sort::Int || self.number(b.0).is_none_or(Rat::is_int)
            };
            if good && at == steps.len() && !vars.iter().zip(&bound).all(whole) {
                good = false;
            }
            if good && at == steps.len() {
                if out.len() - start == most {
                    return false;
                }
                let age = |(_, apps, next): &(usize, Rc<Vec<u32>>, usize)| {
                    self.apps[apps[next - 1] as usize].age
                };
                out.push(Match {
                    age: choices.iter().map(age).max().unwrap_or(0),
                    values: bound[..vars.len()].iter().map(|b| b.0).collect(),
                    terms: (bound[..vars.len()].iter()).map(|b| b.1.clone()).collect(),
                });
                good = false;
            }
            if !good {
                let Some((step, apps, next)) = choices.last_mut() else {
                    return true;
                };
                let Some(&app) = apps.get(*next) else {
                    choices.pop();
                    continue;
                };
                *next += 1;
                *work += 1;
                let (Look::Any { out, .. } | Look::With { out, .. }) = steps[*step] else {
                    unreachable!("a step with a choice")
                };
                let app = &self.apps[app as usize];
                for k in 0..app.count as usize {
                    registers[usize::from(out) + k] = self.args[app.first as usize + k];
                }
                at = *step + 1;
                good = true;
                continue;
            }
            let get = |v: u16| registers[usize::from(v)];
            match &steps[at] {
                Look::Any { symbol, on, .. } => {
                    let apps = self.of.get(&(*symbol, *on)).cloned().unwrap_or_default();
                    choices.push((at, apps, 0));
                    good = false;
                }
                Look::With {
                    symbol, on, value, ..
                } => {
                    let key = (*symbol, *on, get(*value).0);
                    let apps = self.with.get(&key).cloned().unwrap_or_default();
                    choices.push((at, apps, 0));
                    good = false;
                }
                Look::Bind { var, value } => {
                    let var = usize::from(*var);
                    if bound.len() <= var {
                        bound.resize(var + 1, (OPEN, Source::Term(0)));
                    }
                    let (v, t) = get(*value);
                    bound[var] = (v, Source::Term(t));
                }
                Look::Same { var, value } => {
                    good = bound[usize::from(*var)].0 == get(*value).0;
                }
                Look::Fixed { term, value } => {
                    good = self.known(e, Item::Term(*term)) == get(*value).0;
                }
                Look::Solve {
                    var,
                    value,
                    factor,
                    sum,
                    constant,
                } => {
                    let var = usize::from(*var);
                    if bound.len() <= var {
                        bound.resize(var + 1, (OPEN, Source::Term(0)));
                    }
                    let solved = self.solve(e, get(*value), factor, sum, constant, &bound);
                    match solved {
                        Some(b) => bound[var] = b,
                        None => good = false,
                    }
                }
            }
            at += 1;
        }
    }

    /// The number `x` for which `factor * x + sum + constant` is the value of a term.
    fn solve(
        &mut self,
        e: &Engine<'_, '_>,
        (value, term): (u32, Id),
        factor: &Rat,
        sum: &[(Known, Rat)],
        constant: &Rat,
        bound: &[(u32, Source)],
    ) -> Option<(u32, Source)> {
        let by = factor.recip();
        let mut x = self.number(value)?.sub(constant);
        let mut items = vec![(term, by.clone())];
        let mut rest = constant.mul(&by).neg();
        for (known, k) in sum {
            let share = k.mul(&by).neg();
            let v = match *known {
                Known::Term(t) => {
                    items.push((t, share));
                    self.known(e, Item::Term(t))
                }
                Known::Var(v) => {
                    let (v, source) = &bound[usize::from(v)];
                    match source {
                        Source::Term(t) => items.push((*t, share)),
                        Source::Sum(s) => {
                            items.extend(s.0.iter().map(|(t, c)| (*t, c.mul(&share))));
                            rest = rest.add(&s.1.mul(&share));
                        }
                    }
                    *v
                }
            };
            x = x.sub(&self.number(v)?.mul(k));
        }
        let v = self.intern(V::Number(x.mul(&by)));
        Some((v, Source::Sum(Rc::new((items, rest)))))
    }

    /// The value of something without variables.
    pub(super) fn known(&mut self, e: &Engine<'_, '_>, goal: Item) -> u32 {
        if let Some(&v) = self.closed.get(&code(goal)) {
            return v;
        }
        let mut stack = vec![(goal, false)];
        let mut parts = Vec::new();
        while let Some((i, ready)) = stack.pop() {
            if self.closed.contains_key(&code(i)) {
                continue;
            }
            let direct = match i {
                Item::Term(t) => e.node(t).map(|n| self.value(e, n)),
                Item::Expr(x) => e.value_in_search(x).map(|v| self.intern(V::Word(v))),
            };
            if let Some(v) = direct {
                self.closed.insert(code(i), v);
                continue;
            }
            parts.clear();
            parts_of(e.cx, e.store, i, &mut parts);
            if !ready {
                stack.push((i, true));
                stack.extend(parts.iter().map(|&p| (p, false)));
                continue;
            }
            let of: Vec<u32> = parts.iter().map(|p| self.closed[&code(*p)]).collect();
            let symbol = match i {
                Item::Term(t) => symbol_of(e.store, t).unwrap_or(Symbol::Leaf),
                Item::Expr(_) => Symbol::Leaf,
            };
            let v = self.compute(e, i, symbol, &of);
            self.closed.insert(code(i), v);
        }
        self.closed[&code(goal)]
    }

    /// The value of a node of the equality graph.
    fn value(&mut self, e: &Engine<'_, '_>, n: u32) -> u32 {
        let goal = e.graph.root(n);
        let mut stack = vec![(goal, false)];
        let mut open = IdSet::default();
        while let Some((root, ready)) = stack.pop() {
            if self.classes.contains_key(&root) {
                continue;
            }
            let made = (e.graph.value(root))
                .filter(|&c| matches!(e.graph.symbol(c), Symbol::Construct(_)));
            let v = if let Some(c) = made {
                let args = e.graph.args(c).iter().map(|&a| e.graph.root(a));
                if !ready && open.insert(root) {
                    stack.push((root, true));
                    stack.extend(args.map(|a| (a, false)));
                    continue;
                }
                let args: Option<Box<[u32]>> =
                    args.map(|a| self.classes.get(&a).copied()).collect();
                let Symbol::Construct(con) = e.graph.symbol(c) else {
                    unreachable!("a constructor")
                };
                match args {
                    Some(args) => V::Made(con, args),
                    None => V::Class(root),
                }
            } else if root == e.graph.root(TRUE) {
                V::Word(BitVec::from_bool(true))
            } else if root == e.graph.root(FALSE) {
                V::Word(BitVec::from_bool(false))
            } else {
                // (A node that only tests a constructor has no term.)
                let named = e.graph.members(root).find(|&m| e.term(m) != NONE);
                match named.map(|m| e.key(m)) {
                    Some(Key::Number(x)) => V::Number(x),
                    Some(Key::Word(x)) => V::Word(x),
                    _ => V::Class(root),
                }
            };
            let v = self.intern(v);
            self.classes.insert(root, v);
        }
        self.classes[&goal]
    }

    /// Whether a clause holds for these values of its variables, and how many of its
    /// disjuncts are open if that is.
    pub(super) fn holds(
        &mut self,
        e: &Engine<'_, '_>,
        part: &Part,
        values: &[u32],
        scratch: &mut Vec<u32>,
    ) -> (u32, usize) {
        scratch.clear();
        scratch.extend_from_slice(values);
        for n in &part.nodes[values.len()..part.open as usize] {
            let v = self.known(e, n.item);
            scratch.push(v);
        }
        let mut of = Vec::new();
        for n in &part.nodes[part.open as usize..] {
            of.clear();
            let parts = &part.parts[n.first as usize..][..n.count as usize];
            of.extend(parts.iter().map(|&p| scratch[p as usize]));
            let v = self.compute(e, n.item, n.symbol, &of);
            scratch.push(v);
        }
        let mut open = 0;
        for &r in &part.roots {
            match scratch[r as usize] {
                YES => return (YES, 0),
                NO => {}
                _ => open += 1,
            }
        }
        (if open == 0 { NO } else { OPEN }, open)
    }
}

impl Engine<'_, '_> {
    /// A multiple of a product is one of the multiple of either factor.
    fn scaled(&mut self, p: Id, k: &Rat, value: u32, w: &mut World) {
        let Op::Product = self.store.get(p).op else {
            return;
        };
        let &[x, y] = &*self.store.get(p).args else {
            return;
        };
        let age = self.age(p);
        let on = self.store.sort(x).as_argument();
        for (a, b) in [(x, y), (y, x)] {
            let more = self.number_value(a).mul(k);
            let more = (w.intern(V::Number(more)), self.store.scale(a, k.clone()));
            let same = (w.known(self, Item::Term(b)), b);
            w.add(Symbol::Times, on, &[more, same], value, age);
            w.add(Symbol::Times, on, &[same, more], value, age);
        }
    }

    /// The partial model of the assignment now.
    pub(super) fn world(&mut self, relevant: &Relevant, shapes: &Shapes) -> World {
        let mut w = World::default();
        for v in [true, false] {
            w.intern(V::Word(BitVec::from_bool(v)));
        }
        let mut seen: IdSet<u32> = IdSet::default();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            let value = w.value(self, n);
            if seen.insert(value) {
                let sort = self.store.sort(t);
                w.by_sort.entry(sort).or_default().push((value, t));
            }
            let symbol = self.graph.symbol(n);
            if let Op::Sum(factors, constant) = &self.store.get(t).op
                && let ([k], true) = (&**factors, constant.is_zero())
                && k.is_int()
            {
                let (k, p) = (k.clone(), self.store.get(t).args[0]);
                self.scaled(p, &k, value, &mut w);
            }
            if matches!(symbol, Symbol::Leaf | Symbol::Value) {
                continue;
            }
            let args: Vec<(u32, Id)> = (self.graph.args(n).iter())
                .map(|&a| (w.value(self, a), self.term(a)))
                .collect();
            if args.is_empty() {
                continue;
            }
            let on = self.store.sort(args[0].1).as_argument();
            let age = self.age(t);
            w.add(symbol, on, &args, value, age);
            // (The factors of a product have no order that means anything.)
            if symbol == Symbol::Times {
                w.add(symbol, on, &[args[1], args[0]], value, age);
            }
            if symbol == STORE {
                w.add(SELECT, on, &[(value, t), args[1]], args[2].0, age);
            }
        }
        for &(a, truth) in &relevant.atoms {
            if let Atom::Test(c, t) = self.store.atoms[a as usize].0
                && let Some(n) = self.node(t)
            {
                let x = w.value(self, n);
                let on = self.store.sort(t);
                w.add(
                    Symbol::Test(c),
                    on,
                    &[(x, t)],
                    World::truth(truth),
                    self.age(t),
                );
            }
        }
        let mut roots: Vec<_> = shapes.keys().copied().collect();
        roots.sort_unstable();
        for root in roots {
            let shape = &shapes[&root];
            let array = (w.value(self, root), self.term(root));
            let on = self.store.sort(array.1);
            for &(i, v) in &shape.cells {
                let index = (w.value(self, i), self.term(i));
                let value = w.value(self, v);
                let age = self.age(array.1).max(self.age(index.1));
                w.add(SELECT, on, &[array, index], value, age);
            }
            if let Some(r) = shape.rest {
                let rest = w.value(self, r);
                w.rests.insert(array.0, rest);
            }
        }
        w
    }
}
