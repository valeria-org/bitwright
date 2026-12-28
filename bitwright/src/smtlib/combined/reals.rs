//! Real numbers that are no fractions, and systems of comparisons that may need them: with
//! products of unknowns, whose solutions [`super::cells`] looks for.

use super::big::{Int, Rat};
use super::cells::{Cells, Constraint, Outcome};
use super::engine::{Engine, Relevant, Round};
use super::model::{Model, Value};
use super::place::{Place, Point};
use super::poly::Poly;
use super::terms::{Atom, Id, Op, Sort, Store};
use super::{Budget, Stop};
use crate::UnOp;
use crate::hash::{IdMap, IdSet};
use crate::prove::Unknown;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::fmt;
use std::rc::Rc;

/// Work for one operation on such numbers.
const WORK: u64 = 1 << 22;
/// Unknowns that depend on each other, at most.
const UNKNOWNS: usize = 128;
/// Longer fractions are no help as a first guess.
const LONG: u32 = 64;

/// A fraction of two polynomials in the coordinates of a point.
#[derive(Clone)]
pub(super) struct Real {
    place: Rc<RefCell<Place>>,
    num: Poly,
    den: Poly,
}

// These tell apart how a number is written, not what it is. As a key it can be missed, but not
// taken for another.
impl PartialEq for Real {
    fn eq(&self, o: &Self) -> bool {
        Rc::ptr_eq(&self.place, &o.place) && self.num == o.num && self.den == o.den
    }
}

impl Eq for Real {}

impl std::hash::Hash for Real {
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        (&self.num, &self.den).hash(h);
    }
}

impl Ord for Real {
    fn cmp(&self, o: &Self) -> Ordering {
        format!("{self:?}").cmp(&format!("{o:?}"))
    }
}

impl PartialOrd for Real {
    fn partial_cmp(&self, o: &Self) -> Option<Ordering> {
        Some(self.cmp(o))
    }
}

impl fmt::Debug for Real {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?} / {:?}", self.num, self.den)
    }
}

/// Two polynomials whose quotient a value is, with the point they are in if they need one.
type Parts<'a> = (Option<&'a Rc<RefCell<Place>>>, Poly, Poly);

fn parts(v: &Value) -> Option<Parts<'_>> {
    match v {
        Value::Number(x) => Some((None, x.num().clone().into(), x.den().clone().into())),
        Value::Real(x) => Some((Some(&x.place), x.num.clone(), x.den.clone())),
        _ => None,
    }
}

/// Of two, the point both are in.
fn joined<'a>(
    a: Option<&'a Rc<RefCell<Place>>>,
    b: Option<&'a Rc<RefCell<Place>>>,
) -> Option<Option<&'a Rc<RefCell<Place>>>> {
    match (a, b) {
        (Some(x), Some(y)) => Rc::ptr_eq(x, y).then_some(a),
        _ => Some(a.or(b)),
    }
}

fn made(place: Option<&Rc<RefCell<Place>>>, num: Poly, den: Poly) -> Option<Value> {
    if let (Some(n), Some(d)) = (num.constant(), den.constant()) {
        return Some(Value::Number(Rat::new(n.clone(), d.clone())));
    }
    let place = place?.clone();
    Some(Value::Real(Real { place, num, den }))
}

/// The sum of these multiples and a constant.
pub(super) fn sum<'a>(
    items: impl Iterator<Item = (&'a Value, &'a Rat)>,
    constant: &Rat,
) -> Option<Value> {
    let budget = &mut Budget::new(WORK, None);
    let mut place = None;
    let mut num = Poly::from(constant.num().clone());
    let mut den = Poly::from(constant.den().clone());
    for (v, k) in items {
        let (p, n, d) = parts(v)?;
        place = joined(place, p)?;
        let (n, d) = (n.scaled(k.num()), d.scaled(k.den()));
        if d == den {
            num = num.add(&n);
        } else {
            num = (num.mul(&d, budget).ok()?).add(&n.mul(&den, budget).ok()?);
            den = den.mul(&d, budget).ok()?;
        }
    }
    made(place, num, den)
}

pub(super) fn product(factors: &[&Value]) -> Option<Value> {
    let budget = &mut Budget::new(WORK, None);
    let (mut place, mut num, mut den) = (None, Poly::ONE, Poly::ONE);
    for v in factors {
        let (p, n, d) = parts(v)?;
        place = joined(place, p)?;
        num = num.mul(&n, budget).ok()?;
        den = den.mul(&d, budget).ok()?;
    }
    made(place, num, den)
}

/// The quotient of two numbers, or zero for a divisor of zero.
pub(super) fn quotient(x: &Value, y: &Value) -> Option<Value> {
    if sign(y)?.is_eq() {
        return Some(Value::Number(Rat::ZERO));
    }
    let budget = &mut Budget::new(WORK, None);
    let ((p, n, d), (q, m, e)) = (parts(x)?, parts(y)?);
    let place = joined(p, q)?;
    made(place, n.mul(&e, budget).ok()?, d.mul(&m, budget).ok()?)
}

pub(super) fn sign(v: &Value) -> Option<Ordering> {
    match v {
        Value::Number(x) => Some(x.sign()),
        Value::Real(x) => {
            let budget = &mut Budget::new(WORK, None);
            let place = &mut *x.place.borrow_mut();
            let (n, d) = (
                place.sign(&x.num, budget).ok()?,
                place.sign(&x.den, budget).ok()?,
            );
            Some(if d.is_lt() { n.reverse() } else { n })
        }
        _ => None,
    }
}

/// The greatest integer that is not above a number.
pub(super) fn floor(v: &Value) -> Option<Int> {
    if let Some(x) = v.number() {
        return Some(x.floor());
    }
    let above = |k: &Int| {
        let less = sum([(v, &Rat::ONE)].into_iter(), &Rat::from(k.neg()))?;
        Some(sign(&less)?.is_lt())
    };
    let mut step = Int::ONE;
    let negative = sign(v)?.is_lt();
    // From the end that is not above, in steps as large as there is room for.
    let mut low = Int::ZERO;
    if negative {
        while above(&low)? {
            low = low.sub(&step);
            step = step.add(&step);
        }
    } else {
        while !above(&step)? {
            step = step.add(&step);
        }
    }
    while !step.is_zero() {
        let next = low.add(&step);
        if !above(&next)? {
            low = next;
        }
        step = step.euclid(&Int::from(2)).0;
    }
    Some(low)
}

impl Real {
    /// As the zero with this number, from the least, of a polynomial. Z3 reads and writes
    /// numbers so. There is no notation in the standard.
    pub(super) fn text(&self) -> String {
        let budget = &mut Budget::new(u64::MAX, None);
        let Ok((point, i)) = self.by_itself(budget) else {
            unreachable!("a limit where there is none")
        };
        match point {
            Point::Number(x) => x.text(true),
            Point::Root(r) => {
                format!(
                    "(root-obj {} {})",
                    in_powers(&Poly::new(0, r.poly().to_vec())),
                    i + 1
                )
            }
        }
    }

    /// The number as a zero of a polynomial with whole factors, and how many others are less.
    fn by_itself(&self, budget: &mut Budget<'_>) -> Result<(Point, usize), Stop> {
        let place = &mut *self.place.borrow_mut();
        // The number itself, as the first variable, times the denominator is the numerator.
        let next = |v: u32| (Poly::variable(v + 1), Int::ONE);
        let den = compose(&self.den, &next, budget)?.0;
        let num = compose(&self.num, &next, budget)?.0;
        let mut p = den.mul(&Poly::variable(0), budget)?.sub(&num);
        while let Some(v @ 1..) = p.last() {
            let of = match &place.points[v as usize - 1] {
                Point::Number(x) => {
                    Poly::new(v, vec![x.num().neg().into(), x.den().clone().into()])
                }
                Point::Root(r) => compose(&Poly::new(v - 1, r.poly().to_vec()), &next, budget)?.0,
            };
            // A factor both have is not what is zero here.
            let shared = of.gcd(&p, budget)?;
            let of = of.divided(&shared, budget)?.expect("a divisor");
            p = super::poly::resultant(&p, &of, v, budget)?;
        }
        for f in p.factors(budget)? {
            // What the factor is at the number.
            let mut value = Poly::ZERO;
            let mut scale = Poly::ONE;
            for k in f.powers(0).iter().rev() {
                value = value.mul(&self.num, budget)?.add(&k.mul(&scale, budget)?);
                scale = scale.mul(&self.den, budget)?;
            }
            if place.sign(&value, budget)?.is_ne() {
                continue;
            }
            let d = place.sign(&self.den, budget)?;
            let mut roots = Place::default().roots(&f, budget)?.expect("not zero");
            for i in 0..roots.len() {
                let (left, right) = roots.split_at_mut(i + 1);
                // It is this one if it is less than what is before the next.
                let last = right.is_empty();
                let below = last || {
                    let end = Place::default().between(
                        left.last_mut(),
                        right.first_mut(),
                        None,
                        budget,
                    )?;
                    let less = (self.num.scaled(end.den())).sub(&self.den.scaled(end.num()));
                    place.sign(&less, budget)? != d
                };
                if !below {
                    continue;
                }
                return Ok((roots.swap_remove(i), i));
            }
        }
        unreachable!("a zero of the resultant")
    }
}

/// A polynomial in one variable, `x`.
fn in_powers(p: &Poly) -> String {
    let mut out: Vec<String> = Vec::new();
    for (i, k) in p.powers(0).iter().enumerate().rev() {
        let k = k.constant().expect("a number");
        if k.is_zero() {
            continue;
        }
        let number = Rat::from(k.clone()).text(false);
        let power = match i {
            0 => String::new(),
            1 => "x".into(),
            _ => format!("(^ x {i})"),
        };
        out.push(match (i, k.is_one()) {
            (0, _) => number,
            (_, true) => power,
            _ => format!("(* {number} {power})"),
        });
    }
    match &*out {
        [one] => one.clone(),
        _ => format!("(+ {})", out.join(" ")),
    }
}

/// `p` with polynomials in place of its variables, each over a positive number, and the number
/// it is over.
fn compose(
    p: &Poly,
    of: &dyn Fn(u32) -> (Poly, Int),
    budget: &mut Budget<'_>,
) -> Result<(Poly, Int), Stop> {
    let Poly::Powers(v, all) = p else {
        return Ok((p.clone(), Int::ONE));
    };
    let (x, d) = of(*v);
    let (mut num, mut den) = (Poly::ZERO, Int::ONE);
    for c in all.iter().rev() {
        let (n, e) = compose(c, of, budget)?;
        num = num.mul(&x, budget)?;
        if !num.is_zero() {
            den = den.mul(&d);
        }
        let shared = den.gcd(&e);
        let (a, b) = (e.exact(&shared), den.exact(&shared));
        num = num.scaled(&a).add(&n.scaled(&b));
        den = den.mul(&a);
    }
    Ok((num, den))
}

/// `sum - bound` is negative, zero or positive, whichever of these is allowed.
#[derive(Clone, Debug)]
pub(super) struct Fact {
    pub(super) items: Vec<(Id, Rat)>,
    pub(super) bound: Rat,
    pub(super) signs: [bool; 3],
    pub(super) name: u32,
}

pub(super) enum Answer {
    /// Facts that contradict each other.
    Conflict(Vec<u32>),
    /// Values for the unknowns that are in products, or depend on some that are.
    Values(Vec<(Id, Value)>),
}

/// A fact about polynomials in numbered unknowns, with the names of those it follows from.
#[derive(Clone)]
struct Known {
    poly: Poly,
    signs: [bool; 3],
    names: Vec<u32>,
}

/// An unknown that is a polynomial in the others, over a positive number.
struct Solved {
    v: u32,
    num: Poly,
    den: Int,
}

const EQUAL: [bool; 3] = [false, true, false];

/// Decides whether numbers for the unknowns satisfy all facts. `near` has values that satisfy
/// them as far as nothing is multiplied.
pub(super) fn solve(
    store: &Store,
    facts: &[Fact],
    near: &dyn Fn(Id) -> Rat,
    budget: &mut Budget<'_>,
) -> Result<Answer, Stop> {
    let mut values = Vec::new();
    for part in independent(store, facts, budget)? {
        match decide(store, &part, near, budget)? {
            Answer::Conflict(names) => return Ok(Answer::Conflict(names)),
            Answer::Values(more) => values.extend(more),
        }
    }
    Ok(Answer::Values(values))
}

/// The unknowns of a sum, and whether some are multiplied.
pub(super) fn unknowns(store: &Store, items: &[(Id, Rat)]) -> (IdSet<Id>, bool) {
    let mut out = IdSet::default();
    let mut seen = IdSet::default();
    let mut multiplied = false;
    let mut stack: Vec<Id> = items.iter().map(|t| t.0).collect();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let term = store.get(t);
        match term.op {
            Op::Sum(..) | Op::Product => {
                multiplied |= term.op == Op::Product;
                stack.extend(&*term.args);
            }
            Op::Number(_) => {}
            _ => {
                out.insert(t);
            }
        }
    }
    (out, multiplied)
}

/// The facts in groups without a common unknown, of those with a product.
fn independent(
    store: &Store,
    facts: &[Fact],
    budget: &mut Budget<'_>,
) -> Result<Vec<Vec<Fact>>, Stop> {
    let mut group: Vec<usize> = (0..facts.len()).collect();
    fn root(group: &mut [usize], mut i: usize) -> usize {
        while group[i] != i {
            group[i] = group[group[i]];
            i = group[i];
        }
        i
    }
    let mut first: IdMap<Id, usize> = IdMap::default();
    let mut multiplied = Vec::with_capacity(facts.len());
    for (i, f) in facts.iter().enumerate() {
        let (vars, products) = unknowns(store, &f.items);
        budget.charge(vars.len() + 1)?;
        multiplied.push(products);
        for v in vars {
            let j = *first.entry(v).or_insert(i);
            let (a, b) = (root(&mut group, i), root(&mut group, j));
            group[a.max(b)] = a.min(b);
        }
    }
    let mut out: Vec<Vec<Fact>> = vec![Vec::new(); facts.len()];
    let mut wanted = vec![false; facts.len()];
    for (i, f) in facts.iter().enumerate() {
        let r = root(&mut group, i);
        out[r].push(f.clone());
        wanted[r] |= multiplied[i];
    }
    let mut parts: Vec<Vec<Fact>> = (out.into_iter().zip(wanted))
        .filter_map(|(part, wanted)| wanted.then_some(part))
        .collect();
    parts.sort_by_key(Vec::len);
    Ok(parts)
}

/// Terms as polynomials, with a number for every unknown.
pub(super) struct Reader<'s> {
    store: &'s Store,
    unknowns: Vec<Id>,
    numbers: IdMap<Id, u32>,
    polys: IdMap<Id, (Poly, Int)>,
}

impl<'s> Reader<'s> {
    /// The unknowns in `known` have their places there for numbers.
    pub(super) fn new(store: &'s Store, known: &[Id]) -> Self {
        Self {
            store,
            unknowns: known.to_vec(),
            numbers: known.iter().copied().zip(0..).collect(),
            polys: IdMap::default(),
        }
    }

    pub(super) fn sum(
        &mut self,
        items: &[(Id, Rat)],
        constant: &Rat,
        budget: &mut Budget<'_>,
    ) -> Result<(Poly, Int), Stop> {
        let mut num = Poly::from(constant.num().clone());
        let mut den = constant.den().clone();
        for (t, k) in items {
            let (n, d) = self.term(*t, budget)?;
            let d = d.mul(k.den());
            let shared = den.gcd(&d);
            let (a, b) = (d.exact(&shared), den.exact(&shared));
            budget.charge(n.size() + 1)?;
            num = num.scaled(&a).add(&n.scaled(&b.mul(k.num())));
            den = den.mul(&a);
        }
        Ok((num, den))
    }

    /// A term as a polynomial over a positive number.
    fn term(&mut self, t: Id, budget: &mut Budget<'_>) -> Result<(Poly, Int), Stop> {
        let mut stack = vec![t];
        while let Some(&t) = stack.last() {
            if self.polys.contains_key(&t) {
                stack.pop();
                continue;
            }
            let store = self.store;
            let term = store.get(t);
            let found = match &term.op {
                Op::Number(x) => (x.num().clone().into(), x.den().clone()),
                Op::Sum(..) | Op::Product => {
                    let open = stack.len();
                    stack.extend(term.args.iter().filter(|a| !self.polys.contains_key(a)));
                    if stack.len() > open {
                        continue;
                    }
                    if let Op::Sum(factors, constant) = &term.op {
                        let items: Vec<(Id, Rat)> = (term.args.iter().copied())
                            .zip(factors.iter().cloned())
                            .collect();
                        self.sum(&items, constant, budget)?
                    } else {
                        let (mut num, mut den) = (Poly::ONE, Int::ONE);
                        for a in &term.args {
                            let (n, d) = &self.polys[a];
                            num = num.mul(n, budget)?;
                            den = den.mul(d);
                        }
                        (num, den)
                    }
                }
                _ => {
                    let next = self.unknowns.len() as u32;
                    let v = *self.numbers.entry(t).or_insert(next);
                    if v == next {
                        self.unknowns.push(t);
                    }
                    (Poly::variable(v), Int::ONE)
                }
            };
            self.polys.insert(t, found);
        }
        Ok(self.polys[&t].clone())
    }
}

/// The unknowns that are in a polynomial by themselves only, times a number.
fn alone(p: &Poly) -> Vec<(u32, Int)> {
    let mut out: Vec<(u32, Int)> = Vec::new();
    let mut others: Vec<u32> = Vec::new();
    let mut p = p;
    while let Poly::Powers(v, all) = p {
        match &all[1..] {
            [Poly::Constant(k)] => out.push((*v, k.clone())),
            more => {
                others.push(*v);
                more.iter().for_each(|p| p.variables(&mut others));
            }
        }
        p = &all[0];
    }
    out.retain(|(v, _)| !others.contains(v));
    out
}

/// How often a variable is multiplied by itself at most.
pub(super) fn degree_in(p: &Poly, v: u32) -> usize {
    match p {
        Poly::Constant(_) => 0,
        Poly::Powers(w, all) if *w == v => all.len() - 1,
        Poly::Powers(w, _) if *w < v => 0,
        Poly::Powers(_, all) => all.iter().map(|p| degree_in(p, v)).max().unwrap_or(0),
    }
}

/// How many variables are multiplied at most.
fn total_degree(p: &Poly) -> usize {
    match p {
        Poly::Constant(_) => 0,
        Poly::Powers(_, all) => (all.iter().enumerate())
            .filter(|(_, p)| !p.is_zero())
            .map(|(i, p)| i + total_degree(p))
            .max()
            .unwrap_or(0),
    }
}

/// Solves equations for unknowns that are in them by themselves, and puts what they are in all
/// other facts. A contradiction if one becomes false.
fn solve_equations(
    facts: &mut Vec<Known>,
    budget: &mut Budget<'_>,
) -> Result<Result<Vec<Solved>, Vec<u32>>, Stop> {
    let mut gone: Vec<Solved> = Vec::new();
    loop {
        let mut best: Option<((usize, usize, usize), u32, Int)> = None;
        for (i, f) in facts.iter().enumerate().filter(|f| f.1.signs == EQUAL) {
            let own = total_degree(&f.poly);
            for (v, k) in alone(&f.poly) {
                budget.charge(facts.len())?;
                let others = (facts.iter().enumerate()).filter(|&(j, _)| j != i);
                let degrees = others.map(|(_, f)| degree_in(&f.poly, v));
                let (uses, most) =
                    degrees.fold((0, 0), |(n, m), d| (n + usize::from(d > 0), m.max(d)));
                // Else the others would get harder than they are with the unknown.
                if own > 1 && (own > 2 || most > 1) && uses > 0 {
                    continue;
                }
                let score = (own, uses, i);
                if best.as_ref().is_none_or(|b| score < b.0) {
                    best = Some((score, v, k));
                }
            }
        }
        let Some(((_, _, i), v, k)) = best else {
            return Ok(Ok(gone));
        };
        let Known { poly, names, .. } = facts.remove(i);
        let rest = poly.sub(&Poly::variable(v).scaled(&k));
        let num = if k.is_negative() { rest } else { rest.neg() };
        let new = Solved {
            v,
            num,
            den: k.abs(),
        };
        let of = |w: u32| {
            if w == v {
                (new.num.clone(), new.den.clone())
            } else {
                (Poly::variable(w), Int::ONE)
            }
        };
        let mut wrong = None;
        for f in facts.iter_mut() {
            if degree_in(&f.poly, v) == 0 {
                continue;
            }
            f.poly = compose(&f.poly, &of, budget)?.0.primitive();
            f.names.extend(&names);
            f.names.sort_unstable();
            f.names.dedup();
            if let Some(k) = f.poly.constant()
                && !f.signs[(k.sign() as i8 + 1) as usize]
            {
                wrong = Some(f.names.clone());
                break;
            }
        }
        if let Some(names) = wrong {
            return Ok(Err(names));
        }
        facts.retain(|f| f.poly.constant().is_none());
        for g in &mut gone {
            let (num, den) = compose(&g.num, &of, budget)?;
            (g.num, g.den) = (num, g.den.mul(&den));
        }
        gone.push(new);
    }
}

/// The order in which unknowns get values: those with high powers first, as they are the most
/// trouble to get rid of.
fn order(facts: &[Known], unknowns: usize, gone: &[Solved]) -> Vec<u32> {
    let mut all: Vec<u32> = (0..unknowns as u32)
        .filter(|&v| gone.iter().all(|g| g.v != v))
        .collect();
    all.sort_by_cached_key(|&v| {
        let degrees = facts.iter().map(|f| degree_in(&f.poly, v));
        let (uses, most) = degrees.fold((0, 0), |(n, m), d| (n + usize::from(d > 0), m.max(d)));
        (std::cmp::Reverse(most), std::cmp::Reverse(uses), v)
    });
    all
}

fn decide(
    store: &Store,
    facts: &[Fact],
    near: &dyn Fn(Id) -> Rat,
    budget: &mut Budget<'_>,
) -> Result<Answer, Stop> {
    let mut reader = Reader::new(store, &[]);
    let mut known = Vec::with_capacity(facts.len());
    for f in facts {
        let poly = reader.sum(&f.items, &f.bound.neg(), budget)?.0.primitive();
        if let Some(k) = poly.constant() {
            if f.signs[(k.sign() as i8 + 1) as usize] {
                continue;
            }
            return Ok(Answer::Conflict(vec![f.name]));
        }
        known.push(Known {
            poly,
            signs: f.signs,
            names: vec![f.name],
        });
    }
    let unknowns = reader.unknowns;
    if unknowns.len() > UNKNOWNS {
        return Err(budget.spent());
    }
    let gone = match solve_equations(&mut known, budget)? {
        Ok(gone) => gone,
        Err(names) => return Ok(Answer::Conflict(names)),
    };
    let order = order(&known, unknowns.len(), &gone);
    let mut place_of = vec![u32::MAX; unknowns.len()];
    for (i, &v) in order.iter().enumerate() {
        place_of[v as usize] = i as u32;
    }
    let of = |v: u32| (Poly::variable(place_of[v as usize]), Int::ONE);
    let mut constraints = Vec::with_capacity(known.len());
    for (i, f) in known.iter().enumerate() {
        constraints.push(Constraint {
            poly: compose(&f.poly, &of, budget)?.0,
            signs: f.signs,
            name: i as u32,
        });
    }
    let guess = |&v: &u32| Some(near(unknowns[v as usize])).filter(|x| x.bits() <= LONG);
    let near: Vec<Option<Rat>> = order.iter().map(guess).collect();
    let place = match Cells::new(budget).decide(&constraints, &near)? {
        Outcome::Point(place) => place,
        Outcome::Conflict(which) => {
            let mut names: Vec<u32> = (which.iter())
                .flat_map(|&i| known[i as usize].names.iter().copied())
                .collect();
            names.sort_unstable();
            names.dedup();
            return Ok(Answer::Conflict(names));
        }
    };
    let place = Rc::new(RefCell::new(place));
    let mut out = Vec::with_capacity(unknowns.len());
    let value = |num: &Poly, den: &Int| match exact(&place.borrow(), num) {
        Some(x) => Value::Number(x.div(&den.clone().into())),
        None => Value::Real(Real {
            place: place.clone(),
            num: num.clone(),
            den: den.clone().into(),
        }),
    };
    for (i, &v) in order.iter().enumerate() {
        out.push((
            unknowns[v as usize],
            value(&Poly::variable(i as u32), &Int::ONE),
        ));
    }
    for g in &gone {
        let (num, den) = compose(&g.num, &of, budget)?;
        out.push((unknowns[g.v as usize], value(&num, &den.mul(&g.den))));
    }
    Ok(Answer::Values(out))
}

/// The value of a polynomial if the coordinates in it are fractions.
fn exact(place: &Place, p: &Poly) -> Option<Rat> {
    match p {
        Poly::Constant(k) => Some(k.clone().into()),
        Poly::Powers(v, all) => {
            let x = place.points[*v as usize].number()?;
            let mut sum = Rat::ZERO;
            for p in all.iter().rev() {
                sum = sum.mul(x).add(&exact(place, p)?);
            }
            Some(sum)
        }
    }
}

/// A number as a coordinate that does not depend on others.
pub(super) fn point_of(v: &Value, budget: &mut Budget<'_>) -> Result<Option<Point>, Stop> {
    Ok(match v {
        Value::Number(x) => Some(Point::Number(x.clone())),
        Value::Real(x) => Some(x.by_itself(budget)?.0),
        _ => None,
    })
}

/// How much work solutions of systems with products may take in a search.
pub(super) struct Patience {
    /// For the next one.
    work: u64,
    /// How many to leave out before that, and after another failure.
    wait: [u32; 2],
}

impl Default for Patience {
    fn default() -> Self {
        Self {
            work: 1 << 18,
            wait: [0, 1],
        }
    }
}

impl Engine<'_, '_> {
    /// Decides whether the comparisons of this assignment can hold together with what products
    /// are. If not, that is a lemma. Else there are values, and `model` with these may do.
    pub(super) fn curves(
        &mut self,
        relevant: &Relevant,
        model: Option<&mut Model>,
        round: &mut Round,
    ) -> Result<bool, Stop> {
        let [wait, _] = &mut self.patience.wait;
        if *wait > 0 {
            *wait -= 1;
            return Ok(false);
        }
        let mut facts = Vec::new();
        for (i, &(a, truth)) in (0..).zip(&relevant.atoms) {
            if let Atom::Below { row, bound, strict } = &self.store.atoms[a as usize].0 {
                facts.push(Fact {
                    items: self.store.rows[*row as usize].terms.to_vec(),
                    bound: bound.clone(),
                    signs: if truth {
                        [true, !strict, false]
                    } else {
                        [false, *strict, true]
                    },
                    name: i,
                });
            }
        }
        let mut values = match self.point(relevant, &facts, &[], round)? {
            Some(values) => values,
            None => return Ok(false),
        };
        let Some(model) = model else {
            return Ok(false);
        };
        // Integers are whole for the simplex, but not on every curve.
        let is_int = |s: &Self, t: Id| s.store.sort(t) == Sort::Int;
        let whole = |v: &Value| matches!(v, Value::Number(x) if x.is_int());
        let mut fits = values.iter().all(|(t, v)| !is_int(self, *t) || whole(v));
        // With real numbers beside them they keep the values they have.
        if !fits && values.iter().any(|(t, _)| !is_int(self, *t)) {
            let fixed: Vec<Id> = (values.iter().map(|v| v.0))
                .filter(|&t| is_int(self, t))
                .collect();
            for (i, &t) in (relevant.atoms.len() as u32..).zip(&fixed) {
                facts.push(Fact {
                    items: vec![(t, Rat::ONE)],
                    bound: self.number_value(t),
                    signs: [false, true, false],
                    name: i,
                });
            }
            match self.point(relevant, &facts, &fixed, round)? {
                Some(found) => values = found,
                None => return Ok(false),
            }
            fits = true;
        }
        if fits {
            for (t, v) in &values {
                if matches!(self.store.get(*t).op, Op::Variable(_) | Op::Witness(_)) {
                    model.set(*t, v.clone());
                }
            }
            if self.satisfies(model)? {
                return Ok(true);
            }
        }
        for (t, v) in values {
            let sort = self.store.sort(t);
            if let Value::Number(x) = v
                && x != self.number_value(t)
                && (sort == Sort::Real || x.is_int())
            {
                let x = self.store.number(x, sort);
                let e = self.store.same(self.cx, t, x)?;
                if !self.denied_already(e) {
                    round.attempts.push(e);
                }
            }
        }
        Ok(false)
    }

    /// Values for which all facts hold. If there are none, that is a lemma. The facts after
    /// those of the atoms are that these integers have the value they have now. If they are
    /// wrong by themselves, there is no lemma: products say more than that.
    fn point(
        &mut self,
        relevant: &Relevant,
        facts: &[Fact],
        fixed: &[Id],
        round: &mut Round,
    ) -> Result<Option<Vec<(Id, Value)>>, Stop> {
        let work = self.patience.work.min(self.budget.left());
        let mut own = Budget::new(work, self.budget.deadline);
        let near = |t: Id| self.number_value(t);
        let found = solve(self.store, facts, &near, &mut own);
        self.budget.charge(own.used as usize)?;
        match found {
            Err(Stop(why @ Unknown::Deadline)) => Err(Stop(why)),
            Err(_) => {
                self.patience.work = self.patience.work.saturating_mul(2);
                let [wait, next] = &mut self.patience.wait;
                (*wait, *next) = (*next, *next * 2);
                Ok(None)
            }
            Ok(Answer::Conflict(names)) => {
                let real = |i: &u32| {
                    let mut items = facts[facts.partition_point(|f| f.name < *i)].items.iter();
                    items.any(|(t, _)| self.store.sort(*t) == Sort::Real)
                };
                if !fixed.is_empty() && !names.iter().any(real) {
                    return Ok(None);
                }
                let mut any = Vec::with_capacity(names.len());
                for i in names {
                    let (e, truth) = match relevant.atoms.get(i as usize) {
                        Some(&(a, truth)) => (self.store.atoms[a as usize].1, truth),
                        None => {
                            let t = fixed[i as usize - relevant.atoms.len()];
                            let v = self.store.number(self.number_value(t), Sort::Int);
                            (self.store.same(self.cx, t, v)?, true)
                        }
                    };
                    any.push(if truth { self.cx.un(UnOp::Not, e)? } else { e });
                }
                round.lemma(any);
                Ok(None)
            }
            Ok(Answer::Values(values)) => Ok(Some(values)),
        }
    }
}
