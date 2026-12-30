//! Small terms on their own, and rewriting with equations between them. An equation is used in
//! the direction that gives a smaller term, whichever that is for the term at hand, so it may
//! say that the order of arguments does not matter.

use super::terms::Sort;
use super::{Budget, Stop};
use crate::hash::IdMap;
use std::cmp::Ordering;
use std::collections::HashMap;

/// What a tree has at its root.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Head {
    Variable(u32),
    Truth(bool),
    Not,
    Or,
    /// Whether two values are equal, or the first number is at most the second.
    Same,
    AtMost,
    Number(i64),
    Sum,
    Construct(u32),
    Apply(u32),
}

pub(super) struct Symbol {
    pub(super) head: Head,
    pub(super) args: Box<[Sort]>,
    pub(super) sort: Sort,
}

struct Node {
    symbol: u32,
    args: Box<[u32]>,
    size: u32,
}

/// How many variables each sort has.
pub(super) const VARIABLES: usize = 3;
/// Trees by their number, parts before what has them. Variables are the first symbols, those of
/// a sort next to each other.
#[derive(Default)]
pub(super) struct Trees {
    pub(super) symbols: Vec<Symbol>,
    nodes: Vec<Node>,
    index: HashMap<(u32, Box<[u32]>), u32>,
    variables: usize,
}

/// What variables stand for, by their symbols.
type Binding = Vec<Option<u32>>;

impl Trees {
    pub(super) fn symbol(&mut self, symbol: Symbol) -> u32 {
        if matches!(symbol.head, Head::Variable(_)) {
            self.variables += 1;
        }
        self.symbols.push(symbol);
        self.symbols.len() as u32 - 1
    }

    pub(super) fn add(&mut self, symbol: u32, args: &[u32]) -> u32 {
        let key = (symbol, args.into());
        if let Some(&t) = self.index.get(&key) {
            return t;
        }
        let size = 1 + args.iter().map(|&a| self.size(a) as u32).sum::<u32>();
        let t = self.nodes.len() as u32;
        let args = args.into();
        self.nodes.push(Node { symbol, args, size });
        self.index.insert(key, t);
        t
    }

    pub(super) fn get(&self, t: u32) -> (u32, &[u32]) {
        let n = &self.nodes[t as usize];
        (n.symbol, &n.args)
    }

    pub(super) fn size(&self, t: u32) -> usize {
        self.nodes[t as usize].size as usize
    }

    pub(super) fn sort(&self, t: u32) -> Sort {
        self.symbols[self.nodes[t as usize].symbol as usize].sort
    }

    fn is_variable(&self, t: u32) -> bool {
        (self.nodes[t as usize].symbol as usize) < self.variables
    }

    /// Everything in some trees, parts first.
    pub(super) fn below(&self, roots: impl IntoIterator<Item = u32>) -> Vec<u32> {
        let mut out: Vec<u32> = Vec::new();
        let mut stack: Vec<u32> = roots.into_iter().collect();
        while let Some(t) = stack.pop() {
            if !out.contains(&t) {
                out.push(t);
                stack.extend(self.get(t).1);
            }
        }
        out.sort_unstable();
        out
    }

    /// The variables of a tree, in the order they are read.
    pub(super) fn variables(&self, t: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if self.is_variable(t) && !out.contains(&t) {
                out.push(t);
            }
            stack.extend(self.get(t).1.iter().rev());
        }
        out
    }

    /// The same two trees with the first variables of each sort.
    pub(super) fn renamed(&mut self, (a, b): (u32, u32)) -> (u32, u32) {
        let mut by: Binding = vec![None; self.variables];
        let mut used = vec![0; self.variables / VARIABLES];
        let mut all = self.variables(a);
        all.extend(self.variables(b));
        for v in all {
            let at = self.get(v).0 as usize;
            if by[at].is_none() {
                let sort = at / VARIABLES;
                by[at] = Some(self.add((sort * VARIABLES + used[sort]) as u32, &[]));
                used[sort] += 1;
            }
        }
        (self.put(a, &by), self.put(b, &by))
    }

    /// The smaller one of two trees: that with fewer symbols, or else by the first that differ.
    fn compare(&self, a: u32, b: u32) -> Ordering {
        let mut stack = vec![(a, b)];
        while let Some((a, b)) = stack.pop() {
            if a == b {
                continue;
            }
            let (x, y) = (&self.nodes[a as usize], &self.nodes[b as usize]);
            let o = (x.size, x.symbol).cmp(&(y.size, y.symbol));
            if o.is_ne() {
                return o;
            }
            stack.extend(x.args.iter().copied().zip(y.args.iter().copied()).rev());
        }
        Ordering::Equal
    }

    /// Whether the first of two trees is greater than the second whatever its variables are.
    pub(super) fn is_greater(&self, a: u32, b: u32) -> bool {
        let mut left = self.occurrences(a);
        for v in self.occurrences(b) {
            match left.iter().position(|&w| w == v) {
                Some(i) => left.swap_remove(i),
                None => return false,
            };
        }
        let (mut a, mut b) = (a, b);
        loop {
            let (x, y) = (&self.nodes[a as usize], &self.nodes[b as usize]);
            if a == b || self.is_variable(a) || self.is_variable(b) && x.size == y.size {
                return false;
            }
            let o = (x.size, x.symbol).cmp(&(y.size, y.symbol));
            if o.is_ne() {
                return o.is_gt();
            }
            let mut parts = x.args.iter().zip(&*y.args);
            (a, b) = match parts.find(|(p, q)| p != q) {
                Some((&p, &q)) => (p, q),
                None => return false,
            };
        }
    }

    /// The variables of a tree, as often as it has them.
    fn occurrences(&self, t: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if self.is_variable(t) {
                out.push(t);
            }
            stack.extend(self.get(t).1);
        }
        out
    }

    /// Whether two trees are others with something for their variables.
    pub(super) fn is_instance(&self, (a, b): (u32, u32), of: (u32, u32)) -> bool {
        let mut by: Binding = vec![None; self.variables];
        [(a, b), (b, a)].into_iter().any(|(a, b)| {
            by.iter_mut().for_each(|x| *x = None);
            self.binds(of.0, a, &mut by) && self.binds(of.1, b, &mut by)
        })
    }

    /// Whether `t` is `p` with something for its variables.
    fn matches(&self, p: u32, t: u32, by: &mut Binding) -> bool {
        by.iter_mut().for_each(|b| *b = None);
        self.binds(p, t, by)
    }

    fn binds(&self, p: u32, t: u32, by: &mut Binding) -> bool {
        let mut stack = vec![(p, t)];
        while let Some((p, t)) = stack.pop() {
            let x = &self.nodes[p as usize];
            if self.is_variable(p) {
                if *by[x.symbol as usize].get_or_insert(t) != t {
                    return false;
                }
                continue;
            }
            let y = &self.nodes[t as usize];
            if x.symbol != y.symbol {
                return false;
            }
            stack.extend(x.args.iter().copied().zip(y.args.iter().copied()));
        }
        true
    }

    /// A tree with something else for its variables.
    fn put(&mut self, t: u32, by: &Binding) -> u32 {
        let all = self.below([t]);
        let mut new: Vec<u32> = Vec::with_capacity(all.len());
        for &t in &all {
            let (symbol, args) = self.get(t);
            let t = if self.is_variable(t) {
                by[symbol as usize].unwrap_or(t)
            } else {
                let place = |a: &u32| new[all.binary_search(a).expect("a part")];
                let args: Vec<u32> = args.iter().map(place).collect();
                self.add(symbol, &args)
            };
            new.push(t);
        }
        new[all.binary_search(&t).expect("itself")]
    }
}

/// Equations to rewrite trees with.
#[derive(Default)]
pub(super) struct Equations {
    /// Both sides, by the symbol of the first.
    by: IdMap<u32, Vec<(u32, u32)>>,
    normal: IdMap<u32, u32>,
    /// Trees get smaller whatever their variables are, not only with these.
    strict: bool,
}

impl Equations {
    /// What they do is right for everything that has the same form.
    fn strict() -> Self {
        Self {
            strict: true,
            ..Self::default()
        }
    }

    pub(super) fn add(&mut self, trees: &Trees, (a, b): (u32, u32)) {
        self.normal.clear();
        for (p, q) in [(a, b), (b, a)] {
            let known = trees.variables(p);
            if !trees.is_variable(p) && trees.variables(q).iter().all(|v| known.contains(v)) {
                self.by.entry(trees.get(p).0).or_default().push((p, q));
            }
        }
    }

    /// The tree that is left when no equation gives a smaller one.
    pub(super) fn normal(
        &mut self,
        trees: &mut Trees,
        t: u32,
        budget: &mut Budget<'_>,
    ) -> Result<u32, Stop> {
        let mut by: Binding = vec![None; trees.variables];
        let mut stack = vec![t];
        while let Some(&t) = stack.last() {
            if self.normal.contains_key(&t) {
                stack.pop();
                continue;
            }
            let (symbol, args) = trees.get(t);
            if let Some(&a) = args.iter().find(|a| !self.normal.contains_key(a)) {
                stack.push(a);
                continue;
            }
            let args: Vec<u32> = args.iter().map(|a| self.normal[a]).collect();
            let mut new = trees.add(symbol, &args);
            if new == t {
                for &(p, q) in self.by.get(&symbol).into_iter().flatten() {
                    budget.charge(1)?;
                    if trees.matches(p, t, &mut by) {
                        let smaller = trees.put(q, &by);
                        let good = if self.strict {
                            trees.is_greater(t, smaller)
                        } else {
                            trees.compare(smaller, t).is_lt()
                        };
                        if good {
                            new = smaller;
                            break;
                        }
                    }
                }
            }
            // (Each step gives a smaller tree, so this ends.)
            let end = if new == t {
                Some(t)
            } else {
                self.normal.get(&new).copied()
            };
            match end {
                Some(n) => {
                    self.normal.insert(t, n);
                }
                None => stack.push(new),
            }
        }
        Ok(self.normal[&t])
    }
}

/// Whether equations say that two trees are equal.
pub(super) fn agree(
    trees: &mut Trees,
    by: &mut Equations,
    (a, b): (u32, u32),
    budget: &mut Budget<'_>,
) -> Result<bool, Stop> {
    let a = by.normal(trees, a, budget)?;
    Ok(a == by.normal(trees, b, budget)?)
}

/// Drops equations that the others imply now that there is the last one.
pub(super) fn without_implied<T>(
    trees: &mut Trees,
    all: &mut Vec<T>,
    none: fn() -> Equations,
    sides: impl Fn(&T) -> (u32, u32),
    budget: &mut Budget<'_>,
) -> Result<(), Stop> {
    let Some(last) = all.last().map(&sides) else {
        return Ok(());
    };
    let mut new = none();
    new.add(trees, last);
    let mut i = 0;
    while i + 1 < all.len() {
        let (a, b) = sides(&all[i]);
        let touched = new.normal(trees, a, budget)? != a || new.normal(trees, b, budget)? != b;
        if touched {
            let mut others = none();
            for (j, e) in all.iter().enumerate() {
                if i != j {
                    others.add(trees, sides(e));
                }
            }
            if agree(trees, &mut others, (a, b), budget)? {
                all.remove(i);
                continue;
            }
        }
        i += 1;
    }
    Ok(())
}

/// Equations none of which follows from the others by rewriting.
pub(super) struct System {
    pub(super) rules: Vec<(u32, u32)>,
    pub(super) equations: Equations,
    /// The same, used only where that is right for everything of the same form.
    strict: Equations,
}

impl System {
    pub(super) fn new() -> Self {
        Self {
            rules: Vec::new(),
            equations: Equations::default(),
            strict: Equations::strict(),
        }
    }

    pub(super) fn normal(
        &mut self,
        trees: &mut Trees,
        t: u32,
        budget: &mut Budget<'_>,
    ) -> Result<u32, Stop> {
        self.equations.normal(trees, t, budget)
    }

    /// Adds an equation. Those that are there are enough if they say all cases of it, whatever
    /// its variables are.
    pub(super) fn add(
        &mut self,
        trees: &mut Trees,
        sides: (u32, u32),
        budget: &mut Budget<'_>,
    ) -> Result<(), Stop> {
        if agree(trees, &mut self.strict, sides, budget)? {
            return Ok(());
        }
        self.rules.push(sides);
        without_implied(trees, &mut self.rules, Equations::strict, |r| *r, budget)?;
        self.equations = Equations::default();
        self.strict = Equations::strict();
        for &r in &self.rules {
            self.equations.add(trees, r);
            self.strict.add(trees, r);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Trees over numbers with a sum, a successor and zero, and the first variables.
    fn numbers() -> (Trees, [u32; 3], [u32; 3]) {
        let mut trees = Trees::default();
        let sort = Sort::Int;
        let mut symbol = |head, count: usize| {
            let args = vec![sort; count].into();
            trees.symbol(Symbol { head, args, sort })
        };
        let first: Vec<u32> = (0..VARIABLES as u32)
            .map(|v| symbol(Head::Variable(v), 0))
            .collect();
        let made = [
            symbol(Head::Apply(0), 0),
            symbol(Head::Apply(1), 1),
            symbol(Head::Apply(2), 2),
        ];
        let vars = [0, 1, 2].map(|v| trees.add(first[v], &[]));
        (trees, vars, made)
    }

    /// Where the order and the grouping of a sum do not matter, all ways to add the same up are
    /// written alike, also with larger terms in it, and different sums are not.
    #[test]
    fn sums_have_one_form() {
        let (mut trees, [x, y, z], [zero, next, add]) = numbers();
        let mut budget = Budget::unlimited();
        let mut system = System::new();
        let sum = |t: &mut Trees, a, b| t.add(add, &[a, b]);
        let (xy, yx) = (sum(&mut trees, x, y), sum(&mut trees, y, x));
        let (yz, xz) = (sum(&mut trees, y, z), sum(&mut trees, x, z));
        let (left, right) = (sum(&mut trees, xy, z), sum(&mut trees, x, yz));
        let across = sum(&mut trees, y, xz);
        for sides in [(xy, yx), (left, right), (right, across)] {
            (system.add(&mut trees, sides, &mut budget)).expect("no limit");
        }
        let zero = trees.add(zero, &[]);
        let parts = [x, trees.add(next, &[xy]), zero, trees.add(next, &[zero])];
        let mut forms = Vec::new();
        for k in 0..4 * 4 * 4 * 4 {
            let order = [k % 4, k / 4 % 4, k / 16 % 4, k / 64];
            if (0..4).any(|i| !order.contains(&i)) {
                continue;
            }
            let [a, b, c, d] = order.map(|i: usize| parts[i]);
            let (ab, bc) = (sum(&mut trees, a, b), sum(&mut trees, b, c));
            let cd = sum(&mut trees, c, d);
            let (first, last) = (sum(&mut trees, ab, c), sum(&mut trees, bc, d));
            for (l, r) in [(ab, cd), (first, d), (a, last)] {
                let t = sum(&mut trees, l, r);
                forms.push(system.normal(&mut trees, t, &mut budget).expect("no limit"));
            }
        }
        forms.sort_unstable();
        forms.dedup();
        assert_eq!(forms.len(), 1);
        let other = sum(&mut trees, right, x);
        let other = system
            .normal(&mut trees, other, &mut budget)
            .expect("no limit");
        assert_ne!(other, forms[0]);
    }

    /// With something large for `x`, the smaller one of two trees can be the larger one.
    #[test]
    fn what_has_a_variable_more_often_is_not_smaller() {
        let (mut trees, [x, y, _], [_, next, add]) = numbers();
        let [xy, xx] = [[x, y], [x, x]].map(|args| trees.add(add, &args));
        let more = trees.add(next, &[xy]);
        assert!(trees.is_greater(more, xy));
        assert!(!trees.is_greater(more, xx));
    }

    /// `0 + x = x` says more than `x + 0 = x` and the order of a sum: with something large for
    /// `x`, changing places gives no smaller term.
    #[test]
    fn what_a_larger_case_needs_is_kept() {
        let (mut trees, [x, y, _], [zero, next, add]) = numbers();
        let mut budget = Budget::unlimited();
        let mut system = System::new();
        let zero = trees.add(zero, &[]);
        let sums = [[x, zero], [zero, x], [x, y], [y, x]].map(|args| trees.add(add, &args));
        for sides in [(sums[2], sums[3]), (sums[0], x), (sums[1], x)] {
            system
                .add(&mut trees, sides, &mut budget)
                .expect("no limit");
        }
        let large = trees.add(next, &[sums[2]]);
        for args in [[zero, large], [large, zero]] {
            let t = trees.add(add, &args);
            let n = system.normal(&mut trees, t, &mut budget).expect("no limit");
            assert_eq!(n, large);
        }
    }
}
