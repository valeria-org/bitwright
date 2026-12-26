//! Arrays by lemmas on demand. The candidate assignment gives every array class its
//! reads and writes. Following them through stores finds two values for one cell, or
//! shows that the arrays exist.

use super::Stop;
use super::engine::{Engine, Lemma, Relevant, Round, SELECT, STORE};
use super::graph::Symbol;
use super::model::Key;
use super::terms::{Atom, Op, Sort};
use crate::hash::IdMap;
use crate::prove::sat::Lit;
use std::collections::{HashMap, VecDeque};

/// An index by its value. Values of two sorts can look the same.
type Place = (Sort, Key);

/// A value known for a cell of an array class.
#[derive(Clone, Copy)]
struct Cell {
    value: u32,
    /// The array node it was read from or written to.
    array: u32,
    /// The node of the index, unless the array is the same everywhere.
    index: Option<u32>,
}

struct Edge {
    store: u32,
    /// The classes after and before the store.
    ends: [u32; 2],
    index: u32,
}

/// The cells of an array class in the model.
#[derive(Default)]
pub(super) struct Shape {
    /// Index and value nodes.
    pub(super) cells: Vec<(u32, u32)>,
    /// The value everywhere else, if the assignment fixes it.
    pub(super) rest: Option<u32>,
    /// Classes that only differ in finitely many cells share this number.
    pub(super) group: u32,
}

pub(super) type Shapes = IdMap<u32, Shape>;

impl Engine<'_, '_> {
    /// Finds cells with two values, and asks for a cell where different arrays differ.
    pub(super) fn arrays(
        &mut self,
        relevant: &Relevant,
        round: &mut Round,
    ) -> Result<Shapes, Stop> {
        let mut shapes = Shapes::default();
        let mut edges: Vec<Edge> = Vec::new();
        let mut cells: HashMap<Place, IdMap<u32, Cell>> = HashMap::new();
        let mut everywhere: IdMap<u32, Cell> = IdMap::default();
        for &t in &relevant.terms {
            let Some(n) = self.node(t) else { continue };
            if self.sorts.cells(self.store.sort(t)).is_some() {
                shapes.entry(self.graph.root(n)).or_default();
            }
            let symbol = self.graph.symbol(n);
            let args = self.graph.args(n);
            let (at, cell) = if symbol == SELECT {
                let cell = Cell {
                    value: n,
                    array: args[0],
                    index: Some(args[1]),
                };
                (args[0], cell)
            } else if symbol == STORE {
                edges.push(Edge {
                    store: n,
                    ends: [self.graph.root(n), self.graph.root(args[0])],
                    index: args[1],
                });
                let cell = Cell {
                    value: args[2],
                    array: n,
                    index: Some(args[1]),
                };
                (n, cell)
            } else if let Symbol::Fill(_) = symbol {
                let cell = Cell {
                    value: args[0],
                    array: n,
                    index: None,
                };
                (n, cell)
            } else {
                continue;
            };
            let root = self.graph.root(at);
            let place = match cell.index {
                Some(i) => cells.entry(self.place(i)).or_default(),
                None => &mut everywhere,
            };
            if let Some(&old) = place.get(&root) {
                self.agree(old, cell, &[], cell.index, round)?;
            } else {
                place.insert(root, cell);
            }
        }
        self.budget.charge(edges.len() + cells.len())?;
        // Classes joined by stores, whatever the index.
        let mut near: IdMap<u32, Vec<usize>> = IdMap::default();
        for (i, e) in edges.iter().enumerate() {
            for end in e.ends {
                near.entry(end).or_default().push(i);
                shapes.entry(end).or_default();
            }
        }
        let mut group = 0;
        let mut classes: Vec<u32> = shapes.keys().copied().collect();
        classes.sort_unstable();
        let mut fills: IdMap<u32, Cell> = IdMap::default();
        for &c in &classes {
            if shapes[&c].group != 0 {
                continue;
            }
            group += 1;
            let mut todo = vec![c];
            while let Some(c) = todo.pop() {
                let s = shapes.get_mut(&c).expect("a class");
                if s.group != 0 {
                    continue;
                }
                s.group = group;
                for &i in near.get(&c).map_or(&[][..], |v| v) {
                    todo.extend(edges[i].ends);
                }
            }
        }
        // Two arrays with one value each everywhere, a few stores apart.
        for &c in &classes {
            let Some(&cell) = everywhere.get(&c) else {
                continue;
            };
            let g = shapes[&c].group;
            match fills.get(&g) {
                None => {
                    fills.insert(g, cell);
                }
                Some(&old) => {
                    let path = self.path(&edges, &near, old.array, cell.array, None);
                    let sort = self.store.sort(self.term(cell.array));
                    let (index, _) = self.sorts.cells(sort).expect("an array");
                    // Some cell none of the stores touches has both values.
                    if let Some(path) = path
                        && (self.sorts.at_least(index)).is_none_or(|n| n > path.len() as u64)
                    {
                        self.agree(old, cell, &path, None, round)?;
                    }
                }
            }
        }
        // Carry every known cell through the stores that do not write it.
        let keys: Vec<Place> = {
            let mut all: Vec<_> = cells
                .iter()
                .map(|(k, m)| (m.values().map(|c| c.value).min(), k))
                .collect();
            all.sort_unstable_by_key(|a| a.0);
            all.into_iter().map(|(_, k)| k.clone()).collect()
        };
        let labels: Vec<_> = edges.iter().map(|e| self.place(e.index)).collect();
        for key in keys {
            let mut found = cells.remove(&key).expect("a key");
            let index = found
                .values()
                .filter_map(|c| c.index)
                .min()
                .expect("a cell");
            let mut starts: Vec<(u32, Cell)> = found.iter().map(|(&r, &c)| (r, c)).collect();
            // An array with one value everywhere has it here too.
            let groups: Vec<u32> = starts.iter().map(|(r, _)| shapes[r].group).collect();
            for (&r, &c) in &everywhere {
                if groups.contains(&shapes[&r].group) {
                    if let Some(&old) = found.get(&r) {
                        self.agree(old, c, &[], Some(index), round)?;
                    } else {
                        found.insert(r, c);
                        starts.push((r, c));
                    }
                }
            }
            starts.sort_unstable_by_key(|s| s.0);
            let mut queue: VecDeque<u32> = starts.iter().map(|s| s.0).collect();
            while let Some(c) = queue.pop_front() {
                let cell = found[&c];
                for &i in near.get(&c).map_or(&[][..], |v| v) {
                    self.budget.charge(1)?;
                    if labels[i] == key {
                        continue;
                    }
                    let other = edges[i].ends[usize::from(edges[i].ends[0] == c)];
                    match found.get(&other) {
                        None => {
                            found.insert(other, cell);
                            queue.push_back(other);
                        }
                        Some(&old) if self.key(old.value) != self.key(cell.value) => {
                            let path = self.path(
                                &edges,
                                &near,
                                old.array,
                                cell.array,
                                Some((&labels, &key)),
                            );
                            let path = path.expect("the classes were joined");
                            self.agree(old, cell, &path, Some(index), round)?;
                        }
                        Some(_) => {}
                    }
                }
            }
            for (r, c) in found {
                let shape = shapes.get_mut(&r).expect("a class");
                shape.cells.push((index, c.value));
            }
        }
        for s in shapes.values_mut() {
            s.rest = fills.get(&s.group).map(|c| c.value);
        }
        // Arrays that differ do so somewhere.
        for &(a, value) in &relevant.atoms {
            let Atom::Same(x, y) = self.store.atoms[a as usize].0 else {
                continue;
            };
            let Some((index, element)) = self.sorts.cells(self.store.sort(x)) else {
                continue;
            };
            if value || !self.extended.insert(a) {
                continue;
            }
            let k = self.store.witness(index);
            let (p, q) = (
                self.store.add(Op::Select, &[x, k], element),
                self.store.add(Op::Select, &[y, k], element),
            );
            let e = self.store.atoms[a as usize].1;
            let same = self.store.same(self.cx, p, q)?;
            let differ = self.cx.un(crate::UnOp::Not, same)?;
            round.lemma(vec![e, differ]);
        }
        Ok(shapes)
    }

    fn place(&self, index: u32) -> Place {
        (self.store.sort(self.term(index)), self.key(index))
    }

    /// The stores between two array nodes, by class, avoiding those at one index.
    fn path(
        &self,
        edges: &[Edge],
        near: &IdMap<u32, Vec<usize>>,
        from: u32,
        to: u32,
        avoid: Option<(&[Place], &Place)>,
    ) -> Option<Vec<(u32, u32, u32)>> {
        let (start, goal) = (self.graph.root(from), self.graph.root(to));
        let mut back: IdMap<u32, Option<(usize, u32)>> = IdMap::default();
        back.insert(start, None);
        let mut queue = VecDeque::from([start]);
        while let Some(c) = queue.pop_front() {
            if c == goal {
                break;
            }
            for &i in near.get(&c).map_or(&[][..], |v| v) {
                if avoid.is_some_and(|(labels, key)| labels[i] == *key) {
                    continue;
                }
                let other = edges[i].ends[usize::from(edges[i].ends[0] == c)];
                back.entry(other).or_insert_with(|| {
                    queue.push_back(other);
                    Some((i, c))
                });
            }
        }
        // Each step: the node it leaves from, the one it arrives at, and the index stored.
        let mut steps = Vec::new();
        let mut at = goal;
        while let Some((i, before)) = *back.get(&at)? {
            let e = &edges[i];
            let inner = self.graph.args(e.store)[0];
            let (leave, arrive) = if e.ends[0] == before && e.ends[1] == at {
                (e.store, inner)
            } else {
                (inner, e.store)
            };
            steps.push((leave, arrive, e.index));
            at = before;
        }
        steps.reverse();
        Some(steps)
    }

    /// The lemma that two cells hold one value if the stores between them write elsewhere.
    /// Without an index the caller knows of a cell none of the stores writes.
    fn agree(
        &mut self,
        a: Cell,
        b: Cell,
        path: &[(u32, u32, u32)],
        index: Option<u32>,
        round: &mut Round,
    ) -> Result<(), Stop> {
        if self.key(a.value) == self.key(b.value) {
            return Ok(());
        }
        let mut pairs = Vec::with_capacity(path.len() + 1);
        let mut at = a.array;
        for &(leave, arrive, _) in path {
            pairs.push((at, leave));
            at = arrive;
        }
        pairs.push((at, b.array));
        let unless: Vec<Lit> = self.graph.explain(&pairs);
        let mut any = Vec::new();
        if let Some(i) = index {
            let i = self.term(i);
            for j in [a.index, b.index].into_iter().flatten() {
                let same = self.store.same(self.cx, i, self.terms[j as usize])?;
                any.push(self.cx.un(crate::UnOp::Not, same)?);
            }
            for &(_, _, k) in path {
                any.push(self.store.same(self.cx, i, self.terms[k as usize])?);
            }
        }
        any.push(self.store.same(
            self.cx,
            self.terms[a.value as usize],
            self.terms[b.value as usize],
        )?);
        round.lemmas.push(Lemma { any, unless });
        Ok(())
    }
}
