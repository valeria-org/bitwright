//! Families of pairwise disjoint masks with nonempty low-bit requirements.
//!
//! Each variable needs at least one set bit below its limit. In a clique
//! of disjoint variables these bits must be distinct. If a clique outgrows
//! any prefix of available bits, the original constraints are inconsistent.
//! For a model, color the graph greedily, then assign one bit to each
//! color, using the tightest prefixes first. The caller replays the
//! original assertions, including any declarations of known bits.

use super::{BitVec, Context, Counter, Expr, IdMap, IdSet, MAX_ATOMS, Meter, Model, OpCode, Trial};

const MAX: usize = crate::Width::MAX_BITS as usize;
const SEEDS: usize = 32;

#[derive(Clone, Copy, Default)]
struct Set([u64; MAX / 64]);

impl Set {
    fn add(&mut self, v: usize) {
        self.0[v / 64] |= 1 << (v % 64);
    }
    fn remove(&mut self, v: usize) {
        self.0[v / 64] &= !(1 << (v % 64));
    }
    fn size(self) -> usize {
        self.0.iter().map(|x| x.count_ones() as usize).sum()
    }
    fn intersect(mut self, other: Self) -> Self {
        for (x, y) in self.0.iter_mut().zip(other.0) {
            *x &= y;
        }
        self
    }
    fn members(self) -> impl Iterator<Item = usize> {
        self.0.into_iter().enumerate().flat_map(|(i, mut bits)| {
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let n = bits.trailing_zeros();
                bits &= bits - 1;
                Some(i * 64 + n as usize)
            })
        })
    }
    fn first_free(self) -> Option<usize> {
        self.0
            .iter()
            .enumerate()
            .find_map(|(i, x)| (*x != u64::MAX).then(|| i * 64 + x.trailing_ones() as usize))
    }
}
enum Atom {
    Occupies(u32, usize),
    Excludes(u32, u32),
}

fn atom(cx: &Context, id: u32) -> Option<Atom> {
    use OpCode::*;
    let n = cx.node(id);
    let (n, neg) = if n.op == Not {
        (cx.node(n.a), true)
    } else {
        (n, false)
    };
    let (value, nonzero) = if matches!(n.op, Eq | Ne) {
        let (expr, constant) = if let Some(c) = cx.const_val(n.b) {
            (n.a, c)
        } else {
            (n.b, cx.const_val(n.a)?)
        };
        let bit = !constant.is_zero();
        if bit && cx.wid(expr) != 1 {
            return None;
        }
        (expr, (n.op == Ne) ^ neg ^ bit)
    } else if n.op == Extract && n.width == 1 && n.b == 0 && !neg {
        return Some(Atom::Occupies(n.a, 1));
    } else {
        return None;
    };
    let v = cx.node(value);
    match (nonzero, v.op) {
        (true, Sym) => Some(Atom::Occupies(value, v.width as usize)),
        (true, Extract) if v.b == 0 => Some(Atom::Occupies(v.a, v.width as usize)),
        (false, And) if v.a != v.b => Some(Atom::Excludes(v.a, v.b)),
        _ => None,
    }
}

struct Vertex {
    id: u32,
    limit: usize,
    adjacent: Set,
    degree: usize,
}

fn read(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Vec<Vertex>> {
    let mut ids = IdMap::default();
    let mut vs = Vec::new();
    let mut width = None;
    let mut stack = Vec::new();
    let mut seen = IdSet::default();
    let mut edges = 0;
    for e in es {
        stack.push(e.index());
        while let Some(i) = stack.pop() {
            meter.visit().ok()?;
            let n = cx.node(i);
            if n.op == OpCode::And {
                if seen.insert(i) {
                    if seen.len() > MAX_ATOMS {
                        return None;
                    }
                    stack.extend([n.b, n.a]);
                }
                continue;
            }
            let mut vertex = |id| {
                let s = cx.node(id);
                if s.op != OpCode::Sym || s.width <= 1 || *width.get_or_insert(s.width) != s.width {
                    return None;
                }
                let pos = *ids.entry(id).or_insert_with(|| {
                    let j = vs.len();
                    vs.push(Vertex {
                        id,
                        limit: 0,
                        adjacent: Set::default(),
                        degree: 0,
                    });
                    j
                });
                (pos < MAX).then_some(pos)
            };
            match atom(cx, i)? {
                Atom::Occupies(x, limit) => {
                    let v = vertex(x)?;
                    let t = &mut vs[v];
                    if t.limit == 0 || limit < t.limit {
                        t.limit = limit;
                    }
                }
                Atom::Excludes(x, y) => {
                    let (a, b) = (vertex(x)?, vertex(y)?);
                    vs[a].adjacent.add(b);
                    vs[b].adjacent.add(a);
                    edges += 1;
                }
            }
        }
    }
    if edges == 0 || vs.iter().any(|v| v.limit == 0) {
        return None;
    }
    for v in &mut vs {
        v.degree = v.adjacent.size();
    }
    Some(vs)
}

fn clique(vs: &[Vertex], start: usize, meter: &mut Meter<'_>) -> Option<bool> {
    let mut left = vs[start].adjacent;
    let mut limits = vec![vs[start].limit];
    while left.size() != 0 {
        meter
            .charge(Counter::PassWork, 1 + (MAX / 64 * left.size()) as u64)
            .ok()?;
        let i = left.members().max_by_key(|&j| {
            (
                vs[j].adjacent.intersect(left).size(),
                vs[j].degree,
                std::cmp::Reverse(j),
            )
        })?;
        limits.push(vs[i].limit);
        left = left.intersect(vs[i].adjacent);
    }
    limits.sort_unstable();
    Some(limits.into_iter().enumerate().any(|(i, k)| i >= k))
}

fn color(vs: &[Vertex], width: usize, meter: &mut Meter<'_>) -> Option<Vec<usize>> {
    let mut left = Set::default();
    let mut forbidden = vec![Set::default(); vs.len()];
    let mut colors = vec![0; vs.len()];
    let mut limits = Vec::<usize>::new();
    for i in 0..vs.len() {
        left.add(i);
    }
    for count in (1..=vs.len()).rev() {
        meter
            .charge(Counter::PassWork, (count * (2 * MAX / 64 + 1)) as u64)
            .ok()?;
        let i = left.members().max_by_key(|&i| {
            (
                forbidden[i].size(),
                vs[i].adjacent.intersect(left).size(),
                vs[i].degree,
                std::cmp::Reverse(i),
            )
        })?;
        let c = forbidden[i].first_free()?;
        if c >= width {
            return None;
        }
        if c == limits.len() {
            limits.push(width);
        }
        limits[c] = limits[c].min(vs[i].limit);
        colors[i] = c;
        left.remove(i);
        for j in vs[i].adjacent.intersect(left).members() {
            forbidden[j].add(c);
        }
    }
    let mut order: Vec<_> = (0..limits.len()).collect();
    order.sort_unstable_by_key(|&i| (limits[i], i));
    for (bit, c) in order.into_iter().enumerate() {
        if bit >= limits[c] {
            return None;
        }
        limits[c] = bit;
    }
    for i in &mut colors {
        *i = limits[*i];
    }
    Some(colors)
}

pub(super) fn trial(cx: &Context, es: &[Expr], meter: &mut Meter<'_>) -> Option<Trial> {
    let first = es.first()?.index();
    if cx.node(first).op != OpCode::And && atom(cx, first).is_none() {
        return None;
    }
    let vs = read(cx, es, meter)?;
    let w = cx.width_of(vs.first()?.id);
    let mut order: Vec<_> = (0..vs.len()).collect();
    order.sort_unstable_by_key(|&i| (std::cmp::Reverse(vs[i].degree), i));
    for (n, i) in order.into_iter().take(SEEDS).enumerate() {
        if n == 1
            && let Some(colors) = color(&vs, w.bits() as usize, meter)
        {
            let mut model = Model::new();
            for (v, c) in vs.iter().zip(colors) {
                let key = cx.symbol_key(crate::SymbolId(cx.node(v.id).a))?;
                let mut limbs = [0; MAX / 64];
                limbs[c / 64] = 1u64 << (c % 64);
                model.push((key.clone(), BitVec::wrapping_from_limbs(w, &limbs)));
            }
            return Some(Trial::Candidate(model));
        }
        if clique(&vs, i, meter)? {
            return Some(Trial::Conflict);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::IncrementalAnswer::{Sat, Unsat};
    use crate::{BinOp, CmpOp, Error, Width, prove};

    fn graph(
        cx: &mut Context,
        width: u16,
        limits: &[u16],
        edges: impl Fn(usize, usize) -> bool,
    ) -> Result<Vec<Expr>, Error> {
        let w = Width::new(width)?;
        let vs: Vec<_> = (0..limits.len())
            .map(|i| cx.symbol(format!("v{i}"), w))
            .collect::<Result<_, _>>()?;
        let zero = cx.constant(&BitVec::zero(w))?;
        let mut es = Vec::new();
        for (i, &limit) in limits.iter().enumerate() {
            let l = Width::new(limit)?;
            let x = if l == w {
                vs[i]
            } else {
                cx.extract(vs[i], 0, l)?
            };
            let z = cx.constant(&BitVec::zero(l))?;
            es.push(cx.cmp(CmpOp::Ne, x, z)?);
        }
        for (i, &v) in vs.iter().enumerate() {
            for (j, &u) in vs[..i].iter().enumerate() {
                if edges(i, j) {
                    let a = cx.bin(BinOp::And, u, v)?;
                    es.push(cx.cmp(CmpOp::Eq, a, zero)?);
                }
            }
        }
        Ok(es)
    }

    #[test]
    fn disjoint_cliques_require_all_edges_and_every_nonempty_prefix() -> Result<(), Error> {
        for width in [3, 65, Width::MAX_BITS] {
            let mut cx = Context::new();
            let es = graph(&mut cx, width, &[2, 2, 2], |_, _| true)?;
            let solve = |cx: &mut Context, es: &[Expr]| {
                super::super::trial(cx, es, &mut prove::Config::default(), None)
            };
            assert!(matches!(solve(&mut cx, &es)?, Some(Unsat(_))));
            for omitted in 0..es.len() {
                let subset: Vec<_> = es
                    .iter()
                    .enumerate()
                    .filter_map(|(i, &e)| (i != omitted).then_some(e))
                    .collect();
                match solve(&mut cx, &subset)? {
                    Some(Sat(model)) => assert!(super::super::holds(&mut cx, &subset, &model)?),
                    Some(Unsat(_)) => panic!("omitting {omitted} permits a model"),
                    None => assert!(omitted < 3),
                    Some(prove::IncrementalAnswer::Unknown(_)) => {
                        panic!("unexpected budget exhaustion")
                    }
                }
            }
            let mut and = es[0];
            for &e in &es[1..] {
                and = cx.bin(BinOp::And, and, e)?;
            }
            assert!(matches!(solve(&mut cx, &[and])?, Some(Unsat(_))));
            let or = cx.bin(BinOp::Or, and, es[0])?;
            assert!(!matches!(solve(&mut cx, &[or])?, Some(Unsat(_))));
            for mut cfg in [
                prove::Config::default().with_certificate(true),
                prove::Config::default().with_simplify(false),
                prove::Config::default().with_simplify_fuel(1),
            ] {
                assert!(super::super::trial(&mut cx, &es, &mut cfg, None)?.is_none());
            }
        }
        Ok(())
    }

    #[test]
    fn prefixes_and_overlapping_sets_agree_with_all_small_colorings() -> Result<(), Error> {
        // Three nonempty sets admit a disjoint assignment along edges
        // exactly when a one-bit witness can be selected in each set.
        let mut cx = Context::new();
        for index in 0..27 {
            let limits = [1 + index % 3, 1 + index / 3 % 3, 1 + index / 9];
            for mask in 1..8 {
                let edge = |i: usize, j: usize| mask & (1 << (i * (i - 1) / 2 + j)) != 0;
                let es = graph(&mut cx, 3, &limits, edge)?;
                let valid = (0..27).any(|p| {
                    let c = [p % 3, p / 3 % 3, p / 9];
                    (0..3).all(|i| c[i] < limits[i] && (0..i).all(|j| !edge(i, j) || c[i] != c[j]))
                });
                let mut m = Meter::new(prove::Config::default().simplify_budget, None);
                match trial(&cx, &es, &mut m) {
                    Some(Trial::Conflict) => assert!(!valid),
                    Some(Trial::Candidate(model)) => {
                        assert!(valid);
                        assert!(super::super::holds(&mut cx, &es, &model)?);
                    }
                    None => {}
                }
            }
        }
        Ok(())
    }

    #[test]
    fn wide_coloring_sets_a_real_high_limb_and_obeys_the_vertex_cap() -> Result<(), Error> {
        let mut cx = Context::new();
        let es = graph(&mut cx, Width::MAX_BITS, &[Width::MAX_BITS; 65], |_, _| {
            true
        })?;
        let Some(Sat(model)) =
            super::super::trial(&mut cx, &es, &mut prove::Config::default(), None)?
        else {
            panic!("65 colors fit")
        };
        assert!(super::super::holds(&mut cx, &es, &model)?);
        assert!(model.iter().any(|(_, v)| v.limbs()[1] != 0));
        let big = graph(&mut cx, Width::MAX_BITS, &[1; MAX + 1], |i, j| i == j + 1)?;
        let mut m = Meter::new(prove::Config::default().simplify_budget, None);
        assert!(trial(&cx, &big, &mut m).is_none());
        Ok(())
    }
}
