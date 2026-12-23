//! Fold input definitions in a projected circuit before building its CNF.
//!
//! The roots are conjoined. A true conjunction requires both children,
//! and a true exclusive-or fixes one operand to the complement of the
//! other. Substituting these identities into every root preserves every
//! satisfying assignment. We never discard an equation, even with multiple
//! definitions or a cycle.

use super::{Aig, Counter, FALSE, L, Meter, TRUE};

pub(super) struct Reduced {
    pub graph: Aig,
    pub roots: Vec<L>,
    map: Vec<L>,
}

fn index(l: L) -> usize {
    (l >> 1) as usize
}

fn image(map: &[L], l: L) -> L {
    map[index(l)] ^ (l & 1)
}

impl Reduced {
    /// Recover the original gates, including the values of symbols that
    /// became definitions and may no longer be reachable in the CNF.
    pub fn lift(&self, values: &[bool]) -> Vec<bool> {
        self.map.iter().map(|&l| Aig::value(values, l)).collect()
    }
}

const PROBE: usize = 64;

/// Return one forced definition per input. The visit marks distinguish
/// opposite literals. In particular a disjunction does not force its arms.
fn bindings(graph: &Aig, roots: &[L], meter: &mut Meter<'_>) -> Option<Vec<Option<L>>> {
    // Check direct unit literals before spending visits on the walk.
    // The bound and the probe's work are accounted for in pass().
    let mut aliases = vec![None; graph.len()];
    let probe = &roots[..roots.len().min(PROBE)];
    for &l in probe {
        if graph.is_input(index(l)) {
            aliases[index(l)] = Some(TRUE ^ (l & 1));
        }
    }
    if probe
        .iter()
        .any(|&l| fixed(graph, &aliases, l, 3) == Some(FALSE))
    {
        return None;
    }
    let mut seen = vec![false; graph.len() * 2];
    let mut stack: Vec<_> = roots.iter().rev().copied().collect();
    while let Some(l) = stack.pop() {
        meter.visit().ok()?;
        if l <= TRUE || core::mem::replace(&mut seen[l as usize], true) {
            continue;
        }
        if graph.is_input(index(l)) {
            aliases[index(l)] = Some(TRUE ^ (l & 1));
        } else if let Some((a, other)) = graph.xor_children(l) {
            let b = other ^ 1;
            // Keep the earlier input as representative of an equality
            // between two inputs. Leave non-input gates intact.
            let (x, y) = if !graph.is_input(index(b)) || (graph.is_input(index(a)) && a > b) {
                (a, b)
            } else {
                (b, a)
            };
            if graph.is_input(index(x)) && index(x) != index(y) {
                aliases[index(x)].get_or_insert(y ^ (x & 1));
            }
        } else if l & 1 == 0
            && let Some((a, b)) = graph.gate(index(l))
        {
            stack.extend([b, a]);
        }
    }
    Some(aliases)
}

/// Rebuilding the whole graph can be wasteful when existing units
/// already falsify a shallow root. Check at most three conjunction
/// levels, enough for a disjunction containing an equality of inputs.
/// This is only a reason to keep the original solver path.
fn fixed(graph: &Aig, aliases: &[Option<L>], l: L, depth: u8) -> Option<L> {
    if l <= TRUE {
        return Some(l);
    }
    let bit = if let Some((a, b)) = graph.gate(index(l)) {
        let next = depth.checked_sub(1)?;
        fixed(graph, aliases, a, next)? & fixed(graph, aliases, b, next)?
    } else {
        aliases[index(l)].filter(|&v| v <= TRUE)?
    };
    Some(bit ^ (l & 1))
}

/// Every new gate corresponds to one old gate. Process acyclic definitions
/// first. Any input still blocked by a cycle stays free, allowing the rest
/// of the original graph to be copied in its own topological order.
fn pass(graph: &Aig, roots: &[L], meter: &mut Meter<'_>) -> Option<Reduced> {
    let count = graph.len();
    // Per root the shallow check reads one literal and up to 15 nodes.
    let work = 15 * count + roots.len() + 16 * roots.len().min(PROBE);
    meter.charge(Counter::PassWork, work as u64).ok()?;
    let aliases = bindings(graph, roots, meter)?;
    if !aliases.iter().any(Option::is_some) {
        return None;
    }
    // Build contiguous parent lists without a heap allocation per gate.
    let mut offsets = vec![0u32; count + 1];
    let mut waiting = vec![0u8; count];
    let mut ready = Vec::new();
    for n in 1..count {
        meter.visit().ok()?;
        if let Some((a, b)) = graph.gate(n) {
            offsets[index(a)] += 1;
            offsets[index(b)] += 1;
            waiting[n] = 2;
        } else if let Some(l) = aliases[n] {
            offsets[index(l)] += 1;
            waiting[n] = 1;
        } else {
            ready.push(n as u32);
        }
    }
    // There are at most two edges per node. The graph limit makes
    // every prefix sum fit in u32. Fill the ranges backwards so their
    // final offsets are starts and parents remain in ascending order.
    let mut total = 0;
    for end in &mut offsets {
        total += *end;
        *end = total;
    }
    let mut parents = vec![0u32; total as usize];
    for (n, &binding) in aliases.iter().enumerate().skip(1).rev() {
        meter.visit().ok()?;
        let mut link = |l| {
            let at = &mut offsets[index(l)];
            *at -= 1;
            parents[*at as usize] = n as u32;
        };
        if let Some((a, b)) = graph.gate(n) {
            link(a);
            link(b);
        } else if let Some(l) = binding {
            link(l);
        }
    }
    let mut reduced = Aig::new();
    reduced.limit_nodes(count);
    let mut map = vec![FALSE; count];
    ready.push(0);
    let mut at = 0;
    while let Some(&v) = ready.get(at) {
        meter.visit().ok()?;
        at += 1;
        let n = v as usize;
        map[n] = if n == 0 {
            FALSE
        } else if let Some((a, b)) = graph.gate(n) {
            reduced.and(image(&map, a), image(&map, b))
        } else if let Some(l) = aliases[n] {
            image(&map, l)
        } else {
            reduced.input()
        };
        for &parent in &parents[offsets[n] as usize..offsets[n + 1] as usize] {
            let rem = &mut waiting[parent as usize];
            *rem -= 1;
            if *rem == 0 {
                ready.push(parent);
            }
        }
    }
    if at < count {
        for (n, &pending) in waiting.iter().enumerate() {
            if pending == 0 {
                continue;
            }
            meter.visit().ok()?;
            map[n] = if let Some((a, b)) = graph.gate(n) {
                reduced.and(image(&map, a), image(&map, b))
            } else {
                reduced.input()
            };
        }
    }
    if reduced.refused_gate() || reduced.len() >= count {
        return None;
    }
    let roots = roots.iter().map(|&l| image(&map, l)).collect();
    Some(Reduced {
        graph: reduced,
        roots,
        map,
    })
}

pub(super) fn reduce(
    graph: &Aig,
    roots: &[L],
    cap: usize,
    meter: &mut Meter<'_>,
) -> Option<Reduced> {
    // Limit live circuit storage, including the untouched source. A second
    // round may expose required equations hidden by an earlier definition.
    if !(1024..=131_072).contains(&graph.len()) || graph.len() > cap / 2 {
        return None;
    }
    let mut first = pass(graph, roots, meter)?;
    if roots.len() > 1
        && graph.len() + 2 * first.graph.len() <= cap
        && let Some(other) = pass(&first.graph, &first.roots, meter)
    {
        meter
            .charge(Counter::PassWork, first.map.len() as u64)
            .ok()?;
        for l in &mut first.map {
            *l = image(&other.map, *l);
        }
        first.graph = other.graph;
        first.roots = other.roots;
    }
    Some(first)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::budget::Budget;

    fn models(graph: &Aig, roots: &[L]) -> Vec<Vec<bool>> {
        let inputs = (0..graph.len()).filter(|&j| graph.is_input(j)).count();
        let mut models = Vec::new();
        for assignment in 0..(1 << inputs) {
            let values = graph.eval_all(|k| (assignment >> k) & 1 != 0);
            if roots.iter().all(|&l| Aig::value(&values, l)) {
                models.push(values);
            }
        }
        models
    }

    fn check(graph: &Aig, roots: &[L]) -> usize {
        let mut meter = Meter::new(Budget::default(), None);
        let reduced = pass(graph, roots, &mut meter).unwrap();
        let mut expanded: Vec<_> = models(&reduced.graph, &reduced.roots)
            .iter()
            .map(|m| reduced.lift(m))
            .collect();
        let mut expected = models(graph, roots);
        expanded.sort_unstable();
        expected.sort_unstable();
        assert_eq!(expanded, expected);
        expected.len()
    }

    #[test]
    fn only_asserted_conjunctions_and_equalities_force_inputs() {
        let mut g = Aig::new();
        let [a, b, c, p] = core::array::from_fn(|_| g.input());
        let eq = g.xnor(a, b);
        let both = g.and(c, eq);
        let either = g.or(c, eq);
        // p ensures there is a separate forced definition to fold.
        assert_eq!(check(&g, &[p, both]), 2);
        assert_eq!(check(&g, &[p, both ^ 1]), 6);
        assert_eq!(check(&g, &[p, either]), 6);
        assert_eq!(check(&g, &[p, either ^ 1]), 2);
        assert_eq!(check(&g, &[p, eq, eq ^ 1]), 0);
        let branch = g.mux(c, eq, a);
        assert_eq!(check(&g, &[p, branch]), 4);
    }

    #[test]
    fn an_immediate_clash_keeps_the_native_solver_path() {
        let mut g = Aig::new();
        let [a, b, p] = core::array::from_fn(|_| g.input());
        let eq = g.xnor(a, b);
        let either = g.or(p, eq);
        let mut meter = Meter::new(Budget::default(), None);
        assert!(pass(&g, &[either, a, b ^ 1, p ^ 1], &mut meter).is_none());
        assert_eq!(check(&g, &[either, a, b ^ 1, p]), 1);
        assert_eq!(check(&g, &[either, a, b, p ^ 1]), 1);
    }

    #[test]
    fn blocked_cycles_leave_inputs_free_and_retain_duplicate_constraints() {
        let mut g = Aig::new();
        let [a, b, c, p] = core::array::from_fn(|_| g.input());
        let left = g.and(b, c);
        let right = g.or(a, c);
        let x = g.xnor(a, left);
        let y = g.xnor(b, right);
        let second = g.xnor(a, c ^ 1);
        assert_eq!(check(&g, &[p, x, y]), 2);
        assert_eq!(check(&g, &[p, x, y, second]), 0);
    }

    #[test]
    fn a_second_pass_preserves_every_original_gate_and_obeys_caps() {
        let mut g = Aig::new();
        let [a, b, c] = core::array::from_fn(|_| g.input());
        let equal = g.xnor(a, b);
        let guarded = g.or(c ^ 1, equal);
        // Keep a chain outside the CNF to test recovery of unused values.
        let mut tail = a;
        for _ in 0..1024 {
            tail = g.and(tail, c);
        }
        let roots = [c, guarded];
        let mut meter = Meter::new(Budget::default(), None);
        assert!(reduce(&g, &roots, g.len(), &mut meter).is_none());
        let mut empty = Meter::new(Budget::ZERO, None);
        assert!(reduce(&g, &roots, 1 << 16, &mut empty).is_none());
        let reduced = reduce(&g, &roots, 1 << 16, &mut meter).unwrap();
        assert_eq!(
            (0..reduced.graph.len())
                .filter(|&n| reduced.graph.is_input(n))
                .count(),
            1
        );
        let original = models(&g, &roots);
        let expanded: Vec<_> = models(&reduced.graph, &reduced.roots)
            .iter()
            .map(|v| reduced.lift(v))
            .collect();
        assert_eq!(expanded, original);
    }
}
