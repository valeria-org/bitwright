//! Exact width search for claims that cover a whole domain. Compiler diagnostics can sample
//! widths. Here an incomplete search must be distinguishable from an empty set of solutions.

use crate::Width;

use super::{CompileLimits, Rule, WCons};

/// One axis of a width assignment. Unary constraints can be applied once when building its
/// domain. Test a relation as soon as its last variable has been assigned.
#[derive(Default)]
struct Axis<'a> {
    domain: Vec<u16>,
    relations: Vec<&'a WCons>,
}

fn variables(constraint: &WCons) -> impl Iterator<Item = usize> + '_ {
    let (a, b) = match constraint {
        WCons::Cmp(a, _, b) => (a, Some(b)),
        WCons::Mod(a, _, _) => (a, None),
    };
    a.terms
        .iter()
        .chain(b.into_iter().flat_map(|b| &b.terms))
        .map(|&(i, _)| usize::from(i))
}

struct Search<'a> {
    rule: &'a Rule,
    slots: Vec<u16>,
    work: u64,
    remaining: usize,
}

impl Search<'_> {
    fn charge(&mut self, cost: usize) -> bool {
        let Some(left) = self.work.checked_sub(cost as u64) else {
            return false;
        };
        self.work = left;
        true
    }

    fn enumerate(&mut self, axes: &[Axis<'_>], visit: &mut impl FnMut(&[u16]) -> bool) -> bool {
        let Some((axis, rest)) = axes.split_last() else {
            // Width and format constraints are independent of rounding modes. The zero
            // suffix is a valid assignment, even when there are two mode variables.
            if !self.charge(1 + self.rule.nodes.len() + self.rule.constraints.len()) {
                return false;
            }
            if !self.rule.admits(&self.slots) {
                return true;
            }
            if self.remaining == 0 {
                return false;
            }
            self.remaining -= 1;
            return visit(&self.slots[..self.rule.width_vars.len()]);
        };
        for &width in &axis.domain {
            if !self.charge(1 + axis.relations.len()) {
                return false;
            }
            self.slots[rest.len()] = width;
            if axis.relations.iter().all(|c| c.holds(&self.slots)) && !self.enumerate(rest, visit) {
                return false;
            }
        }
        true
    }
}

/// Visit all admitted width prefixes (without rounding modes), first variable fastest.
/// Return false if the visitor stopped or the search reached its work or row limit.
pub(crate) fn visit(rule: &Rule, max_width: u16, mut visit: impl FnMut(&[u16]) -> bool) -> bool {
    let n = rule.width_vars.len();
    let mut search = Search {
        rule,
        slots: vec![0; n + rule.modes.len()],
        work: CompileLimits::default().max_work,
        remaining: 1 << 20,
    };
    let mut axes: Vec<_> = (0..n).map(|_| Axis::default()).collect();
    let mut unary = vec![Vec::new(); n];
    for constraint in &rule.constraints {
        let Some(i) = variables(constraint).min() else {
            if !constraint.holds(&search.slots) {
                return true;
            }
            continue;
        };
        if variables(constraint).all(|j| i == j) {
            unary[i].push(constraint);
        } else {
            // Variables with larger indices are already fixed when this axis is visited.
            axes[i].relations.push(constraint);
        }
    }
    for (i, axis) in axes.iter_mut().enumerate() {
        for w in 1..=max_width.min(Width::MAX_BITS) {
            if !search.charge(1 + unary[i].len()) {
                return false;
            }
            search.slots[i] = w;
            if unary[i].iter().all(|c| c.holds(&search.slots)) {
                axis.domain.push(w);
            }
        }
        if axis.domain.is_empty() {
            return true;
        }
    }
    search.enumerate(&axes, &mut visit)
}
