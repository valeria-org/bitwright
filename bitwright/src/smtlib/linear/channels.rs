//! Compile complete tables of guarded equalities into affine forms.
//! If all branches of a definition agree with c + sum(a_i * b_i),
//! each Boolean b_i can be represented by one shared 0/1 column. This
//! exposes the bounds even before SAT chooses a branch, and lets the
//! linear solver see relationships between different tables.

use super::super::{Form, evaluate};
use super::{Atom, Context, Expr, Number, Work, boolean, sat};
use crate::{
    SymbolId, SymbolKey,
    expr::OpCode,
    hash::{IdMap, IdSet},
    prove::Unknown,
};
use std::collections::BTreeMap;
use std::rc::Rc;

#[path = "allocation.rs"]
mod allocation;
#[path = "balance.rs"]
mod balance;
#[path = "flow.rs"]
mod flow;

struct Entry {
    root: u32,
    guard: Vec<(u32, bool)>,
    value: Number,
}

fn signed(cx: &Context, id: u32, positive: bool) -> (u32, bool) {
    let node = cx.node(id);
    if node.op == OpCode::Not {
        (node.a, !positive)
    } else {
        (id, positive)
    }
}

fn entry(cx: &Context, atoms: &IdMap<u32, &Atom>, root: u32) -> Option<(u32, Entry)> {
    let (id, sign) = signed(cx, root, true);
    let node = cx.node(id);
    if !matches!((node.op, sign), (OpCode::Or, true) | (OpCode::And, false)) {
        return None;
    }
    // An equality is a conjunction of non-strict bounds on one variable.
    let bound = |id, sign| {
        let (id, positive) = signed(cx, id, sign);
        let a = atoms.get(&id)?;
        let &[(v, Number::ONE)] = &*a.row else {
            return None;
        };
        (a.strict != positive).then_some((v, a.lower == positive, a.bound))
    };
    let equality = |id: u32| {
        let (id, sign) = signed(cx, id, sign);
        let n = cx.node(id);
        if !matches!((n.op, sign), (OpCode::And, true) | (OpCode::Or, false)) {
            return None;
        }
        let (v, lower, c) = bound(n.a, sign)?;
        let (w, other, d) = bound(n.b, sign)?;
        (v == w && lower != other && c == d).then_some((v, c))
    };
    let ((v, value), condition) = equality(node.b)
        .map(|p| (p, node.a))
        .or_else(|| equality(node.a).map(|p| (p, node.b)))?;
    let mut pending = vec![(condition, !sign)];
    let mut guard = Vec::new();
    while let Some((id, s)) = pending.pop() {
        let (id, s) = signed(cx, id, s);
        let n = cx.node(id);
        match (n.op, s) {
            (OpCode::And, true) | (OpCode::Or, false) => pending.extend([(n.a, s), (n.b, s)]),
            (OpCode::Sym, _) if !atoms.contains_key(&id) && n.width == 1 => guard.push((id, s)),
            _ => return None,
        }
        if pending.len() + guard.len() > 8 {
            return None;
        }
    }
    guard.sort_unstable();
    if guard.windows(2).any(|p| p[0].0 == p[1].0) {
        return None;
    }
    Some((v, Entry { root, guard, value }))
}

/// Derive coefficients from the all-false and singleton rows, then
/// check every entry. Reject holes, duplicates and mismatched guards.
fn affine(entries: &[Entry]) -> Option<(Number, Vec<(u32, Number)>)> {
    let guard = &entries.first()?.guard;
    if entries.len() != 1 << guard.len() {
        return None;
    }
    let mut values = vec![None; entries.len()];
    for entry in entries {
        if entry.guard.len() != guard.len() {
            return None;
        }
        let mut at = 0;
        for (i, &(id, positive)) in entry.guard.iter().enumerate() {
            if id != guard[i].0 {
                return None;
            }
            at |= usize::from(positive) << i;
        }
        if values[at].replace(entry.value).is_some() {
            return None;
        }
    }
    let base = values[0]?;
    let mut coeffs = Vec::new();
    for (i, &(id, _)) in guard.iter().enumerate() {
        coeffs.push((id, values[1 << i]?.plus(base.negate().ok()?).ok()?));
    }
    for (at, value) in values.into_iter().enumerate() {
        let mut sum = base;
        for (i, &(_, c)) in coeffs.iter().enumerate() {
            if at & (1 << i) != 0 {
                sum = sum.plus(c).ok()?;
            }
        }
        if value != Some(sum) {
            return None;
        }
    }
    Some((base, coeffs))
}

/// A direct attempt can prove a necessary bound inconsistent or return
/// a model for the caller to validate on the original assertions.
pub(super) enum Direct {
    Conflict,
    Candidate(super::Model),
}

pub(super) struct Plan {
    pub(super) roots: Vec<Expr>,
    pub(super) atoms: Vec<(Atom, Expr)>,
    pub(super) n: usize,
    definitions: BTreeMap<u32, Form>,
    controls: Vec<SymbolKey>,
}

impl Plan {
    pub(super) fn compile(
        cx: &Context,
        ps: &[Expr],
        active: &[(&Atom, Expr)],
        n: usize,
        cap: usize,
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        if active.len() < 8 || active.len() > cap {
            return Ok(None);
        }
        let map: IdMap<_, _> = active.iter().map(|&(a, v)| (v.index(), a)).collect();
        let mut stack: Vec<_> = ps.iter().map(|p| p.index()).collect();
        let mut roots = Vec::new();
        let mut groups: BTreeMap<u32, Vec<Entry>> = BTreeMap::new();
        let mut seen = IdSet::default();
        while let Some(id) = stack.pop() {
            if !seen.insert(id) {
                continue;
            }
            if seen.len() > cap {
                return Ok(None);
            }
            work.step()?;
            let node = cx.node(id);
            if node.op == OpCode::And {
                stack.extend([node.a, node.b]);
                continue;
            }
            if let Some((v, row)) = entry(cx, &map, id) {
                groups.entry(v).or_default().push(row);
            }
            roots.push(cx.handle(id));
        }
        let mut definitions = BTreeMap::new();
        let mut removed = IdSet::default();
        let mut controls = Vec::new();
        let mut by_symbol = IdMap::default();
        let mut extra = Vec::new();
        for (v, entries) in groups {
            work.charge(entries.len())?;
            let Some((offset, coeffs)) = affine(&entries) else {
                continue;
            };
            let mut row = Vec::new();
            for (id, c) in coeffs {
                if c == Number::ZERO {
                    continue;
                }
                let col = if let Some(&j) = by_symbol.get(&id) {
                    j
                } else {
                    let Ok(j) = u32::try_from(n + controls.len()) else {
                        return Ok(None);
                    };
                    let Some(key) = cx.symbol_key(SymbolId(cx.node(id).a)) else {
                        return Ok(None);
                    };
                    controls.push(key.clone());
                    by_symbol.insert(id, j);
                    // The first pair always holds. SAT activates one of
                    // the last two bounds according to the Boolean bit.
                    for (lower, bound) in [(true, 0), (false, 1), (true, 1), (false, 0)] {
                        extra.push((
                            Atom {
                                row: Rc::from([(j, Number::ONE)]),
                                lower,
                                strict: false,
                                bound: Number::integer(bound),
                            },
                            cx.handle(id),
                        ));
                    }
                    j
                };
                row.push((col, c));
            }
            row.sort_unstable_by_key(|&(j, _)| j);
            definitions.insert(
                v,
                Form {
                    offset,
                    row: row.into(),
                },
            );
            removed.extend(entries.iter().map(|e| e.root));
        }
        if definitions.is_empty() || controls.len() > cap / 4 {
            return Ok(None);
        }
        roots.retain(|p| !removed.contains(&p.index()));
        let mut atoms = Vec::with_capacity(active.len() + extra.len());
        for &(atom, symbol) in active {
            work.charge(atom.row.len())?;
            let Some(next) = substitute(atom, &definitions) else {
                return Ok(None);
            };
            atoms.push((next, symbol));
        }
        atoms.extend(extra);
        Ok(Some(Self {
            roots,
            atoms,
            n: n + controls.len(),
            definitions,
            controls,
        }))
    }

    pub(super) fn direct(
        &self,
        cx: &Context,
        cap: usize,
        model: bool,
        work: &mut Work<'_>,
    ) -> Result<Option<Direct>, Unknown> {
        if !(4..=8192).contains(&self.controls.len()) || self.roots.len() > 4096 || self.n > 16_384
        {
            return Ok(None);
        }
        let limit = (work.limit.saturating_sub(work.propagations) / 16).min(8_000_000);
        if limit < self.atoms.len() as u64 {
            return Ok(None);
        }
        let mut trial = Work::new(limit, work.deadline);
        let checked = (|| {
            let original = self.atoms.len() - 4 * self.controls.len();
            trial.charge(original).ok()?;
            let active: Vec<_> = self.atoms[..original]
                .iter()
                .map(|(a, e)| (a, *e))
                .collect();
            let rows = super::binary::conjunction(cx, &self.roots, &active, true, cap, &mut trial)
                .ok()??;
            let width = self.controls.len();
            if allocation::refute(self.n - width, width, &rows, &mut trial)? {
                return Some(Direct::Conflict);
            }
            if !model {
                return None;
            }
            let n = self.n - width;
            let mut values = flow::point(n, width, &rows, &mut trial)
                .or_else(|| balance::point(n, width, &rows, &mut trial))?;
            let assignment = self
                .controls
                .iter()
                .zip(&values[n..])
                .map(|(key, &v)| (key.clone(), crate::BitVec::from_bool(v == Number::ONE)))
                .collect();
            for f in self.definitions.values() {
                trial.charge(f.row.len() + 1).ok()?;
            }
            self.restore(&mut values).ok()?;
            Some(Direct::Candidate((values, assignment)))
        })();
        work.charge(trial.propagations as usize)?;
        if work.expired() {
            return Err(Unknown::Deadline);
        }
        Ok(checked)
    }

    pub(super) fn bind(
        &self,
        encoding: &mut boolean::Encoding,
        base: usize,
    ) -> Vec<(usize, sat::Lit)> {
        let mut hints = Vec::with_capacity(self.controls.len());
        let by_name: std::collections::HashMap<_, _> = encoding.symbols.iter().cloned().collect();
        for (i, key) in self.controls.iter().enumerate() {
            let l = if let Some(&l) = by_name.get(key) {
                l
            } else {
                let l = sat::Lit::pos(encoding.sat.new_var());
                encoding.symbols.push((key.clone(), l));
                encoding.bounds.extend([None, None]);
                l
            };
            hints.push((self.n - self.controls.len() + i, l));
            let at = base + 4 * i;
            for k in at..at + 2 {
                let unit = sat::Lit::pos(encoding.sat.new_var());
                encoding.sat.add_clause(&[unit]);
                encoding.bounds.extend([Some((k, false)), None]);
            }
            encoding.bounds[l.0 as usize] = Some((at + 2, false));
            encoding.bounds[(!l).0 as usize] = Some((at + 3, false));
        }
        hints
    }

    pub(super) fn restore(&self, values: &mut Vec<Number>) -> Result<(), Unknown> {
        for (&v, f) in &self.definitions {
            values[v as usize] = evaluate(&f.row, values)
                .and_then(|x| x.plus(f.offset))
                .map_err(|e| Unknown::Unsupported(e.to_string()))?;
        }
        values.truncate(self.n - self.controls.len());
        Ok(())
    }
}

fn substitute(atom: &Atom, defs: &BTreeMap<u32, Form>) -> Option<Atom> {
    if !atom.row.iter().any(|&(v, _)| defs.contains_key(&v)) {
        return Some(atom.clone());
    }
    let mut terms = vec![Form::constant(atom.bound.negate().ok()?)];
    for &(v, c) in &*atom.row {
        if let Some(f) = defs.get(&v) {
            terms.push(f.scaled(c).ok()?);
        } else {
            terms.push(Form {
                row: Rc::from([(v, c)]),
                offset: Number::ZERO,
            });
        }
    }
    let mut f = Form::sum(&terms, false).ok()?;
    if atom.lower {
        f = f.scaled(Number::MINUS_ONE).ok()?;
    }
    f.atom(atom.strict, true).ok()
}

#[cfg(test)]
mod tests {
    use super::super::super::{
        super::{Bodies, Env, State, Sx},
        Theory,
    };
    use super::*;

    #[test]
    fn only_a_complete_affine_definition_can_be_removed() {
        for (changes, expected) in [
            ("", true),
            ("hole", false),
            ("nonlinear", false),
            ("conflict", false),
        ] {
            let mut cx = Context::new();
            let mut env = Env::new(true);
            env.arithmetic = Some(Box::new(Theory::new("QF_LRA")));
            let mut sx = Sx::default();
            let mut pos = 0;
            let mut src=String::from("(declare-const a Bool)(declare-const b Bool)(declare-const x Real)(declare-const y Real)
                  (assert (<= (+ x y) 5))(assert (<= y 3))");
            for (i, c) in [
                "(and a b)",
                "(and (not a) b)",
                "(and a (not b))",
                "(and (not a) (not b))",
            ]
            .iter()
            .enumerate()
            {
                if changes == "hole" && i == 2 {
                    continue;
                }
                let v = if changes == "nonlinear" && i == 0 {
                    9
                } else {
                    [7, 3, 5, 1][i]
                };
                src.push_str(&format!("(assert (=> {c} (= x {v})))"));
                if changes == "conflict" && i == 2 {
                    src.push_str(&format!("(assert (=> {c} (= x 11)))"));
                }
            }
            while let Some(top) = sx.read(&src, &mut pos).unwrap() {
                let bodies = Bodies::default();
                State::new(&mut cx, &mut env, &bodies)
                    .command(&sx, top)
                    .unwrap();
            }
            let t = env.arithmetic.as_ref().unwrap();
            let atoms: Vec<_> = t.atoms.iter().map(|(a, v, _)| (a, *v)).collect();
            let mut work = Work::new(100_000, None);
            let plan = Plan::compile(&cx, &env.out.assertions, &atoms, 3, 4096, &mut work).unwrap();
            assert_eq!(plan.is_some(), expected, "case {changes}");
            if let Some(plan) = plan {
                assert_eq!(plan.roots.len(), 2);
                assert_eq!(plan.controls.len(), 2);
            }
        }
    }
}
