//! Avoid equivalent choices of indexed Boolean and integer variables.
//! Names only suggest a permutation. Verify the actual substitution on
//! the entire formula, including assumptions, before adding any clause.
//!
//! Use a single Boolean matrix for all verified swaps. Choose the
//! lexicographically greatest row-major assignment among all models.
//! If a right-hand entry is true, the left column must have been true
//! in this row or earlier. Otherwise the swap increases the assignment
//! at its first differing bit, contradicting maximality.

use super::{Atom, Context, Expr, HashMap, SymbolKey, Unknown, Work, boolean::Encoding, sat::Lit};
use crate::{expr::OpCode, hash::IdMap};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy)]
enum Cell {
    Bool(u32, Lit),
    Int(usize),
}
type Matrix = BTreeMap<u32, BTreeMap<u32, Cell>>;
type Pattern<'a> = (&'a str, &'a str, &'a str);

/// The last two decimal runs suggest a row and a column. For example
/// "item_4_bin_2" and "item_5_bin_3" are in one candidate matrix.
fn suffix(s: &str) -> Option<(&str, u32, &str)> {
    let end = s.as_bytes().iter().rposition(u8::is_ascii_digit)? + 1;
    let prefix = s[..end].trim_end_matches(|c: char| c.is_ascii_digit());
    Some((prefix, s[prefix.len()..end].parse().ok()?, &s[end..]))
}

fn pattern(name: &str) -> Option<(Pattern<'_>, u32, u32)> {
    let (a, col, tail) = suffix(name)?;
    let (start, row, middle) = suffix(a)?;
    Some(((start, middle, tail), row, col))
}

type Literal = (u32, bool);
type Clause = Vec<[Literal; 2]>;

struct Formula {
    clauses: BTreeSet<Clause>,
    atoms: HashMap<Atom, Literal>,
}

impl Formula {
    fn new(
        cx: &Context,
        ps: &[Expr],
        active: &[(&Atom, Expr)],
        cap: usize,
        work: &mut Work<'_>,
    ) -> Option<Self> {
        let mut clauses = BTreeSet::new();
        let mut left = cap.min(500_000);
        let roots = ps.iter().map(|p| (p.index(), true)).collect();
        for r in super::flatten(cx, roots, true, &mut left, work)? {
            let mut clause = Vec::new();
            for alternative in super::flatten(cx, vec![r], false, &mut left, work)? {
                // Most arithmetic comparisons are single leaves. An
                // equality can be a pair of complementary directions.
                let a = super::flatten(cx, vec![alternative], true, &mut left, work)?;
                let pair = match a.as_slice() {
                    [l] => [*l, *l],
                    [l, r] => [(*l).min(*r), (*l).max(*r)],
                    _ => return None,
                };
                if pair.iter().any(|&(id, _)| cx.node(id).op != OpCode::Sym) {
                    return None;
                }
                clause.push(pair);
            }
            clause.sort_unstable();
            clauses.insert(clause);
        }
        let mut atoms = HashMap::new();
        for &(a, v) in active {
            work.charge(a.row.len() + 1).ok()?;
            if a.strict || a.bound.den != 1 || a.row.iter().any(|&(_, c)| c.den != 1) {
                return None;
            }
            for (bound, sign) in [(a.clone(), true), (a.opposite(false).ok()?, false)] {
                if atoms.insert(bound, (v.index(), sign)).is_some() {
                    return None;
                }
            }
        }
        Some(Self { clauses, atoms })
    }

    fn image(&self, a: &Atom, perm: &[u32]) -> Option<Literal> {
        let mut row = a.row.to_vec();
        for (v, _) in &mut row {
            *v = perm[*v as usize];
        }
        row.sort_unstable_by_key(|e| e.0);
        let mut lower = a.lower;
        let mut bound = a.bound;
        if row.first()?.1.num < 0 {
            for (_, c) in &mut row {
                c.num = c.num.checked_neg()?;
            }
            lower = !lower;
            bound.num = bound.num.checked_neg()?;
        }
        self.atoms
            .get(&Atom {
                row: row.into(),
                bound,
                lower,
                strict: false,
            })
            .copied()
    }

    fn invariant(
        &self,
        active: &[(&Atom, Expr)],
        perm: &[u32],
        mut bits: IdMap<u32, Literal>,
        work: &mut Work<'_>,
    ) -> Option<()> {
        for &(atom, symbol) in active {
            work.charge(atom.row.len() + 1).ok()?;
            if atom.row.iter().any(|&(v, _)| perm[v as usize] != v) {
                bits.insert(symbol.index(), self.image(atom, perm)?);
            }
        }
        // Each candidate is a product of disjoint transpositions.
        // Also check the signed mapping on normalized atom symbols.
        if bits
            .iter()
            .any(|(&v, &(w, same))| bits.get(&w) != Some(&(v, same)))
        {
            return None;
        }
        let image = |(v, pos): Literal| {
            let (w, same) = bits.get(&v).copied().unwrap_or((v, true));
            (w, pos == same)
        };
        let mut mapped = Vec::new();
        for c in &self.clauses {
            work.charge(c.len() + 1).ok()?;
            mapped.clear();
            let mut changed = false;
            for &[x, y] in c {
                let (u, v) = (image(x), image(y));
                changed |= x != u || y != v;
                mapped.push([u.min(v), u.max(v)]);
            }
            if changed {
                mapped.sort_unstable();
                if !self.clauses.contains(&mapped) {
                    return None;
                }
            }
        }
        Some(())
    }
}

fn clauses(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    names: &[Option<String>],
    encoding: &Encoding,
    cap: usize,
    work: &mut Work<'_>,
) -> Option<Vec<Vec<Lit>>> {
    let mut families: BTreeMap<Pattern<'_>, Matrix> = BTreeMap::new();
    for (name, cell) in names
        .iter()
        .enumerate()
        .filter_map(|(i, k)| Some((k.as_deref()?, Cell::Int(i + 1))))
        .chain(encoding.symbols.iter().filter_map(|(k, l)| match k {
            SymbolKey::Str(s) => Some((s.as_ref(), Cell::Bool(cx.find_symbol(k)?.index(), *l))),
            _ => None,
        }))
    {
        work.charge(name.len() + 1).ok()?;
        if let Some((key, row, col)) = pattern(name)
            && families
                .entry(key)
                .or_default()
                .entry(row)
                .or_default()
                .insert(col, cell)
                .is_some()
        {
            return None;
        }
    }
    let matrix = families
        .values()
        .filter(|m| {
            (2..=64).contains(&m.len())
                && m.values()
                    .flatten()
                    .all(|(_, c)| matches!(c, Cell::Bool(..)))
        })
        .max_by_key(|m| m.values().map(BTreeMap::len).sum::<usize>())?;
    let columns: BTreeSet<_> = matrix.values().flat_map(|m| m.keys().copied()).collect();
    if !(3..=32).contains(&columns.len()) {
        return None;
    }
    let formula = Formula::new(cx, ps, active, cap, work)?;
    let mut clauses = Vec::new();
    for (&left, &right) in columns.iter().zip(columns.iter().skip(1)) {
        let mut perm: Vec<_> = (0..=names.len() as u32).collect();
        let mut bits = IdMap::default();
        for row in families.values().flat_map(|g| g.values()) {
            work.step().ok()?;
            match (row.get(&left), row.get(&right)) {
                (Some(&Cell::Bool(a, _)), Some(&Cell::Bool(b, _))) => {
                    bits.insert(a, (b, true));
                    bits.insert(b, (a, true));
                }
                (Some(&Cell::Int(a)), Some(&Cell::Int(b))) => perm.swap(a, b),
                _ => {}
            }
        }
        if formula.invariant(active, &perm, bits, work).is_none() {
            continue;
        }
        let mut prefix = vec![];
        for row in matrix.values() {
            if let (Some(&Cell::Bool(_, x)), Some(&Cell::Bool(_, y))) =
                (row.get(&left), row.get(&right))
            {
                work.charge(prefix.len() + 2).ok()?;
                prefix.push(x);
                let mut clause = prefix.clone();
                clause.push(!y);
                clauses.push(clause);
            }
        }
    }
    Some(clauses)
}

pub(super) fn reduce(
    cx: &Context,
    ps: &[Expr],
    active: &[(&Atom, Expr)],
    names: &[Option<String>],
    encoding: &mut Encoding,
    cap: usize,
    work: &mut Work<'_>,
) -> Result<bool, Unknown> {
    if !(12..=8192).contains(&encoding.symbols.len())
        || names.len() > 8192
        || active.len() > 16_384
        || ps.len() > cap.min(16_384)
    {
        return Ok(true);
    }
    let mut probe = Work::new(
        (work.limit.saturating_sub(work.propagations) / 8).min(4_000_000),
        work.deadline,
    );
    let extra = clauses(cx, ps, active, names, encoding, cap, &mut probe);
    work.charge(probe.propagations as usize)?;
    if let Some(extra) = extra {
        for c in extra {
            if !encoding.sat.add_clause(&c) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_two_bounded_numeric_runs_suggest_a_position() {
        assert_eq!(
            pattern("batch17_étage4_002fin"),
            Some((("batch17_étage", "_", "fin"), 4, 2))
        );
        assert_eq!(pattern("00v3"), Some((("", "v", ""), 0, 3)));
        for s in ["", "b", "index3", "x1index4294967296", "𝟛b9", "33"] {
            assert_eq!(pattern(s), None);
        }
    }
}
