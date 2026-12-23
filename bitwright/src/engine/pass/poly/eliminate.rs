//! Disprove a strict comparison under modular equality premises. First try
//! canceling one shared monomial from two equations. Longer proofs reduce
//! the tested difference by exact multiples of the equations, preserving
//! its zero set in Z/(2^W) at every step.
mod power;
mod product;

use super::{
    BitVec, Context, LeafKey, LeafTables, MAX_LEAVES, Mono, OpCode, Poly, add, leaf_poly, mul,
};
use crate::BinOp;
use crate::engine::dispatch::bit;
use crate::engine::{Allowance, Budget};
use crate::facts::known::{bv_shl, trailing_zeros};

// This trial precedes ordinary guard lifting. Keep both expansion and
// the number of row pairs small, on the caller's existing allowance.
const TERMS: usize = 8;
const CLAUSES: usize = u16::BITS as usize; // One bit per original assertion.
const MAX_EQUATIONS: u32 = 8;
const DEPTH: u8 = 8;
const MAX_WORK: u64 = 512;

const _: () = assert!(MAX_LEAVES <= u32::BITS as usize);

// Polynomials are sorted by monomial and omit zero coefficients.
fn constant_zeros(p: &Poly) -> Option<u32> {
    let (m, c) = p.first()?;
    (*m == [0; MAX_LEAVES]).then(|| trailing_zeros(c))
}

// Scheduling only. Every accepted step still checks an exact polynomial identity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Endpoint {
    Seen,
    Expand,
    Absent,
}

struct Trial {
    leaves: LeafTables,
    left: u64,
    exhausted: bool,
    // Strict comparisons still eligible for either search, by original index.
    goals: u16,
    // Attempt a powered pair only for a binomial read by a failed chain.
    can_power: bool,
}

impl Trial {
    fn charge(&mut self, work: usize) -> Option<()> {
        if self.exhausted {
            return None;
        }
        let Some(next) = self.left.checked_sub(work as u64) else {
            // Terminal for the entire trial. A failed operation may cost more
            // than what is left. Do not retry a cheaper path with the residue.
            self.exhausted = true;
            return None;
        };
        self.left = next;
        Some(())
    }

    /// Keep bitwise operations and large subexpressions as shared atoms.
    /// No assumption of independence is needed for polynomial identities.
    fn read(&mut self, cx: &Context, id: u32, depth: u8) -> Option<Poly> {
        self.charge(1)?;
        let w = cx.width_of(id);
        if let Some(k) = cx.const_val(id) {
            return Some(if k.is_zero() {
                Vec::new()
            } else {
                vec![([0; MAX_LEAVES], k)]
            });
        }
        let n = cx.node(id);
        let out = match n.op {
            OpCode::Add | OpCode::Sub | OpCode::Mul if depth > 0 => {
                let x = self.read(cx, n.a, depth - 1)?;
                let y = self.read(cx, n.b, depth - 1)?;
                if n.op == OpCode::Mul {
                    self.charge(x.len() * y.len())?;
                    mul(&x, &y)?
                } else {
                    self.charge(x.len() + y.len())?;
                    add(&x, &y, n.op == OpCode::Sub)
                }
            }
            OpCode::Shl if depth > 0 && cx.is_const(n.b) => {
                let shift = cx.const_val(n.b)?.to_u64()?;
                if shift >= u64::from(w.bits()) {
                    return Some(Vec::new());
                }
                let x = self.read(cx, n.a, depth - 1)?;
                self.charge(x.len())?;
                mul(
                    &x,
                    &vec![([0; MAX_LEAVES], bv_shl(&BitVec::one(w), shift as u32))],
                )?
            }
            OpCode::Shl if depth > 0 => {
                let x = self.read(cx, n.a, depth - 1)?;
                self.charge(x.len() + 1)?;
                let k = leaf_poly(&mut self.leaves, w, LeafKey::ShiftFactor(n.b))?;
                mul(&x, &k)?
            }
            // Keep unrelated signed leaves opaque to preserve the
            // existing work bound for elimination over signed factors.
            OpCode::Neg if depth > 0 && cx.node(n.a).op == OpCode::Shl => {
                let x = self.read(cx, n.a, depth - 1)?;
                self.charge(x.len())?;
                add(&Vec::new(), &x, true)
            }
            _ => leaf_poly(&mut self.leaves, w, LeafKey::Node(id))?,
        };
        (out.len() <= TERMS).then_some(out)
    }

    fn row(&mut self, cx: &Context, i: u32) -> Option<Poly> {
        let n = cx.node(i);
        let a = self.read(cx, n.a, DEPTH)?;
        let b = self.read(cx, n.b, DEPTH)?;
        self.charge(a.len() + b.len())?;
        let row = add(&a, &b, true);
        (row.len() <= TERMS).then_some(row)
    }

    fn derives(&mut self, g: &Poly, h: &Poly, target: &Poly) -> Option<bool> {
        for (m, a) in g {
            for (n, b) in h {
                self.charge(1)?;
                let (mut x, mut y): (Mono, Mono) = (*m, *n);
                let mut shared = false;
                for (i, j) in x.iter_mut().zip(&mut y) {
                    let k = (*i).min(*j);
                    *i -= k;
                    *j -= k;
                    shared |= k != 0;
                }
                if !shared {
                    continue;
                }
                // Multiplying G by (b/2^t)*y and H by (a/2^t)*x
                // cancels the pivot. These are multipliers of the original
                // premises. Arithmetic shift chooses signed representatives.
                let t = trailing_zeros(a).min(trailing_zeros(b));
                let shift = BitVec::wrapping_from_u64(a.width(), u64::from(t));
                let scaled = |c: &BitVec| BitVec::bin_unchecked(BinOp::AShr, c, &shift);
                self.charge(3 * (g.len() + h.len()))?;
                let left = mul(g, &vec![(y, scaled(b))])?;
                let right = mul(h, &vec![(x, scaled(a))])?;
                if add(&left, &right, true) == *target || add(&right, &left, true) == *target {
                    return Some(true);
                }
            }
        }
        Some(false)
    }

    // A two-row consequence cannot introduce an atom absent from both rows.
    fn pairs(&mut self, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        let mut rows = Vec::with_capacity(ids.len());
        for (k, &target) in ids.iter().enumerate() {
            let goal = cx.node(target);
            if self.goals & (1 << k) == 0 {
                continue;
            }
            // Strict order implies disequality. All three differences
            // must use exactly the same ring.
            let w = cx.wid(goal.a);
            rows.clear();
            for (i, &id) in ids.iter().enumerate() {
                self.charge(1)?;
                let eq = cx.node(id);
                if eq.op == OpCode::Eq && cx.wid(eq.a) == w {
                    rows.push((i, self.row(cx, id)?));
                }
            }
            if rows.len() < 2 {
                continue;
            }
            let diff = self.row(cx, target)?;
            // The constant term of any row combination is a multiple of
            // the common power of two in the premise constants. Multiplying
            // the goal by an odd unit preserves this necessary condition.
            // Test it only after every same-width equation was read.
            if let Some(t) = constant_zeros(&diff)
                && rows
                    .iter()
                    .all(|(_, row)| constant_zeros(row).is_none_or(|k| k > t))
            {
                self.goals &= !(1 << k);
                continue;
            }
            let mut supports = [0; CLAUSES];
            let mut needed = 0;
            if rows.len() > 2 {
                for (slot, (_, row)) in supports.iter_mut().zip(&rows) {
                    *slot = Self::support(row);
                }
                needed = Self::support(&diff);
            }
            for (j, (b, h)) in rows.iter().enumerate() {
                for (i, (a, g)) in rows[..j].iter().enumerate() {
                    self.charge(1)?;
                    if needed & !(supports[i] | supports[j]) != 0 {
                        continue;
                    }
                    if self.derives(g, h, &diff)? {
                        let mut core = vec![*a, *b, k];
                        core.sort_unstable();
                        return Some(core);
                    }
                }
            }
        }
        None
    }

    // A chain reads rows of one width into a fresh table. A failed
    // branch can discard its own leaves without renumbering older atoms.
    fn atoms(&self) -> &[LeafKey] {
        debug_assert!(self.leaves.by_width.len() <= 1);
        self.leaves
            .by_width
            .first()
            .map_or(&[], |(_, v)| v.as_slice())
    }

    fn endpoint(&self, cx: &Context, value: u32) -> Endpoint {
        let known = |id| cx.is_const(id) || self.atoms().contains(&LeafKey::Node(id));
        let opaque = |id| {
            !matches!(
                cx.node(id).op,
                OpCode::Mul | OpCode::Add | OpCode::Sub | OpCode::Shl
            )
        };
        let n = cx.node(value);
        let seen = match n.op {
            OpCode::Const => false,
            OpCode::Mul if opaque(n.a) && opaque(n.b) => known(n.a) && known(n.b),
            _ if opaque(value) => known(value),
            _ => return Endpoint::Expand,
        };
        if seen {
            Endpoint::Seen
        } else {
            Endpoint::Absent
        }
    }

    /// Given a·m in G and b·n in R, require m to divide n and t = v₂(a) ≤ v₂(b).
    /// Under G = 0, R vanishes exactly when (a/2ᵗ)R − (b/2ᵗ)(n/m)G does.
    /// The first multiplier is odd. Subtract exponents to form n/m without
    /// ever dividing by the value of an atom or canceling an even factor.
    fn reduce_row(&mut self, residual: &Poly, eq: &Poly) -> Option<Poly> {
        for (m, a) in eq {
            if *m == [0; MAX_LEAVES] {
                continue;
            }
            let t = trailing_zeros(a);
            'each: for (n, b) in residual {
                self.charge(1)?;
                if trailing_zeros(b) < t {
                    continue;
                }
                let mut x = *n;
                for (u, v) in x.iter_mut().zip(m) {
                    if *u < *v {
                        continue 'each;
                    }
                    *u -= *v;
                }
                self.charge(3 * (eq.len() + residual.len()))?;
                let shift = BitVec::wrapping_from_u64(a.width(), u64::from(t));
                let div = |v: &BitVec| BitVec::bin_unchecked(BinOp::AShr, v, &shift);
                let u = div(a);
                if u.bit(0) != Some(true) {
                    continue;
                }
                let left = mul(residual, &vec![([0; MAX_LEAVES], u)])?;
                let Some(right) = mul(eq, &vec![(x, div(b))]) else {
                    continue;
                };
                let next = add(&left, &right, true);
                if next.len() <= TERMS {
                    return Some(next);
                }
            }
        }
        None
    }

    // The mask starts with the strict comparison. Use each additional
    // position at most once and return only the positions on a successful path.
    fn walk(
        &mut self,
        cx: &Context,
        ids: &[u32],
        width: u16,
        r: &Poly,
        mask: u16,
        penalty: u16,
    ) -> Option<u16> {
        if r.is_empty() {
            return Some(mask);
        }
        if mask.count_ones() > MAX_EQUATIONS {
            return None;
        }
        let mut choices = Vec::with_capacity(ids.len());
        for (i, &id) in ids.iter().enumerate() {
            if mask & (1 << i) != 0 {
                continue;
            }
            self.charge(1)?;
            let n = cx.node(id);
            if n.op != OpCode::Eq || cx.wid(n.a) != width {
                continue;
            }
            let rank = self.endpoint(cx, n.a).min(self.endpoint(cx, n.b));
            if rank != Endpoint::Absent {
                let meta = cx.meta[id as usize];
                choices.push((penalty & (1 << i) != 0, rank, meta.tree, meta.shash, i));
            }
        }
        choices.sort_unstable();
        for (_, _, _, _, i) in choices {
            if self.exhausted || self.left == 0 {
                return None;
            }
            let prior = self.atoms().len();
            if let Some(eq) = self.row(cx, ids[i])
                && let Some(next) = self.reduce_row(r, &eq)
                && let Some(core) = self.walk(cx, ids, width, &next, mask | (1 << i), penalty)
            {
                return Some(core);
            }
            if let Some((_, atoms)) = self.leaves.by_width.first_mut() {
                atoms.truncate(prior);
            }
        }
        None
    }

    // Reading every row up front can fail on an unrelated product. Start
    // from one comparison instead, expanding each premise only as needed.
    fn chains(&mut self, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        let mut goals = Vec::with_capacity(ids.len());
        for (i, &id) in ids.iter().enumerate() {
            self.charge(1)?;
            if self.goals & (1 << i) != 0 {
                let meta = cx.meta[id as usize];
                let mul = meta.ops & bit(OpCode::Mul) != 0;
                goals.push((!mul, meta.tree, meta.shash, i));
            }
        }
        goals.sort_unstable();
        for (_, _, _, i) in goals {
            let goal = ids[i];
            self.leaves = LeafTables::default();
            let width = cx.wid(cx.node(goal).a);
            if let Some(diff) = self.row(cx, goal)
                && !self.constant_obstruction(cx, ids, width, &diff)?
                && let Some(penalty) = self.isolated_rows(cx, ids, width)
            {
                if let Some(mask) = self.walk(cx, ids, width, &diff, 1 << i, penalty) {
                    return Some((0..ids.len()).filter(|k| mask & (1 << k) != 0).collect());
                }
                // Renumbering leaves cannot turn a first power into a higher one.
                if self.goals.is_power_of_two() && !self.exhausted {
                    self.can_power = matches!(diff.as_slice(), [(m, _), (n, _)]
                        if !m.contains(&1) && !n.contains(&1));
                }
            }
        }
        None
    }

    fn support(p: &Poly) -> u32 {
        p.iter().fold(0, |mask, (m, _)| {
            m.iter()
                .enumerate()
                .fold(mask, |s, (i, d)| s | (u32::from(*d != 0) << i))
        })
    }

    /// Two degree-two rows cannot eliminate to a nonzero polynomial
    /// containing a term of degree four or more: the pivot shares >=1 atom.
    /// This test changes priority only. A miss can still try the pair search.
    fn prefer_chain(&mut self, cx: &Context, ids: &[u32]) -> Option<bool> {
        // Fixed-cost admission from at most sixteen row headers. Heights
        // count edges. A sum of height <=3 has children of height <=2.
        // Such a child can exceed degree two only if it is itself a product.
        let long = |i: u32| {
            let v = cx.meta[i as usize];
            v.tree >= 7
                && v.height <= u32::from(DEPTH)
                && v.ops & !(bit(OpCode::Sym) | bit(OpCode::Mul)) == 0
        };
        if ids.len() < 5 || !self.goals.is_power_of_two() {
            return Some(false);
        }
        let n = cx.node(ids[self.goals.trailing_zeros() as usize]);
        if !long(n.a) || !long(n.b) {
            return Some(false);
        }
        let no_product = |i: u32| cx.meta[i as usize].ops & bit(OpCode::Mul) == 0;
        let shallow = |i: u32| {
            let side = cx.node(i);
            side.op != OpCode::Mul || no_product(side.a) && no_product(side.b)
        };
        let quadratic = |i: u32| {
            let side = cx.node(i);
            if no_product(i) {
                return true;
            }
            match side.op {
                OpCode::Mul => shallow(i),
                OpCode::Add | OpCode::Sub if cx.meta[i as usize].height <= 3 => {
                    shallow(side.a) && shallow(side.b)
                }
                _ => false,
            }
        };
        let mut inspected = 0;
        for &id in ids {
            let e = cx.node(id);
            if e.op == OpCode::Eq && cx.wid(e.a) == cx.wid(n.a) {
                if !quadratic(e.a) || !quadratic(e.b) {
                    return Some(false);
                }
                inspected += 2;
            }
        }
        // No speculative arithmetic on a declined shape. A recognized
        // higher-degree trial accounts for both sides of each premise.
        self.charge(inspected)?;
        Some(true)
    }

    /// Rows introducing an atom that is used nowhere else tend to be
    /// distractors. Demote them without ever assuming they are false.
    fn isolated_rows(&mut self, cx: &Context, ids: &[u32], width: u16) -> Option<u16> {
        if ids.len() < 6 {
            return Some(0);
        }
        let mut owners = crate::hash::IdMap::<u32, u16>::default();
        for (i, &id) in ids.iter().enumerate() {
            let n = cx.node(id);
            if n.op != OpCode::Eq || cx.wid(n.a) != width {
                continue;
            }
            self.charge(1)?;
            for side in [n.a, n.b] {
                let s = cx.node(side);
                let mut mark = |atom| {
                    if !cx.is_const(atom) {
                        *owners.entry(atom).or_default() |= 1 << i;
                    }
                };
                if s.op == OpCode::Mul {
                    self.charge(2)?;
                    mark(s.a);
                    mark(s.b);
                } else {
                    self.charge(1)?;
                    mark(side);
                }
            }
        }
        let mut penalty = 0;
        for (atom, mask) in owners {
            if mask.is_power_of_two() && !self.atoms().contains(&LeafKey::Node(atom)) {
                penalty |= mask;
            }
        }
        Some(penalty)
    }

    // A row combination cannot generate a nonzero constant term if every
    // input row has zero formal constant. This is only an algebraic miss,
    // never a model: an opaque atom need not take value zero.
    fn constant_obstruction(
        &mut self,
        cx: &Context,
        ids: &[u32],
        width: u16,
        p: &Poly,
    ) -> Option<bool> {
        if constant_zeros(p).is_none() {
            return Some(false);
        }
        for &id in ids {
            self.charge(1)?;
            let n = cx.node(id);
            if n.op == OpCode::Eq
                && cx.wid(n.a) == width
                && cx.meta[id as usize].ops & bit(OpCode::Const) != 0
            {
                return Some(false);
            }
        }
        Some(true)
    }

    fn search(&mut self, cx: &Context, ids: &[u32]) -> Option<Vec<usize>> {
        if self.left == 0 {
            return None;
        }
        let chain_first = self.prefer_chain(cx, ids)?;
        let result = if chain_first {
            self.chains(cx, ids)
        } else {
            self.pairs(cx, ids)
        };
        if result.is_some() || self.exhausted || self.left == 0 || self.goals == 0 {
            return result;
        }
        self.leaves = LeafTables::default();
        if chain_first {
            self.pairs(cx, ids)
        } else {
            self.chains(cx, ids)
        }
    }
}

/// A short equality needs no system of premises. Expand both operands
/// over the same leaves. An empty difference is identically zero. A
/// nonzero difference alone says nothing about its value at a point.
pub(crate) fn identical(cx: &Context, cmp: u32, allowance: &mut Allowance) -> bool {
    let n = cx.node(cmp);
    let arithmetic = |x| {
        matches!(
            cx.node(x).op,
            OpCode::Add | OpCode::Sub | OpCode::Mul | OpCode::Shl | OpCode::Neg
        )
    };
    if !matches!(
        n.op,
        OpCode::Eq | OpCode::Ne | OpCode::Ult | OpCode::Ule | OpCode::Slt | OpCode::Sle
    ) || !arithmetic(n.a)
        || !arithmetic(n.b)
        || cx.meta[cmp as usize].ops & bit(OpCode::Mul) == 0
    {
        return false;
    }
    let limit = (allowance.remaining().pass_work / 8).min(MAX_WORK);
    let mut trial = Trial {
        leaves: LeafTables::default(),
        left: limit,
        exhausted: false,
        goals: 0,
        can_power: false,
    };
    let equal = trial.row(cx, cmp).is_some_and(|p| p.is_empty());
    allowance.spend(&Budget::ZERO.with_pass_work(limit - trial.left));
    equal
}

pub(crate) fn conflict(
    cx: &Context,
    units: &[u32],
    external: &[u32],
    allowance: &mut Allowance,
) -> Option<Vec<usize>> {
    let count = units.len() + external.len();
    if !(3..=CLAUSES).contains(&count) {
        return None;
    }
    let mut ids = [0; CLAUSES];
    let mut equations = 0;
    let mut goals = 0u16;
    let mut ops = 0;
    for (i, &id) in units.iter().chain(external).enumerate() {
        ids[i] = id;
        let n = cx.node(id);
        equations += usize::from(n.op == OpCode::Eq);
        if matches!(n.op, OpCode::Ne | OpCode::Ult | OpCode::Slt) {
            goals |= 1 << i;
        }
        ops |= cx.meta[id as usize].ops;
    }
    if equations < 2 || goals == 0 || ops & bit(OpCode::Mul) == 0 {
        return None;
    }
    let limit = (allowance.remaining().pass_work / 8).min(MAX_WORK);
    let mut trial = Trial {
        leaves: LeafTables::default(),
        left: limit,
        exhausted: false,
        goals,
        can_power: false,
    };
    let ids = &ids[..count];
    let result = trial
        .search_with_products(cx, ids, ops)
        .or_else(|| trial.powered_pair(cx, ids));
    allowance.spend(&Budget::ZERO.with_pass_work(limit - trial.left));
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Error, ParseOptions, Width};

    fn check(bits: u16, g: &str, h: &str, target: &str) -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::new(bits)?);
        let x = cx.parse(g, &opts)?.index();
        let y = cx.parse(h, &opts)?.index();
        let bad = cx.parse(&format!("~({target})"), &opts)?.index();
        let extra = cx.parse("unused==not_needed", &opts)?.index();
        let mut budget = Allowance::new(Budget::fuel(200_000));
        let input = [y, extra, bad, x];
        let core = conflict(&cx, &input, &[], &mut budget);
        assert_eq!(
            core,
            Some(vec![0, 2, 3]),
            "W{bits} {g} and {h} imply {target}"
        );
        assert!(budget.spent().pass_work > 0 && budget.spent().pass_work <= 512);
        assert_eq!(
            conflict(&cx, &[bad], &[x, y], &mut budget),
            Some(vec![0, 1, 2])
        );
        assert!(conflict(&cx, &[bad, extra, x], &[], &mut budget).is_none());
        let mut empty = Allowance::new(Budget::ZERO);
        assert!(conflict(&cx, &input, &[], &mut empty).is_none());
        assert_eq!(empty.spent().pass_work, 0);
        Ok(())
    }

    #[test]
    fn eliminate_shared_monomials_with_exact_premises() -> Result<(), Error> {
        for bits in [8, 31, 64, 127, 512] {
            for (g, h, t) in [
                ("x*a==b", "x*c==d", "a*d==b*c"),
                ("x*a+w==b", "x*c+z==d", "a*(d-z)==(b-w)*c"),
                ("6*x==p", "10*x==q", "3*q==5*p"),
                ("x*(a&b)==y*y", "x*(a^b)==z*z", "(a&b)*z*z==(a^b)*y*y"),
                ("x*x*a==y*y", "x*x*c==z*z", "a*z*z==c*y*y"),
                ("(x*(a|1)<<1)==y*y", "(x*b<<1)==z*z", "(a|1)*z*z==b*y*y"),
                ("x*(~x)==z*z", "x*(x^w)==y*y", "(~x)*y*y==(x^w)*z*z"),
            ] {
                check(bits, g, h, t)?;
            }
        }
        Ok(())
    }

    #[test]
    fn shift_factors_are_shared_by_count_and_distinct_from_the_count() -> Result<(), Error> {
        for bits in [3, 8, 31, 64, 127, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(bits)?);
            for (text, expected) in [
                ("a*(b<<s)==b*(a<<s)", true),
                ("a*(b<<(a*b))==b*(a<<(a*b))", true),
                ("((a<<s)*(b<<t))==((a*b<<t)<<s)", true),
                ("a*(b<<s)+a*(c<<s)==(a*(b+c)<<s)", true),
                ("(a<<s)*b==((a*b)<<s)", true),
                ("a*(b<<s)==b*(a<<t)", false),
                ("a*(b<<s)==(a*b)*s", false),
                ("a*(b>>u s)==b*(a>>u s)", false),
                ("a*(b>>s s)==b*(a>>s s)", false),
                ("((a<<s)*(b<<t))==((a*b)<<(s+t))", false),
            ] {
                let id = cx.parse(text, &opts)?.index();
                let mut room = Allowance::new(Budget::UNLIMITED);
                assert_eq!(identical(&cx, id, &mut room), expected, "W{bits} {text}");
                assert!(room.spent().pass_work <= MAX_WORK);
                let mut empty = Allowance::new(Budget::ZERO);
                assert!(!identical(&cx, id, &mut empty));
            }
        }
        Ok(())
    }

    #[test]
    fn equal_shift_factors_support_exact_row_elimination() -> Result<(), Error> {
        for w in [8, 31, 128, 512] {
            check(w, "(a<<s)==x", "(b<<s)==y", "a*y==b*x")?;
            // At count w the two left sides are zero for any a and b.
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(w)?);
            let mut ids = Vec::new();
            for text in ["(a<<s)==x", "(b<<s)==x", "a!=b"] {
                ids.push(cx.parse(text, &opts)?.index());
            }
            assert!(conflict(&cx, &ids, &[], &mut Allowance::new(Budget::UNLIMITED)).is_none());
        }
        Ok(())
    }

    #[test]
    fn never_cancel_a_nonunit_from_a_consequence() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W8);
        // x = p = 0 and q = 128 satisfies these three clauses.
        let mut ids = Vec::new();
        for src in ["x==p", "2*x==2*q", "p!=q"] {
            ids.push(cx.parse(src, &opts)?.index());
        }
        assert!(conflict(&cx, &ids, &[], &mut Allowance::new(Budget::fuel(200_000))).is_none());
        Ok(())
    }
    #[test]
    fn failed_charge_stops_the_entire_trial() -> Result<(), Error> {
        // Expansion attempts 49 products before encountering the term cap.
        // Using unspent work after an unaffordable multiplication used to let
        // a smaller allowance prove this when a larger one could not.
        for bits in [64, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(bits)?);
            let mut ids = Vec::new();
            for text in [
                "(a0+a1+a2+a3+a4+a5+a6)*(b0+b1+b2+b3+b4+b5+b6)==h",
                "6*x==6*y",
                "2*x!=2*y",
            ] {
                ids.push(cx.parse(text, &opts)?.index());
            }
            let mut first = None;
            for units in 0..=MAX_WORK {
                let mut allowance = Allowance::new(Budget::ZERO.with_pass_work(units * 8));
                let outcome = conflict(&cx, &ids[..1], &ids[1..], &mut allowance);
                let cost = allowance.spent().pass_work;
                assert_eq!(allowance.spent(), Budget::ZERO.with_pass_work(cost));
                assert!(cost <= units);
                if let Some(core) = outcome {
                    assert_eq!(core, [1, 2]);
                    assert_eq!(*first.get_or_insert(cost), cost);
                } else {
                    assert!(first.is_none(), "W{bits} lost the proof at {units}");
                }
            }
            assert!(first.is_some());
        }
        Ok(())
    }

    #[test]
    fn long_chain_uses_the_last_clause_bit_and_only_its_own_rows() -> Result<(), Error> {
        for bits in [8, 64, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(bits)?);
            let mut parse = |text: &str| cx.parse(text, &opts).map(|p| p.index());
            let mut ids = Vec::new();
            // The distractors together would fill the atom table. Each
            // bridge forwards one factor from the right product to the left.
            for j in 0..7 {
                ids.push(parse(&format!("a+v{j}==w{j}"))?);
            }
            ids.push(parse("a*x==y*y")?);
            let mut prev = "x".to_string();
            for i in 2..8 {
                ids.push(parse(&format!("b{i}*{prev}==c{i}*u{i}"))?);
                prev = format!("u{i}");
            }
            ids.push(parse("b8*u7==z*z")?);
            ids.push(parse("a*c2*c3*c4*c5*c6*c7*z*z!=y*y*b2*b3*b4*b5*b6*b7*b8")?);
            assert_eq!(ids.len(), CLAUSES);
            let expected = (7..CLAUSES).collect::<Vec<_>>();
            let mut allowance = Allowance::new(Budget::UNLIMITED);
            assert_eq!(
                conflict(&cx, &ids[..10], &ids[10..], &mut allowance),
                Some(expected)
            );
            let spent = allowance.spent();
            assert!(spent.pass_work <= MAX_WORK);
            ids.push(ids[0]);
            assert!(conflict(&cx, &ids, &[], &mut allowance).is_none());
            assert_eq!(allowance.spent(), spent);
        }
        Ok(())
    }

    #[test]
    fn signed_pairs_and_competing_links_keep_the_polynomial_budget() -> Result<(), Error> {
        fn check(rows: &[String], units: u64, first: usize) -> Result<(), Error> {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::W64);
            let mut ids = Vec::new();
            for row in rows {
                ids.push(cx.parse(row, &opts)?.index());
            }
            let mut allowance = Allowance::new(Budget::ZERO.with_pass_work(units * 8));
            assert_eq!(
                conflict(&cx, &ids[..1], &ids[1..], &mut allowance),
                Some((first..ids.len()).collect()),
                "{rows:?}"
            );
            Ok(())
        }

        // These are the previous pair and chain search costs. Trying
        // substitutions first would spend the budget on the wrong square.
        check(
            &[
                "(-a)*x==y*y".into(),
                "b*x==z*z".into(),
                "(-a)*z*z!=y*y*b".into(),
            ],
            56,
            0,
        )?;
        check(
            &[
                "(-c)*v==y*y".into(),
                "a*x==y*y".into(),
                "(-b)*x==z*z".into(),
                "a*z*z!=y*y*(-b)".into(),
            ],
            67,
            1,
        )?;
        for (links, units) in [(5, 227), (6, 274), (7, 322), (8, 374)] {
            let mut rows = vec!["(-decoy)*g==y*y".into(), "a*x==y*y".into()];
            let mut prev = "x".to_string();
            let mut left = "a".to_string();
            let mut right = "y*y".to_string();
            for i in 2..links {
                rows.push(format!("b{i}*{prev}==c{i}*u{i}"));
                prev = format!("u{i}");
                left.push_str(&format!("*c{i}"));
                right.push_str(&format!("*b{i}"));
            }
            rows.push(format!("b{links}*{prev}==z*z"));
            rows.push(format!("{left}*z*z!={right}*b{links}"));
            check(&rows, units, 1)?;
        }
        Ok(())
    }

    #[test]
    fn a_cubic_below_an_add_keeps_the_two_row_budget() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let mut ids = Vec::new();
        for src in [
            "x*a*b+h==u*v*w+h",
            "x*c==z*z",
            "r==s",
            "t==k",
            "a*b*z*z!=u*v*w*c",
        ] {
            ids.push(cx.parse(src, &opts)?.index());
        }
        // The released pair search needed 86 pass-work units for this case.
        let mut allowance = Allowance::new(Budget::ZERO.with_pass_work(86 * 8));
        assert_eq!(
            conflict(&cx, &ids, &[], &mut allowance),
            Some(vec![0, 1, 4])
        );
        Ok(())
    }
    #[test]
    fn rejecting_a_shifted_constant_leaves_other_goals_available() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let mut ids = Vec::new();
        for src in [
            "3*x+6==5*y+10",
            "7*y+14==9*z+18",
            "11*z+22==13*w+26",
            "231*(x+2)!=585*(w+2)+1",
            "231*(x+2)!=585*(w+2)",
        ] {
            ids.push(cx.parse(src, &opts)?.index());
        }
        let mut allowance = Allowance::new(Budget::UNLIMITED);
        // All premise constants are even. Only the first goal has an odd
        // constant difference. Its presence must not disable the second.
        assert!(conflict(&cx, &ids[..4], &[], &mut allowance).is_none());
        assert_eq!(
            conflict(&cx, &ids[..3], &ids[3..], &mut allowance),
            Some(vec![0, 1, 2, 4])
        );
        Ok(())
    }

    #[test]
    fn a_rejected_row_releases_its_leaf_slots() -> Result<(), Error> {
        let mut cx = Context::new();
        let opts = ParseOptions::width(Width::W64);
        let mut ids = Vec::new();
        // The distractor has a visible endpoint in the goal and enough
        // fresh factors to fill the leaf table. The other rows need x and w.
        for src in [
            "a==(k0*k1*k2+k3*k4*k5+k6*k7*k8+k9*k10*k11)+(k12*k13*k14+k15*k16*k17+k18*k19*k20+k21*k22*k23)",
            "a*x+u==p*p+u",
            "b*x+v==d*w+v",
            "e*w+h==q*q+h",
            "a*d*q*q!=b*e*p*p",
        ] {
            ids.push(cx.parse(src, &opts)?.index());
        }
        let mut allowance = Allowance::new(Budget::UNLIMITED);
        assert_eq!(
            conflict(&cx, &ids, &[], &mut allowance),
            Some(vec![1, 2, 3, 4])
        );
        Ok(())
    }
}
