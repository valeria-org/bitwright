//! Compare the zero sets of uniform linear MBAs without requiring equal word values.
//! Every accepted identity holds for arbitrary values of the cut atoms, including
//! correlated ones. Failure supplies no information about the original expressions.

use super::{
    Context, Counter, Fin, OpCode, Region, Runner, Scratch, Stop, bit, bitwise, signature_wide,
    signature_words, walk,
};
use crate::facts::known::{bv_lshr, trailing_zeros};
use crate::{BinOp, BitVec};

const LIMIT: u64 = 4096;
/// The quick region walk allows five atoms. Keep the same bound on their union.
const MAX_AXES: usize = 5;
const MAX_ROWS: usize = 1 << MAX_AXES;

// Keep the narrow probe on borrowed u64 rows. A paired test at W65–128
// needs both limbs through normalization and the determinant test.
trait Word: Copy {
    fn is_zero(self) -> bool;
    fn odd(self) -> bool;
    fn trailing(self) -> u32;
    fn sub(self, other: Self) -> Self;
    fn mul(self, other: Self) -> Self;
    fn normalize(f: &mut [Self], width: u32) -> u32;
}

macro_rules! word {
    ($ty:ty) => {
        impl Word for $ty {
            fn is_zero(self) -> bool {
                self == 0
            }
            fn odd(self) -> bool {
                self & 1 != 0
            }
            fn trailing(self) -> u32 {
                self.trailing_zeros()
            }
            fn sub(self, other: Self) -> Self {
                self.wrapping_sub(other)
            }
            fn mul(self, other: Self) -> Self {
                self.wrapping_mul(other)
            }

            /// Strip the common power of two. Effective width zero means
            /// the difference vanishes at every corner.
            fn normalize(f: &mut [Self], width: u32) -> u32 {
                let mask = Self::MAX >> (Self::BITS - width);
                let common = (f.iter().fold(0, |a, b| a | b) & mask).trailing_zeros();
                if common >= width {
                    return 0;
                }
                for x in f {
                    *x = (*x & mask) >> common;
                }
                width - common
            }
        }
    };
}
word!(u64);
word!(u128);

impl Word for BitVec {
    fn odd(self) -> bool {
        self.bit(0) == Some(true)
    }
    fn is_zero(self) -> bool {
        BitVec::is_zero(&self)
    }
    fn trailing(self) -> u32 {
        trailing_zeros(&self)
    }
    fn sub(self, other: Self) -> Self {
        BitVec::bin_unchecked(BinOp::Sub, &self, &other)
    }
    fn mul(self, other: Self) -> Self {
        BitVec::bin_unchecked(BinOp::Mul, &self, &other)
    }
    fn normalize(f: &mut [Self], width: u32) -> u32 {
        let common = f.iter().map(trailing_zeros).min().unwrap_or(width);
        if common != 0 && common < width {
            for x in f {
                *x = bv_lshr(x, common);
            }
        }
        width - common
    }
}

/// For a normalized corner table f the negative of the word is
/// sum_j 2^j f[row_j] modulo 2^n. This includes constants since sum_j 2^j = -1.
/// If m is the least valuation of an even row, no odd row can occur before
/// position m in a solution: its first odd row would set an uncancellable bit.
/// Thus f[p]*g[r] - g[p]*f[r] need only vanish modulo 2^(n-m) on odd rows.
/// Exact agreement modulo 2^n on even rows makes m the same for g. Summing
/// the weighted differences on a solution of either side proves the other,
/// since both pivot values are odd units.
/// Wrapping products retain all required low bits, at every width.
fn same_zero<T: Word>(f: &[T], g: &[T], n: u32) -> bool {
    if n == 0 {
        return true;
    }
    if f.iter().zip(g).any(|(x, y)| x.odd() != y.odd()) {
        return false;
    }
    let Some(p) = f.iter().position(|x| x.odd()) else {
        return false;
    };
    let m = f
        .iter()
        .filter(|x| !x.odd())
        .fold(n, |m, x| m.min(x.trailing()));
    f.iter().zip(g).all(|(&x, &y)| {
        let d = f[p].mul(y).sub(g[p].mul(x));
        d.trailing() >= if x.odd() { n - m } else { n }
    })
}

/// Does f = 0 (mod 2^n) force g = 0 (mod 2^m)? The consequent only
/// observes the first m columns. If all even f rows vanish there, a
/// solution must use only those rows through column m-1. Odd rows of g
/// are then unconstrained. Otherwise apply the slope argument at the
/// shorter precision. Failure says nothing about correlated cut atoms.
///
/// With independent columns and n,m > 0 the condition is necessary too.
/// For any odd premise row p and even row e, use p in the columns given
/// by the mask f[e]/(f[p]-f[e]) mod 2^n, e elsewhere. This zeros f. For
/// m <= n it forces f[p]*g[e] == f[e]*g[p] mod 2^m. A least-valuation
/// even row then forces all odd rows to have the same slope to the
/// remaining precision. If m > n, freely changing column n forces all g
/// rows to have equal parity, hence all odd by normalization.
fn implies_zero<T: Word>(f: &[T], n: u32, g: &[T], m: u32) -> bool {
    if m == 0 || f.iter().all(|x| x.odd()) {
        return true;
    }
    if n < m {
        return false;
    }
    if f.iter().all(|x| x.odd() || x.trailing() >= m) {
        return f.iter().zip(g).all(|(&x, &y)| x.odd() || y.is_zero());
    }
    same_zero(f, g, m)
}

/// If all even rows equal e and odd rows match p modulo 2^(n-v2(e)),
/// the same argument lets us replace every odd row by p. For the Boolean
/// word B marking odd rows, this gives -e + (p-e)*B == 0.
fn project(f: &[u64], n: u32) -> Option<(u8, u64)> {
    let e = *f.iter().find(|x| *x & 1 == 0)?;
    let p = *f.iter().find(|x| *x & 1 != 0)?;
    let precision = n.saturating_sub(e.trailing_zeros());
    for &x in f {
        let valid = if x & 1 == 0 {
            x == e
        } else {
            (x ^ p).trailing_zeros() >= precision
        };
        if !valid {
            return None;
        }
    }
    let value = crate::value::narrow::solve_mul_mod_u64(p.wrapping_sub(e), e, n as u16)?;
    let table = (0..8).fold(0, |tt, i| tt | ((f[i % f.len()] as u8 & 1) << i));
    Some((table, value))
}

enum Reduction {
    Constant(bool),
    Variable,
    Gate {
        atoms: Vec<u32>,
        table: u8,
        bits: u16,
        value: u64,
    },
}

/// A budget-dependent miss must not be cached as a normal form. Distinguish
/// it from hitting this algorithm's own fixed bound on every call.
struct Trial {
    left: u64,
    short: bool,
}

impl Trial {
    fn reserve(&mut self, work: u64) -> Option<()> {
        self.short = self.left < work;
        self.left = self.left.checked_sub(work)?;
        Some(())
    }
}

/// Charge the local signatures and align the cut atoms once per operand.
/// The callback borrows the narrow signature directly from scratch.
fn visit_regions(
    trial: &mut Trial,
    regions: &[(u32, Region)],
    atoms: &[u32],
    mut read: impl FnMut(&mut Trial, usize, u32, &Region, &[usize]) -> Option<()>,
) -> Option<()> {
    for (i, (word, reg)) in regions.iter().enumerate() {
        let cost = ((reg.order.len() + reg.atoms.len()) << reg.atoms.len())
            + (1 << atoms.len()) * (reg.atoms.len() + 4);
        trial.reserve(cost as u64)?;
        let mut positions = [0; MAX_AXES];
        for (&a, pos) in reg.atoms.iter().zip(&mut positions) {
            *pos = atoms.iter().position(|&b| a == b)?;
        }
        read(trial, i, *word, reg, &positions[..reg.atoms.len()])?;
    }
    Some(())
}

/// Reindex a local signature by the joint ordering of cut atoms.
fn align<T: Word>(dst: &mut [T], local: &[T], positions: &[usize], first: bool) {
    for (row, dst) in dst.iter_mut().enumerate() {
        let mut index = 0;
        for (j, &pos) in positions.iter().enumerate() {
            index |= ((row >> pos) & 1) << j;
        }
        *dst = if first {
            local[index]
        } else {
            dst.sub(local[index])
        };
    }
}

fn compare<T: Word>(
    cx: &Context,
    id: u32,
    trial: &mut Trial,
    rows: [&mut [T]; 2],
    w: u32,
    direct: bool,
) -> Option<Reduction> {
    let node = cx.node(id);
    let [f, g] = rows;
    let n = T::normalize(f, w);
    let m = T::normalize(g, w);
    if matches!(node.op, OpCode::Or | OpCode::And) {
        // !F | G proves true and F & !G proves false by the same
        // implication F => G. The two comparisons may be swapped.
        if cx.node(node.a).op == cx.node(node.b).op {
            return None;
        }
        trial.reserve(4 * f.len() as u64)?;
        let disjunction = node.op == OpCode::Or;
        let forward = (cx.node(node.a).op == OpCode::Ne) == disjunction;
        let holds = if forward {
            implies_zero(f, n, g, m)
        } else {
            implies_zero(g, m, f, n)
        };
        return if holds {
            Some(Reduction::Constant(disjunction))
        } else if direct && n != 0 && m != 0 {
            // The two-row argument gives a counterexample for independent
            // symbols. An odd premise row everywhere gives the other truth
            // value. This skips a redundant trial without publishing a model.
            Some(Reduction::Variable)
        } else {
            None
        };
    }
    if m != n || !same_zero(f, g, n) {
        return None;
    }
    let same = cx.node(node.a).op == cx.node(node.b).op;
    Some(Reduction::Constant(same == (node.op == OpCode::Eq)))
}

/// Keep the large row buffers and wide arithmetic out of native stack frames.
/// The quick walk uses uniform, equally wide words. Every corner is evaluated
/// at the original width, including constant shift counts.
#[inline(never)]
fn large_pair(
    cx: &Context,
    id: u32,
    trial: &mut Trial,
    regions: &[(u32, Region)],
    atoms: &[u32],
    direct: bool,
) -> Option<Reduction> {
    let width = cx.width_of(regions[0].0);
    let limbs = usize::from(width.bits().div_ceil(64));
    let count = 1 << atoms.len();
    // Additional limb products beyond the two native limbs, twice per row
    // for the determinant. The existing per-trial cap still applies.
    trial.reserve((2 * count * (limbs * limbs - 4)) as u64)?;
    let mut rows = vec![BitVec::zero(width); 2 * count];
    visit_regions(trial, regions, atoms, |trial, i, word, reg, positions| {
        let local = 1 << reg.atoms.len();
        let nodes = reg.order.len() + reg.atoms.len();
        let extra = (limbs - 2) * (nodes * local + count);
        trial.reserve((limbs * (nodes + local) + extra) as u64)?;
        let sig = signature_wide(cx, reg, word);
        if sig.len() != local {
            return None;
        }
        let start = (i / 2) * count;
        align(&mut rows[start..start + count], &sig, positions, i % 2 == 0);
        Some(())
    })?;
    let (a, b) = rows.split_at_mut(count);
    compare(cx, id, trial, [a, b], width.bits().into(), direct)
}

/// Read each operand in its own region, then align its local coordinates by
/// node identity before subtracting. A constant inside a nonuniform Boolean
/// term, a cast, or a nonlinear operation stays behind an opaque cut. The
/// quick walk declines a conflict between readings of the same node.
fn analyze(
    cx: &Context,
    s: &mut Scratch,
    id: u32,
    trial: &mut Trial,
    direct: bool,
) -> Option<Reduction> {
    let node = cx.node(id);
    let pair = cx.wid(node.a) == 1;
    let predicates = [if pair { node.a } else { id }, node.b];
    let predicates = &predicates[..if pair { 2 } else { 1 }];
    if !predicates
        .iter()
        .all(|&id| matches!(cx.node(id).op, OpCode::Eq | OpCode::Ne))
    {
        return None;
    }
    let w = cx.wid(cx.node(predicates[0]).a);
    // A paired proof returns a Boolean constant. Standalone projection
    // still uses the one-word modular solver and gate builder.
    if w < 2 || !pair && w > 64 {
        return None;
    }
    let mut regions = Vec::with_capacity(2 * predicates.len());
    let mut atoms = Vec::new();
    let max_axes = if pair { MAX_AXES } else { 3 };
    for &cmp in predicates {
        let test = cx.node(cmp);
        if cx.wid(test.a) != w {
            return None;
        }
        for word in [test.a, test.b] {
            // The quick walk stops at its 161st distinct node.
            trial.reserve(161)?;
            s.forced.begin(cx.len());
            let mut unused = 161;
            let charge = || {
                unused -= 1;
                Ok(())
            };
            let reg = walk::<true>(cx, word, s, charge, false, false);
            trial.left += unused;
            let reg = reg.ok()?;
            for &a in &reg.atoms {
                if !atoms.contains(&a) {
                    atoms.push(a);
                }
            }
            if atoms.len() > max_axes {
                return None;
            }
            regions.push((word, reg));
        }
    }
    if atoms.is_empty() || !regions.iter().any(|(_, reg)| reg.mixed) {
        return None;
    }
    // Only the prover's direct trial can skip a later round on a miss.
    // Leave correlated cuts and known-bit simplifications to that round.
    if direct
        && atoms
            .iter()
            .any(|&a| cx.node(a).op != OpCode::Sym || cx.declared_at(a).is_some())
    {
        return None;
    }
    atoms.sort_by(|a, b| cx.order(*a, *b));
    if w > 128 {
        return large_pair(cx, id, trial, &regions, &atoms, direct);
    }
    let count = 1 << atoms.len();
    if w > 64 {
        let mut rows = [[0u128; MAX_ROWS]; 2];
        visit_regions(trial, &regions, &atoms, |trial, i, word, reg, positions| {
            // The quick walk admits uniform Boolean operations and linear
            // terms only. Casts, variable shifts and nonlinear products are
            // opaque. signature_wide keeps both limbs of constant shift counts,
            // so oversized shifts still give zero.
            let local_count = 1 << reg.atoms.len();
            // Charge the general evaluator's row allocations and two-limb
            // copy before invoking it, within the same cap as W64.
            let nodes = reg.order.len() + reg.atoms.len();
            trial.reserve(2 * (nodes + local_count) as u64)?;
            let sig = signature_wide(cx, reg, word);
            if sig.len() != local_count {
                return None;
            }
            let mut local = [0u128; MAX_ROWS];
            for (dst, x) in local.iter_mut().zip(sig) {
                *dst = x.to_u128()?;
            }
            align(
                &mut rows[i / 2][..count],
                &local[..local_count],
                positions,
                i % 2 == 0,
            );
            Some(())
        })?;
        let [f, g] = &mut rows;
        let (f, g) = (&mut f[..count], &mut g[..count]);
        return compare(cx, id, trial, [f, g], w.into(), direct);
    }
    let mut rows = [[0u64; MAX_ROWS]; 2];
    visit_regions(trial, &regions, &atoms, |_, i, word, reg, positions| {
        let local = signature_words(cx, reg, word, s)?;
        align(&mut rows[i / 2][..count], local, positions, i % 2 == 0);
        Some(())
    })?;
    let [a, b] = &mut rows;
    let f = &mut a[..count];
    if pair {
        return compare(cx, id, trial, [f, &mut b[..count]], w.into(), false);
    }
    let n = u64::normalize(f, w.into());
    if n == 0 || f.iter().all(|x| x & 1 != 0) {
        return Some(Reduction::Constant((n == 0) == (node.op == OpCode::Eq)));
    }
    let (table, value) = project(f, n)?;
    Some(Reduction::Gate {
        atoms,
        table,
        bits: n as u16,
        value,
    })
}

fn scaled_bitwise(ops: u128) -> bool {
    ops & (bit(OpCode::Mul) | bit(OpCode::Shl)) != 0
        && ops & (bit(OpCode::And) | bit(OpCode::Or) | bit(OpCode::Xor)) != 0
}

/// Cheap admission test shared with the proof trial. Look below the Boolean
/// connective, which would otherwise count as the required bitwise operation.
pub(crate) fn directed_zero_pair(cx: &Context, id: u32) -> bool {
    let node = cx.node(id);
    let (a, b) = (cx.node(node.a), cx.node(node.b));
    if !matches!(
        (a.op, b.op),
        (OpCode::Eq, OpCode::Ne) | (OpCode::Ne, OpCode::Eq)
    ) {
        return false;
    }
    let w = cx.wid(a.a);
    if w < 2 || w != cx.wid(b.a) {
        return false;
    }
    // Both sides contribute with opposite signs, even if the input has
    // no explicit subtraction (for example 5*(x^y) == 6*z).
    let ops = cx.meta[node.a as usize].ops | cx.meta[node.b as usize].ops;
    scaled_bitwise(ops)
        && (ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0
            || [a, b].iter().any(|cmp| {
                cx.node(cmp.a).op != OpCode::Const && cx.node(cmp.b).op != OpCode::Const
            }))
}

/// Try the raw uniform relation before scheduling a whole simplifier round.
/// A miss on correlated or unrecognized inputs still needs the ordinary trial.
#[cfg(feature = "prove")]
pub(crate) fn try_wide_pair(
    cx: &Context,
    id: u32,
    meter: &mut crate::engine::budget::Meter<'_>,
) -> std::ops::ControlFlow<Option<bool>> {
    use std::ops::ControlFlow::{Break, Continue};
    let node = cx.node(id);
    // Opposite equality polarities at one common width. Narrow comparisons
    // can still benefit from projecting individual predicates in the engine.
    if !matches!(node.op, OpCode::Or | OpCode::And)
        || !directed_zero_pair(cx, id)
        || cx.wid(cx.node(node.a).a) <= 64
        || meter.left_in(|b| b.pass_work) / 8 < LIMIT
        || meter.left_in(|b| b.rewrites) == 0
    {
        return Continue(());
    }
    if meter.visit().is_err() || meter.charge(Counter::Candidates, 1).is_err() {
        return Break(None);
    }
    let mut trial = Trial {
        left: LIMIT,
        short: false,
    };
    let answer = analyze(cx, &mut Scratch::default(), id, &mut trial, true);
    if meter.charge(Counter::PassWork, LIMIT - trial.left).is_err()
        || matches!(answer, Some(Reduction::Constant(_)))
            && meter.charge(Counter::Rewrites, 1).is_err()
        || meter.deadline_now().is_err()
    {
        return Break(None);
    }
    match answer {
        Some(Reduction::Constant(value)) => Break(Some(value)),
        Some(Reduction::Variable) => Break(None),
        _ => Continue(()),
    }
}

/// Compare zero sets, or project a single predicate to a Boolean gate.
pub(in crate::engine::pass) fn reduce_predicate(
    r: &mut Runner<'_, '_>,
    cx: &mut Context,
    id: u32,
    fin: &mut Fin,
) -> Result<Option<(u32, Vec<u32>)>, Stop> {
    let eligible = match cx.node(id).op {
        OpCode::And | OpCode::Or => directed_zero_pair(cx, id),
        _ => {
            let ops = cx.meta[id as usize].ops;
            ops & (bit(OpCode::Add) | bit(OpCode::Sub)) != 0 && scaled_bitwise(ops)
        }
    };
    if !eligible {
        return Ok(None);
    }
    // Keep at least seven eighths of the remaining budget for the normal
    // comparison logic, including on inputs this probe cannot simplify.
    let cap = (r.meter.left_in(|b| b.pass_work) / 8).min(LIMIT);
    let mut trial = Trial {
        left: cap,
        short: false,
    };
    let answer = analyze(cx, &mut r.linear_mba, id, &mut trial, false);
    r.meter.charge(Counter::PassWork, cap - trial.left)?;
    if trial.short && cap < LIMIT {
        *fin = fin.and(Fin::PROVISIONAL);
    }
    match answer {
        Some(Reduction::Constant(value))
            if r.hooks.is_none_or(|h| h.fold_known(cx, cx.handle(id))) =>
        {
            let e = r.build(cx, |cx| cx.mk_const_u64(1, u64::from(value)))?;
            Ok(Some((e, Vec::new())))
        }
        Some(Reduction::Gate {
            atoms,
            table,
            bits,
            value,
        }) => {
            let Some(cmp) = cx.node(id).op.as_cmp() else {
                return Ok(None);
            };
            let mut word = bitwise::emit(r, cx, table, &atoms)?;
            if bits < cx.wid(word) {
                word = r.build(cx, |cx| cx.c_extract(word, 0, bits))?;
            }
            let target = r.build(cx, |cx| cx.mk_const_u64(bits, value))?;
            let result = r.build(cx, |cx| cx.c_cmp(cmp, word, target))?;
            Ok(Some((result, atoms)))
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::{Engine, Phase, Strategy};
    use crate::{ParseOptions, Width};

    // Direct evaluation of every sequence of rows, independent of the slope
    // test, row alignment and modular inverse used by the implementation.
    #[test]
    fn small_signatures_agree_with_every_assignment() {
        for w in 1..=3u32 {
            let mask = (1u64 << w) - 1;
            let mut cases = Vec::new();
            for packed in 0..1u64 << (4 * w) {
                let raw: [u64; 4] = core::array::from_fn(|i| (packed >> (i as u32 * w)) & mask);
                let mut f = raw;
                let n = u64::normalize(&mut f, w);
                let projection = if n == 0 { None } else { project(&f, n) };
                let mut truth = 0u64;
                for input in 0..1usize << (2 * w) {
                    let row = |j| (input >> (2 * j)) & 3usize;
                    let sum: u64 = (0..w).map(|j| raw[row(j)] << j).sum();
                    let accepted = sum & mask == 0;
                    truth |= u64::from(accepted) << input;
                    if let Some((gate, target)) = projection {
                        let value: u64 = (0..n).map(|j| u64::from(gate >> row(j) & 1) << j).sum();
                        assert_eq!(accepted, value == target, "{raw:?} at {input}");
                    }
                }
                if w <= 2 {
                    cases.push((f, n, truth));
                }
            }
            for &(f, n, a) in &cases {
                for &(g, m, b) in &cases {
                    assert_eq!(
                        implies_zero(&f, n, &g, m),
                        a & !b == 0,
                        "{f:?} at {n} implies {g:?} at {m}"
                    );
                    if n == m {
                        assert_eq!(same_zero(&f, &g, n), a == b, "{f:?} vs {g:?} at {n}");
                    }
                }
            }
        }
    }

    #[cfg(feature = "prove")]
    #[test]
    fn direct_trial_distinguishes_mixed_tables_from_fallbacks() {
        use crate::engine::{Budget, budget::Meter};
        use std::ops::ControlFlow::{Break, Continue};

        let mut cx = Context::new();
        let wide = Width::new(127).unwrap();
        let parse = |cx: &mut Context, width, text: &str| {
            cx.parse(text, &ParseOptions::width(width)).unwrap().index()
        };
        let check = |cx: &Context, id, budget| try_wide_pair(cx, id, &mut Meter::new(budget, None));
        let full = Budget::fuel(2048);
        let src = "let d=x^y; (5*d+(3*z<<63)!=0) | ((15*d+(9*z<<63)+((d&a)<<63))<<1==0)";
        let good = parse(&mut cx, wide, src);
        assert_eq!(check(&cx, good, full), Break(Some(true)));
        let dual = parse(
            &mut cx,
            wide,
            "let d=x^y; (5*d+(3*z<<63)==0) & ((15*d+(9*z<<63)+((d&a)<<63))<<1!=0)",
        );
        assert_eq!(check(&cx, dual, full), Break(Some(false)));
        let early = parse(&mut cx, wide, &src.replace("d&a)<<63", "d&a)<<62"));
        assert_eq!(check(&cx, early, full), Break(None));
        for text in [
            src.replace("x^y", "(x*y)^y"),
            src.replace("!=0", "==0"),
            src.replace(" | ", " ^ "),
            "(5*(x^y)+z!=0) | (trunc<65>(x+y)==0)".to_owned(),
        ] {
            let id = parse(&mut cx, wide, &text);
            assert_eq!(check(&cx, id, full), Continue(()), "{text}");
        }
        for width in [Width::W32, Width::W64] {
            let mut other = Context::new();
            let id = parse(&mut other, width, src);
            assert_eq!(check(&other, id, full), Continue(()));
        }
        assert_eq!(check(&cx, good, full.with_rewrites(0)), Continue(()));
        assert_eq!(check(&cx, good, full.with_pass_work(1)), Continue(()));
        let x = cx.symbol("x", wide).unwrap();
        cx.declare_known(x, crate::KnownBits::constant(&crate::BitVec::zero(wide)))
            .unwrap();
        assert_eq!(check(&cx, good, full), Continue(()));
    }

    #[cfg(feature = "prove")]
    #[test]
    fn large_pairs_use_every_limb_and_respect_the_existing_cap() {
        use crate::engine::{Budget, budget::Meter};
        use std::ops::ControlFlow::{Break, Continue};
        let check = |cx: &Context, id| {
            let mut meter = Meter::new(Budget::fuel(2048), None);
            let result = try_wide_pair(cx, id, &mut meter);
            assert!(meter.spent.pass_work <= LIMIT);
            result
        };
        for bits in [129, 193, 257, 512] {
            let mut cx = Context::new();
            let opts = ParseOptions::width(Width::new(bits).unwrap());
            // If d is nonzero its first set bit survives the perturbation.
            let good = cx
                .parse("let d=x^y; (5*d!=0) | (15*d+((d&a)<<1)==0)", &opts)
                .unwrap();
            assert_eq!(check(&cx, good.index()), Break(Some(true)));
            // At x=y=0, a=1, only the top bit distinguishes these equations.
            let bad = cx
                .parse(
                    &format!("let d=x^y; (5*d!=0) | (15*d+(a<<{})==0)", bits - 1),
                    &opts,
                )
                .unwrap();
            assert_eq!(check(&cx, bad.index()), Break(None));
            // Truncating the shift count to two limbs would erase the distinction.
            let shift = cx.parse("let d=x^y; (5*d!=0) | (15*d+(a<<340282366920938463463374607431768211457)==(a<<1))", &opts).unwrap();
            assert_eq!(check(&cx, shift.index()), Break(None));
        }
        let mut cx = Context::new();
        let dense = cx
            .parse(
                "let d=x^y^z^t; (5*d!=0) | (15*d+((d&a)<<1)==0)",
                &ParseOptions::width(Width::W512),
            )
            .unwrap();
        assert_eq!(check(&cx, dense.index()), Continue(()));
    }

    #[test]
    fn weighted_and_translated_predicates() {
        for strategy in [
            Strategy::new("zero", vec![Phase::Compares]),
            Strategy::standard(),
        ] {
            let eng = Engine::builder()
                .builtin()
                .strategy(strategy)
                .build()
                .unwrap();
            for (w, input, target) in [
                (8, "p*3 + q*11 - (p&q)*14 == 32", "(p^q) == 96"),
                (8, "(p^q) + 2*(p&q) == p+q", "1:1"),
                (8, "(p^q) + 2*(p&q) == p+q+1", "0:1"),
                (8, "p*6 + q*22 - (p&q)*28 != 32", "trunc<7>(p^q) != 48:7"),
                (8, "(p&~q)*3 + (q&~p)*11 == 32", "(p^q) == 96"),
                (8, "(x+4*y == 12) == (x+4*y+64*(x&z) == 12)", "1:1"),
                (8, "(x+4*y == 12) == (x+4*y+64*(x&z) != 12)", "0:1"),
                (8, "(x+4*y == 12) ^ (x+4*y+64*(x&z) == 12)", "0:1"),
                (
                    64,
                    "(x+4*y == 0) != (x+4*y+4611686018427387904*(x&z) == 0)",
                    "0:1",
                ),
                (64, "3*p + 11*q == (p&q)*14", "(p^q) == 0"),
                (
                    64,
                    "(5*(x^y) != 6442450944*z) | (30*(x^y) == 38654705664*z)",
                    "1:1",
                ),
            ] {
                let mut cx = Context::new();
                let opts = ParseOptions::width(Width::new(w).unwrap());
                let e = cx.parse(input, &opts).unwrap();
                let expected = cx.parse(target, &opts).unwrap();
                let actual = eng.simplify(&mut cx, e).unwrap().expr;
                let expected = eng.simplify(&mut cx, expected).unwrap().expr;
                assert_eq!(
                    actual,
                    expected,
                    "{input} -> {}, expected {}",
                    cx.display(actual),
                    cx.display(expected)
                );
            }
        }
    }

    #[test]
    fn nonmatches_and_limits_are_inconclusive() {
        let mut s = Scratch::default();
        for (w, text, fuel) in [
            (8, "3*p + 11*q - (p&q)*14 == 16", 4096),
            (8, "2*p + 6*q - (p&q)*8 == 4", 4096),
            (8, "(x+4*y == 0) == (2*x+8*y+128*(x&z) == 0)", 4096),
            (8, "(x+4*y == 0) == (x+4*y+64*(x&z&a&b&c) == 0)", 4096),
            (8, "(x+4*y == 12) == (x+4*y+32*(x&z) == 12)", 4096),
            (8, "(x+4*y == 10) == (x+4*y+64*(x&z) == 10)", 4096),
            (8, "(x+4*y+64*(x&z) == 0) == (x+4*y+64*(z&1) == 0)", 4096),
            (8, "(x+4*y == 0) == (x+4*y+64*(x&z) == 0)", 160),
            (8, "3*p + 11*q - (p&q)*14 == 32", 0),
            (65, "3*p + 11*q - (p&q)*14 == 0", 4096),
        ] {
            let mut cx = Context::new();
            let root = cx
                .parse(text, &ParseOptions::width(Width::new(w).unwrap()))
                .unwrap()
                .index();
            let mut trial = Trial {
                left: fuel,
                short: false,
            };
            assert!(
                analyze(&cx, &mut s, root, &mut trial, false).is_none(),
                "{text}"
            );
        }
    }
}
