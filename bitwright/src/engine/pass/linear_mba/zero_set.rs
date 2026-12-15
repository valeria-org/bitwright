//! Compare the zero sets of uniform linear MBAs without requiring equal word values.
//! Every accepted identity holds for arbitrary values of the cut atoms, including
//! correlated ones. Failure supplies no information about the original expressions.

use super::{
    Context, Counter, Fin, OpCode, Runner, Scratch, Stop, bit, bitwise, signature_words, walk,
};

/// The quick region walk allows five atoms. Keep the same bound on their union.
const MAX_AXES: usize = 5;
const MAX_ROWS: usize = 1 << MAX_AXES;

/// Remove the largest common power of two from a difference. All zero rows
/// give the always-true predicate, encoded by an effective width of zero.
fn normalize(f: &mut [u64], width: u32) -> u32 {
    let mask = u64::MAX >> (64 - width);
    let common = (f.iter().fold(0, |a, b| a | b) & mask).trailing_zeros();
    if common >= width {
        return 0;
    }
    for x in f {
        *x = (*x & mask) >> common;
    }
    width - common
}

/// For a normalized corner table f the negative of the word is
/// sum_j 2^j f[row_j] modulo 2^n. This includes constants since sum_j 2^j = -1.
/// If m is the least valuation of an even row, no odd row can occur before
/// position m in a solution: its first odd row would set an uncancellable bit.
/// Thus f[p]*g[r] - g[p]*f[r] need only vanish modulo 2^(n-m) on odd rows.
/// Exact agreement modulo 2^n on even rows makes m the same for g. Summing
/// the weighted differences on a solution of either side proves the other,
/// since both pivot values are odd units.
fn same_zero(f: &[u64], g: &[u64], n: u32) -> bool {
    if n == 0 {
        return true;
    }
    if f.iter().zip(g).any(|(x, y)| (x ^ y) & 1 != 0) {
        return false;
    }
    let Some(p) = f.iter().position(|x| x & 1 != 0) else {
        return false;
    };
    let m = f
        .iter()
        .filter(|x| *x & 1 == 0)
        .fold(n, |m, x| m.min(x.trailing_zeros()));
    f.iter().zip(g).all(|(&x, &y)| {
        let d = f[p].wrapping_mul(y).wrapping_sub(g[p].wrapping_mul(x));
        d.trailing_zeros() >= if x & 1 == 0 { n } else { n - m }
    })
}

/// Does f = 0 (mod 2^n) force g = 0 (mod 2^m)? The consequent only
/// observes the first m columns. If all even f rows vanish there, a
/// solution must use only those rows through column m-1. Odd rows of g
/// are then unconstrained. Otherwise apply the slope argument at the
/// shorter precision. Failure says nothing about correlated cut atoms.
fn implies_zero(f: &[u64], n: u32, g: &[u64], m: u32) -> bool {
    if m == 0 || f.iter().all(|x| x & 1 != 0) {
        return true;
    }
    if n < m {
        return false;
    }
    if f.iter().all(|x| x & 1 != 0 || x.trailing_zeros() >= m) {
        return f.iter().zip(g).all(|(&x, &y)| x & 1 != 0 || y == 0);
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

/// Read each operand in its own region, then align its local coordinates by
/// node identity before subtracting. A constant inside a nonuniform Boolean
/// term, a cast, or a nonlinear operation stays behind an opaque cut. The
/// quick walk declines a conflict between readings of the same node.
fn analyze(cx: &Context, s: &mut Scratch, id: u32, trial: &mut Trial) -> Option<Reduction> {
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
    if !(2..=64).contains(&w) {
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
            let mut visits = 0;
            let reg = walk::<true>(cx, word, s, &mut visits, false, false);
            trial.left += 161 - visits as u64;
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
    atoms.sort_by(|a, b| cx.order(*a, *b));
    let count = 1 << atoms.len();
    let mut rows = [[0u64; MAX_ROWS]; 2];
    for (i, (word, reg)) in regions.iter().enumerate() {
        let cost = ((reg.order.len() + reg.atoms.len()) << reg.atoms.len())
            + count * (reg.atoms.len() + 4);
        trial.reserve(cost as u64)?;
        let local = signature_words(cx, reg, *word, s)?;
        let mut positions = [0; MAX_AXES];
        for (&a, pos) in reg.atoms.iter().zip(&mut positions) {
            *pos = atoms.iter().position(|&b| a == b)?;
        }
        for (row, dst) in rows[i / 2][..count].iter_mut().enumerate() {
            let mut index = 0;
            for (j, &pos) in positions[..reg.atoms.len()].iter().enumerate() {
                index |= ((row >> pos) & 1) << j;
            }
            *dst = if i % 2 == 0 {
                local[index]
            } else {
                dst.wrapping_sub(local[index])
            };
        }
    }
    let [a, b] = &mut rows;
    let f = &mut a[..count];
    let n = normalize(f, w.into());
    if pair {
        let g = &mut b[..count];
        let m = normalize(g, w.into());
        if matches!(node.op, OpCode::Or | OpCode::And) {
            // !F | G proves true and F & !G proves false by the same
            // implication F => G. The two comparisons may be swapped.
            if cx.node(node.a).op == cx.node(node.b).op {
                return None;
            }
            trial.reserve(4 * count as u64)?;
            let disjunction = node.op == OpCode::Or;
            let forward = (cx.node(node.a).op == OpCode::Ne) == disjunction;
            let holds = if forward {
                implies_zero(f, n, g, m)
            } else {
                implies_zero(g, m, f, n)
            };
            return holds.then_some(Reduction::Constant(disjunction));
        }
        if m != n || !same_zero(f, g, n) {
            return None;
        }
        let same = cx.node(node.a).op == cx.node(node.b).op;
        return Some(Reduction::Constant(same == (node.op == OpCode::Eq)));
    }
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
    if !(2..=64).contains(&w) || w != cx.wid(b.a) {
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
    const LIMIT: u64 = 4096;
    let cap = (r.meter.left_in(|b| b.pass_work) / 8).min(LIMIT);
    let mut trial = Trial {
        left: cap,
        short: false,
    };
    let answer = analyze(cx, &mut r.linear_mba, id, &mut trial);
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
                let n = normalize(&mut f, w);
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
            assert!(analyze(&cx, &mut s, root, &mut trial).is_none(), "{text}");
        }
    }
}
