//! Byte lanes: a word computed lane by lane from one base word, each byte of it a function of
//! the same byte of the base alone, of the form `((b ^ a) + c) ^ d` (a byte add between xor
//! keys, the add an obfuscator spells differently in every lane).
//!
//! The lanes are read off by evaluating the word on bases whose bytes are all equal (one
//! evaluation gives every lane's value at that byte), checked on random bases, and solved for
//! `(a, c, d)` lane by lane. The packed adder `((z & 0x7f…) + C) ^ (z & 0x80…) ^ D` with
//! `z = base ^ A` replaces the word once the circuit prover proves the two equal. A key that
//! depends on one bit (`select(c, A1, A0)`) is read with the bit at each value.

use super::{Fin, PassKind, Runner, Step, Stop, finish, worth_building};
use crate::BitVec;
use crate::engine::Exhausted;
use crate::engine::budget::Counter;
use crate::engine::dispatch::bit;
use crate::engine::oracle::{EqualityCaps, EqualityVerdict};
use crate::expr::{Context, OpCode};
use crate::hash::IdMap;
use crate::ops::BinOp;

/// The most nodes below a word that are evaluated.
const MAX_REGION: usize = 512;
/// The fewest: a smaller word is no lane adder written out.
const MIN_REGION: usize = 12;
/// The random bases the lanes are checked on, after the equal-byte ones they are read from.
const PROBES: usize = 16;
/// The bases tried, and the bits tried with each.
const MAX_BASES: usize = 8;
const MAX_CONDS: usize = 16;
/// The prover's caps: what an adder already written in a few dozen nodes proves within.
const MAX_PROOF_NODES: usize = 1 << 15;
const MAX_PROPAGATIONS: u64 = 1 << 18;

/// One lane: `((b ^ a) + c) ^ d` (`c < 0x80`, its top bit moved into `d`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Lane {
    a: u8,
    c: u8,
    d: u8,
}

impl Lane {
    fn at(self, b: u8) -> u8 {
        (b ^ self.a).wrapping_add(self.c) ^ self.d
    }
}

/// The lane whose table `f` is, with `a < 0x80` (its top bit moves into `d`) and `c < 0x80`
/// (likewise: adding `0x80` flips the top bit).
fn solve(f: &[u8; 256]) -> Option<Lane> {
    // Every such lane is a permutation of the bytes.
    let mut hit = [false; 256];
    for &v in f {
        if std::mem::replace(&mut hit[usize::from(v)], true) {
            return None;
        }
    }
    // The low bit is `b0 ^ a0 ^ c0 ^ d0` whatever the carries: a lane where it is not is none.
    let low = f[0] & 1;
    if (0..=255u8).any(|b| f[usize::from(b)] & 1 != (b & 1) ^ low) {
        return None;
    }
    for a in 0..0x80u8 {
        for c in 0..0x80u8 {
            let d = f[0] ^ a.wrapping_add(c);
            let lane = Lane { a, c, d };
            if [1u8, 2, 4, 8, 16, 32, 64, 0x80, 0x7f, 0xff]
                .iter()
                .all(|&b| lane.at(b) == f[usize::from(b)])
                && (0..=255u8).all(|b| lane.at(b) == f[usize::from(b)])
            {
                return Some(lane);
            }
        }
    }
    None
}

/// The key `a` (any byte) with which `f` is `((b ^ a) + c) ^ d` for the given `c` and `d`.
fn key_for(f: &[u8; 256], c: u8, d: u8) -> Option<u8> {
    (0..=255u8).find(|&a| {
        let lane = Lane { a, c, d };
        (0..=255u8).all(|b| lane.at(b) == f[usize::from(b)])
    })
}

/// The nodes `n` is computed from above `cuts`, operands first; `None` when a symbol (or
/// anything not evaluated) is reached other than through a cut, or past [`MAX_REGION`].
fn region(cx: &Context, n: u32, cuts: &[u32]) -> Option<Vec<u32>> {
    let mut order = Vec::new();
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![(n, false)];
    while let Some((i, done)) = stack.pop() {
        if done {
            order.push(i);
            continue;
        }
        if seen.insert(i, ()).is_some() {
            continue;
        }
        if seen.len() > MAX_REGION {
            return None;
        }
        if cuts.contains(&i) {
            order.push(i);
            continue;
        }
        let nd = cx.node(i);
        if nd.op == OpCode::Sym || cx.is_opaque_call(i) || nd.op.is_arr() || nd.op.is_array_sort() {
            return None;
        }
        stack.push((i, true));
        for c in nd.children() {
            if !seen.contains_key(&c) {
                stack.push((c, false));
            }
        }
    }
    Some(order)
}

/// The base word and the bit a key may depend on: every symbol below `n` is read through
/// them. The base is a symbol of `n`'s width or an xor of two words; the bit, a 1-bit node
/// over a symbol (`extract<i, 1>(v)`, a comparison of it with a constant).
fn cuts(cx: &Context, n: u32) -> Option<(u32, Option<u32>, Vec<u32>)> {
    let w = cx.wid(n);
    let mut all = Vec::new();
    let mut syms = 0usize;
    let mut seen: IdMap<u32, ()> = IdMap::default();
    let mut stack = vec![n];
    while let Some(i) = stack.pop() {
        if seen.insert(i, ()).is_some() {
            continue;
        }
        let nd = cx.node(i);
        // Lanes of words up to 64 bits, from at most a word and a bit's source.
        if seen.len() > MAX_REGION || nd.width > 64 {
            return None;
        }
        if nd.op == OpCode::Sym {
            syms += 1;
            if syms > 3 {
                return None;
            }
        }
        all.push(i);
        stack.extend(nd.children());
    }
    let mut bases: Vec<u32> = all
        .iter()
        .copied()
        .filter(|&u| u != n && cx.wid(u) == w && cx.node(u).op == OpCode::Sym)
        .collect();
    bases.extend(all.iter().copied().filter(|&u| {
        let nd = cx.node(u);
        u != n && nd.width == w && nd.op == OpCode::Xor && !cx.is_const(nd.a) && !cx.is_const(nd.b)
    }));
    bases.truncate(MAX_BASES);
    let over_sym = |u: u32| cx.node(u).children().any(|c| cx.node(c).op == OpCode::Sym);
    let conds: Vec<u32> = all
        .iter()
        .copied()
        .filter(|&u| u != n && cx.wid(u) == 1 && !cx.is_const(u) && over_sym(u))
        .take(MAX_CONDS)
        .collect();
    for &b in &bases {
        if let Some(order) = region(cx, n, &[b]) {
            return Some((b, None, order));
        }
    }
    for &b in &bases {
        for &c in &conds {
            if let Some(order) = region(cx, n, &[b, c]) {
                return Some((b, Some(c), order));
            }
        }
    }
    None
}

/// The value of `n` with the base `x` and the bit `cv`.
fn eval(
    cx: &Context,
    order: &[u32],
    at: &IdMap<u32, usize>,
    base: u32,
    cond: Option<u32>,
    x: u64,
    cv: bool,
) -> Result<u64, Stop> {
    let mut vals: Vec<BitVec> = Vec::with_capacity(order.len());
    for &i in order {
        let v = if i == base {
            BitVec::wrapping_from_u64(cx.width_of(i), x)
        } else if Some(i) == cond {
            BitVec::wrapping_from_u64(cx.width_of(i), u64::from(cv))
        } else {
            cx.eval_node(i, |j| vals[at[&j]], |_, _| None)
                .map_err(Stop::Error)?
        };
        vals.push(v);
    }
    Ok(vals.last().and_then(|v| v.to_u64()).unwrap_or(0))
}

fn splitmix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The lanes of `n` under the bit value `cv`: `None` unless every byte of it is a function of
/// the same byte of the base alone, of the lane form.
#[allow(clippy::too_many_arguments)]
fn lanes(
    r: &mut Runner<'_, '_>,
    cx: &Context,
    n: u32,
    order: &[u32],
    at: &IdMap<u32, usize>,
    base: u32,
    cond: Option<u32>,
    cv: bool,
) -> Result<Option<Vec<[u8; 256]>>, Stop> {
    let w = u32::from(cx.wid(n));
    let nl = (w / 8) as usize;
    let mask = u64::MAX >> (64 - w);
    let rep = 0x0101_0101_0101_0101u64 & mask;
    // A quick look first: a byte of the base changed changes that byte of the word alone.
    let seed = cx.meta[n as usize].shash;
    r.meter.charge(Counter::PassWork, 8 * order.len() as u64)?;
    for k in 0..4u64 {
        let x = splitmix(seed ^ k) & mask;
        let lane = (k as usize) % nl;
        let y = x ^ (0x5a << (8 * lane));
        let fx = eval(cx, order, at, base, cond, x, cv)?;
        let d = fx ^ eval(cx, order, at, base, cond, y, cv)?;
        if d & !(0xff << (8 * lane)) != 0 {
            return Ok(None);
        }
        // Each lane's low bit is the base byte's, under a constant: flipping every byte's low
        // bit flips every lane's.
        if k < 2 && (fx ^ eval(cx, order, at, base, cond, x ^ rep, cv)?) & rep != rep {
            return Ok(None);
        }
    }
    r.meter.charge(
        Counter::PassWork,
        (256 + PROBES as u64) * order.len() as u64,
    )?;
    let mut tables = vec![[0u8; 256]; nl];
    for b in 0..256u64 {
        let v = eval(cx, order, at, base, cond, b * rep, cv)?;
        for (i, t) in tables.iter_mut().enumerate() {
            t[b as usize] = (v >> (8 * i)) as u8;
        }
    }
    for k in 0..PROBES as u64 {
        let x = splitmix(seed.wrapping_add(k).wrapping_mul(0x2545_f491_4f6c_dd1d)) & mask;
        let v = eval(cx, order, at, base, cond, x, cv)?;
        let want = tables.iter().enumerate().fold(0u64, |acc, (i, t)| {
            acc | (u64::from(t[((x >> (8 * i)) & 0xff) as usize]) << (8 * i))
        });
        if v != want {
            return Ok(None);
        }
    }
    Ok(Some(tables))
}

/// The key per lane (one for each value of the bit), the adds and the output key.
struct Adder {
    keys: (u64, u64),
    adds: u64,
    out: u64,
}

fn fit(on: &[[u8; 256]], off: Option<&[[u8; 256]]>) -> Option<Adder> {
    let mut adder = Adder {
        keys: (0, 0),
        adds: 0,
        out: 0,
    };
    for (i, f1) in on.iter().enumerate() {
        let l1 = solve(f1)?;
        let a0 = match off {
            None => l1.a,
            Some(off) => key_for(&off[i], l1.c, l1.d)?,
        };
        adder.keys.0 |= u64::from(l1.a) << (8 * i);
        adder.keys.1 |= u64::from(a0) << (8 * i);
        adder.adds |= u64::from(l1.c) << (8 * i);
        adder.out |= u64::from(l1.d) << (8 * i);
    }
    Some(adder)
}

/// The lane step at `n` (see the module).
pub(super) fn step(r: &mut Runner<'_, '_>, cx: &mut Context, n: u32) -> Result<Option<Step>, Stop> {
    let w = cx.wid(n);
    if !matches!(w, 16 | 32 | 64) {
        return Ok(None);
    }
    let node = cx.node(n);
    if !matches!(
        node.op,
        OpCode::Add | OpCode::Sub | OpCode::Xor | OpCode::Or | OpCode::And
    ) {
        return Ok(None);
    }
    let meta = cx.meta[n as usize];
    if meta.ops & (bit(OpCode::Add) | bit(OpCode::Sub)) == 0
        || meta.ops & bit(OpCode::And) == 0
        || (meta.tree as usize) < MIN_REGION
        || (meta.tree as usize) > 16 * MAX_REGION
    {
        return Ok(None);
    }
    if r.bitwise.lanes_tried.insert(n, ()).is_some() {
        return Ok(None);
    }
    let Some((base, cond, order)) = cuts(cx, n) else {
        return Ok(None);
    };
    r.meter.charge(Counter::PassWork, order.len() as u64)?;
    if order.len() < MIN_REGION {
        return Ok(None);
    }
    // (What the pass work left or the root's floor declines is not final: another call may
    // have the work, another root no floor.)
    // A word about as large as one the prover gave up on in this root is not asked again.
    if r.bitwise
        .lanes_floor
        .is_some_and(|f| 4 * order.len() >= 3 * f)
    {
        r.bitwise.lanes_tried.remove(&n);
        return Ok(Some(Step::Normal(Fin::PROVISIONAL)));
    }
    // A word cut as lanes are, which the proof below may not have the pass work for.
    if r.meter.left_in(|b| b.pass_work) < 4 * MAX_PROPAGATIONS {
        r.bitwise.lanes_tried.remove(&n);
        return Ok(Some(Step::Normal(Fin::capped(Exhausted::PassWork))));
    }
    let stops: Vec<u32> = core::iter::once(base).chain(cond).collect();
    // The adder: three masks and their two ands, the add and its constant, the xor of the
    // halves, the output key and its xor, and the key (with a select of two for a bit).
    let estimate = 11 + if cond.is_some() { 4 } else { 2 };
    if worth_building(r, cx, n, &stops, estimate)?.is_some() {
        return Ok(None);
    }
    let at: IdMap<u32, usize> = order.iter().enumerate().map(|(k, &i)| (i, k)).collect();
    let Some(on) = lanes(r, cx, n, &order, &at, base, cond, true)? else {
        return Ok(None);
    };
    let off = match cond {
        Some(_) => match lanes(r, cx, n, &order, &at, base, cond, false)? {
            Some(t) => Some(t),
            None => return Ok(None),
        },
        None => None,
    };
    let Some(adder) = fit(&on, off.as_deref()) else {
        return Ok(None);
    };
    // Lanes of xors alone are a xor of the base: the xor passes' reading.
    if adder.adds == 0 {
        return Ok(None);
    }
    let width = cx.width_of(n);
    let bits = u32::from(w);
    let lo = 0x7f7f_7f7f_7f7f_7f7fu64 >> (64 - bits);
    let hi = 0x8080_8080_8080_8080u64 >> (64 - bits);
    let before = cx.len() as u32;
    let k = |v: u64| BitVec::wrapping_from_u64(width, v);
    let e = r.build(cx, |cx| {
        let key = match cond {
            Some(c) if adder.keys.0 != adder.keys.1 => {
                let k1 = cx.mk_const(&k(adder.keys.0))?;
                let k0 = cx.mk_const(&k(adder.keys.1))?;
                Some(cx.c_select(c, k1, k0)?)
            }
            _ if adder.keys.0 == 0 => None,
            _ => Some(cx.mk_const(&k(adder.keys.0))?),
        };
        let z = match key {
            Some(key) => cx.c_bin(BinOp::Xor, base, key)?,
            None => base,
        };
        let lm = cx.mk_const(&k(lo))?;
        let hm = cx.mk_const(&k(hi))?;
        let adds = cx.mk_const(&k(adder.adds))?;
        let low = cx.c_bin(BinOp::And, z, lm)?;
        let sum = cx.c_bin(BinOp::Add, low, adds)?;
        let high = cx.c_bin(BinOp::And, z, hm)?;
        let packed = cx.c_bin(BinOp::Xor, sum, high)?;
        if adder.out == 0 {
            return Ok(packed);
        }
        let out = cx.mk_const(&k(adder.out))?;
        cx.c_bin(BinOp::Xor, packed, out)
    })?;
    // What was read off on samples is taken only as the prover's answer.
    let mut scratch = Context::new();
    let terms = scratch
        .import(cx, &[cx.handle(n), cx.handle(e)])
        .map_err(Stop::Error)?;
    let caps = EqualityCaps {
        samples: 0,
        max_nodes: MAX_PROOF_NODES,
        max_propagations: MAX_PROPAGATIONS,
    };
    r.meter.deadline_now()?;
    let proof =
        crate::circuit_equality()(&mut scratch, terms[0], terms[1], &caps).map_err(Stop::Error)?;
    let cost = (proof.nodes as u64).saturating_add(proof.propagations);
    let left = r.meter.left_in(|b| b.pass_work);
    r.meter.charge(Counter::PassWork, cost.min(left))?;
    if !matches!(proof.verdict, EqualityVerdict::Proved) {
        if matches!(
            proof.verdict,
            EqualityVerdict::Budget | EqualityVerdict::Unknown
        ) {
            let f = r.bitwise.lanes_floor.get_or_insert(order.len());
            *f = (*f).min(order.len());
        }
        super::discard(r, cx, before);
        return Ok(None);
    }
    Ok(Some(finish(
        r,
        cx,
        PassKind::Bitwise,
        n,
        e,
        before,
        &stops,
        Fin::FINAL,
    )?))
}

#[cfg(test)]
mod tests {
    use crate::engine::{Engine, Strategy};
    use crate::{BitVec, Context, Expr, FnEnv, ParseOptions, SymbolKey, Width};

    fn deobfuscate(src: &str) -> (Context, Expr, Expr, String) {
        let engine = Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate())
            .build()
            .unwrap();
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap().expr;
        let text = cx.display(out).to_string();
        (cx, e, out, text)
    }

    /// `e` and `out` agree with every symbol given by `value` (by name).
    fn agree(cx: &mut Context, e: Expr, out: Expr, value: &dyn Fn(&str) -> u64) -> bool {
        let env = FnEnv(|k: &SymbolKey, w: Width| {
            Some(BitVec::wrapping_from_u64(w, value(&k.to_string())))
        });
        cx.eval(&[e], &env).unwrap() == cx.eval(&[out], &env).unwrap()
    }

    /// Byte lanes each written its own way (a subtraction from a constant, sums of single
    /// lanes, a packed half) are one packed adder; a key that depends on a bit is a select of
    /// two keys.
    #[test]
    fn lane_by_lane_words_become_packed_adders() {
        let cases = [
            (
                "let %0 = #4294967296:64 ^ 0x732cd23a00000000;\n\
                 ((0xffff99ffffffffff - %0 & 0xfc0000000000) - (%0 + 0x8f00000000 & 0xfe00000000) \
                 + ((#4294967296 ^ 0x200ebdbdedc) & 0x301ffffffff) + ((((#4294967296 ^ 0x14242122) \
                 & 0x7f7f7f7e) + 0x78371636 & #4294967296 & 0x80808080) << 1) + 0xffff00fd87c8e9ca \
                 & ((%0 & 0x7f7f000000000000) + 0x3127000000000000 ^ #4294967296 & \
                 0x8080000000000000 ^ 0xb47fffffffffffff) ^ 0xff027d0a57526d8d) + 272",
                "let %0 = #4294967296 ^ 0xc2c2c3a10242022;\n\
                 ((%0 & 0x7f7f7f7f7f7f7f7f) + 0x4f271a0f78371636 ^ %0 & 0x8080808080808080 \
                 ^ 0xb47dfd75acad9373) + 272",
            ),
            (
                "let %0 = extract<4, 1>(v110:64);\n\
                 let %1 = select(%0, 0x73d7d33a14252123:64, 0x73c1d33a14258123) ^ v130:64;\n\
                 let %2 = sext<64>(%0);\n\
                 let %3 = zext<64>((trunc<32>(%1) & 0x7f7f7f7c) + 0x5837163c);\n\
                 let %4 = %3 & %2;\n\
                 (~(%1 + 0xee000000000000 & 0xff000000000000) & (0xffff99ffffffffff - %1 & \
                 0xfc0000000000 | (%2 & v130 & 32768) << 1) + ((%4 & 32768) << 1) + ((%3 & v130 \
                 & 0x80808080) << 1) + ((v130 ^ 0x200ebda80dc) & 0x301ffff83ff) - ((%1 + \
                 0x8f00000000 & 0xfe00000000 | %3) & 0xfe0000fc00) - (%2 & 32768) - ((%4 & v130 \
                 & 32768) << 2) + 0xffff00fda7c97bc4 & (((v130 ^ 0xf300000000000000) & \
                 0xff00000000000000) + 0xb100000000000000 ^ 0xb4ffffffffffffff) ^ \
                 0xff257d0ab7526d2b) + 184",
                "let %0 = select(extract<4, 1>(v110), 0xc282c3a10252020:64, 0xc3e2c3a10258020) \
                 ^ v130;\n\
                 ((%0 & 0x7f7f7f7f7f7f7f7f) + 0x4f121a0f5837163c ^ %0 & 0x8080808080808080 \
                 ^ 0xb425fd754cad13d7) + 184",
            ),
        ];
        for (src, want) in cases {
            let (mut cx, e, out, text) = deobfuscate(src);
            assert_eq!(text, want, "{src}");
            for (x, y) in [
                (0u64, 0u64),
                (u64::MAX, u64::MAX),
                (0x8080_8080_8080_8080, 0x10),
                (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210),
            ] {
                assert!(
                    agree(&mut cx, e, out, &|k| if k == "v110" { y } else { x }),
                    "x={x:#x} y={y:#x}: {text}"
                );
            }
        }
    }

    /// A word that is the packed adder at every base but one is not taken for it on the
    /// samples the lanes are read off: the base where the two differ still differs.
    #[test]
    fn lanes_read_off_samples_still_need_the_proof() {
        let point = 0x1234_5678_9abc_def1u64;
        let src = format!(
            "let %0 = #4294967296:64 ^ 0x732cd23a00000000;\n\
             ((0xffff99ffffffffff - %0 & 0xfc0000000000) - (%0 + 0x8f00000000 & 0xfe00000000) \
             + ((#4294967296 ^ 0x200ebdbdedc) & 0x301ffffffff) + ((((#4294967296 ^ 0x14242122) \
             & 0x7f7f7f7e) + 0x78371636 & #4294967296 & 0x80808080) << 1) + 0xffff00fd87c8e9ca \
             & ((%0 & 0x7f7f000000000000) + 0x3127000000000000 ^ #4294967296 & \
             0x8080000000000000 ^ 0xb47fffffffffffff) ^ 0xff027d0a57526d8d ^ \
             select(#4294967296 == {point:#x}, 0x8000000000000000:64, 0)) + 272"
        );
        let (mut cx, e, out, text) = deobfuscate(&src);
        for x in [point, point ^ 1, 0, u64::MAX] {
            assert!(agree(&mut cx, e, out, &|_| x), "x={x:#x}: {text}");
        }
    }
}
