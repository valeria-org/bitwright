//! The words pass: soundness (exhaustive over narrow symbols), what it reads, that it reaches a
//! fixed point, and that it does not depend on how an expression was built.

use super::int::Int;
use crate::engine::tests::{equivalent, generator};
use crate::engine::{End, Engine, Phase, Run, Strategy};
use crate::hash::IdMap;
use crate::testutil::Rng;
use crate::{BitVec, Context, Expr, ParseOptions, SymbolKey, Width};

fn engine(phases: Vec<Phase>) -> Engine {
    Engine::builder()
        .builtin()
        .strategy(Strategy::new("t", phases))
        .build()
        .unwrap()
}

fn simplify(eng: &Engine, src: &str, w: u16) -> String {
    let mut cx = Context::new();
    let e = cx
        .parse(src, &ParseOptions::width(Width::new(w).unwrap()))
        .unwrap();
    let out = eng.simplify(&mut cx, e).unwrap();
    cx.display(out.expr).to_string()
}

/// `x <u y` as a virtual machine's handlers spell it.
fn below(x: &str, y: &str) -> String {
    format!("~((-{x} + {y} == 0) | ({y} <u {x}))")
}

#[test]
fn words_fixtures() {
    let eng = engine(vec![Phase::Words]);
    let mut wrong = Vec::new();
    for (src, w, want) in [
        // The high digit of a sum: the digits of the operands and the carry out of the low
        // digits, written as a comparison.
        (
            "trunc<20>((a:32 >>u 12) + (b:32 >>u 12) + zext<32>((a + b & 4095) <u (a & 4095)))"
                .to_string(),
            20,
            "extract<12, 20>(a + b)",
        ),
        // At the registers' width the sum's own carry is there too: the sum is one bit wider.
        (
            "(a >>u 12) + (b >>u 12) + zext<32>((a + b & 4095) <u (a & 4095))".to_string(),
            32,
            "zext<32>(extract<12, 21>(zext<33>(b) + zext<33>(a)))",
        ),
        // Of a difference, with the borrow.
        (
            "trunc<20>((a:32 >>u 12) - (b:32 >>u 12) - zext<32>((a & 4095) <u (b & 4095)))"
                .to_string(),
            20,
            "extract<12, 20>(a - b)",
        ),
        // The comparison spelled with an equality, sign-extended and subtracted.
        (
            format!(
                "trunc<20>((a:32 >>u 12) + (b:32 >>u 12) - sext<32>({}))",
                below("(a + b & 4095)", "(a & 4095)")
            ),
            20,
            "extract<12, 20>(a + b)",
        ),
        // Three limbs of 8 bits: the carry into the third is the carry out of the second,
        // which has a carry in (`b1` all ones and a carry in, or the sum below `a1`).
        (
            "let %0 = zext<32>((a:32 + b:32 & 255) <u (a & 255)); \
             let %1 = (a >>u 8 & 255) + (b >>u 8 & 255) + %0; \
             let %2 = zext<32>(((b >>u 8) + 1 & 255) == 0) & %0 \
             | zext<32>((%1 & 255) <u (a >>u 8 & 255)); \
             trunc<16>((a >>u 16) + (b >>u 16) + %2)"
                .to_string(),
            16,
            "extract<16, 16>(a + b)",
        ),
        // The same with the comparisons spelled as a virtual machine does, and the digit
        // compared with all ones.
        (
            format!(
                "let %0 = zext<32>({}); \
                 let %1 = (a >>u 8 & 255) + (b >>u 8 & 255) + %0; \
                 let %2 = zext<32>((b >>u 8 & 255) == 255) & %0 | zext<32>({}); \
                 trunc<16>((a >>u 16) + (b >>u 16) + %2)",
                below("(a:32 + b:32 & 255)", "(a & 255)"),
                below("(%1 & 255)", "(a >>u 8 & 255)")
            ),
            16,
            "extract<16, 16>(a + b)",
        ),
        // Of a difference: the borrow into the third limb is the borrow out of the second,
        // which has a borrow in (`b1` all ones and a borrow in, or `a1` below the digit left).
        (
            format!(
                "let %0 = zext<32>({}); \
                 let %1 = (a >>u 8 & 255) - (b >>u 8 & 255) - %0; \
                 let %2 = zext<32>((~(b >>u 8) & 255) == 0) & %0 | zext<32>({}); \
                 trunc<16>((a >>u 16) - (b >>u 16) - %2)",
                below("(a:32 & 255)", "(b:32 & 255)"),
                below("(a >>u 8 & 255)", "(%1 & 255)")
            ),
            16,
            "extract<16, 16>(a - b)",
        ),
        // An operand that is the high half of a register: the word is the sum with that
        // half, not a wider one with the register.
        (
            "trunc<16>((x:32 >>u 16) + (extract<32, 32>(s:64) >>u 16) \
             + zext<32>((x + extract<32, 32>(s) & 0xffff) <u (x & 0xffff)))"
                .to_string(),
            16,
            "extract<16, 16>(extract<32, 32>(s) + x)",
        ),
        // And an XOR of it in limbs, written `x + y − 2·(x & y)`.
        (
            "let %0 = extract<32, 32>(s:64); let %1 = x:32 & %0; \
             trunc<16>((x >>u 16) + (%0 >>u 16) - (%1 >>u 15) \
             - zext<32>((x + %0 & 0xffff) <u (x + %0 - %1 * 2 & 0xffff)) \
             + zext<32>((x + %0 & 0xffff) <u (x & 0xffff)))"
                .to_string(),
            16,
            "extract<16, 16>(extract<32, 32>(s) ^ x)",
        ),
        // A product by a constant done on the limbs: each limb by its own shift of the
        // constant.
        (
            "(x & 0xffff) * 0x1234567 + (x >>u 16) * 0x45670000".to_string(),
            32,
            "x * 0x1234567",
        ),
        // A constant added limb by limb: the word with the low limb's part is a node, the
        // high limb adds its own part to a slice of it.
        (
            "extract<16, 16>(x:32 * 5 + 0x1234) + 0xab".to_string(),
            16,
            "extract<16, 16>(x * 5 + 0xab1234)",
        ),
        // A value chosen limb by limb is the limbs of the value chosen.
        (
            "concat(select(c:1, extract<8, 8>(x:32), extract<8, 8>(y:32)), \
             select(c, trunc<8>(x), trunc<8>(y)))"
                .to_string(),
            16,
            "select(c, trunc<16>(x), trunc<16>(y))",
        ),
        // Chosen between the low half of one register and the high half of another: the
        // limbs are taken from different places of the two.
        (
            "concat(select(c:1, extract<8, 8>(x:64), extract<40, 8>(y:64)), \
             select(c, trunc<8>(x), extract<32, 8>(y)))"
                .to_string(),
            16,
            "select(c, trunc<16>(x), extract<32, 16>(y))",
        ),
        // A sum with such a value, its high limb chosen on its own: a limb of the sum with
        // the value chosen.
        (
            "let %0 = select(c:1, trunc<32>(p:64), extract<32, 32>(q:64)); \
             trunc<16>((x:32 >>u 16) + zext<32>(select(c, extract<16, 16>(p), \
             extract<48, 16>(q))) + zext<32>((x + %0 & 0xffff) <u (x & 0xffff)))"
                .to_string(),
            16,
            "extract<16, 16>(select(c, trunc<32>(p), extract<32, 32>(q)) + x)",
        ),
        // And an XOR with it in limbs.
        (
            "let %0 = select(c:1, trunc<32>(p:64), extract<32, 32>(q:64)); let %1 = x:32 & %0; \
             trunc<16>((x >>u 16) + (%0 >>u 16) - (%1 >>u 15) \
             - zext<32>((x + %0 & 0xffff) <u (x + %0 - %1 * 2 & 0xffff)) \
             + zext<32>((x + %0 & 0xffff) <u (x & 0xffff)))"
                .to_string(),
            16,
            "extract<16, 16>(select(c, trunc<32>(p), extract<32, 32>(q)) ^ x)",
        ),
        // A borrow chosen: the two arms are 1 apart modulo the width, each wrapped on its
        // own.
        (
            "trunc<20>(select((a:32 & 4095) <u (b:32 & 4095), (a >>u 12) + ~(b >>u 12), \
             (a >>u 12) - (b >>u 12)))"
                .to_string(),
            20,
            "extract<12, 20>(a - b)",
        ),
        // An OR and an XOR of the same operands, as sums: one AND is left.
        ("(a ^ b) + (a & b) * 3".to_string(), 32, "a + b + (a & b)"),
        // The carry out of a sum of one bit and a constant is the bit.
        ("extract<8, 1>(zext<9>(c:1) + 255)".to_string(), 1, "c"),
        // A digit of a value (what one slice of it has more than the next, shifted up) is
        // below its base: with 0xff00 it does not reach bit 16.
        (
            "trunc<8>(((x:32 >>u 8) - ((x >>u 16) << 8) + 0xff00) >>u 16)".to_string(),
            8,
            "0:8",
        ),
        // Read only in its low 33 bits, a value is written as any value that has them: `x`
        // itself, not its two slices put together.
        (
            "~concat(zext<48>(extract<16, 17>(x)), trunc<16>(x)) & 0x100050040".to_string(),
            64,
            "-1 - x & 0x100050040",
        ),
        // An XOR with twice the AND of the two is their sum; with the AND, their OR.
        ("(a:32 ^ b:32) + (a & b) * 2".to_string(), 32, "a + b"),
        ("(a:32 ^ b:32) + (a & b)".to_string(), 32, "a | b"),
        // XORs of three values, grouped two ways, are one value;
        (
            "((a:32 ^ b:32) ^ c:32) - (b ^ (c ^ a))".to_string(),
            32,
            "0:32",
        ),
        // in limbs they are the limbs of the one XOR,
        (
            "trunc<20>(((a:32 >>u 12) ^ (b:32 >>u 12)) ^ (c:32 >>u 12))".to_string(),
            20,
            "extract<12, 20>(a ^ c ^ b)",
        ),
        (
            "((a:32 & 4095) ^ (b:32 & 4095) ^ (c:32 & 4095)) \
             | (((a >>u 12) ^ (b >>u 12) ^ (c >>u 12)) << 12)"
                .to_string(),
            32,
            "a ^ c ^ b",
        ),
        // and an AND of two of them with the third has its relation with it.
        (
            "(a:32 ^ b:32 ^ c:32) + 2 * ((a ^ b) & c) - (a ^ b) - c".to_string(),
            32,
            "0:32",
        ),
        // A product of an XOR by a constant, the XOR and the product both done limb by limb.
        (
            "((a:32 & 0xffff) ^ (b:32 & 0xffff)) * 0x1234567 \
             + ((a >>u 16) ^ (b >>u 16)) * 0x45670000"
                .to_string(),
            32,
            "(a ^ b) * 0x1234567",
        ),
        (
            "((a:32 & 0xffff) ^ (b:32 & 0xffff) ^ (c:32 & 0xffff)) * 0x1234567 \
             + ((c >>u 16) ^ (a >>u 16) ^ (b >>u 16)) * 0x45670000"
                .to_string(),
            32,
            "(a ^ c ^ b) * 0x1234567",
        ),
        // Two of one value cancel, under truncations.
        (
            "trunc<16>(x:32 ^ y:32) ^ trunc<16>(y) ^ trunc<16>(z:32)".to_string(),
            16,
            "trunc<16>(z) ^ trunc<16>(x)",
        ),
        // A value chosen limb by limb between a constant and a register is the limbs of the
        // one choice: each limb is chosen against its own digits of the constant.
        (
            "zext<32>(select(c:1, 113, trunc<12>(r:32))) \
             | (zext<32>(select(c, 0x352ac, extract<12, 20>(r))) << 12)"
                .to_string(),
            32,
            "select(c, 0x352ac071, r)",
        ),
        (
            "select(c:1, 0x352ac071, r:32) - (zext<32>(select(c, 113, trunc<12>(r))) \
             | (zext<32>(select(c, 0x352ac, extract<12, 20>(r))) << 12))"
                .to_string(),
            32,
            "0:32",
        ),
        (
            "extract<12, 20>(select(c:1, r:32, 0x352ac071)) - select(c, extract<12, 20>(r), 0x352ac)"
                .to_string(),
            20,
            "0:20",
        ),
        // ANDs and ORs of three, grouped two ways.
        (
            "(a:32 & b:32 & c:32) ^ (c & (b & a))".to_string(),
            32,
            "0:32",
        ),
        (
            "(a:32 | b:32 | c:32) - (c | (a | b))".to_string(),
            32,
            "0:32",
        ),
        // An XOR of one value with a run of ones is the value and a slice of it, whichever
        // of the value's terms comes first and with whatever sign.
        (
            "zext<8>(-2 <=u (trunc<2>(a:64 - b:64) ^ 1))".to_string(),
            8,
            "zext<8>(extract<1, 1>(a - b))",
        ),
        (
            "zext<8>(-2 <=u (trunc<2>(b:64 - a:64) ^ 1))".to_string(),
            8,
            "zext<8>(extract<1, 1>(b - a))",
        ),
        // No digits and nothing that cancels: as it was.
        (
            "a * b + (a >>u 3 ^ b)".to_string(),
            32,
            "a * b + (a >>u 3 ^ b)",
        ),
    ] {
        let got = simplify(&eng, &src, w);
        if got != want {
            wrong.push(format!("{src}\n   got: {got}\n  want: {want}"));
        }
    }
    assert!(wrong.is_empty(), "\n{}", wrong.join("\n"));
}

/// The high limb of `a ^ b` in limbs of 25 and 7 bits, the XOR written `a + b − 2·(a & b)`:
/// the digits, the carry of the sum and the borrow of the difference.
fn xor_high() -> String {
    let m = "0x1ffffff";
    format!(
        "let %0 = a:32 & b:32; let %1 = a + b; let %2 = -(%0 << 1) + %1; \
         trunc<7>((a >>u 25) + (b >>u 25) - (%0 >>u 24) + sext<32>({}) + zext<32>({}))",
        below(&format!("(%1 & {m})"), &format!("(%2 & {m})")),
        below(&format!("(%1 & {m})"), &format!("(a & {m})")),
    )
}

#[test]
fn words_reads_an_xor_in_limbs_as_a_slice_of_the_word() {
    // Alone, the word is as the limbs spell it; with the linear-MBA pass after it, an XOR.
    let eng = engine(vec![Phase::Words]);
    assert_eq!(simplify(&eng, &xor_high(), 32), "extract<25, 7>(a ^ b)");
    let eng = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate())
        .build()
        .unwrap();
    assert_eq!(simplify(&eng, &xor_high(), 32), "extract<25, 7>(a ^ b)");
}

/// A random expression built the way limb code is, right or wrong: digits of values of
/// 4-bit symbols held in 8-bit registers, in several spellings; carries and borrows as
/// comparisons of digits, with and without a carry in; products of digits by constants;
/// and-terms; choices; slices at other bits, of a value that may be extended from one of
/// its middle bits (so that a floor of it holds floors of itself); summed, and read whole,
/// masked, truncated, shifted or joined.
fn limb_text(g: &mut Rng) -> (String, u16) {
    let w = 8u64;
    let sym = |g: &mut Rng| format!("zext<8>({}:4)", ["a", "b", "c"][g.below(3) as usize]);
    let value = |g: &mut Rng| {
        let (x, y) = (sym(g), sym(g));
        let c = g.below(1 << w);
        match g.below(9) {
            0 | 1 => x,
            2 => format!("({x} + {y})"),
            3 => format!("({x} - {y})"),
            4 => format!("({x} + {c})"),
            5 => format!("({x} + {y} - ({x} & {y}) * 2)"),
            6 => format!("({x} * {c})"),
            7 => format!("({x} << {})", g.below(5)),
            _ => format!("({x} | {y} << 4)"),
        }
    };
    let k = 1 + g.below(w - 1);
    let mask = (1u64 << k) - 1;
    let lo = |g: &mut Rng, v: &str| match g.below(3) {
        0 => format!("({v} & {mask})"),
        1 => format!("zext<8>(trunc<{k}>({v}))"),
        _ => format!("({v} - (({v} >>u {k}) << {k}))"),
    };
    let hi = |g: &mut Rng, v: &str| match g.below(3) {
        0 => format!("({v} >>u {k})"),
        1 => format!("zext<8>(extract<{k}, {}>({v}))", w - k),
        _ => format!("(({v} & {}) >>u {k})", 255 & !mask),
    };
    let (p, q) = (value(g), value(g));
    let s = match g.below(4) {
        0 => format!("({p} + {q})"),
        1 => format!("({p} - {q})"),
        2 => value(g),
        _ => format!("({p} + {q} + 1)"),
    };
    let s = if g.chance(1, 4) {
        let j = 1 + g.below(6);
        let (high, low) = (256 - (1u64 << j), (1u64 << j) - 1);
        format!("(zext<8>(extract<{j}, 1>({s})) * {high} | {s} & {low})")
    } else {
        s
    };
    let compare = |g: &mut Rng, x: &str, y: &str| match g.below(6) {
        0 => format!("({x} <u {y})"),
        1 => below(x, y),
        2 => format!("({x} <=u {y})"),
        3 => format!("({x} == {y})"),
        4 => format!("({x} <s {y})"),
        _ => format!("~({y} <=u {x})"),
    };
    let bit = |g: &mut Rng| {
        let (x, y) = match g.below(4) {
            0 => (lo(g, &s), lo(g, &p)),
            1 => (lo(g, &p), lo(g, &q)),
            2 => (lo(g, &s), lo(g, &q)),
            _ => {
                let v = value(g);
                (lo(g, &v), format!("{}", g.below(1 << k)))
            }
        };
        let c = compare(g, &x, &y);
        // A carry in: the other operand's digit all ones and the carry below.
        if g.chance(1, 4) {
            let (x2, y2) = (lo(g, &p), lo(g, &q));
            let below = compare(g, &x2, &y2);
            let ones = match g.below(2) {
                0 => format!("(({q} + 1 & {mask}) == 0)"),
                _ => format!("((~{q} & {mask}) == 0)"),
            };
            format!("({ones} & {below} | {c})")
        } else {
            c
        }
    };
    let mut src = String::new();
    for i in 0..2 + g.below(5) {
        let t = match g.below(14) {
            0 | 1 => {
                let ext = if g.chance(1, 4) { "sext" } else { "zext" };
                format!("{ext}<8>({})", bit(g))
            }
            2 => hi(g, &p),
            3 => hi(g, &q),
            4 => hi(g, &s),
            5 => format!("({} * {})", lo(g, &p), g.below(1 << w)),
            6 => format!("({} * {})", hi(g, &p), g.below(1 << w)),
            7 => format!(
                "({} & ({} * 2 + ({} >>u {})))",
                hi(g, &p),
                hi(g, &q),
                lo(g, &q),
                k - 1
            ),
            8 => format!("select({}, {}, {})", bit(g), hi(g, &p), hi(g, &q)),
            // A choice between slices from different places, or of different lengths; and
            // between two values a constant apart, each wrapped on its own.
            11 => format!("select({}, {}, {})", bit(g), lo(g, &p), hi(g, &q)),
            12 => format!("select({}, {}, ({q} >>u {}))", bit(g), lo(g, &p), w - k),
            13 => {
                let (u, v) = (hi(g, &p), hi(g, &q));
                let c = g.below(3);
                format!("select({}, ({u} - {v}), ({u} + ~{v} + {c}))", bit(g))
            }
            9 => {
                let r = g.below(7);
                let len = 1 + g.below(8 - r);
                format!("(zext<8>(extract<{r}, {len}>({s})) * {})", g.below(256))
            }
            _ => format!("(({s} >>u {}) * {})", g.below(8), g.below(256)),
        };
        let sign = if i > 0 && g.chance(1, 3) { '-' } else { '+' };
        if i == 0 {
            src.push_str(&t);
        } else {
            src.push_str(&format!(" {sign} {t}"));
        }
    }
    match g.below(6) {
        0 => (format!("({src}) & {mask}"), 8),
        1 => {
            let j = 1 + g.below(7);
            (format!("trunc<{j}>({src})"), j as u16)
        }
        2 => (format!("(({src}) << {k}) | {}", lo(g, &s)), 8),
        3 => (
            format!("concat(trunc<{}>({src}), trunc<{k}>({s}))", w - k),
            8,
        ),
        4 => (format!("({src}) >>u {}", g.below(4)), 8),
        _ => (src, 8),
    }
}

/// A sum or a difference of two values of 4-bit symbols in three limbs, as limb code writes
/// it, right or wrong: the carry or borrow into the second limb a comparison of the first,
/// the one into the third that of the second with the one below coming in, the comparisons
/// and the test for a digit of all ones in several spellings (some of them another
/// comparison). Read as its top limb, or all three joined.
fn chain_text(g: &mut Rng) -> (String, u16) {
    let sym = |g: &mut Rng| format!("zext<8>({}:4)", ["a", "b", "c"][g.below(3) as usize]);
    let value = |g: &mut Rng| {
        let (x, y) = (sym(g), sym(g));
        match g.below(4) {
            0 => x,
            1 => format!("({x} | {y} << 4)"),
            2 => format!("({x} * {})", g.below(256)),
            _ => format!("({x} + ({y} << {}))", g.below(5)),
        }
    };
    let (p, q) = (value(g), value(g));
    let k1 = 1 + g.below(3);
    let n = 1 + g.below(3);
    let k2 = k1 + n;
    let (m1, m2) = ((1u64 << k1) - 1, (1u64 << n) - 1);
    let digits = |v: &str| {
        (
            format!("({v} & {m1})"),
            format!("({v} >>u {k1} & {m2})"),
            format!("({v} >>u {k2})"),
        )
    };
    let ((p0, p1, p2), (q0, q1, q2)) = (digits(&p), digits(&q));
    // `x <u y`, mostly.
    let less = |g: &mut Rng, x: &str, y: &str| match g.below(8) {
        0 | 1 => format!("({x} <u {y})"),
        2..=4 => below(x, y),
        5 | 6 => format!("~({y} <=u {x})"),
        _ => format!("({x} <=u {y})"),
    };
    // Whether a digit is all ones, mostly.
    let ones = |g: &mut Rng, d: &str, m: u64| match g.below(7) {
        0 | 1 => format!("(({d} + 1 & {m}) == 0)"),
        2 | 3 => format!("((~{d} & {m}) == 0)"),
        4 | 5 => format!("({d} == {m})"),
        _ => format!("({d} == 0)"),
    };
    let sub = g.chance(1, 2);
    let op = if sub { '-' } else { '+' };
    let low = format!("({p0} {op} {q0})");
    let c0 = if sub {
        less(g, &p0, &q0)
    } else {
        less(g, &format!("({low} & {m1})"), &p0)
    };
    let mid = format!("({p1} {op} {q1} {op} zext<8>({c0}))");
    let digit = format!("({mid} & {m2})");
    let out = if sub {
        less(g, &p1, &digit)
    } else {
        less(g, &digit, &p1)
    };
    let c1 = format!("({} & {c0} | {out})", ones(g, &q1, m2));
    let top = format!("({p2} {op} {q2} {op} zext<8>({c1}))");
    match g.below(3) {
        0 => {
            let j = 8 - k2 as u16;
            (format!("trunc<{j}>({top})"), j)
        }
        1 => (top, 8),
        _ => (
            format!(
                "concat(concat(trunc<{}>({top}), trunc<{n}>({mid})), trunc<{k1}>({low}))",
                8 - k2
            ),
            8,
        ),
    }
}

/// `ops` joined by `op` in a random order and association.
fn tree(g: &mut Rng, ops: &[String], op: &str) -> String {
    let mut xs = ops.to_vec();
    for i in (1..xs.len()).rev() {
        xs.swap(i, g.below(i as u64 + 1) as usize);
    }
    while xs.len() > 1 {
        let i = g.below(xs.len() as u64 - 1) as usize;
        let joined = format!("({} {op} {})", xs[i], xs[i + 1]);
        xs.splice(i..i + 2, [joined]);
    }
    xs.remove(0)
}

/// Bitwise operations of several values in random orders, mixed with sums, masks, shifts and
/// constants, over 3-bit symbols in 6-bit registers: XORs and ANDs of the same operands
/// written in different orders, an XOR spelled `x + y − 2·(x & y)` beside the one written
/// `^`, complements, and slices of them.
fn bitwise_text(g: &mut Rng) -> (String, u16) {
    let sym = |g: &mut Rng| format!("zext<6>({}:3)", ["a", "b", "c", "d"][g.below(4) as usize]);
    let value = |g: &mut Rng| {
        let x = sym(g);
        match g.below(8) {
            0..=2 => x,
            3 => format!("({x} << {})", g.below(4)),
            4 => format!("({x} + {})", sym(g)),
            5 => format!("({x} * {})", g.below(64)),
            6 => format!("~{x}"),
            _ => format!("{}:6", g.below(64)),
        }
    };
    let n = 2 + g.below(4) as usize;
    let ops: Vec<String> = (0..n).map(|_| value(g)).collect();
    let word = |g: &mut Rng, ops: &[String]| {
        let op = ["^", "^", "&", "|"][g.below(4) as usize];
        match g.below(4) {
            // Spelled as sums: `x + y − 2·(x & y)`, `x + y − (x & y)`.
            0 => {
                let mut x = ops[0].clone();
                for o in &ops[1..] {
                    let k = if g.chance(1, 4) { 1 } else { 2 };
                    x = format!("({x} + {o} - ({x} & {o}) * {k})");
                }
                x
            }
            _ => tree(g, ops, op),
        }
    };
    let (x, y) = (word(g, &ops), word(g, &ops));
    let k = 1 + g.below(5);
    match g.below(7) {
        0 => (format!("{x} - {y}"), 6),
        1 => (format!("({x} >>u {k}) - ({y} >>u {k})"), 6),
        2 => (format!("{x} + {y} * {}", g.below(64)), 6),
        3 => (format!("({x} & {}) ^ ({y} & {})", sym(g), sym(g)), 6),
        4 => (format!("trunc<{k}>({x}) ^ trunc<{k}>({y})"), k as u16),
        5 => (format!("({x} ^ {}) + ({y} | {})", g.below(64), sym(g)), 6),
        _ => (format!("{x} == {y}"), 1),
    }
}

/// Every node's form has the node's value, at every assignment of the symbols: the reading
/// and the algebra, apart from what is written back; with each of the three kinds of forms a
/// root is asked with.
#[test]
fn forms_have_the_values_of_their_nodes() {
    let mut g = generator(0x3074_0005);
    for i in 0..1600 {
        let mut cx = Context::new();
        let e = if i % 4 == 0 {
            let w = 1 + g.rng.below(6) as u16;
            g.expr(&mut cx, w, 5).0
        } else {
            let (src, w) = match i % 4 {
                1 => limb_text(&mut g.rng),
                2 => chain_text(&mut g.rng),
                _ => bitwise_text(&mut g.rng),
            };
            cx.parse(&src, &ParseOptions::width(Width::new(w).unwrap()))
                .unwrap()
        };
        let order: Vec<Expr> = cx.post_order(&[e]).unwrap();
        let ids: Vec<u32> = order.iter().map(|&x| cx.id(x).unwrap()).collect();
        let mut lift = match i % 3 {
            0 => super::lift::Lift::default(),
            1 => super::lift::Lift::values(),
            _ => super::lift::Lift::plain(),
        };
        for &n in &ids {
            lift.read(&cx, n);
        }
        let syms = cx.symbols_in(&[e]).unwrap();
        let keys: Vec<(SymbolKey, Width)> = syms
            .iter()
            .map(|&s| {
                (
                    cx.symbol_key(s).unwrap().clone(),
                    cx.symbol_width(s).unwrap(),
                )
            })
            .collect();
        let bits: u32 = keys.iter().map(|(_, w)| u32::from(w.bits())).sum();
        let cases: u64 = if bits <= 12 { 1 << bits } else { 512 };
        for case in 0..cases {
            let mut rest = if bits <= 12 { case } else { g.rng.next() };
            let vals: Vec<(SymbolKey, BitVec)> = keys
                .iter()
                .map(|(k, w)| {
                    let v = rest & ((1u64 << w.bits()) - 1);
                    rest = rest.rotate_right(u32::from(w.bits()));
                    (k.clone(), BitVec::wrapping_from_u64(*w, v))
                })
                .collect();
            let mut at: IdMap<u32, BitVec> = IdMap::default();
            for &n in &ids {
                let v = cx
                    .eval_node(
                        n,
                        |j| at[&j],
                        |k, _| vals.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v),
                    )
                    .unwrap();
                at.insert(n, v);
            }
            let leaf = |n: u32| at[&n].to_u128().map_or(Int::ZERO, Int::from);
            for &n in &ids {
                if cx.node(n).width > 64 {
                    continue;
                }
                let f = lift.value(&cx, n).unwrap();
                let (got, want) = (lift.alg.eval(&f, &leaf), leaf(n));
                assert_eq!(
                    got,
                    want,
                    "{} (in {}) at {vals:?}",
                    cx.display(cx.handle(n)),
                    cx.display(e)
                );
            }
        }
    }
}

#[test]
fn words_is_sound_and_idempotent() {
    let eng = engine(vec![Phase::Words]);
    let mut g = generator(0x3074_0001);
    let mut rng = Rng(5);
    let mut changed = 0;
    for i in 0..4000 {
        let mut cx = Context::new();
        // Limb code, right and wrong; bitwise code in several orders; and every operator the
        // pass reads, in any mixture.
        let e = if i % 5 == 0 {
            let w = 1 + g.rng.below(6) as u16;
            g.expr(&mut cx, w, 5).0
        } else {
            let (src, w) = match i % 5 {
                3 => chain_text(&mut g.rng),
                4 => bitwise_text(&mut g.rng),
                _ => limb_text(&mut g.rng),
            };
            cx.parse(&src, &ParseOptions::width(Width::new(w).unwrap()))
                .unwrap()
        };
        let out = eng.run(&mut cx, &[e], Run::default()).unwrap();
        let r = out.roots[0];
        assert_eq!(r.end, End::Completed);
        assert_eq!(out.stats.rejected, 0, "{}", cx.display(e));
        assert!(
            equivalent(&mut cx, e, r.expr, &mut rng),
            "{} vs {}",
            cx.display(e),
            cx.display(r.expr)
        );
        changed += u64::from(r.changed);
        // A fixed point (recomputed, not answered from the memo).
        cx.memo.clear();
        let out2 = eng.run(&mut cx, &[r.expr], Run::default()).unwrap();
        assert!(
            !out2.roots[0].changed,
            "not idempotent: {} -> {}",
            cx.display(r.expr),
            cx.display(out2.roots[0].expr)
        );
    }
    assert!(changed > 300, "{changed}");
}

/// The same with every other pass of the deobfuscating strategy around it.
#[test]
fn words_is_sound_among_the_other_passes() {
    let eng = Engine::builder()
        .builtin()
        .strategy(Strategy::deobfuscate())
        .build()
        .unwrap();
    let mut g = Rng(0x3074_0002);
    let mut rng = Rng(6);
    for i in 0..800 {
        let mut cx = Context::new();
        let (src, w) = match i % 4 {
            2 => chain_text(&mut g),
            3 => bitwise_text(&mut g),
            _ => limb_text(&mut g),
        };
        let e = cx
            .parse(&src, &ParseOptions::width(Width::new(w).unwrap()))
            .unwrap();
        let out = eng.run(&mut cx, &[e], Run::default()).unwrap();
        let r = out.roots[0];
        assert_eq!(out.stats.rejected, 0, "{src}");
        assert!(
            equivalent(&mut cx, e, r.expr, &mut rng),
            "{src} vs {}",
            cx.display(r.expr)
        );
    }
}

#[test]
fn words_is_independent_of_construction_order() {
    let eng = engine(vec![Phase::Words]);
    let mut g = Rng(0x3074_0003);
    for i in 0..600 {
        // The same expression in two contexts whose symbols were created in opposite orders
        // (so node indices differ), the second read back from the text of the first.
        let (src, w) = if i % 3 == 2 {
            chain_text(&mut g)
        } else {
            limb_text(&mut g)
        };
        let mut c1 = Context::new();
        let mut c2 = Context::new();
        for name in ["c", "b", "a"] {
            c2.symbol(name, Width::new(4).unwrap()).unwrap();
        }
        let o = ParseOptions::width(Width::new(w).unwrap());
        let e1 = c1.parse(&src, &o).unwrap();
        let text = c1.display(e1).to_string();
        let e2 = c2.parse(&text, &o).unwrap();
        let r1 = eng.simplify(&mut c1, e1).unwrap().expr;
        let r2 = eng.simplify(&mut c2, e2).unwrap().expr;
        assert_eq!(
            c1.display(r1).to_string(),
            c2.display(r2).to_string(),
            "{src}"
        );
    }
}

/// A root with more nodes under it than the pass reads is not asked, whatever the budget;
/// its operands are, and the call completes.
#[test]
fn a_root_over_the_bound_is_left_to_its_operands() {
    let eng = engine(vec![Phase::Words]);
    let mut cx = Context::new();
    // 3000 distinct terms in a chain, the limb code at the bottom.
    let mut src = String::from(
        "let %0 = (a:32 >>u 12) + (b:32 >>u 12) + zext<32>((a + b & 4095) <u (a & 4095)); ",
    );
    for i in 1..3000 {
        src.push_str(&format!("let %{i} = (%{} ^ {i}) * 3; ", i - 1));
    }
    src.push_str("%2999");
    let e = cx.parse(&src, &ParseOptions::width(Width::W32)).unwrap();
    let out = eng.run(&mut cx, &[e], Run::default()).unwrap();
    assert_eq!(out.roots[0].end, End::Completed);
    // The chain is left as it is (no other pass runs), and the sum under it is read.
    let text = cx.display(out.roots[0].expr).to_string();
    assert!(
        text.contains("zext<33>(b) + zext<33>(a)"),
        "{}",
        &text[..200.min(text.len())]
    );
    assert!(!text.contains("<u"));
}

/// With `words_proved`, the pass writes what a circuit and a search prove, the same results
/// where they do; and nothing where no prover is given a chance (a propagation cap of the
/// pass's own stands in the way only of the large).
#[cfg(feature = "prove")]
#[test]
fn words_writes_only_what_is_proved_when_asked_to() {
    let plain = engine(vec![Phase::Words]);
    let proved = Engine::builder()
        .builtin()
        .strategy(Strategy::new("t", vec![Phase::Words]).with_words_proved(true))
        .build()
        .unwrap();
    for (src, w) in [
        (
            "trunc<20>((a:32 >>u 12) + (b:32 >>u 12) + zext<32>((a + b & 4095) <u (a & 4095)))",
            20,
        ),
        (
            "trunc<20>((a:32 >>u 12) - (b:32 >>u 12) - zext<32>((a & 4095) <u (b & 4095)))",
            20,
        ),
        (
            "(a >>u 12) + (b >>u 12) + zext<32>((a + b & 4095) <u (a & 4095))",
            32,
        ),
    ] {
        let (want, got) = (simplify(&plain, src, w), simplify(&proved, src, w));
        assert_eq!(want, got, "{src}");
        assert_ne!(got.len(), src.len(), "{src}: rewritten");
    }
    assert_eq!(simplify(&proved, &xor_high(), 32), "extract<25, 7>(a ^ b)");
}

/// Words of 65 to 128 bits in limbs at any split: read back as the word's own arithmetic, and
/// every result equal to what it replaces (at sampled values, and where a carry is dropped
/// or a limb is wrong, left as it was or still equal).
#[test]
fn words_reads_limbs_of_wide_words() {
    let eng = engine(vec![Phase::Words]);
    let mut rng = Rng(0x71de_0128);
    let (mut read, mut wrong_kept) = (0, 0);
    for round in 0..120 {
        let w = 65 + rng.below(64) as u16;
        let k = 2 + rng.below(u64::from(w) - 3) as u16;
        let h = w - k;
        let (lo, hi) = (
            |v: &str| format!("trunc<{k}>({v})"),
            |v: &str| format!("extract<{k}, {h}>({v})"),
        );
        let carry = format!(
            "zext<{h}>(extract<{k}, 1>(zext<{}>({}) + zext<{}>({})))",
            k + 1,
            lo("x"),
            k + 1,
            lo("y")
        );
        let borrow = format!("zext<{h}>({} <u {})", lo("x"), lo("y"));
        // A sum, a difference, an exclusive or (its low limb as a sum); and each with the
        // carry or the borrow left out, which is another function.
        let (src, want) = match round % 6 {
            0 => (
                format!(
                    "concat({} + {} + {carry}, {} + {})",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y")
                ),
                Some("x + y"),
            ),
            1 => (
                format!(
                    "concat({} - {} - {borrow}, {} - {})",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y")
                ),
                Some("x - y"),
            ),
            2 => (
                format!(
                    "concat({} ^ {}, {} + {} - 2 * ({} & {}))",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y"),
                    lo("x"),
                    lo("y")
                ),
                // (The limbs become exclusive ors; joining them is another pass's.)
                Some("^"),
            ),
            3 => (
                format!(
                    "concat({} + {}, {} + {})",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y")
                ),
                None,
            ),
            4 => (
                format!(
                    "concat({} - {}, {} - {})",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y")
                ),
                None,
            ),
            _ => (
                format!(
                    "concat({} + {} + {borrow}, {} + {})",
                    hi("x"),
                    hi("y"),
                    lo("x"),
                    lo("y")
                ),
                None,
            ),
        };
        let mut cx = Context::new();
        let o = ParseOptions::width(Width::new(w).unwrap());
        let e = cx.parse(&src, &o).unwrap();
        let out = eng.simplify(&mut cx, e).unwrap().expr;
        assert!(equivalent(&mut cx, e, out, &mut rng), "w={w} k={k}: {src}");
        match want {
            Some("^") => {
                let text = cx.display(out).to_string();
                assert!(
                    !text.contains(" + ") && !text.contains(" * "),
                    "w={w} k={k}: {text}"
                );
                read += 1;
            }
            Some(text) => {
                assert_eq!(cx.display(out).to_string(), text, "w={w} k={k}: {src}");
                read += 1;
            }
            None => {
                let text = cx.display(out).to_string();
                assert!(
                    !matches!(text.as_str(), "x + y" | "x - y"),
                    "w={w} k={k}: {src}"
                );
                wrong_kept += 1;
            }
        }
    }
    assert_eq!((read, wrong_kept), (60, 60));
}

/// A word made handler by handler in limbs of `k` and `32 − k` bits: each operand after the
/// first joins it by XOR (`x`, written `w + o − 2·(w & o)`), by addition (`a`) or by
/// subtraction (`s`), with the carries and borrows between the limbs. The handlers, and the
/// high limb as a 32-bit value.
fn limbs(ops: &[String], kinds: &[u8], k: u32) -> (String, String) {
    fn add(lets: &mut Vec<String>, e: String) -> String {
        lets.push(e);
        format!("%{}", lets.len() - 1)
    }
    let m = (1u64 << k) - 1;
    let mut lets: Vec<String> = Vec::new();
    let mut word = ops[0].clone();
    let mut low = add(&mut lets, format!("{word} & {m}"));
    let mut high = add(&mut lets, format!("{word} >>u {k}"));
    for (o, kind) in ops[1..].iter().zip(kinds) {
        let ol = add(&mut lets, format!("{o} & {m}"));
        match kind {
            b'a' => {
                let s = add(&mut lets, format!("{word} + {o}"));
                let sl = add(&mut lets, format!("{s} & {m}"));
                let carry = below(&sl, &low);
                high = add(
                    &mut lets,
                    format!("{high} + ({o} >>u {k}) + zext<32>({carry})"),
                );
                (word, low) = (s, sl);
            }
            b's' => {
                let s = add(&mut lets, format!("{word} - {o}"));
                let sl = add(&mut lets, format!("{s} & {m}"));
                let borrow = below(&low, &ol);
                high = add(
                    &mut lets,
                    format!("{high} - ({o} >>u {k}) - zext<32>({borrow})"),
                );
                (word, low) = (s, sl);
            }
            _ => {
                let a = add(&mut lets, format!("{word} & {o}"));
                let s = add(&mut lets, format!("{word} + {o}"));
                let x = add(&mut lets, format!("{s} + {a} * -2"));
                let sl = add(&mut lets, format!("{s} & {m}"));
                let xl = add(&mut lets, format!("{x} & {m}"));
                let carry = format!("zext<32>({})", below(&sl, &low));
                let borrow = format!("sext<32>({})", below(&sl, &xl));
                let both = format!(
                    "trunc<32>((zext<64>({high}) << 1) + zext<64>({low} >>u {}))",
                    k - 1
                );
                high = add(
                    &mut lets,
                    format!(
                        "-({o} >>u {} & {both}) + ({high} + ({o} >>u {k}) + {carry}) + {borrow}",
                        k - 1
                    ),
                );
                (word, low) = (x, xl);
            }
        }
    }
    let text = lets
        .iter()
        .enumerate()
        .map(|(i, e)| format!("let %{i} = {e}; "))
        .collect();
    (text, high)
}

/// One operation over many values is one value, whatever the order and the grouping it was
/// written in: of 3 operands as of 100.
#[test]
fn many_operands_in_any_order_are_one_value() {
    let eng = engine(vec![Phase::Words]);
    let mut g = Rng(0x6d61_6e79);
    for n in [3, 5, 12, 40, 100] {
        let ops: Vec<String> = (0..n).map(|i| format!("v{i}:32")).collect();
        for op in ["^", "+", "&", "|"] {
            let (t, u) = (tree(&mut g, &ops, op), tree(&mut g, &ops, op));
            assert_eq!(
                simplify(&eng, &format!("{t} - {u}"), 32),
                "0:32",
                "{op} of {n}"
            );
            assert_eq!(
                simplify(&eng, &format!("{t} == {u}"), 1),
                "1:1",
                "{op} of {n}"
            );
            // In a slice of the two, and under a mask.
            let slices = format!("extract<7, 25>({t}) - extract<7, 25>({u})");
            assert_eq!(simplify(&eng, &slices, 25), "0:25", "{op} of {n}");
            let masked = format!("({t} & m:32) - ({u} & m:32)");
            assert_eq!(simplify(&eng, &masked, 32), "0:32", "{op} of {n}");
        }
    }
}

/// A word made in limbs from many operands is read as the word: the high limb is the slice
/// of the word the operations make, whatever order that one is written in.
#[test]
fn a_word_made_in_limbs_of_many_operands_is_the_word() {
    let eng = engine(vec![Phase::Words]);
    let mut g = Rng(0x6c69_6d62);
    for (kind, op, sizes) in [
        (b'x', "^", [2usize, 3, 5, 9, 24]),
        (b'a', "+", [2, 3, 5, 9, 60]),
    ] {
        for n in sizes {
            for k in [7, 18] {
                let ops: Vec<String> = (0..n).map(|i| format!("v{i}:32")).collect();
                let (lets, high) = limbs(&ops, &vec![kind; n - 1], k);
                let w = 32 - k;
                let word = tree(&mut g, &ops, op);
                let src = format!("{lets}trunc<{w}>({high}) - extract<{k}, {w}>({word})");
                let zero = format!("0:{w}");
                assert_eq!(simplify(&eng, &src, w as u16), zero, "{op} of {n} at {k}");
            }
        }
    }
    // The operations mixed: the word is the operands joined in the handlers' order.
    let ops: Vec<String> = (0..7).map(|i| format!("v{i}:32")).collect();
    let (lets, high) = limbs(&ops, b"axsxas", 12);
    let word = "((((((v0:32 + v1:32) ^ v2:32) - v3:32) ^ v4:32) + v5:32) - v6:32)";
    let src = format!("{lets}trunc<20>({high}) - extract<12, 20>({word})");
    assert_eq!(simplify(&eng, &src, 20), "0:20");
}

/// The questions are kept by the engine across its calls and answered by what they did (see
/// `Quiet`), those that found an answer with that answer built again: a call that meets one
/// again, in any context, ends as it would have, with the same result, the same counters (the
/// budget it spent) and the same context, under the deobfuscating strategy as with the pass
/// alone.
#[test]
fn words_kept_questions_answer_as_asked() {
    use std::sync::atomic::Ordering;
    let strategies = [
        Strategy::new("t", vec![Phase::Words]),
        Strategy::deobfuscate(),
    ];
    for strategy in strategies {
        let build = || {
            Engine::builder()
                .builtin()
                .strategy(strategy.clone())
                .build()
                .unwrap()
        };
        let warm = build();
        let mut g = generator(0x5157_0001);
        let mut hits = 0;
        let found_before = warm.inner.words_quiet.found_hits.load(Ordering::Relaxed);
        for i in 0..400 {
            let (src, w) = match i % 3 {
                0 => chain_text(&mut g.rng),
                1 => bitwise_text(&mut g.rng),
                _ => limb_text(&mut g.rng),
            };
            let run = |eng: &Engine| {
                let mut cx = Context::new();
                let e = cx
                    .parse(&src, &ParseOptions::width(Width::new(w).unwrap()))
                    .unwrap();
                let out = eng.run(&mut cx, &[e], Run::default()).unwrap();
                (
                    cx.display(out.roots[0].expr).to_string(),
                    format!("{:?}", out.stats),
                    cx.len(),
                )
            };
            let first = run(&warm);
            let before = warm.inner.words_quiet.hits.load(Ordering::Relaxed);
            let again = run(&warm);
            let cold = run(&build());
            assert_eq!(first, cold, "{src}");
            assert_eq!(again, cold, "{src}");
            hits += usize::from(warm.inner.words_quiet.hits.load(Ordering::Relaxed) > before);
        }
        assert!(hits > 100, "{hits}");
        let found = warm.inner.words_quiet.found_hits.load(Ordering::Relaxed) - found_before;
        assert!(found > 20, "{found}");
    }
}

#[test]
fn words_lifts_umulhi_with_constant_multiplier() {
    let eng = engine(vec![Phase::Words, Phase::Linear]);
    let mut rng = Rng(0x5157_9901);
    let mut cx = Context::new();
    // `umulhi(x:16, 0x8000) == x >>u 1` via exact floor `floor((x * 2^15) / 2^16) = floor(x / 2)`.
    let src = "umulhi(x:16, 0x8000) - (x >>u 1)";
    let e = cx.parse(src, &ParseOptions::width(Width::W16)).unwrap();
    let out = eng.simplify(&mut cx, e).unwrap();
    let zero = cx.constant_u64(Width::W16, 0).unwrap();
    assert_eq!(out.expr, zero, "got {}", cx.display(out.expr));
    assert!(equivalent(&mut cx, e, out.expr, &mut rng));
}

#[test]
fn covered_high_ids_stay_sparse_across_phase_runs() {
    let len = 2_000_000;
    let mut state = super::State::default();
    for _ in 0..2 {
        state.begin(len);
        for offset in 1..=1025 {
            let id = (len - offset) as u32;
            assert!(state.covered.insert(id));
            assert!(state.covered.contains(id));
        }
        assert!(!state.covered.0.dense);
        assert!(state.covered.0.stamp.is_empty());
    }
}

#[test]
fn word_question_and_equality_lens_respect_remaining_work() {
    use crate::engine::{Budget, Runner, budget::Meter};
    let eng = engine(vec![Phase::Words]);
    let mut cx = Context::new();
    let options = ParseOptions::width(Width::W16);
    let a = cx.parse("umulhi(x:16, 0x8000)", &options).unwrap().index();
    let b = cx.parse("x:16 >>u 1", &options).unwrap().index();
    let mut r = Runner::new(
        &eng.inner,
        Meter::new(Budget::UNLIMITED, None),
        None,
        None,
        None,
        &[a, b],
    );
    let nodes = super::cone(&mut r, &cx, a).ok().unwrap().unwrap();
    r.words.work = super::MAX_WORK - 3;
    let leg = super::leg(
        &mut r,
        &mut cx,
        super::lift::Lift::default(),
        super::write::Build::default(),
        nodes,
        &[],
        None,
    )
    .ok()
    .unwrap();
    assert!(leg.found.is_none());
    assert!(!leg.fin.done);
    assert_eq!(r.words.work, super::MAX_WORK);

    r.words.work = super::MAX_WORK - 3;
    assert_eq!(
        super::prove_equal(&mut r, &mut cx, a, b, 16).ok().unwrap(),
        None
    );
    assert_eq!(r.words.work, super::MAX_WORK);
    assert!(r.words.proved.is_empty());
    r.words.work = 0;
    assert!(
        super::prove_equal(&mut r, &mut cx, a, b, 16)
            .ok()
            .unwrap()
            .is_some()
    );
}

#[test]
fn caller_pass_work_limits_both_word_lifts() {
    use crate::engine::{Budget, Exhausted, Runner, Stop, budget::Meter};
    let eng = engine(vec![Phase::Words]);
    let mut cx = Context::new();
    let options = ParseOptions::width(Width::W16);
    let mut terms: Vec<_> = (0..38).map(|i| format!("(v{i}:16 >>u 2)")).collect();
    let a = cx.parse(&terms.join(" + "), &options).unwrap().index();
    terms.reverse();
    let b = cx.parse(&terms.join(" + "), &options).unwrap().index();
    assert_ne!(a, b);
    for lens in [false, true] {
        let budget = Budget {
            pass_work: 1100,
            ..Budget::UNLIMITED
        };
        let mut r = Runner::new(
            &eng.inner,
            Meter::new(budget, None),
            None,
            None,
            None,
            &[a, b],
        );
        r.words.turn = true;
        let result = if lens {
            super::prove_equal(&mut r, &mut cx, a, b, 16).map(|_| ())
        } else {
            let nodes = super::cone(&mut r, &cx, a).ok().unwrap().unwrap();
            super::leg(
                &mut r,
                &mut cx,
                super::lift::Lift::default(),
                super::write::Build::default(),
                nodes,
                &[],
                None,
            )
            .map(|_| ())
        };
        assert!(
            matches!(result, Err(Stop::Exhausted(Exhausted::PassWork))),
            "lens={lens}"
        );
        assert!(r.words.proved.is_empty());
    }
}

#[cfg(all(feature = "mba", feature = "prove"))]
mod gap_regression_tests {
    use super::*;
    use crate::engine::{Budget, End, Engine, Run, Strategy};
    use crate::mba::MbaConfig;
    use crate::ops::CmpOp;

    fn deobf_engine() -> Engine {
        Engine::builder()
            .builtin()
            .strategy(Strategy::deobfuscate().with_mba(MbaConfig::default()))
            .build()
            .unwrap()
    }

    fn prove_equiv(cx: &mut Context, a: Expr, b: Expr) {
        let eq = cx.eq(a, b).unwrap();
        let prover = crate::prove::Simplifiers::new();
        let cfg = crate::prove::Config::default().with_simplify_fuel(1 << 16);
        let out = crate::prove::valid_under_with(cx, eq, None, &cfg, &prover).unwrap();
        assert!(
            matches!(out, crate::prove::Outcome::Proved(_)),
            "expected Proved for `{}` == `{}`, got {out:?}",
            cx.display(a),
            cx.display(b)
        );
    }

    fn dag_nodes(cx: &mut Context, e: Expr) -> u32 {
        match cx.dag_size(&[e], 1 << 20).unwrap() {
            crate::expr::Bounded::Exact(n) => n,
            other => panic!("unexpected dag_size: {other:?}"),
        }
    }

    /// Specimen 1A: 64-bit ripple-carry `x + 0x180059e40` with 1-bit `xor` carry out of bit 20
    /// and `sub(zext(c), not(zext(nib))) <s 0` carry out of bit 32.
    #[test]
    fn specimen_1a_xor_carry_and_not_sub_slt_ripple_add() {
        let eng = deobf_engine();
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W64).unwrap();
        let w21 = Width::new(21).unwrap();
        let w20 = Width::new(20).unwrap();
        let w16 = Width::W16;
        let w5 = Width::new(5).unwrap();
        let w4 = Width::new(4).unwrap();

        let lo20_x = cx.extract(x, 0, w20).unwrap();
        let c59e40_20 = cx.constant_u64(w20, 0x59e40).unwrap();
        let lo20 = cx.add(lo20_x, c59e40_20).unwrap();

        let v0 = cx.extract(x, 20, Width::W1).unwrap();
        let x21 = cx.extract(x, 0, w21).unwrap();
        let c59e40_21 = cx.constant_u64(w21, 0x59e40).unwrap();
        let v1 = cx.add(x21, c59e40_21).unwrap();
        let z21 = cx.constant_u64(w21, 0).unwrap();
        let v2 = cx.cmp(CmpOp::Slt, v1, z21).unwrap();
        let c20 = cx.xor(v0, v2).unwrap();

        let add_nib = |cx: &mut Context, c_in: Expr, bit: u16| -> Expr {
            let cz = cx.zext(c_in, w16).unwrap();
            let nb = cx.extract(x, bit, w4).unwrap();
            let nz = cx.zext(nb, w16).unwrap();
            cx.add(cz, nz).unwrap()
        };

        let s20 = add_nib(&mut cx, c20, 20);
        let n5 = cx.extract(s20, 0, w4).unwrap();
        let c24 = cx.extract(s20, 4, Width::W1).unwrap();

        let s24 = add_nib(&mut cx, c24, 24);
        let n6 = cx.extract(s24, 0, w4).unwrap();
        let c28 = cx.extract(s24, 4, Width::W1).unwrap();

        let c8_16 = cx.constant_u64(w16, 0x8).unwrap();
        let s28_a = add_nib(&mut cx, c28, 28);
        let s28 = cx.add(s28_a, c8_16).unwrap();
        let n7 = cx.extract(s28, 0, w4).unwrap();
        let c32 = cx.extract(s28, 4, Width::W1).unwrap();

        // Carry out of bit 32 via `zext<5>(c32) - ~zext<5>(nib8) <s 0`.
        let c32_5 = cx.zext(c32, w5).unwrap();
        let nib8 = cx.extract(x, 32, w4).unwrap();
        let nib8_5 = cx.zext(nib8, w5).unwrap();
        let not_nib8 = cx.not(nib8_5).unwrap();
        let t32 = cx.sub(c32_5, not_nib8).unwrap();
        let z5 = cx.constant_u64(w5, 0).unwrap();
        let c36 = cx.cmp(CmpOp::Slt, t32, z5).unwrap();
        let n8 = cx.extract(t32, 0, w4).unwrap();

        let mut acc = lo20;
        for part in [n5, n6, n7, n8] {
            acc = cx.concat(part, acc).unwrap();
        }
        let mut carry = c36;
        for bit in [36u16, 40, 44, 48, 52, 56, 60] {
            let s = add_nib(&mut cx, carry, bit);
            let dig = cx.extract(s, 0, w4).unwrap();
            carry = cx.extract(s, 4, Width::W1).unwrap();
            acc = cx.concat(dig, acc).unwrap();
        }

        let out = eng.simplify(&mut cx, acc).unwrap();
        assert_eq!(out.end, End::Completed);
        let want = cx
            .parse("x:64 + 0x180059e40", &ParseOptions::width(Width::W64))
            .unwrap();
        prove_equiv(&mut cx, acc, out.expr);
        prove_equiv(&mut cx, out.expr, want);
        let n_after = dag_nodes(&mut cx, out.expr);
        assert!(
            n_after <= 3,
            "expected <= 3 nodes (x + 0x180059e40), got {n_after} (`{}`)",
            cx.display(out.expr)
        );
    }

    /// Specimen 1B: 64-bit `zext<64>(trunc<32>(x)) + 0x1_8005a250` with 1-bit `xor`,
    /// `(q_hi + q_lo) >> 1 + carry`, 2-bit carry difference test, and encoded nibble carry state.
    #[test]
    fn specimen_1b_encoded_nibble_carry_and_2bit_diff() {
        let eng = deobf_engine();
        let mut cx = Context::new();
        let src = "\
            let v287  = extract<12, 1>(x:64); \
            let v5731 = trunc<41>(x) + 0xb4250:41; \
            let v6831 = v287 ^ extract<12, 1>(v5731); \
            let v5737 = extract<12, 29>(v5731) + extract<12, 29>(x); \
            let v5739 = zext<28>(v6831) + extract<1, 28>(v5737); \
            let v5751 = (extract<12, 2>(v5739) - extract<24, 2>(x)) == 1:2; \
            let v5752 = zext<16>(v5751) + zext<16>(extract<24, 4>(x)); \
            let v5753 = extract<4, 1>(v5752); \
            let v339  = zext<16>(v5753) + zext<16>(extract<28, 4>(x)) + 0xc8:16; \
            let v341  = extract<4, 4>(v339) == 0xd:4; \
            let v344  = select(v341, 0x200000000:64, 0x100000000:64); \
            let lo24  = trunc<24>(x) + 0x5a250:24; \
            let nib6  = extract<24, 4>(x) + zext<4>(v5751); \
            let nib7  = extract<28, 4>(x) + zext<4>(v5753) + 0x8:4; \
            v344 | zext<64>(concat(nib7, concat(nib6, lo24)))";
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let out = eng.simplify(&mut cx, e).unwrap();
        assert_eq!(out.end, End::Completed);
        let want = cx
            .parse(
                "zext<64>(trunc<32>(x:64)) + 0x18005a250",
                &ParseOptions::width(Width::W64),
            )
            .unwrap();
        prove_equiv(&mut cx, e, out.expr);
        prove_equiv(&mut cx, out.expr, want);
        let n_after = dag_nodes(&mut cx, out.expr);
        assert!(
            n_after <= 5,
            "expected <= 5 nodes, got {n_after} (`{}`)",
            cx.display(out.expr)
        );
    }

    fn count_op(cx: &Context, root: Expr, op: crate::expr::OpCode) -> usize {
        let mut seen = IdMap::default();
        let mut stack = vec![root.index()];
        let mut cnt = 0usize;
        while let Some(id) = stack.pop() {
            if seen.insert(id, ()).is_some() {
                continue;
            }
            let nd = cx.node(id);
            if nd.op == op {
                cnt += 1;
            }
            stack.extend(nd.children());
        }
        cnt
    }

    /// Specimen 2: Multi-level identical-condition constant `select` trees coalesced across
    /// 3-limb and 16-limb ripple-borrow subtraction into one single `select_tree - x`.
    #[test]
    fn specimen_2_multilevel_select_tree_ripple_borrow() {
        let eng = deobf_engine();

        // 3-limb exact specimen from prompt.
        {
            let mut cx = Context::new();
            let src = "\
                let s3 = s:3 + 3:3; \
                let hi = extract<1, 2>(s3); \
                let c0 = hi == 0:2; \
                let c1 = hi == 1:2; \
                let c2 = hi == 2:2; \
                let c3 = trunc<1>(s); \
                let k0 = select(c0, select(c3, 0x16:16, 0x1e:16), select(c1, select(c3, 0x18:16, 0x12:16), select(c2, select(c3, 0x14:16, 0x1a:16), select(c3, 0x18:16, 0x14:16)))); \
                let k1 = select(c0, select(c3, 0x17:16, 0x13:16), select(c1, select(c3, 0x1e:16, 0x15:16), select(c2, select(c3, 0x1b:16, 0x1d:16), select(c3, 0x1a:16, 0x18:16)))); \
                let k2 = select(c0, select(c3, 0x19:16, 0x1a:16), select(c1, select(c3, 0x18:16, 0x1d:16), select(c2, select(c3, 0x16:16, 0x10:16), select(c3, 0x14:16, 0x1e:16)))); \
                let d0 = k0 - zext<16>(extract<0, 4>(x:64)); \
                let b0 = extract<4, 1>(d0); \
                let d1 = (k1 + zext<16>(b0)) - zext<16>(extract<4, 4>(x)); \
                let b1 = extract<4, 1>(d1); \
                let d2 = (k2 + zext<16>(b1)) - zext<16>(extract<8, 4>(x)); \
                concat(trunc<4>(d2), concat(trunc<4>(d1), trunc<4>(d0)))";
            let e = cx
                .parse(src, &ParseOptions::width(Width::new(12).unwrap()))
                .unwrap();
            let before_sels = count_op(&cx, e, crate::expr::OpCode::Select);
            assert_eq!(before_sels, 21);
            let out = eng.simplify(&mut cx, e).unwrap();
            assert_eq!(out.end, End::Completed);
            prove_equiv(&mut cx, e, out.expr);
            let after_sels = count_op(&cx, out.expr, crate::expr::OpCode::Select);
            assert!(
                after_sels <= 7,
                "expected <= 7 selects (1 tree), got {after_sels} in `{}`",
                cx.display(out.expr)
            );
        }

        // Full 16-limb (64-bit) ripple-borrow subtraction over 8 distinct 64-bit constants.
        {
            let mut cx = Context::new();
            let x = cx.symbol("x", Width::W64).unwrap();
            let s = cx.symbol("s", Width::new(3).unwrap()).unwrap();
            let c3_3 = cx.constant_u64(Width::new(3).unwrap(), 3).unwrap();
            let s3 = cx.add(s, c3_3).unwrap();
            let hi = cx.extract(s3, 1, Width::new(2).unwrap()).unwrap();
            let z0 = cx.constant_u64(Width::new(2).unwrap(), 0).unwrap();
            let z1 = cx.constant_u64(Width::new(2).unwrap(), 1).unwrap();
            let z2 = cx.constant_u64(Width::new(2).unwrap(), 2).unwrap();
            let c0 = cx.eq(hi, z0).unwrap();
            let c1 = cx.eq(hi, z1).unwrap();
            let c2 = cx.eq(hi, z2).unwrap();
            let c3 = cx.extract(s, 0, Width::W1).unwrap();

            let table: [u64; 8] = [
                0x1234_5678_9abc_def6,
                0xfedc_ba98_7654_321e,
                0x0f1e_2d3c_4b5a_6978,
                0x8765_4321_0fed_cba2,
                0xdead_beef_cafe_bab4,
                0x1357_9bdf_2468_acea,
                0x55aa_33cc_0ff0_9968,
                0x7123_8456_9abc_de04,
            ];
            let mk_tree = |cx: &mut Context, vals: [u64; 8], w: Width| -> Expr {
                let k: Vec<Expr> = vals
                    .iter()
                    .map(|&v| cx.constant_u64(w, v).unwrap())
                    .collect();
                let t0 = cx.select(c3, k[0], k[1]).unwrap();
                let t1 = cx.select(c3, k[2], k[3]).unwrap();
                let t2 = cx.select(c3, k[4], k[5]).unwrap();
                let t3 = cx.select(c3, k[6], k[7]).unwrap();
                let u2 = cx.select(c2, t2, t3).unwrap();
                let u1 = cx.select(c1, t1, u2).unwrap();
                cx.select(c0, t0, u1).unwrap()
            };

            let w4 = Width::new(4).unwrap();
            let mut acc: Option<Expr> = None;
            let mut borrow_bar: Option<Expr> = None;
            for limb in 0..16u16 {
                let bias = if limb == 0 { 0x10u64 } else { 0x0fu64 };
                let mut nibs = [0u64; 8];
                for j in 0..8 {
                    nibs[j] = bias + ((table[j] >> (4 * limb)) & 0xf);
                }
                let ki = mk_tree(&mut cx, nibs, Width::W16);
                let xnib = cx.extract(x, 4 * limb, w4).unwrap();
                let rhs = cx.zext(xnib, Width::W16).unwrap();
                let lhs = match borrow_bar {
                    None => ki,
                    Some(b) => {
                        let bz = cx.zext(b, Width::W16).unwrap();
                        cx.add(ki, bz).unwrap()
                    }
                };
                let di = cx.sub(lhs, rhs).unwrap();
                borrow_bar = Some(cx.extract(di, 4, Width::W1).unwrap());
                let dig = cx.extract(di, 0, w4).unwrap();
                acc = Some(match acc {
                    None => dig,
                    Some(lo) => cx.concat(dig, lo).unwrap(),
                });
            }
            let root = acc.unwrap();
            let before_sels = count_op(&cx, root, crate::expr::OpCode::Select);
            assert!(
                before_sels >= 100,
                "expected >= 100 selects before, got {before_sels}"
            );

            let out = eng.simplify(&mut cx, root).unwrap();
            assert_eq!(out.end, End::Completed);
            let want_tree = mk_tree(&mut cx, table, Width::W64);
            let want = cx.sub(want_tree, x).unwrap();
            prove_equiv(&mut cx, root, out.expr);
            prove_equiv(&mut cx, out.expr, want);
            let after_sels = count_op(&cx, out.expr, crate::expr::OpCode::Select);
            assert!(
                after_sels <= 7,
                "expected 16-limb tree to collapse to <= 7 selects (1 tree), got {after_sels} in `{}`",
                cx.display(out.expr)
            );
        }
    }

    /// Builds one obfuscated ChaCha-style nibble-assembled `rotl32(a ^ b, r) + c` step with
    /// partial-width 24-bit, 28-bit, and 32-bit additions as in Specimen 3.
    fn build_obf_arx_step(cx: &mut Context, a: Expr, b: Expr, c: Expr, rot: u16) -> Expr {
        let w4 = Width::new(4).unwrap();
        let w64 = Width::W64;
        let nibs: Vec<Expr> = (0..8u16)
            .map(|i| {
                let bit = ((i * 4) + (32 - rot)) % 32;
                let ea = cx.extract(a, bit, w4).unwrap();
                let eb = cx.extract(b, bit, w4).unwrap();
                cx.xor(ea, eb).unwrap()
            })
            .collect();
        let lo8 = cx.concat(nibs[1], nibs[0]).unwrap();
        let mid8 = cx.concat(nibs[3], nibs[2]).unwrap();
        let hi8 = cx.concat(nibs[5], nibs[4]).unwrap();
        let sh8 = cx.constant_u64(w64, 8).unwrap();
        let sh16 = cx.constant_u64(w64, 16).unwrap();
        let sh24 = cx.constant_u64(w64, 24).unwrap();
        let sh28 = cx.constant_u64(w64, 28).unwrap();

        let p0 = cx.zext(lo8, w64).unwrap();
        let mid8_z = cx.zext(mid8, w64).unwrap();
        let p1 = cx.shl(mid8_z, sh8).unwrap();
        let hi8_z = cx.zext(hi8, w64).unwrap();
        let p2 = cx.shl(hi8_z, sh16).unwrap();
        let p01 = cx.or(p0, p1).unwrap();
        let v541 = cx.or(p01, p2).unwrap();
        let v542 = cx.add(v541, c).unwrap();
        let out5 = cx.extract(v542, 20, w4).unwrap();

        let n6_z = cx.zext(nibs[6], w64).unwrap();
        let p3 = cx.shl(n6_z, sh24).unwrap();
        let v563 = cx.or(v541, p3).unwrap();
        let v564 = cx.add(v563, c).unwrap();
        let out6 = cx.extract(v564, 24, w4).unwrap();

        let n7_z = cx.zext(nibs[7], w64).unwrap();
        let p4 = cx.shl(n7_z, sh28).unwrap();
        let v585 = cx.or(v563, p4).unwrap();
        let v586 = cx.add(v585, c).unwrap();
        let out_lo20 = cx.extract(v542, 0, Width::new(20).unwrap()).unwrap();
        let out7 = cx.extract(v586, 28, w4).unwrap();
        let c5 = cx.concat(out5, out_lo20).unwrap();
        let c6 = cx.concat(out6, c5).unwrap();
        let word32 = cx.concat(out7, c6).unwrap();
        cx.zext(word32, w64).unwrap()
    }

    /// Specimen 3: Deep 20-round unrolled ChaCha20-like ARX DAG with nibble-assembled `rotl32`
    /// and partial-width adds finishes within `Budget::fuel(200_000)` without hitting
    /// `BudgetTerminated(PassWork)` and collapses the nibble rotations and duplicate adds.
    #[test]
    fn specimen_3_deep_20_round_arx_dag_within_budget() {
        let eng = deobf_engine();
        // 1. Prover-verified single obfuscated quarter-round step equivalence & collapse.
        {
            let mut cx = Context::new();
            let x32 = cx.symbol("x32", Width::W64).unwrap();
            let x33 = cx.symbol("x33", Width::W64).unwrap();
            let x36 = cx.symbol("x36", Width::W64).unwrap();
            let v469 = cx.symbol("v469", Width::W32).unwrap();
            let x32_lo = cx.extract(x32, 0, Width::W32).unwrap();
            let v474 = cx.add(v469, x32_lo).unwrap();
            let step = build_obf_arx_step(&mut cx, x33, v474, x36, 16);
            let before = dag_nodes(&mut cx, step);
            let out = eng.simplify(&mut cx, step).unwrap();
            assert_eq!(out.end, End::Completed);
            prove_equiv(&mut cx, step, out.expr);
            let after = dag_nodes(&mut cx, out.expr);
            assert!(
                after * 3 < before,
                "expected nibble-assembled rotl32+add to collapse >3x ({before} -> {after}): `{}`",
                cx.display(out.expr)
            );
        }

        // 2. Deep 20-round unrolled ChaCha20-style ARX DAG over 16 state inputs:
        // exercises true alternating ARX quarter-rounds (`a += b; d = rotl(d^a, 16); c += d;
        // b = rotl(b^c, 12); a += b; d = rotl(d^a, 8); c += d; b = rotl(b^c, 7)`) with
        // nibble-assembled `rotl32` and partial-width adds under a 3.2M `pass_work` budget.
        {
            let mut cx = Context::new();
            let mut st: Vec<Expr> = (0..16)
                .map(|i| cx.symbol(format!("s{i}"), Width::W64).unwrap())
                .collect();
            // 20 chained ARX quarter-round steps over 16 state inputs using ChaCha20's
            // column/diagonal mixing pattern (~800 nodes, < MAX_CONE = 1024).
            let qr = |cx: &mut Context,
                      st: &mut [Expr],
                      a: usize,
                      b: usize,
                      c: usize,
                      d: usize,
                      r: u16| {
                let a_lo = cx.extract(st[a], 0, Width::W32).unwrap();
                let b_lo = cx.extract(st[b], 0, Width::W32).unwrap();
                let sum_ab = cx.add(a_lo, b_lo).unwrap();
                let next_c = if r.is_multiple_of(4) {
                    build_obf_arx_step(cx, st[d], sum_ab, st[c], r)
                } else {
                    let d_lo = cx.extract(st[d], 0, Width::W32).unwrap();
                    let xr = cx.xor(d_lo, sum_ab).unwrap();
                    let lo_part = cx.extract(xr, 32 - r, Width::new(r).unwrap()).unwrap();
                    let hi_part = cx.extract(xr, 0, Width::new(32 - r).unwrap()).unwrap();
                    let rot = cx.concat(hi_part, lo_part).unwrap();
                    let rot_z = cx.zext(rot, Width::W64).unwrap();
                    let added = cx.add(rot_z, st[c]).unwrap();
                    let lo32 = cx.extract(added, 0, Width::W32).unwrap();
                    cx.zext(lo32, Width::W64).unwrap()
                };
                st[a] = cx.zext(sum_ab, Width::W64).unwrap();
                st[d] = next_c;
                st[c] = next_c;
            };
            let rots = [16u16, 12, 8, 7];
            for round in 0..20usize {
                let k = round % 4;
                let (a, b, c, d) = if round % 2 == 0 {
                    (k, 4 + k, 8 + k, 12 + k)
                } else {
                    (k, 4 + ((k + 1) % 4), 8 + ((k + 2) % 4), 12 + ((k + 3) % 4))
                };
                qr(&mut cx, &mut st, a, b, c, d, rots[round % 4]);
                // Mix `c` back into `b` so subsequent rounds alternate `Add <-> Xor/RotL`.
                let mixed_b = cx.xor(st[b], st[c]).unwrap();
                st[b] = mixed_b;
            }
            let root = st[8 + ((19 % 4 + 2) % 4)];
            let before = dag_nodes(&mut cx, root);
            assert!(
                (500..=1024).contains(&before),
                "expected 500..=1024-node 20-round DAG, got {before} nodes"
            );
            let deobf_only = Engine::builder()
                .builtin()
                .strategy(Strategy::deobfuscate())
                .build()
                .unwrap();
            struct PhaseLog(Vec<(u8, usize, u64, Option<crate::engine::Exhausted>)>);
            impl crate::engine::Observer for PhaseLog {
                fn event(&mut self, ev: crate::engine::Event<'_>) {
                    if let crate::engine::Event::PhaseEnd {
                        round,
                        phase,
                        spent,
                        stopped,
                        ..
                    } = ev
                    {
                        self.0.push((round, phase, spent.pass_work, stopped));
                    }
                }
            }
            let mut plog = PhaseLog(Vec::new());
            let d_out = deobf_only
                .run(
                    &mut cx,
                    &[root],
                    Run::default()
                        .with_per_call(Budget::fuel(200_000))
                        .with_observer(&mut plog),
                )
                .unwrap();
            let phase_summary: Vec<String> = plog
                .0
                .iter()
                .filter(|x| x.2 >= 5_000 || x.3.is_some())
                .map(|&(rd, ph, pw, st)| {
                    format!(
                        "r{rd}:{}:{pw}{}",
                        deobf_only.strategy().phases[ph].name(),
                        st.map(|s| format!("({s:?})")).unwrap_or_default()
                    )
                })
                .collect();
            let words_eng = engine(vec![Phase::Words]);
            let w_out = words_eng
                .run(
                    &mut cx,
                    &[root],
                    Run::default().with_per_call(Budget::fuel(200_000)),
                )
                .unwrap();
            let mut mlog = PhaseLog(Vec::new());
            let outcome = eng
                .run(
                    &mut cx,
                    &[root],
                    Run::default()
                        .with_per_call(Budget::default().with_pass_work(3_200_000))
                        .with_observer(&mut mlog),
                )
                .unwrap();
            let out = outcome.roots[0];
            let mba_phases: Vec<String> = mlog
                .0
                .iter()
                .filter(|x| x.2 >= 20_000 || x.3.is_some())
                .map(|&(rd, ph, pw, st)| {
                    format!(
                        "r{rd}:{}:{pw}{}",
                        eng.strategy().phases[ph].name(),
                        st.map(|s| format!("({s:?})")).unwrap_or_default()
                    )
                })
                .collect();
            assert!(
                !matches!(
                    out.end,
                    End::BudgetTerminated(crate::engine::Exhausted::PassWork)
                ),
                "deep 20-round ARX DAG must not hit BudgetTerminated(PassWork): {:?}, before={before}, after={}, deobf=({:?}, pw={}, after={}, phases={phase_summary:?}), words=({:?}, pw={}, after={}), mba_pw={}",
                out.end,
                dag_nodes(&mut cx, out.expr),
                d_out.roots[0].end,
                d_out.stats.pass_work,
                dag_nodes(&mut cx, d_out.roots[0].expr),
                w_out.roots[0].end,
                w_out.stats.pass_work,
                dag_nodes(&mut cx, w_out.roots[0].expr),
                outcome.stats.pass_work
            );
            let after = dag_nodes(&mut cx, out.expr);
            assert!(
                after * 2 < before,
                "expected 20-round ARX DAG to collapse substantially ({before} -> {after}), pass_work={}",
                outcome.stats.pass_work
            );
            let words_phase_pw: u64 = mlog
                .0
                .iter()
                .filter(|x| eng.strategy().phases[x.1].name() == "words")
                .map(|x| x.2)
                .sum();
            assert!(
                words_phase_pw < 500_000,
                "words phase should stay well under 500k pass_work via frontier lifting, spent {words_phase_pw} ({mba_phases:?})"
            );
            assert_eq!(
                d_out.roots[0].end,
                End::Completed,
                "Strategy::deobfuscate() hit budget: {:?}, pass_work={} ({phase_summary:?})",
                d_out.roots[0].end,
                d_out.stats.pass_work
            );
            assert_eq!(
                w_out.roots[0].end,
                End::Completed,
                "direct Phase::Words hit budget: {:?}, pass_work={}",
                w_out.roots[0].end,
                w_out.stats.pass_work
            );
            assert!(
                w_out.stats.pass_work < 1_000_000,
                "direct Phase::Words spent too much pass_work: {}",
                w_out.stats.pass_work
            );
            // Spot-check equivalence on deterministic concrete points.
            let mut rng = Rng(0x5eed_c4ac_4a20_u64);
            for _ in 0..32 {
                let mut map = std::collections::HashMap::new();
                for i in 0..16 {
                    map.insert(
                        SymbolKey::from(format!("s{i}")),
                        BitVec::wrapping_from_u64(Width::W64, rng.next()),
                    );
                }
                let vals = cx
                    .eval(
                        &[root, out.expr, d_out.roots[0].expr, w_out.roots[0].expr],
                        &map,
                    )
                    .unwrap();
                assert_eq!(vals[0], vals[1]);
                assert_eq!(vals[0], vals[2]);
                assert_eq!(vals[0], vals[3]);
            }
        }
    }

    /// Specimen 4: Single-input (`x: i32`) multi-select flag predicate collapses from 29 nodes
    /// to `x != 0xffffffff` (<= 5 nodes), verified by the native prover.
    #[test]
    fn specimen_4_single_input_multi_select_flag_predicate() {
        let eng = deobf_engine();
        let mut cx = Context::new();
        let src = "\
            let v2037 = extract<28, 1>(x:32) ^ ((trunc<29>(x) + 1:29) <s 0:29); \
            let v32   = 0xfffffffe:32 - x; \
            let v39   = select(v2037, 7:4, extract<28, 4>(v32)); \
            let v41   = 0x8ffffffe:32 - x; \
            let v2034 = select(v2037, extract<28, 4>(v41), 8:4); \
            let v45   = v39 <u v2034; \
            let v47   = select(v45, 8:4, 3:4); \
            let v49   = v32 <s 0:32; \
            let v51   = zext<4>(v49) + 7:4; \
            let v52   = v47 & v51; \
            (v52 == 0:4) | (v52 == 3:4)";
        let e = cx.parse(src, &ParseOptions::width(Width::W1)).unwrap();
        let out = eng.simplify(&mut cx, e).unwrap();
        assert_eq!(out.end, End::Completed);
        let want = cx
            .parse("x:32 != 0xffffffff:32", &ParseOptions::width(Width::W1))
            .unwrap();
        prove_equiv(&mut cx, e, out.expr);
        prove_equiv(&mut cx, out.expr, want);
        let n_after = dag_nodes(&mut cx, out.expr);
        assert!(
            n_after <= 5,
            "expected <= 5 nodes, got {n_after} (`{}`)",
            cx.display(out.expr)
        );
    }

    /// Specimen 5: `i128` SIMD broadcast-multiply slice extraction (`b7, b6, b5`, lane-0 non-zero
    /// offset, shifted multiplier with `!k.bit(0)`, and multi-lane concat).
    #[test]
    fn specimen_5_i128_broadcast_multiply_slice_extraction() {
        let eng = deobf_engine();
        let mut cx = Context::new();
        let x = cx.symbol("x", Width::W32).unwrap();
        let v76 = cx.zext(x, Width::W128).unwrap();
        let m = cx
            .constant_u128(Width::W128, 0x0000_0001_0000_0001_0000_0001_0000_0001u128)
            .unwrap();
        let v791 = cx.mul(v76, m).unwrap();
        let c = cx
            .constant_u128(Width::W128, 0x0000_0007_0000_0006_0000_0005_0000_0004u128)
            .unwrap();
        let v793 = cx.or(v791, c).unwrap();

        for (lo, tag) in [(96u16, 7u64), (64, 6), (32, 5)] {
            let lane = cx.extract(v793, lo, Width::W8).unwrap();
            let out = eng.simplify(&mut cx, lane).unwrap();
            assert_eq!(out.end, End::Completed);
            let x8 = cx.extract(x, 0, Width::W8).unwrap();
            let tag_c = cx.constant_u64(Width::W8, tag).unwrap();
            let want = cx.or(x8, tag_c).unwrap();
            prove_equiv(&mut cx, lane, out.expr);
            prove_equiv(&mut cx, out.expr, want);
            let n_after = dag_nodes(&mut cx, out.expr);
            assert!(
                n_after <= 4,
                "expected lane @{lo} to collapse to `trunc<8>(x) | {tag}`, got `{}`",
                cx.display(out.expr)
            );
        }

        // Lane 0 at non-zero byte offset (`lo = 8 < used = 32`).
        let lane0_b1 = cx.extract(v791, 8, Width::W8).unwrap();
        let out_b1 = eng.simplify(&mut cx, lane0_b1).unwrap();
        let want_b1 = cx.extract(x, 8, Width::W8).unwrap();
        prove_equiv(&mut cx, lane0_b1, out_b1.expr);
        assert_eq!(out_b1.expr, want_b1);

        // Shifted broadcast multiplier (`!k.bit(0)`).
        let m_sh = cx
            .constant_u128(Width::W128, 0x0000_0001_0000_0001_0000_0001_0000_0000u128)
            .unwrap();
        let prod_sh = cx.mul(v76, m_sh).unwrap();
        let lane_sh = cx.extract(prod_sh, 96, Width::W8).unwrap();
        let out_sh = eng.simplify(&mut cx, lane_sh).unwrap();
        let want_sh = cx.extract(x, 0, Width::W8).unwrap();
        prove_equiv(&mut cx, lane_sh, out_sh.expr);
        assert_eq!(out_sh.expr, want_sh);

        // Multi-lane concat of broadcast lanes eliminates the i128 Mul even with 3 readers.
        let m7 = cx.extract(v791, 96, Width::W8).unwrap();
        let m6 = cx.extract(v791, 64, Width::W8).unwrap();
        let m5 = cx.extract(v791, 32, Width::W8).unwrap();
        let m65 = cx.concat(m6, m5).unwrap();
        let packed = cx.concat(m7, m65).unwrap();
        let out_packed = eng.simplify(&mut cx, packed).unwrap();
        prove_equiv(&mut cx, packed, out_packed.expr);
        assert_eq!(
            count_op(&cx, out_packed.expr, crate::expr::OpCode::Mul),
            0,
            "expected multi-lane concat to eliminate i128 Mul: `{}`",
            cx.display(out_packed.expr)
        );
    }
}

/// A ripple of `n` digit sums of 4 bits, each 5 bits wide with its carry out on top and
/// the carry in its top bit shifted down (`(s >>u 4)`, or `s <s 0` with `slt`): digit `k`
/// adds `x(k)`, `y(k)` and the carry, the digits joined by `concat`, the top one whole
/// (its carry out too) with `top`.
fn ripple(
    n: u32,
    x: &dyn Fn(u32) -> String,
    y: &dyn Fn(u32) -> String,
    slt: bool,
    top: bool,
) -> String {
    let mut lets = Vec::new();
    for k in 0..n {
        let carry = match (k, slt) {
            (0, _) => String::new(),
            (_, false) => format!(" + (%{} >>u 4)", k - 1),
            (_, true) => format!(" + zext<5>(%{} <s 0)", k - 1),
        };
        lets.push(format!(
            "let %{k} = zext<5>({}) + zext<5>({}){carry};",
            x(k),
            y(k)
        ));
    }
    let mut word = "trunc<4>(%0)".to_string();
    for k in 1..n {
        let digit = if k == n - 1 && top {
            format!("%{k}")
        } else {
            format!("trunc<4>(%{k})")
        };
        word = format!("concat({digit}, {word})");
    }
    format!("{} {word}", lets.join(" "))
}

/// `e` and `r` at each assignment of the symbols to the values in `at` (by name, all of
/// them for each), then at random ones.
fn agree(cx: &mut Context, e: Expr, r: Expr, at: &[u64], rng: &mut Rng) {
    let syms = cx.symbols_in(&[e, r]).unwrap();
    let keys: Vec<(SymbolKey, Width)> = syms
        .iter()
        .map(|&s| {
            (
                cx.symbol_key(s).unwrap().clone(),
                cx.symbol_width(s).unwrap(),
            )
        })
        .collect();
    let mut rows: Vec<Vec<u64>> = Vec::new();
    for &v in at {
        for &u in at {
            rows.push(
                (0..keys.len())
                    .map(|i| if i % 2 == 0 { v } else { u })
                    .collect(),
            );
        }
    }
    for _ in 0..512 {
        rows.push(keys.iter().map(|_| rng.next()).collect());
    }
    for row in rows {
        let vals: Vec<(SymbolKey, BitVec)> = keys
            .iter()
            .zip(&row)
            .map(|((k, w), &v)| (k.clone(), BitVec::wrapping_from_u64(*w, v)))
            .collect();
        let env =
            crate::FnEnv(|k: &SymbolKey, _| vals.iter().find(|(kk, _)| kk == k).map(|(_, v)| *v));
        let got = cx.eval(&[e, r], &env).unwrap();
        assert_eq!(got[0], got[1], "{} at {vals:?}", cx.display(e));
    }
}

fn nodes(cx: &mut Context, e: Expr) -> u32 {
    match cx.dag_size(&[e], 1 << 20).unwrap() {
        crate::expr::Bounded::Exact(n) => n,
        other => panic!("{other:?}"),
    }
}

/// Boundary values of the symbols: 0, all ones, the sign bits of 32 and 64 bits, values
/// that carry through every digit.
const EDGES: [u64; 7] = [
    0,
    u64::MAX,
    1 << 63,
    1 << 31,
    0x0fff_ffff_ffff_ffff,
    0x7fff_ffff,
    0x8000_0001,
];

#[test]
fn words_reads_digit_sums_that_cannot_carry_out_as_the_word() {
    // Each digit sum is 5 bits and below 32: its wrap is none. The digits of `a` and `c`
    // and the carries between them are then the sum of the words, with the carry out of
    // the top digit too, and with a complement taken digit by digit.
    let eng = engine(vec![Phase::Words]);
    let mut rng = Rng(0x2b1);
    let a = |k: u32| format!("extract<{}, 4>(a:32)", 4 * k);
    let na = |k: u32| format!("~extract<{}, 4>(a:32)", 4 * k);
    let c = |k: u32| format!("extract<{}, 4>(c:32)", 4 * k);
    for (src, most) in [
        (ripple(4, &a, &c, false, false), 5),
        (ripple(4, &a, &c, true, true), 7),
        (ripple(4, &na, &c, false, true), 9),
    ] {
        let mut cx = Context::new();
        let e = cx
            .parse(&src, &ParseOptions::width(Width::new(16).unwrap()))
            .unwrap();
        let r = eng.simplify(&mut cx, e).unwrap().expr;
        assert!(nodes(&mut cx, r) <= most, "{src}\n  got {}", cx.display(r));
        agree(&mut cx, e, r, &EDGES, &mut rng);
    }
}

#[test]
fn words_reads_digits_of_the_xor_of_a_product_with_its_shift_as_one_word() {
    // `~(m ^ (m >>u 7)) + u` in digits of 4 bits, `m` a product: digit `k` XORs the digits of
    // `m` at `4k` and `4k + 7`, the top ones the sign bit of `m` (`zext<4>(m <s 0)`) and
    // nothing, the top digit kept with its carry out. Each digit is a slice of the one XOR,
    // and the digits join into the sum of the words.
    let m = "(p:32 * 0x94d049bb)";
    let x = |k: u32| match k {
        6 => format!("~(zext<4>({m} <s 0) ^ extract<24, 4>({m}))"),
        7 => format!("~extract<28, 4>({m})"),
        _ => format!(
            "~(extract<{}, 4>({m}) ^ extract<{}, 4>({m}))",
            4 * k,
            4 * k + 7
        ),
    };
    let u = |k: u32| format!("extract<{}, 4>(u:32)", 4 * k);
    let src = ripple(8, &x, &u, true, true);
    let eng = engine(vec![Phase::Words]);
    let mut cx = Context::new();
    let e = cx
        .parse(&src, &ParseOptions::width(Width::new(33).unwrap()))
        .unwrap();
    let before = nodes(&mut cx, e);
    let r = eng.simplify(&mut cx, e).unwrap().expr;
    assert!(
        nodes(&mut cx, r) <= 16,
        "{before} nodes -> {}",
        cx.display(r)
    );
    let mut rng = Rng(0x2b2);
    agree(&mut cx, e, r, &EDGES, &mut rng);
    // Digits of the product cut at other bits than the XOR's word has (`4k + 6` at the
    // second digit): no word of the others; whatever is read stays the value.
    let off = |k: u32| match k {
        1 => format!("~(extract<4, 4>({m}) ^ extract<10, 4>({m}))"),
        _ => x(k),
    };
    let src = ripple(8, &off, &u, true, true);
    let mut cx = Context::new();
    let e = cx
        .parse(&src, &ParseOptions::width(Width::new(33).unwrap()))
        .unwrap();
    let r = eng.simplify(&mut cx, e).unwrap().expr;
    agree(&mut cx, e, r, &EDGES, &mut rng);
}

#[test]
fn words_writes_high_bits_of_a_product_as_bits_of_its_high_half() {
    // `umulhi(x, c)` is `floor(x·c / 2^64)`: the bits of `x·c` from 104 up are its bits
    // from 40 up, not a slice of the 127-bit product written anew.
    let eng = engine(vec![Phase::Words]);
    let src = "umulhi(x:64, 0x47ae147ae147ae15) \
               + zext<64>(extract<104, 23>(zext<127>(x) * 0x47ae147ae147ae15))";
    let mut cx = Context::new();
    let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
    let r = eng.simplify(&mut cx, e).unwrap().expr;
    assert!(nodes(&mut cx, r) <= 6, "{}", cx.display(r));
    let mut rng = Rng(0x2b3);
    agree(&mut cx, e, r, &EDGES, &mut rng);
}

#[test]
fn words_drops_a_mask_a_scaled_digit_of_a_product_xor_stays_under() {
    // The low 9 bits of `m ^ (m >>u 33)`, `m` a product, scaled by 24 and offset: the sum
    // stays below the next multiple of `2^14`, so the mask keeps all of it, and the digit
    // stays a 9-bit XOR.
    let eng = engine(vec![Phase::Words]);
    let m = "(p:64 * 0xff51afd7ed558ccd)";
    let src = format!(
        "(zext<64>(extract<33, 9>({m}) ^ trunc<9>({m})) * 24 + 0x180714ee0 & 16376) + 0x180714008"
    );
    let want = format!("zext<64>(extract<33, 9>({m}) ^ trunc<9>({m})) * 24 + 0x180714ee8");
    let mut cx = Context::new();
    let o = ParseOptions::width(Width::W64);
    let e = cx.parse(&src, &o).unwrap();
    let want = cx.parse(&want, &o).unwrap();
    let r = eng.simplify(&mut cx, e).unwrap().expr;
    assert!(
        nodes(&mut cx, r) <= nodes(&mut cx, want),
        "{}",
        cx.display(r)
    );
    let mut rng = Rng(0x2b4);
    agree(&mut cx, e, r, &EDGES, &mut rng);
}
