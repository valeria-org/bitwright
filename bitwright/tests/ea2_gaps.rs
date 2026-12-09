#![cfg(all(feature = "mba", feature = "prove"))]

use std::sync::Arc;

use bitwright::engine::{Budget, Engine, Run, Sharing, Strategy, Verify};
use bitwright::mba::{MbaConfig, MbaTrust, NoCache};
use bitwright::prove::{self, Outcome};
use bitwright::{BinOp, BitVec, Context, Expr, ParseOptions, Width};

fn make_engine(with_mba: bool, verify: Verify) -> Engine {
    let mut strat = Strategy::deobfuscate().with_sharing(Sharing::Ignored);
    if with_mba {
        let mba = MbaConfig::default().with_trust(MbaTrust::default());
        strat = strat.with_mba(mba);
    }
    Engine::builder()
        .builtin()
        .mba_cache(Arc::new(NoCache))
        .verify(verify)
        .strategy(strat)
        .build()
        .expect("engine")
}

fn simplify_and_prove(
    cx: &mut Context,
    e: Expr,
    with_mba: bool,
    verify: Verify,
    budget: Budget,
) -> Expr {
    let eng = make_engine(with_mba, verify);
    let res = eng
        .run(cx, &[e], Run::default().with_per_call(budget))
        .expect("run");
    let out = res.roots[0].expr;
    let eq = prove::equal(cx, e, out, &Default::default()).expect("prove");
    assert!(
        matches!(eq, Outcome::Proved(_)),
        "not proved equal:\n  in:  {}\n  out: {}",
        cx.display(e),
        cx.display(out)
    );
    out
}

fn simplify_src(src: &str, w: Width, with_mba: bool) -> (Context, Expr, Expr) {
    let mut cx = Context::new();
    let e = cx
        .parse(src, &ParseOptions::width(w))
        .unwrap_or_else(|err| panic!("parse failed for `{src}`: {err}"));
    let out = simplify_and_prove(
        &mut cx,
        e,
        with_mba,
        Verify::strict(),
        Budget::fuel(1 << 20),
    );
    (cx, e, out)
}

fn assert_proved_equal_src(cx: &mut Context, actual: Expr, expected_src: &str, w: Width) {
    let expected = cx
        .parse(expected_src, &ParseOptions::width(w))
        .unwrap_or_else(|err| panic!("parse expected `{expected_src}`: {err}"));
    let eq = prove::equal(cx, actual, expected, &Default::default()).expect("prove");
    assert!(
        matches!(eq, Outcome::Proved(_)),
        "expected `{expected_src}`, got `{}`",
        cx.display(actual)
    );
}

#[test]
fn gap1_linear_mba_over_scaled_mul_subatoms() {
    // Switch 1 case 0 exact reproducer:
    // u = rotl(x ^ 0x92b63b8805de6280, 29)
    // 0xaf15d673c6e1e300 + 0x50ea298c391e1d00 == 2^64, tz >= 8.
    let case0 = "(((x >>u 27) & 0xe0) | (rotl(x ^ 0x92b63b8805de6280, 29) * 0xaf15d673c6e1e300)) \
                 + (((rotl(x ^ 0x92b63b8805de6280, 29) * 0x50ea298c391e1d00) | 0xf1e668acc9457d00) << 1) \
                 + 0x8e19975336ba8300";
    let want0 = "((rotl(x ^ 0x92b63b8805de6280, 29) * 0x50ea298c391e1d00) | ((x >>u 27) & 0xe0)) ^ 0x71e668acc9457d00";
    for with_mba in [false, true] {
        let (mut cx, _, out) = simplify_src(case0, Width::W64, with_mba);
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains('+') && !rendered.contains('-'),
            "case0 (mba={with_mba}) left arithmetic: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, want0, Width::W64);
    }

    // Odd M1 and -M1 with non-uniform constant mask:
    // 2 * ((u * M) | C) + (u * (-M)) - C == (u * M) ^ C
    let m1 = 0x50ea_298c_391e_1d03u64;
    let neg_m1 = m1.wrapping_neg();
    let c = 0xf1e6_68ac_c945_7d15u64;
    let odd_src =
        format!("(((rotl(x, 17) * {m1:#x}) | {c:#x}) << 1) + (rotl(x, 17) * {neg_m1:#x}) - {c:#x}");
    let odd_want = format!("(rotl(x, 17) * {m1:#x}) ^ {c:#x}");
    let (mut cx, _, out) = simplify_src(&odd_src, Width::W64, true);
    let rendered = cx.display(out).to_string();
    assert!(
        !rendered.contains('+') && !rendered.contains('-'),
        "odd M1/-M1 left arithmetic: {rendered}"
    );
    assert_proved_equal_src(&mut cx, out, &odd_want, Width::W64);

    // M2 == 2^k * M1 scalar multiple relation:
    // ((u * M1) | C) * 2 - (u * (2 * M1)) == ((u * M1) ^ C) + C - (u * M1)
    // Simpler exact collapse: ((u * M1) ^ (u * (4 * M1))) + 2 * ((u * M1) & (u * (4 * M1))) == u * (5 * M1)
    let m_base = 0x1357_9bdf_2468_ace0u64;
    let m_4 = m_base.wrapping_mul(4);
    let m_5 = m_base.wrapping_mul(5);
    let pow2_src = format!(
        "((u * {m_base:#x}) ^ (u * {m_4:#x})) + (((u * {m_base:#x}) & (u * {m_4:#x})) << 1)"
    );
    let pow2_want = format!("u * {m_5:#x}");
    let (mut cx, _, out) = simplify_src(&pow2_src, Width::W64, true);
    let rendered = cx.display(out).to_string();
    assert!(
        !rendered.contains('^') && !rendered.contains('&') && !rendered.contains('+'),
        "M2 == 2^k * M1 left bitwise/add: {rendered}"
    );
    assert_proved_equal_src(&mut cx, out, &pow2_want, Width::W64);

    // M2 == -3 * M1 relation:
    // 3 * ((u * M1) | C) + (u * (-3 * M1)) - 3 * C == 0? No: (A|C) = A + C - (A&C), so
    // 3 * ((u * M1) & C) + 3 * ((u * M1) | C) + (u * (-3 * M1)) - 3 * C == 0.
    let m_neg3 = m_base.wrapping_mul(3u64.wrapping_neg());
    let c3 = c.wrapping_mul(3);
    let mul3_src = format!(
        "((u * {m_base:#x}) & {c:#x}) * 3 + ((u * {m_base:#x}) | {c:#x}) * 3 + (u * {m_neg3:#x}) - {c3:#x}"
    );
    let (cx, _, out) = simplify_src(&mul3_src, Width::W64, true);
    assert!(
        cx.as_const(out).unwrap().is_some_and(|v| v.is_zero()),
        "expected 0 for M2 == -3*M1 cancellation, got {}",
        cx.display(out)
    );
}

#[test]
fn gap2_msb_carry_free_add_sub_to_xor() {
    // Exact 6-switch-case reproducer (+ 2^63 and - 2^63).
    for op in ["+", "-"] {
        let src = format!(
            "((((rotl(x ^ 0x92b63b8805de6280, 29) * 0x59a1081a330e1d00) | ((x >>u 27) & 0xe0)) ^ 0x7506421577d05880) {op} 0x8000000000000000)"
        );
        let want = "((rotl(x ^ 0x92b63b8805de6280, 29) * 0x59a1081a330e1d00) | ((x >>u 27) & 0xe0)) ^ 0xf506421577d05880";
        for with_mba in [false, true] {
            let (mut cx, _, out) = simplify_src(&src, Width::W64, with_mba);
            let rendered = cx.display(out).to_string();
            assert!(
                !rendered.contains('+') && !rendered.contains('-'),
                "MSB {op} 2^63 (mba={with_mba}) left arithmetic: {rendered}"
            );
            assert_proved_equal_src(&mut cx, out, want, Width::W64);
        }
    }

    // Standalone `y ± 2^{w-1} -> y ^ 2^{w-1}` across W8, W32, W64, W128.
    for (w, msb) in [
        (Width::W8, "0x80"),
        (Width::W32, "0x80000000"),
        (Width::W64, "0x8000000000000000"),
        (Width::W128, "0x80000000000000000000000000000000"),
    ] {
        for op in ["+", "-"] {
            let src = format!("y {op} {msb}");
            let (mut cx, _, out) = simplify_src(&src, w, false);
            let rendered = cx.display(out).to_string();
            assert!(
                rendered.contains('^') && !rendered.contains(" + ") && !rendered.contains(" - "),
                "width {w} `{src}` did not fold to XOR: {rendered}"
            );
            assert_proved_equal_src(&mut cx, out, &format!("y ^ {msb}"), w);
        }
    }

    // Negative soundness check: adding 2^62 CAN carry into bit 63 and must NOT fold to XOR.
    let (cx, _, out) = simplify_src(
        "(y ^ 0x123456789abcdef0) + 0x4000000000000000",
        Width::W64,
        false,
    );
    assert!(
        cx.display(out).to_string().contains('+'),
        "adding 2^62 must keep arithmetic: {}",
        cx.display(out)
    );
}

#[test]
fn gap3_low_bit_carry_and_borrow_barriers() {
    // Reproducer A: Switch 1 case 0x18 and case 0x14.
    let case18 = "((rotl(x, 37) ^ 0xbbcc501256c7712e) & 0xe0) \
                  + ((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) ^ 0x636fffbdd1be5f80) \
                  + 0x7fffffffffffff80";
    let case14 = "((rotl(x, 37) ^ 0xbbcc501256c7712e) & 0xe0) \
                  + ((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) ^ 0x636fffbdd1be5fc0) \
                  + 0x7fffffffffffff40";
    let want_3a = "((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) | (rotl(x, 37) & 0xe0)) ^ 0xe36fffbdd1be5f20";
    for (name, src) in [("case0x18", case18), ("case0x14", case14)] {
        for with_mba in [false, true] {
            let (mut cx, _, out) = simplify_src(src, Width::W64, with_mba);
            let rendered = cx.display(out).to_string();
            assert!(
                !rendered.contains('+') && !rendered.contains('-'),
                "{name} (mba={with_mba}) left arithmetic: {rendered}"
            );
            assert_proved_equal_src(&mut cx, out, want_3a, Width::W64);
        }
    }

    // Reproducer B: Switch 2 case 0x54 (De Morgan + `- 1` borrow barrier).
    let case54 = "(((((rotl(x, 54) & 0xe0) ^ 0xffffffffffffff7f) \
                   & ~(((rotl(x, 54) ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300)) \
                  ^ 0xa02b5b6d7da80d9e) - 1)";
    let want54 = "((((rotl(x, 54) ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300) | (rotl(x, 54) & 0xe0)) ^ 0x5fd4a4928257f2e0";
    for with_mba in [false, true] {
        let (mut cx, _, out) = simplify_src(case54, Width::W64, with_mba);
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains('+') && !rendered.contains('-') && !rendered.contains('~'),
            "case0x54 (mba={with_mba}) left add/sub/not: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, want54, Width::W64);
    }

    // Reproducer C: Switch 1 case 8 (`(p - 1) ^ K` where p & 0xff == 0).
    let case8 = "(((x >>u 27) ^ 0xc0) & 0xe0) \
                 | ((((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) - 1) ^ 0xa02beb6d7da83dff))";
    let want8 = "(((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0xfe3d55cae8bee500) ^ ((x >>u 27) & 0xe0) ^ 0x5fd414928257c2c0";
    let (mut cx, _, out) = simplify_src(case8, Width::W64, true);
    let rendered = cx.display(out).to_string();
    assert!(
        !rendered.contains('+') && !rendered.contains('-'),
        "case8 left arithmetic: {rendered}"
    );
    assert_proved_equal_src(&mut cx, out, want8, Width::W64);

    // Non-`mul` `p` with `p & 0xff == 0` in `((x >>u 27 ^ 0xc0) & 0xe0) | ((p - 1) ^ ...ff)`.
    let case8_shift = "(((x >>u 27) ^ 0xc0) & 0xe0) | ((((y << 8) - 1) ^ 0xa02beb6d7da83dff))";
    let (mut cx, _, out) = simplify_src(case8_shift, Width::W64, true);
    assert_proved_equal_src(
        &mut cx,
        out,
        "(-(y << 8)) ^ ((x >>u 27) & 0xe0) ^ 0x5fd414928257c2c0",
        Width::W64,
    );
    assert!(
        !cx.display(out).to_string().contains("0xa02beb6d7da83dff"),
        "expected low-byte cancellation on ((y << 8) - 1) ^ K, got {}",
        cx.display(out)
    );

    // Non-`mul` `p` with `p & 0xff == 0` in `(p + C) ^ K` low-byte cancellation.
    let low_cancel = "(((y << 8) + 0x12345) ^ 0xabcd0045)";
    let (mut cx, _, out) = simplify_src(low_cancel, Width::W64, false);
    assert_proved_equal_src(
        &mut cx,
        out,
        "((y << 8) + 0x12300) ^ 0xabcd0000",
        Width::W64,
    );
    let rendered = cx.display(out).to_string();
    assert!(
        !rendered.contains("0x12345") && !rendered.contains("0xabcd0045"),
        "expected low-byte cancellation on (p + C) ^ K, got {rendered}"
    );

    // Negative soundness check: when bit 0..5 can be 0 before `- 1`, borrow CAN cross bit 5!
    let unsafe_borrow = "(((((rotl(x, 54) & 0xe0) ^ 0xffffffffffffff7f) \
                          & ~(((rotl(x, 54) ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300)) \
                         ^ 0xa02b5b6d7da80d9f) - 1)";
    let (cx, _, out) = simplify_src(unsafe_borrow, Width::W64, false);
    assert!(
        cx.display(out).to_string().contains('-') || cx.display(out).to_string().contains('+'),
        "unsafe borrow crossing bit 5 must preserve arithmetic: {}",
        cx.display(out)
    );
}

#[test]
fn gap4_rotation_and_truncation_across_scaled_arithmetic() {
    // Reproducer 4A: rotl(((uint64_t)b + 1) * 2^48, 16) -> zext<64>(b) + 1.
    for src in [
        "rotl((zext<64>(b:1) + 1) * 0x1000000000000, 16)",
        "rotr((zext<64>(b:1) + 1) * 0x1000000000000, 48)",
        "rotl((zext<64>(b:1) + 1) << 48, 16)",
    ] {
        for with_mba in [false, true] {
            let (mut cx, _, out) = simplify_src(src, Width::W64, with_mba);
            assert_eq!(
                cx.display(out).to_string(),
                "zext<64>(b) + 1",
                "4A `{src}` (mba={with_mba})"
            );
            assert_proved_equal_src(&mut cx, out, "zext<64>(b:1) + 1", Width::W64);
        }
    }

    // Wider 8-bit small value still fits in 16 bits.
    let (cx, _, out) = simplify_src(
        "rotl((zext<64>(x8:8) + 1) * 0x1000000000000, 16)",
        Width::W64,
        false,
    );
    assert_eq!(cx.display(out).to_string(), "zext<64>(x8) + 1");

    // Negative soundness check: 32-bit input does NOT fit in 16 bits, so mask/trunc must remain.
    let (mut cx, _, out) = simplify_src(
        "rotl((zext<64>(x32:32) + 1) * 0x1000000000000, 16)",
        Width::W64,
        false,
    );
    assert_proved_equal_src(&mut cx, out, "zext<64>(trunc<16>(x32) + 1)", Width::W64);
    assert_ne!(cx.display(out).to_string(), "zext<64>(x32) + 1");

    // Reproducer 4B: narrowed constant-chain cancellation (both parsed and built via Context API).
    let (cx, _, out) = simplify_src(
        "trunc<8>((zext<64>(zext<16>(x8:8)) + 0x21b3) + 0xeec7dfcefbe1de4d)",
        Width::W64,
        true,
    );
    assert_eq!(cx.display(out).to_string(), "x8");

    {
        let mut cx = Context::new();
        let x8 = cx.symbol("x8", Width::W8).unwrap();
        let z16 = cx.zext(x8, Width::W16).unwrap();
        let z64 = cx.zext(z16, Width::W64).unwrap();
        let c1 = cx
            .constant(&BitVec::wrapping_from_u64(Width::W64, 0x21b3))
            .unwrap();
        let c2 = cx
            .constant(&BitVec::wrapping_from_u64(
                Width::W64,
                0xeec7_dfce_fbe1_de4d,
            ))
            .unwrap();
        let s1 = cx.bin(BinOp::Add, z64, c1).unwrap();
        let s2 = cx.bin(BinOp::Add, s1, c2).unwrap();
        let tr = cx.trunc(s2, Width::W8).unwrap();
        let out = simplify_and_prove(&mut cx, tr, false, Verify::strict(), Budget::fuel(1 << 20));
        assert_eq!(out, x8);
    }

    // Reproducer 4C: rotation wrapper unwrap over MBA-spelled rotl(lo, 9).
    for src in [
        "rotl((((lo << 9) + ((lo >>u 55) << 1) - ((lo >>u 55) & ((x << 14) + 0x3ff))) + 0x2e2) + 0xfffffffffffffd1e, 55)",
        "let t = (((lo << 9) + ((lo >>u 55) << 1) - ((lo >>u 55) & ((x << 14) + 0x3ff))) + 0x2e2) + 0xfffffffffffffd1e; (t << 55) | (t >>u 9)",
    ] {
        for with_mba in [false, true] {
            let (cx, _, out) = simplify_src(src, Width::W64, with_mba);
            assert_eq!(cx.display(out).to_string(), "lo", "4C (mba={with_mba})");
        }
    }
}

#[test]
fn gap5_subword_slice_reassembly_and_pext_pdep() {
    // 5A: Intermediate sum S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000.
    // Note S mod 2^56 = ((zext<64>(x32) << 23) ^ 0x6c1bc4b3000000) + 0x000fd65f7f800000 <= 0x008fd65f7f000000 < 2^56
    // (provably in [0, 2^56) over Z with no wraparound carry past bit 55).
    let want_5a_full = "((zext<64>(x32:32) ^ 0xd8378966) << 3) + 0x3b0fd65f7f8";
    let want_5a_mod56 = "((zext<64>(x32:32) ^ 0xd8378966) << 3) + 0xfd65f7f8";

    for (src, want_5a) in [
        (
            "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; S >>u 20",
            want_5a_full,
        ),
        (
            "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; zext<64>(extract<20, 36>(S))",
            want_5a_mod56,
        ),
        // Byte-slice reassembly via concat(extract) of the 7 low bytes (56 bits) then `>>u 20`.
        (
            "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; \
             let reasm = concat(0:8, concat(extract<48, 8>(S), concat(extract<40, 8>(S), \
               concat(extract<32, 8>(S), concat(extract<24, 8>(S), concat(extract<16, 8>(S), \
                 concat(extract<8, 8>(S), extract<0, 8>(S)))))))); \
             reasm >>u 20",
            want_5a_mod56,
        ),
        // Byte-slice reassembly via lshr/shl/and/or over the Z-bounded 56-bit range.
        (
            "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; \
             let b2 = (S >>u 20) & 0xf; \
             let b3 = ((S >>u 24) & 0xff) << 4; \
             let b4 = ((S >>u 32) & 0xff) << 12; \
             let b5 = ((S >>u 40) & 0xff) << 20; \
             let b6 = ((S >>u 48) & 0xff) << 28; \
             b2 | b3 | b4 | b5 | b6",
            want_5a_mod56,
        ),
        // Explicit Z-bounded mask `(S & 0x00ffffffffffffff) >>u 20`.
        (
            "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; \
             (S & 0x00ffffffffffffff) >>u 20",
            want_5a_mod56,
        ),
    ] {
        let (mut cx, _, out) = simplify_src(src, Width::W64, true);
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains("concat")
                && !rendered.contains(">>u")
                && !rendered.contains("extract")
                && !rendered.contains('&'),
            "5A slice reassembly did not collapse to linear arithmetic: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, want_5a, Width::W64);
    }

    // Negative soundness check for 5A: when the constant pushes S past 2^56, the 56-bit mask MUST NOT be dropped!
    let wrap_src = "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x00ff000000000000; \
                    (S & 0x00ffffffffffffff) >>u 20";
    let (mut cx, _, out) = simplify_src(wrap_src, Width::W64, false);
    // Soundness is already checked by `simplify_src`'s `prove::equal`; verify it is NOT equal to the unmasked shift.
    let unmasked = cx
        .parse(
            "((zext<64>(x32:32) ^ 0xd8378966) << 3) + 0x00ff0000000",
            &ParseOptions::width(Width::W64),
        )
        .unwrap();
    assert!(
        matches!(
            prove::equal(&mut cx, out, unmasked, &Default::default()).unwrap(),
            Outcome::Refuted(_)
        ),
        "wrapping 56-bit sum must not drop top-bit wraparound"
    );

    // 5B: Constant-mask `pext`/`pdep` lowering & MBA composition.
    // 1. Same-mask distribution over bitwise ops.
    for (src, want) in [
        (
            "pext(x, 0x00ff00ff00ff00ff) ^ pext(y, 0x00ff00ff00ff00ff)",
            "pext(x ^ y, 0x00ff00ff00ff00ff)",
        ),
        (
            "pdep(x, 0x00ff00ff00ff00ff) | pdep(y, 0x00ff00ff00ff00ff)",
            "pdep(x | y, 0x00ff00ff00ff00ff)",
        ),
    ] {
        let (mut cx, _, out) = simplify_src(src, Width::W64, false);
        assert_eq!(
            cx.display(out).to_string().matches("pext").count()
                + cx.display(out).to_string().matches("pdep").count(),
            1,
            "expected single distributed pext/pdep, got {}",
            cx.display(out)
        );
        assert_proved_equal_src(&mut cx, out, want, Width::W64);
    }

    // 2. Single-run masked `pext` / `pdep` lowers to single shift + mask.
    {
        let (mut cx, _, out) =
            simplify_src("pext(x, 0x00ff00ff00ff00ff) & 0xff00", Width::W64, false);
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains("pext"),
            "expected pext lowered: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, "(x >>u 8) & 0xff00", Width::W64);
    }
    {
        let (mut cx, _, out) = simplify_src(
            "pdep(x, 0x00ff00ff00ff00ff) & 0x00ff0000",
            Width::W64,
            false,
        );
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains("pdep"),
            "expected pdep lowered: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, "(x & 0xff00) << 8", Width::W64);
    }

    // 3. Linear MBA over `pdep` collapses cleanly.
    {
        let (mut cx, _, out) = simplify_src(
            "pdep(a, 0xff00ff) + pdep(b, 0xff00ff) - ((pdep(a, 0xff00ff) & pdep(b, 0xff00ff)) << 1)",
            Width::W64,
            true,
        );
        let rendered = cx.display(out).to_string();
        assert!(
            !rendered.contains('+') && !rendered.contains('-'),
            "pdep linear MBA left arithmetic: {rendered}"
        );
        assert_proved_equal_src(&mut cx, out, "pdep(a ^ b, 0xff00ff)", Width::W64);
    }

    // 4. Multi-run constant-mask `pext` and `pdep` cancelling against grouped bit-run shifts in linear MBA.
    for src in [
        "pext(x, 0x00ff00ff) - ((x & 0xff) | ((x >>u 8) & 0xff00))",
        "pdep(x, 0x00ff00ff) - ((x & 0xff) | ((x & 0xff00) << 8))",
    ] {
        let (cx, _, out) = simplify_src(src, Width::W64, true);
        assert!(
            cx.as_const(out).unwrap().is_some_and(|v| v.is_zero()),
            "expected 0 for `{src}`, got {}",
            cx.display(out)
        );
    }
}

#[test]
fn determinism_nocache_and_bounded_budget() {
    let cases = [
        "(((x >>u 27) & 0xe0) | (rotl(x ^ 0x92b63b8805de6280, 29) * 0xaf15d673c6e1e300)) \
         + (((rotl(x ^ 0x92b63b8805de6280, 29) * 0x50ea298c391e1d00) | 0xf1e668acc9457d00) << 1) \
         + 0x8e19975336ba8300",
        "((rotl(x, 37) ^ 0xbbcc501256c7712e) & 0xe0) \
         + ((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) ^ 0x636fffbdd1be5f80) \
         + 0x7fffffffffffff80",
        "(((((rotl(x, 54) & 0xe0) ^ 0xffffffffffffff7f) \
           & ~(((rotl(x, 54) ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300)) \
          ^ 0xa02b5b6d7da80d9e) - 1)",
        "rotl((((lo << 9) + ((lo >>u 55) << 1) - ((lo >>u 55) & ((x << 14) + 0x3ff))) + 0x2e2) + 0xfffffffffffffd1e, 55)",
        "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; S >>u 20",
    ];

    let eng = make_engine(true, Verify::strict());
    for src in cases {
        // Two independent runs on the same engine with `NoCache` and different symbol orders
        // must produce identical outputs and identical stats.
        let mut cx1 = Context::new();
        let _ = cx1.symbol("lo", Width::W64);
        let _ = cx1.symbol("x", Width::W64);
        let e1 = cx1.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let r1 = eng
            .run(
                &mut cx1,
                &[e1],
                Run::default().with_per_call(Budget::fuel(1 << 20)),
            )
            .unwrap();

        let mut cx2 = Context::new();
        let _ = cx2.symbol("x", Width::W64);
        let _ = cx2.symbol("lo", Width::W64);
        let e2 = cx2.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let r2 = eng
            .run(
                &mut cx2,
                &[e2],
                Run::default().with_per_call(Budget::fuel(1 << 20)),
            )
            .unwrap();

        assert_eq!(
            cx1.display(r1.roots[0].expr).to_string(),
            cx2.display(r2.roots[0].expr).to_string(),
            "non-deterministic output under NoCache for `{src}`"
        );
        assert_eq!(
            r1.stats.mba.cache_hits, 0,
            "NoCache must never record cache hits"
        );
        assert_eq!(
            r2.stats.mba.cache_hits, 0,
            "NoCache must never record cache hits"
        );

        // Tight budget must terminate cleanly and preserve soundness.
        let mut cx3 = Context::new();
        let e3 = cx3.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let _ = simplify_and_prove(&mut cx3, e3, true, Verify::strict(), Budget::fuel(16));
    }
}

#[test]
fn derivation_certificates_verify_every_gap() {
    let cases = [
        "(((x >>u 27) & 0xe0) | (rotl(x ^ 0x92b63b8805de6280, 29) * 0xaf15d673c6e1e300)) \
         + (((rotl(x ^ 0x92b63b8805de6280, 29) * 0x50ea298c391e1d00) | 0xf1e668acc9457d00) << 1) \
         + 0x8e19975336ba8300",
        "((((rotl(x ^ 0x92b63b8805de6280, 29) * 0x59a1081a330e1d00) | ((x >>u 27) & 0xe0)) ^ 0x7506421577d05880) + 0x8000000000000000)",
        "((rotl(x, 37) ^ 0xbbcc501256c7712e) & 0xe0) \
         + ((((rotl(x, 37) ^ 0xbbcc501256c771ae) >>u 8) * 0x1c2aa3517411b00) ^ 0x636fffbdd1be5f80) \
         + 0x7fffffffffffff80",
        "(((((rotl(x, 54) & 0xe0) ^ 0xffffffffffffff7f) \
           & ~(((rotl(x, 54) ^ 0xe024ac2ee35d7799) >>u 8) * 0x676d7b8dd92c2300)) \
          ^ 0xa02b5b6d7da80d9e) - 1)",
        "rotl((zext<64>(b:1) + 1) * 0x1000000000000, 16)",
        "trunc<8>((zext<64>(zext<16>(x8:8)) + 0x21b3) + 0xeec7dfcefbe1de4d)",
        "rotl((((lo << 9) + ((lo >>u 55) << 1) - ((lo >>u 55) & ((x << 14) + 0x3ff))) + 0x2e2) + 0xfffffffffffffd1e, 55)",
        "let S = ((zext<64>(x32:32) << 23) ^ 0x6c1bc4b3000000) + 0x3b0fd65f7f800000; S >>u 20",
        "pext(x, 0x00ff00ff) - ((x & 0xff) | ((x >>u 8) & 0xff00))",
        "pdep(x, 0x00ff00ff) - ((x & 0xff) | ((x & 0xff00) << 8))",
    ];
    let eng = make_engine(true, Verify::strict());
    for src in cases {
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let (_out, deriv) = eng
            .derive(
                &mut cx,
                e,
                Run::default().with_per_call(Budget::fuel(1 << 20)),
            )
            .expect("derive");
        let rep = deriv.check(&prove::Config::default()).expect("check");
        assert!(
            rep.certified() && rep.unproved.is_empty(),
            "derivation failed to certify for `{src}`: {rep:?}"
        );
    }
}

#[test]
fn xor_const_over_extract_does_not_index_bit_offset_as_node_id() {
    let engine = Engine::standard();
    let mut cx = Context::new();
    let x = cx.symbol("x", Width::W64).unwrap();
    // `Extract` stores bit offset `32` in `Node.b`, larger than `cx.len()` (4 nodes).
    let hi = cx.extract(x, 32, Width::W32).unwrap();
    let c = cx
        .constant(&BitVec::wrapping_from_u64(Width::W32, 0x1234))
        .unwrap();
    let e = cx.bin(BinOp::Xor, hi, c).unwrap();
    let out = engine.simplify(&mut cx, e).unwrap().expr;
    assert!(matches!(
        prove::equal(&mut cx, e, out, &Default::default()).unwrap(),
        Outcome::Proved(_)
    ));

    // Also verify other non-binary inner ops (`Sym`, `Not`, `Zext`, `Sext`) in tiny contexts.
    for src in [
        "extract<48, 16>(x:64) ^ 0x1234:16",
        "x:32 ^ 0x1234:32",
        "~x:32 ^ 0x1234:32",
        "zext<64>(x:8) ^ 0x1234:64",
        "sext<64>(x:8) ^ 0x1234:64",
    ] {
        let mut cx = Context::new();
        let e = cx.parse(src, &ParseOptions::width(Width::W64)).unwrap();
        let out = engine.simplify(&mut cx, e).unwrap().expr;
        assert!(matches!(
            prove::equal(&mut cx, e, out, &Default::default()).unwrap(),
            Outcome::Proved(_)
        ));
    }
}

#[test]
fn wide_128_bit_extract_in_linear_mba_is_sound() {
    // Regression test for `structural_live_bits` returning 0 on `Extract` from >64-bit operands
    // (128-bit wide mul / udiv), which caused `BpCtx::bp_var` to fold extracts to 0.
    for (src, want) in [
        (
            "let h = extract<64, 64>(zext<128>(x) * zext<128>(y)); \
             (h ^ 0x5555555555555555) + ((h & 0x5555555555555555) << 1)",
            "umulhi(x, y) + 0x5555555555555555",
        ),
        (
            "let h = extract<64, 64>(sext<128>(x) * sext<128>(y)); \
             (h ^ 0xaaaaaaaaaaaaaaaa) + ((h & 0xaaaaaaaaaaaaaaaa) << 1)",
            "smulhi(x, y) + 0xaaaaaaaaaaaaaaaa",
        ),
        (
            "let q = extract<0, 64>(udiv(zext<128>(x), zext<128>(y) | 1:128)); \
             ((q | 0xf0f0f0f000000000) << 1) - q - 0xf0f0f0f000000000",
            "extract<0, 64>(udiv(zext<128>(x), zext<128>(y) | 1:128)) ^ 0xf0f0f0f000000000",
        ),
        (
            "let h = extract<64, 64>(udiv(concat(a, b), 3:128)); \
             ((h | 0x00ff00ff00ff00ff) << 1) - h - 0x00ff00ff00ff00ff",
            "extract<64, 64>(udiv(concat(a, b), 3:128)) ^ 0x00ff00ff00ff00ff",
        ),
    ] {
        for with_mba in [false, true] {
            let (mut cx, _, out) = simplify_src(src, Width::W64, with_mba);
            assert!(
                cx.as_const(out).unwrap().is_none(),
                "128-bit extract MBA (mba={with_mba}) unsoundly folded to constant: {}",
                cx.display(out)
            );
            assert_proved_equal_src(&mut cx, out, want, Width::W64);
        }
    }
}
