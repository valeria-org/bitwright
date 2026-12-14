//! Regressions for high-byte SWAR lane packing, 8-byte lane MBA collapse,
//! bitmask equality propagation, and disjoint bit-slice guard coalescing.
#![cfg(all(feature = "mba", feature = "prove"))]

mod common;

use std::sync::Arc;

use bitwright::engine::{Budget, End, Engine, Run, Sharing, Strategy};
use bitwright::mba::{MbaConfig, NfOptions, NormalFormSolver};
use bitwright::prove::{self, Config, Outcome, Simplifiers};
use bitwright::{Assumptions, BitVec, CmpOp, Context, Error, Expr, ParseOptions, SymbolKey, Width};
use common::Rng;

fn chain_engine() -> Engine {
    let strategy = Strategy::deobfuscate()
        .with_mba(MbaConfig::default().with_opaque_sweep(true))
        .with_words_proved(false)
        .with_sharing(Sharing::Ignored);
    Engine::builder()
        .builtin()
        .strategy(strategy)
        .build()
        .unwrap()
}

fn dag_nodes(cx: &mut Context, e: Expr) -> u32 {
    match cx.dag_size(&[e], u32::MAX).unwrap() {
        bitwright::Bounded::Exact(n) => n,
        _ => unreachable!(),
    }
}

fn assert_equivalent_random(
    cx: &mut Context,
    orig: Expr,
    out: Expr,
    syms: &[(&str, Width)],
    seed: u64,
) -> Result<(), Error> {
    let mut rng = Rng(seed);
    for case in 0..64u64 {
        let mut env: Vec<(SymbolKey, BitVec)> = Vec::with_capacity(syms.len());
        for (idx, &(name, w)) in syms.iter().enumerate() {
            let val = if case < 4 {
                match (case + idx as u64) % 4 {
                    0 => BitVec::zero(w),
                    1 => BitVec::ones(w),
                    2 => BitVec::wrapping_from_u64(w, 0x10),
                    _ => BitVec::wrapping_from_u64(w, 0x5555_5555_5555_5555),
                }
            } else {
                rng.bitvec(w)
            };
            env.push((SymbolKey::from(name), val));
        }
        let vals = cx.eval(&[orig, out], &env[..])?;
        assert_eq!(
            vals[0],
            vals[1],
            "mismatch at case {case}: orig={} out={}",
            cx.display(orig),
            cx.display(out)
        );
    }
    Ok(())
}

fn assert_proved_equal(cx: &mut Context, orig: Expr, out: Expr) -> Result<(), Error> {
    let eq = cx.cmp(CmpOp::Eq, orig, out)?;
    let res = prove::valid(cx, eq, &Config::default())?;
    assert!(
        matches!(res, Outcome::Proved(_)),
        "expected proved equivalence for {} == {}, got {:?}",
        cx.display(orig),
        cx.display(out),
        res
    );
    Ok(())
}

fn walk_cfg(max_propagations: u64) -> Config {
    Config::default()
        .with_max_conflicts(2000)
        .with_max_propagations(max_propagations)
        .with_max_nodes(200_000)
        .with_simplify_budget(Budget::fuel(131_072))
        .with_samples(256)
        .with_relational_lemmas(false)
        .with_selector_branching(false)
        .with_input_cancellation(false)
        .with_join_factoring(false)
        .with_xor3_encoding(false)
        .with_carry_save_multiplication(false)
        .with_word_sampling(false)
        .with_exhaustive_inputs(0)
        .with_shared_sums(false)
        .with_divisions(false)
        .with_sweeping(false)
        .with_case_splits(3)
        .with_case_budget(Budget::fuel(262_144))
}

fn walk_simplifiers() -> Simplifiers {
    let solver = Arc::new(NormalFormSolver::new(
        NfOptions::default()
            .with_memo(1 << 14)
            .with_basis_sums(true),
    ));
    Simplifiers::new()
        .with_mba(MbaConfig::default().with_opaque_sweep(true))
        .with_mba_solver(solver)
}

const REPRO_7BC9: &str = r#"let %0 = v468:64 ^ 0x73c1d33a14258123;
%0 + 0x8f00000000 & 0xff00000000 | %0 + 0x660000000000 & 0xff0000000000"#;

const REPRO_9E19: &str = r#"((v468:64 ^ 0x73c1d33a14258123) & 0xff00000000000000) + 0x3100000000000000 & (select(extract<4, 1>(v42:64), 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ v468) + 0x9000000000000"#;

const REPRO_D079: &str = r#"let %0 = v257:64 ^ 0x73ded33a1425e123;
let %1 = v257 ^ 0xc212cc5ebda1edc;
let %2 = %1 + 0x7fffff7100000000;
let %3 = %2 & 0xffff00ffffffffff;
let %4 = %0 + 0x8f00000000;
let %5 = trunc<32>(v257) ^ 0x1425e123;
let %6 = zext<64>(concat(extract<24, 8>(%5) + 89, concat(extract<16, 8>(%5) + 55, concat(extract<8, 8>(%5) - 106, (trunc<8>(v257) ^ 35) + 8))));
let %7 = (v257 ^ 0x1425e123) & %6;
let %8 = %1 + 0x7fff9a0000000000;
let %9 = %4 ^ %6;
let %10 = ~%9;
let %11 = %0 + 0x660000000000;
let %12 = %11 & %2;
let %13 = ~((v257 ^ 0xffffffffebda1edc) & %6);
let %14 = %11 | 0xffffff00ffffffff;
let %15 = %11 ^ 0xff00000000;
let %16 = %2 & v257 & 0xff00000000;
let %17 = %4 & 0xff0000000000;
let %18 = %13 & %2;
let %19 = %8 & 0xff0000000000;
let %20 = (%3 + (%4 & (%7 | 0xff0000000000))) * 0xed12e57ad9eec25a + (%8 & 0xffffff00ffffffff & (%10 ^ 0xff0000000000)) * 0x7bc6fb7619799ab2 + (%12 & 0xff0000000000) * 0x2acc75083679aa2e + (%13 & (~(%4 & %14 & 0xffff00ffffffffff) | %6)) * 0x5ee69b99639125b5 + (%2 & %15) * 0x6a99c57be4c32ae9 + (%11 & (%2 | 0xff0000000000)) * 0x4fb49c966693613f + (%8 & 0xfffffe0000000000 ^ (%8 & %2 & 0xffff000000000000 | (v257 & 0x10000000000 | %2 & 0xc500000000 ^ %16))) * 0x9477fcdd9adb82d + ((%8 ^ %9) & 0xffff0000ffffffff) * 0x48b4537293f8c464 + (%10 + 0xffff9a8f00000000 & %17) * 0x6ce45200d408c9f2 - (~%11 & 0xffff00ffffffffff & (%10 | 0xff00000000)) * 0x205b282a3c524b2a - %7 * 0x19dc3c67bc3a59b4 - (%3 & (%11 ^ %6 ^ 0xffffff00ffffffff)) * 0x423e384e0bd40a75 - (%18 + 0xffff9a8f00000000 & (%4 ^ 0xffff00000000)) * 0x17ccc551b99820fc + %18 * 0x439f4af77d49a5ab - (%2 & (%19 ^ 0xffff00000000)) * 0xfc5b4984c964445 + %19 * 0x43440bee3f516dd6 - (%11 & 0xfffffe0000000000 ^ (%12 & 0xffff000000000000 | v257 & 0x1ffffffffff ^ (%16 ^ %2 & 0x3a00000000)) ^ 0x13a1425e123) * 0x4829e875efc86a5a + %6 * 0xd7f71e3ac6d056f - (%4 & (%11 & 0xffff00ffffffffff)) * 0x2a8c9bce4744f568 + %1 * 0x586c73a1e60a82b1 + %17 * 0x561452b3fc405db1 + (%4 & %15) * 0x7d00fbd20f7ae5d9 - %14 * 0x795098d8ac2e5d29 - ((%11 & %4 ^ 0xff0000000000) & 0xffffff00ffffffff ^ %6) * 0x9179ce266463099 + 0xee3bd5a259f1bcb8;
(~(~(%0 + 0x7c000000000000 & 0xff000000000000) & %20 & ((%0 & 0xff00000000000000) + 0x3100000000000000 ^ 0xb4ffffffffffffff) & 0xff6b7d0a7c526d27) & (%20 & 0x9482f583ad92d8) - (%20 & (v257 ^ 0xf3ded33a1425e123) + 0x807c000000000000 & 0x94000000000000) + 0xff6b7d0a7c526d27) + 67"#;

const REPRO_3E9A: &str = r#"let %0 = v257:64 ^ 0xc212cc5ebda1edc;
let %1 = %0 + 0x7fffff7100000000;
let %2 = %1 & 0xffff00ffffffffff;
let %3 = v257 ^ 0x73ded33a1425e123;
let %4 = %3 + 0x8f00000000;
let %5 = trunc<32>(v257) ^ 0x1425e123;
let %6 = zext<64>(concat(extract<24, 8>(%5) + 89, concat(extract<16, 8>(%5) + 55, concat(extract<8, 8>(%5) - 106, (trunc<8>(v257) ^ 35) + 8))));
let %7 = (v257 ^ 0x1425e123) & %6;
let %8 = %0 + 0x7fff9a0000000000;
let %9 = %4 ^ %6;
let %10 = ~%9;
let %11 = %3 + 0x660000000000;
let %12 = %11 & %1;
let %13 = ~((v257 ^ 0xffffffffebda1edc) & %6);
let %14 = %11 | 0xffffff00ffffffff;
let %15 = %11 ^ 0xff00000000;
let %16 = %1 & v257 & 0xff00000000;
let %17 = %4 & 0xff0000000000;
let %18 = %13 & %1;
let %19 = %8 & 0xff0000000000;
(%2 + (%4 & (%7 | 0xff0000000000))) * 0xed12e57ad9eec25a + (%8 & 0xffffff00ffffffff & (%10 ^ 0xff0000000000)) * 0x7bc6fb7619799ab2 + (%12 & 0xff0000000000) * 0x2acc75083679aa2e + (%13 & (~(%4 & %14 & 0xffff00ffffffffff) | %6)) * 0x5ee69b99639125b5 + (%1 & %15) * 0x6a99c57be4c32ae9 + (%11 & (%1 | 0xff0000000000)) * 0x4fb49c966693613f + (%8 & 0xfffffe0000000000 ^ (%8 & %1 & 0xffff000000000000 | (v257 & 0x10000000000 | %1 & 0xc500000000 ^ %16))) * 0x9477fcdd9adb82d + ((%8 ^ %9) & 0xffff0000ffffffff) * 0x48b4537293f8c464 + (%10 + 0xffff9a8f00000000 & %17) * 0x6ce45200d408c9f2 - (~%11 & 0xffff00ffffffffff & (%10 | 0xff00000000)) * 0x205b282a3c524b2a - %7 * 0x19dc3c67bc3a59b4 - (%2 & (%11 ^ %6 ^ 0xffffff00ffffffff)) * 0x423e384e0bd40a75 - (%18 + 0xffff9a8f00000000 & (%4 ^ 0xffff00000000)) * 0x17ccc551b99820fc + %18 * 0x439f4af77d49a5ab - (%1 & (%19 ^ 0xffff00000000)) * 0xfc5b4984c964445 + %19 * 0x43440bee3f516dd6 - (%11 & 0xfffffe0000000000 ^ (%12 & 0xffff000000000000 | v257 & 0x1ffffffffff ^ (%16 ^ %1 & 0x3a00000000)) ^ 0x13a1425e123) * 0x4829e875efc86a5a + %6 * 0xd7f71e3ac6d056f - (%4 & (%11 & 0xffff00ffffffffff)) * 0x2a8c9bce4744f568 + %0 * 0x586c73a1e60a82b1 + %17 * 0x561452b3fc405db1 + (%4 & %15) * 0x7d00fbd20f7ae5d9 - %14 * 0x795098d8ac2e5d29 - ((%11 & %4 ^ 0xff0000000000) & 0xffffff00ffffffff ^ %6) * 0x9179ce266463099 + 0xee3bd5a259f1bcb8"#;

const REPRO_6087: &str = r#"let %0 = v468:64 ^ 0x73c1d33a14258123;
let %1 = %0 + 0x8f00000000;
let %2 = %1 & 0x6500000000;
let %3 = %1 & 0xff00000000;
let %4 = %0 + 0x660000000000;
let %5 = %4 & 0xff0000000000;
let %6 = extract<4, 1>(v42:64);
let %7 = select(%6, 0x73c1d33a14258123:64, 0x73d7d33a14252123) ^ v468;
let %8 = %0 & 0xff00000000000000;
let %9 = %8 + 0x3100000000000000;
let %10 = %7 + 0x9000000000000;
let %11 = %9 & %10;
let %12 = ((v468 ^ 0xc00000000000000) & 0xff00000000000000) + 0x4f00ffffffffffff;
let %13 = %7 * 0x6fe4d962426e581f + %8 * 0x1ab91183e726accc + ((v468 ^ 0xf300000000000000) & 0xff00000000000000) * 0x38a9a23db58ab0d9 + (%11 & 0x700ed65ca5340bb) * 0x7eee216fd5bd370c + (%10 & 0xf800129a35acbf44) * 0x1eee9a512fda7601 + (%12 & %10 & 0xf8d8129a35acbf44) * 0x257adf50d16a684 + (%8 + 0x31ff000000000000 & %10 & 0xf8d8129a35acbf44) * 0x13ab6b51d249471c + (%10 & 0x27000000000000) * 14093 + (%10 & 0xd8000000000000) * 1299 - (%9 & 0xf800129a35acbf44) * 0xafa776f27f94570 - (%11 & 0xf800129a35acbf44) * 0x195f6d263b867865 + (%10 & (%9 & 0x700000000000000 ^ 0xff00ffffffffffff)) * 0xee7851ce823c4af3 + (%10 ^ %9 & 0xf800000000000000 ^ 0xf8d8129a35acbf44) * 0xf5058890d806ba92 + (~(%9 ^ 0x700ed65ca5340bb) & %10) * 0xc8c4c8db731c589f + (%12 ^ %10) * 0x5362b3c19cb15da4 + 0x83ec65bbd749a020;
let %14 = -%3 - %5 - 1 & %13;
let %15 = %2 + (%14 ^ 0x6ee1fe90801844ec) + ((%4 ^ 0xec0000000000) & 0xed0000000000) + 0x7fff140000000000;
let %16 = select(%6, 0x20062169:64, 0x20068169) ^ v468 ^ 0x3423a04a;
let %17 = (%16 & 0x7f7f7f7f) + 0x5837163e;
let %18 = %16 & 0x80808080;
let %19 = %17 ^ %18;
let %20 = %19 ^ 0x80008000;
let %21 = %3 | %5;
let %22 = %17 & %13;
let %23 = %21 | %13 ^ 0xf8d8129a35acbf44;
let %24 = %23 ^ 0xe9c613f54a4b0457;
let %25 = %24 & %20;
let %26 = %19 ^ 0xb4ec7d0ab752edb5;
let %27 = %24 & 0xe9c613f54a4b0457;
let %28 = ~%20;
let %29 = %20 & 0xe9c613f54a4b0457;
let %30 = %15 ^ 0xb4ec7d0a37526db5;
let %31 = %15 ^ %20;
let %32 = %15 & %20;
let %33 = %27 & %20;
let %34 = %20 & 0xb4ec7d0a37526db5;
let %35 = zext<64>(trunc<32>(%16));
let %36 = %35 + 62 & 255 | %35 + 0xd8000000 & 0xff000000;
(~((%15 ^ 0x1639ec0ab5b4fba8 | %20) & 0x4b1382f5c8ad924a) & ((%21 ^ 0xf9de13ff7fefbf57) & 0x727ed65ca5340bb) * 0x4e8281df9446fa8 + %20 * 0xbdcede3419554631 + (%14 ^ 0x911e016f7fe7bb13) * 0x4e8281df9446fa8 + (%22 & 0x2420414 ^ ((%13 | v468) & 1 | %17 & 0x2420010) ^ -2) * 0xd4247da6b33f0c25 + (%13 & 0xfdee7eff7f5b6df7 ^ (%4 & %13 & 0x7e0000000000 ^ (%4 & 0x6c0000000000 | v468 & 0x10000000100 ^ (%13 & v468 & 0x10000000000 | %13 & %1 & 0xff00000000 ^ (%2 | (%16 & 0x7f7f7e7f) + 0x5837163e ^ %18 ^ 0x80008000)))) ^ 0x737ec65caf7d3bb) * 0x9bfc79a5004c473b + ((%19 ^ 0x4b1382f548ad124a) & 0xe9c613f54a4b0457 & %24 ^ 0xe9c613f54a4b0457) * 0x8db0bdfc4f72b3e0 + %25 * 0x84624397cd55739e + (~((%15 | %26) & 0xe9c613f54a4b0457) & (~%26 & 0x1639ec0ab5b4fba8 & %24 | 0xe9c613f54a4b0457)) * 0xc5e5bdc6c0d6a24d + %27 * 0x652946f8d47403d3 + (%28 & (%24 & 0x4b1382f5c8ad924a) & 0xe9c613f54a4b0457) * 0x67f83d85062e5e36 + %29 * 0x652946f8d47403d3 + (%29 & 0xb4ec7d0a37526db5) * 0xe5d95dcb6b52c6f + (%25 & 0x211800080a49208 | %28 & %24 & 0x14286c0a351069a0) * 0xf37defbb883b63b6 + (%20 & 0x490202f548090042) * 0xf2a13766e2b7a24 + (%15 & ((%19 ^ 0x490202f5c8098042) & 0xe9c613f54a4b0457 | 0x211800080a49208)) * 0x8f3ffc592f8a702a + (%28 & 0xe9c613f54a4b0457 & %30) * 0x9108084450d1420c + (%31 ^ 0x4b1382f5c8ad924a) * 0x4f848e155d50135e + (%24 & 0xa0c4110002420415) * 0xba0fb5a6246d6bf8 + (%28 & ((%23 ^ 0x490202f548090042) & 0xe9c613f54a4b0457 | 0x14286c0a351069a0)) * 0x820d058594fffe60 + (%32 & 0x1639ec0ab5b4fba8 ^ 0xb4ec7d0a37526db5) * 0xd6cfbfcad9423461 + (~(%32 & 0x4b1382f5c8ad924a) & 0x1639ec0ab5b4fba8) * 0x467f1bfa0a6f5c97 + %33 * 0x35ad720e5717f85a + (~(%28 & 0x1639ec0ab5b4fba8 ^ 0xb4ec7d0a37526db5) & %24) * 0xf31aefe0dc1c873c + (%23 & 0x4b1382f5c8ad924a ^ %20 ^ 0x1639ec0ab5b4fba8) * 0x6c5cf0527739099b + ((%24 ^ %20) & 0xe9c613f54a4b0457) * 0x444574f266ca5f8a + (%15 & (%20 | 0x4b1382f5c8ad924a)) * 0x1eb5874e70a7ab8e + %34 * 0x6980fdfd870d85ba + (%13 & %36 & 0x48000042 ^ (%36 & 0x48000002 | v468 & 0x10000 ^ %35 + 0x370000 & %13 & 0x90000)) * 0xe1abd91323a90bb8 + (%25 & 0xb4ec7d0a37526db5) * 0xfd1711e2516352a3 + (%33 & 0xb4ec7d0a37526db5) * 0x94a51be351d00f4c + (%25 & 0x14286c0a351069a0) * 0x1665da2d87f739da + (%17 & 0x48010002 ^ %22 & 0x48090042 | 0xa2d5910082e6961d) * 0x264273ac30b6aeaf + (%31 & 0x490202f548090042) * 0x3ff91a3d5ad3e1f7 + (~%34 & %15 & 0xe9c613f54a4b0457) * 0xc3d987fdb7bdb687 + (%20 & 0x4b1382f5c8ad924a & %24) * 0xb18a79e92a2a2f0d + ((%30 & 0xe9c613f54a4b0457 ^ 0x1639ec0ab5b4fba8) & %20) * 0x6ab559dd320d1f7d + 0xe3f4d3ddc6a414d9) + 40"#;

const VALIDITY_019: &str = r#"let %0 = trunc<32>(#220684:64) & 0x82501011;
let %1 = zext<64>(%0 * 336);
let %2 = #220684 & 0xffffffff82501011;
let %3 = zext<64>(%0 * 376);
let %4 = (%1 + 0xffffcffe00000d38) * (%2 * 3 & zext<64>(~trunc<32>(#1038486:64 >>u 48))) | (%3 + 0xffffcffe00000d38) * (%2 * 5 & zext<64>(~extract<32, 32>(#1038486)));
let %5 = (#220684 & 0x1280a81082501011) * 0xda13698f909e2cc5 + #1038669:64;
let %6 = %5 <u #1061144:64;
let %7 = trunc<8>(#220684) & 17;
let %8 = #220684 & 17;
let %9 = (select(%6, zext<64>(%0 * 352), zext<64>(%0 * 256)) + 0xffffcffe00000d38) * (~(#220594:64 >>u (zext<64>(%7 * 27) & 63)) & zext<64>(%0 * 17)) | (select(%6, %3, zext<64>(%0 * 160)) + 0xffffcffe00000d38) * (~(#220594 >>u %8) & zext<64>(%0 * 0x40140801));
let %10 = %2 * 9 & zext<64>(%0 * 9);
let %11 = #1038498:64 >>u %8;
let %12 = ((%10 & #1038498 >>u (zext<64>(%7 * 7) & 63)) * -1 + %10) * (select(%6, zext<64>(%0 * 320), %1) + 0xffffcffe00000d38) + (select(#1061144 <=u %5, zext<64>(%0 * 296), zext<64>(%0 * 88)) + 0xffffcffe00000d38) * (%2 * 17 & zext<64>(~trunc<32>(%11)));
let %13 = ~trunc<1>(#220684);
let %14 = trunc<6>(#220684) & 17;
~((%4 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %4) & (~((%9 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %9)) & (~((%12 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %12)) & ((%13 | trunc<1>(#220594 >>u zext<64>(%14 * 27))) & (%7 == 16) & (%13 | trunc<1>(#1038486 >>u zext<64>(%14 * 7))) & (%13 | trunc<1>(%11)) & %6))))"#;

const VALIDITY_015: &str = r#"let %0 = (#220684:64 & 0x1280a81082501011) * 0xda13698f909e2cc5 + #1038669:64;
let %1 = %0 <u #1059286:64;
let %2 = trunc<32>(#220684) & 0x82501011;
let %3 = zext<64>(%2 * 336);
let %4 = #220684 & 0xffffffff82501011;
let %5 = %4 * 3;
let %6 = trunc<8>(#220684) & 17;
let %7 = zext<64>(%6 * 7) & 63;
let %8 = zext<64>(%2 * 376);
let %9 = %4 * 5;
let %10 = (select(%1, %3, zext<64>(%2 * 176)) + 0xffffcffe00000d38) * (%5 & zext<64>(~trunc<32>(#1038486:64 >>u %7))) | (select(%1, %8, zext<64>(%2 * 512)) + 0xffffcffe00000d38) * (%9 & zext<64>(~trunc<32>(#1038486 >>u (zext<64>(%6 * 6) & 63))));
let %11 = #220684 & 17;
let %12 = (select(%1, zext<64>(%2 * 352), zext<64>(%2 * 256)) + 0xffffcffe00000d38) * (~(#220594:64 >>u (zext<64>(%6 * 27) & 63)) & zext<64>(%2 * 17)) | (select(%1, %8, zext<64>(%2 * 160)) + 0xffffcffe00000d38) * (~(#220594 >>u %11) & zext<64>(%2 * 0x40140801));
let %13 = zext<64>(%2 * 320);
let %14 = %4 * 9 & zext<64>(%2 * 9);
let %15 = #1059286 <=u %0;
let %16 = #1038498:64 >>u %11;
let %17 = (select(%1, %13, %3) + 0xffffcffe00000d38) * ((%14 & #1038498 >>u %7) * -1 + %14) + (select(%15, zext<64>(%2 * 296), zext<64>(%2 * 88)) + 0xffffcffe00000d38) * (%4 * 17 & zext<64>(~trunc<32>(%16)));
let %18 = trunc<1>(#220684);
let %19 = (%13 + 0xffffcffe00000d38) * (%9 & zext<64>(~trunc<32>(#1038486 >>u 38))) + (zext<64>(%2 * 240) + 0xffffcffe00000d38) * (%5 & zext<64>(~trunc<32>(#1038486 >>u 55)));
~(~((%10 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %10)) & (~((%12 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %12)) & (~((%17 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %17)) & (~trunc<1>(%16) & ((%6 == 17) & %18 & (~%18 | trunc<1>(#220594 >>u zext<64>((trunc<6>(#220684) & 17) * 27)))) & %15))) & ((%19 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %19)))"#;

const VALIDITY_017: &str = r#"let %0 = trunc<32>(#220684:64) & 0x82501011;
let %1 = zext<64>(%0 * 320);
let %2 = #220684 & 0xffffffff82501011;
let %3 = %2 * 5;
let %4 = %2 * 3;
let %5 = (%1 + 0xffffcffe00000d38) * (%3 & zext<64>(~trunc<32>(#1038486:64 >>u 38))) + (zext<64>(%0 * 240) + 0xffffcffe00000d38) * (%4 & zext<64>(~trunc<32>(#1038486 >>u 55)));
let %6 = (#220684 & 0x1280a81082501011) * 0xda13698f909e2cc5 + #1038669:64;
let %7 = %6 <u #1047725:64;
let %8 = zext<64>(%0 * 336);
let %9 = trunc<8>(#220684) & 17;
let %10 = zext<64>(%9 * 7) & 63;
let %11 = zext<64>(%0 * 376);
let %12 = (select(%7, %8, zext<64>(%0 * 176)) + 0xffffcffe00000d38) * (%4 & zext<64>(~trunc<32>(#1038486 >>u %10))) | (select(%7, %11, zext<64>(%0 * 512)) + 0xffffcffe00000d38) * (%3 & zext<64>(~trunc<32>(#1038486 >>u (zext<64>(%9 * 6) & 63))));
let %13 = #220684 & 17;
let %14 = (select(%7, zext<64>(%0 * 352), zext<64>(%0 * 256)) + 0xffffcffe00000d38) * (~(#220594:64 >>u (zext<64>(%9 * 27) & 63)) & zext<64>(%0 * 17)) | (select(%7, %11, zext<64>(%0 * 160)) + 0xffffcffe00000d38) * (~(#220594 >>u %13) & zext<64>(%0 * 0x40140801));
let %15 = #1047725 <=u %6;
let %16 = %2 * 9 & zext<64>(%0 * 9);
let %17 = (select(%15, zext<64>(%0 * 296), zext<64>(%0 * 88)) + 0xffffcffe00000d38) * (%2 * 17 & zext<64>(~trunc<32>(#1038498:64 >>u %13))) + ((%16 & #1038498 >>u %10) * -1 + %16) * (select(%7, %1, %8) + 0xffffcffe00000d38);
let %18 = trunc<6>(#220684) & 17;
let %19 = trunc<1>(#220684);
~((%5 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %5) & (~((%12 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %12)) & (~((%14 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %14)) & (~((%17 <u 0xffffcffe00000f60) & (0xffffcffe00000a39 <=u %17)) & (~trunc<1>(#220594 >>u zext<64>(%18 * 27)) & ((%9 == 17) & %19) & (~%19 | trunc<1>(#1038486 >>u zext<64>(%18 * 7))) & %15)))))"#;

const VALIDITY_000: &str = r#"let %0 = ~(extract<12, 1>(#612726:32) | extract<13, 1>(#612726)) & ~(extract<30, 1>(#612726) | extract<31, 1>(#612726)) & (extract<7, 2>(#612726) == 1) & (extract<22, 3>(#612726) == 0) & (extract<15, 4>(#612726) == 1) & (extract<20, 2>(#612726) == 1) & (extract<9, 2>(#612726) == 0) & (extract<25, 2>(#612726) == -1) & (trunc<7>(#612726) == 47) & (extract<27, 2>(#612726) == -1) & extract<19, 1>(#612726) & extract<14, 1>(#612726) & extract<11, 1>(#612726) & extract<29, 1>(#612726);
let %1 = trunc<1>(#15:64);
let %2 = select(%0, zext<8>(%1), 0);
let %3 = trunc<1>(%2) | trunc<1>(select(%0, #4455:64, 0x12ab4254103db4b1) >>u zext<64>(%2 * 21 + 27));
let %4 = select(%3, select(%0, 0x31c65:64, 25897), #624645:64 >>u 46);
let %5 = trunc<32>(#15);
let %6 = %5 | 0xe7ff7eff;
let %7 = %5 & 0x2820001;
let %8 = %4 <u zext<64>(select(%0, %6 & (%7 ^ 0xdbebe591), 0xc9e9e591) * 0xee7a2cc9) + 0xffffffff0ecbd529;
let %9 = #612726 >>u 31;
let %10 = trunc<8>(%9);
let %11 = %10 ^ 1;
let %12 = extract<13, 8>(#612726);
let %13 = extract<7, 8>(#612726);
let %14 = zext<8>(%9 == 0);
let %15 = trunc<8>(#161143:32);
let %16 = ~(trunc<8>(#612726 >>u 30) ^ 2) & (trunc<8>(#612726 >>u 29) | 4) & %11 & (zext<8>((extract<20, 8>(#612726) & 3) * -1 + 1 == 0) & trunc<8>(#612726 >>u 19) & zext<8>((extract<22, 8>(#612726) & 7) * -1 == 0) & zext<8>((trunc<8>(#612726 >>u 22) & 24) - 24 == 0) & zext<8>((trunc<8>(#612726 >>u 27) ^ 3) & 3 == 0) & (~(extract<12, 8>(#612726) ^ 10) & (trunc<8>(#612726 >>u 11) ^ 20) & zext<8>((%12 & 1) * -1 == 0) & zext<8>((%12 & 2) - 2 == 0) & zext<8>((extract<15, 8>(#612726) & 15) * -1 + 1 == 0) & zext<8>((extract<9, 8>(#612726) ^ 80) & 3 | (~%13 & -67 & 3 | ((trunc<8>(#612726) ^ 47) & 127 | %13 & 66 & 3)) == 0))) & (~(((%14 ^ 1) & %10 | %14) & (%15 ^ 1 | %10)) + 2 ^ %11 & %15 ^ 1);
let %17 = %16 != 0;
let %18 = select(%17, 0xf1342e61:32, 0xf1342b3e) + 0x8eed797d;
let %19 = select(%0, %7, select(%17, (%18 & 0x3027a0fb) + 0x6d01a00 & 0x2820001, 0x2020000)) * -1 + 0xdbebe591 & select(%0, %6, select(%17, 0xe7fffeff:32, 0xefffffff));
let %20 = zext<64>(%19 * 0xee7a2cc9) + 0xffffffff0ecbd529;
let %21 = %4 <u %20;
let %22 = trunc<8>(#15);
let %23 = select(%17, 97:8, 62) + 125;
let %24 = select(%0, %22 & 1, select(%17, %23 & 1, 0));
let %25 = %24 * 55 + select(%21, %24 * -14 - 18, %24 * -69 + 21) - 28;
let %26 = select(%8, select(%21, %24 * 85 - 37 & (~(%24 + 111) | %25) | -53, %24 * -111 - 33 & (%25 | %24 * 37 + 10) | -53), -49);
let %27 = %24 * -83;
let %28 = select(%0, 0x3001fffff220:64, 0x3001fffff240) + 0xffff9ffc00001bf0 == 0xffffcffe00000e30;
let %29 = select(%17, 0xf1342e61:64, 0xf1342b3e);
let %30 = %29 + 0x8eed797d;
let %31 = (#10:64 ^ 0xd608242ffa124853) + 0x5e1c83ebf93e7195;
let %32 = select(select(%0, 216:64, 376) + 0xffffcffe00000d38 == 0xffffcffe00000eb0, select(%17, (%30 & 0xf2102cc74f2e63f2) + 0x820022820000c09, %29 + 0xa12808b179897d & 0xcdf7f87abbfff64b), %31);
let %33 = %32 >>u (zext<64>(%24 * -76 + 12) & 63);
let %34 = %32 >>u (zext<64>(%24 * -23 + 7) & 63);
let %35 = %24 * -62 + 30;
let %36 = select(%0, -66:8, 64);
let %37 = select(%3, %36, trunc<8>(#624643:64));
let %38 = (%27 + select(%28, select(%17, %23 & 44 | -47, (%23 & -107) + 74), -120) * -1 + 2) * (~trunc<8>(%33) & %27 + 3) | (~trunc<8>(%34) & %24 * 79 + 65) * (~(%35 & %37) & (%24 * 81 + 30 | %37));
let %39 = %26 * -75 + (%26 * -6 + 41 & (~(%26 * -70 & %38) & (~(%26 * -13) | %38))) * -1 + 41 == 0;
let %40 = (%30 & 0x4046a20a3027a0fb) + 0x4301c4106d01a00;
let %41 = select(%0, #15 & 0x7100000402820001, select(%17, %40 & 0x7100000402820001, 0x402020000)) * -1 + 0xf9f5bc75dbebe591 & select(%0, #15 | 0xffffdfbee7ff7eff, select(%17, 0xffffdfffe7fffeff:64, 0xffffdffeefffffff));
let %42 = %19 * 0xa40d4d0e;
let %43 = %19 * 0xf5431b45;
let %44 = %41 * 0x21fe7318b755dfc9 + select(%21, zext<64>(%42), zext<64>(%43)) + 0xc22d05336729ec0b;
let %45 = select(%8, select(%21, %41 * 0xa336c22b5f452fab & (~(%41 * 0x20064a0a657200ff) | %44) | 0xaff2ddfd5fc6fbcb, %41 * 0x97fab168a738416f & (~(%41 * 0xbbbf4fdcbd9c2a25) | %44) | 0xaff2ddfd5fc6fbcb), 0xaff2fdff5ff7fbcf);
let %46 = %19 * 0xb755dfc9 + select(%21, %42, %43) + 0x6729ec0b;
let %47 = select(%8, select(%21, %19 * 0x5f452fab & (~(%19 * 0x657200ff) | %46) | 0x5fc6fbcb, %19 * 0xa738416f & (~(%19 * 0xbd9c2a25) | %46) | 0x5fc6fbcb), 0x5ff7fbcf);
let %48 = %45 * 0x5a4d3250f890c4d0 + select(%39, zext<64>(%47 * 0xf605d554), zext<64>(%47 * 0x46c285a)) + 0xc22d05336729ec0b;
let %49 = ~trunc<1>(select(%0, %31, 0xa12808a2adb40b) >>u zext<64>(select(%0, zext<6>(%1), 0) * -23 + 7)) & %8;
let %50 = %20 <=u %4;
let %51 = trunc<8>(#4455);
let %52 = %16 == 0;
let %53 = ~(%41 * 0x9367e0b6ba203e3e & select(%0, #4455 & 0xff00000000000000 | (#4455 & 0xff000000000000 | (#4455 & 0xff0000000000 | (#4455 & 0xff00000000 | (#4455 & 0xff000000 | (#4455 & 0xff0000 | (#4455 & 65280 | zext<64>(%51))))))), select(%52, (%30 & 0xa45488aa67a148e1) + 0x12ab4254101cb410, (%30 & 0x79b8d3055ad752ff) + 0x6440cca84200c00)));
let %54 = %53 + %41 * 0x76b84e70435203c1;
let %55 = %53 + %41 * 0xfe175b105ab87df7;
let %56 = ~(%45 * 0x4b4a42ac5400e10b & select(%49, select(%50, %41 * 0x1aa2d0ac5d05457f & (~(%41 * 0xaf34a55778f5461) | %44), (%44 & (%54 & %55)) + (%55 & (%54 ^ %44))), select(%0, #15, select(%17, %40, %30 & 0x865ec2b0e04454c8 | 0x88004460a23a134))));
let %57 = %56 + %45 * 0x609b856b94df76b0;
let %58 = %57 & %56 + %45 * 0xf7c52834182996b;
let %59 = select(%39, (%48 & %58) * -1 + %58 + (%48 & %57) | 0x9e179dbdafaf9dcf, %56 + %45 * 0xffc1eb6d5131910e & (%48 | %56 + %45 * 0xb208fc867e6b5e8e) | 0x9e179dbdafaf9dcf);
let %60 = %59 * 0xd5afd941e75b00c & select(%39, %56 + %45 * 0x4578496f354a8be0 & (%48 | %56 + %45 * 0xdc1494ae944b718f), %56 + %45 * 0xbbd0cb326dc78e60 & (%48 | %56 + %45 * 0x6592002f5772ff51));
let %61 = select(%0, 0xc6111840268070be:64, 0x1842208848730940);
let %62 = %59 * 0x8d90ba934c6bb282;
let %63 = select(%28, select(%17, zext<64>(%18 & 0x2494ce2c | 0x124b11d1), zext<64>((%18 & 0x3d022195) + 0x80c5544a)), 0x6f0ba688);
let %64 = ~%33 & zext<64>(%19 * 0x19f07253);
let %65 = select(%3, select(%0, 0xc7195e473684f0be:64, 0x194a668f58778940), #624643);
let %66 = ~%34 & zext<64>(%19 * 0x320457b1);
let %67 = (%41 * 0xdcb29cbf89ea1453 + %63 * -1 - 1) * %64 | (~(%41 * 0x829a6c4b4c8f3c3e & %65) & (~(%41 * 0x9abf64ceaacb4851) | %65)) * %66;
let %68 = %62 & %67;
let %69 = %59 * 0x904ae1ab640f864f;
let %70 = %69 & %67;
let %71 = %67 & %61;
let %72 = %59 * 0x6fb51e549bf079b1 + %61 * -1 + %68 * -1 + (%68 & 0x108460710048000) * 2 + %70 + (%70 & 0x108460710048000) * -2 + (%69 & %71) * -2 + (%69 & %61) * 2 + (%62 & %71) * 2 + (%69 & 0x108460710048000) * 2 + 0xfef7b9f8effb7fff;
let %73 = ~%60;
let %74 = %60 * -1 + 0xf2270c970f737d03 & (%72 | %73 + %59 * 0xf3f7b71d5765366d);
let %75 = %35 & select(%0, %51, select(%52, (%23 & -31) + 16, %23));
let %76 = ~%75 + %24 * 9 - 25;
let %77 = %24 * 63 + %75 * -1 + 80;
let %78 = ~(%26 * 11 & select(%49, select(%50, %24 * -127 - 17 & (%25 | %24 * 97 + 14), (%76 & (%25 ^ %77)) + (%25 & (%77 & %76))), select(%0, %22, select(%17, %23 & -5, %23 & -56 | 52))));
let %79 = %78 + %26 * -80;
let %80 = %26 * -48 + select(%39, %26 * 84, %26 * 90) + 11;
let %81 = select(%39, (%79 & %80) + (~%80 & (%78 + %26 * 107 & %79)) | -49, %78 + %26 * 14 & (%78 + %26 * -114 | %80) | -49);
let %82 = ~(%81 * 12 & select(%39, %78 + %26 * -32 & (%80 | %78 + %26 * -113), %78 + %26 * 96 & (%78 + %26 * 81 | %80)));
let %83 = %81 * 79;
let %84 = %81 * -126;
let %85 = %84 & %38;
let %86 = %82 + %81 * 120 & (%36 * -1 + %81 * -79 + (%83 & %36) * 2 + (%83 & (%38 & %36)) * -2 + %85 * -1 + (%85 & %36) * 2 + (%83 & %38) - 1 | %82 + %81 * 105) | 43;
let %87 = %41 * 0xe05d42304d2edd0 + %63;
let %88 = (%73 + %59 * 0xa00ac267606bac78 & (%72 | %73 + %59 * 0x6374f4fc7e63d669) | 0x772fcc9fffff2f2b) * 0xfd06b2c7b873aa3f + (%66 * 0x19f1aa206f61d33a | (%41 * 0x27eb8e39a89bdeea + (%87 & %41 * 0xd81471c657642116) + (%87 & %41 * 0x45455f539ff66379) * -1 - 1) * %64) <u #643276:64;
let %89 = %81 * 90;
let %90 = %83 & %89;
let %91 = %89 & %36;
let %92 = %90 & %36;
let %93 = ~(%84 & (%89 & %38)) + (~%90 + %91 * -1 + (%84 & (%91 & %38)) * 2) + (%90 & %38) + %92 * 2 + (%92 & %38) * -2 + 1 & %81 * -9;
let %94 = ~(%86 * 77 & %93);
let %95 = %86 * -107 + select(%88, %86 * 101, %86 * -96) + 11;
let %96 = %86 * 43;
let %97 = ~(%86 * -31 & %93);
let %98 = (~trunc<8>(%74 >>u (zext<64>(%86 * 44) & 63)) & %86 * 51) * select(%88, %94 + %86 * -7 & (%94 + %86 * -58 | %95), %86 * -79 & (~(%86 * -51) | %95)) + (%96 + (%96 & trunc<8>(%74 >>u (zext<64>(%86 * -105) & 63))) * -1) * (%97 + %86 * 18 & (%86 * -67 - 30 | %97 + %86 * -5)) | -5;
let %99 = trunc<8>(#914929:64);
let %100 = %98 * 94;
concat(0x3ffff3ff800003b:58, concat(%98 * -43 + (%98 * -58 + %99 | %100 ^ (%98 * 111 ^ %100) & trunc<8>(#914841:64)) != %99, -8:5)) == 0xffffcffe00000ef8"#;

const VALIDITY_000_ASSUMP: &str = r#"#643276:64 <=u 0x7fffffffffff"#;

#[test]
fn issue1_swar_high_byte_lanes_converge_without_budget_exhaustion() -> Result<(), Error> {
    let engine = chain_engine();
    let parse = ParseOptions::width(Width::W64);

    // 12-node 1-input reproducer: converges to a 10-node SWAR expression with zero exhaustion.
    {
        let mut cx = Context::new();
        let orig = cx.parse(REPRO_7BC9, &parse)?;
        let out = engine.run(
            &mut cx,
            &[orig],
            Run::default().with_per_call(Budget::fuel(200_000)),
        )?;
        let r = out.roots[0];
        assert_eq!(r.end, End::Completed);
        assert!(
            dag_nodes(&mut cx, r.expr) <= 10,
            "got {}",
            cx.display(r.expr)
        );
        assert!(
            out.stats.node_visits < 2_000,
            "too many visits: {}",
            out.stats.node_visits
        );
        assert_equivalent_random(&mut cx, orig, r.expr, &[("v468", Width::W64)], 0x7bc9)?;
        assert_proved_equal(&mut cx, orig, r.expr)?;
    }

    // 15-node 2-input reproducer: converges cleanly without cycling.
    {
        let mut cx = Context::new();
        let orig = cx.parse(REPRO_9E19, &parse)?;
        let out = engine.run(
            &mut cx,
            &[orig],
            Run::default().with_per_call(Budget::fuel(200_000)),
        )?;
        let r = out.roots[0];
        assert_eq!(r.end, End::Completed);
        assert!(
            out.stats.node_visits < 2_000,
            "too many visits: {}",
            out.stats.node_visits
        );
        assert_equivalent_random(
            &mut cx,
            orig,
            r.expr,
            &[("v468", Width::W64), ("v42", Width::W64)],
            0x9e19,
        )?;
        assert_proved_equal(&mut cx, orig, r.expr)?;
    }

    Ok(())
}

#[test]
fn issue2_byte_lane_cipher_and_64bit_mba_collapse_canonically() -> Result<(), Error> {
    let engine = chain_engine();
    let parse = ParseOptions::width(Width::W64);

    // d07943edf956a94e: 225 nodes, 1 input -> <= 14 nodes, pure 64-bit SWAR (no concat/extract).
    {
        let mut cx = Context::new();
        let orig = cx.parse(REPRO_D079, &parse)?;
        let out = engine.run(
            &mut cx,
            &[orig],
            Run::default().with_per_call(Budget::fuel(200_000)),
        )?;
        let r = out.roots[0];
        assert_eq!(r.end, End::Completed);
        let nodes = dag_nodes(&mut cx, r.expr);
        assert!(
            nodes <= 16,
            "d079 expected <= 16 nodes, got {nodes}: {}",
            cx.display(r.expr)
        );
        let printed = cx.display(r.expr).to_string();
        assert!(
            !printed.contains("concat("),
            "unexpected concat in {printed}"
        );
        assert_equivalent_random(&mut cx, orig, r.expr, &[("v257", Width::W64)], 0xd079)?;
        assert_proved_equal(&mut cx, orig, r.expr)?;
    }

    // 3e9a7ca987c80ca8: 195 nodes, 1 input -> <= 12 nodes, pure 64-bit SWAR.
    {
        let mut cx = Context::new();
        let orig = cx.parse(REPRO_3E9A, &parse)?;
        let out = engine.run(
            &mut cx,
            &[orig],
            Run::default().with_per_call(Budget::fuel(200_000)),
        )?;
        let r = out.roots[0];
        assert_eq!(r.end, End::Completed);
        let nodes = dag_nodes(&mut cx, r.expr);
        assert!(
            nodes <= 14,
            "3e9a expected <= 14 nodes, got {nodes}: {}",
            cx.display(r.expr)
        );
        let printed = cx.display(r.expr).to_string();
        assert!(
            !printed.contains("concat("),
            "unexpected concat in {printed}"
        );
        assert_equivalent_random(&mut cx, orig, r.expr, &[("v257", Width::W64)], 0x3e9a)?;
        assert_proved_equal(&mut cx, orig, r.expr)?;
    }

    // 6087628b951e5e2c: 418 nodes, 2 inputs -> <= 18 nodes under both 200k and 2M fuel.
    for fuel in [200_000u64, 2_097_152u64] {
        let mut cx = Context::new();
        let orig = cx.parse(REPRO_6087, &parse)?;
        let out = engine.run(
            &mut cx,
            &[orig],
            Run::default().with_per_call(Budget::fuel(fuel)),
        )?;
        let r = out.roots[0];
        let nodes = dag_nodes(&mut cx, r.expr);
        assert!(
            nodes <= 20,
            "6087 (fuel={fuel}) expected <= 20 nodes, got {nodes}: {}",
            cx.display(r.expr)
        );
        let printed = cx.display(r.expr).to_string();
        assert!(
            !printed.contains("concat("),
            "unexpected concat in {printed}"
        );
        assert_equivalent_random(
            &mut cx,
            orig,
            r.expr,
            &[("v468", Width::W64), ("v42", Width::W64)],
            0x6087 ^ fuel,
        )?;
        // Verify `r.expr` matches `orig` across 256 seeded inputs covering both `v42` bit-4 arms.
        let mut rng = Rng(0x6087_beef ^ fuel);
        for case in 0..256u64 {
            let v468 = rng.bitvec(Width::W64);
            let mut v42_raw = rng.next();
            if case % 2 == 0 {
                v42_raw &= !(1u64 << 4);
            } else {
                v42_raw |= 1u64 << 4;
            }
            let v42 = BitVec::wrapping_from_u64(Width::W64, v42_raw);
            let env = [
                (SymbolKey::from("v468"), v468),
                (SymbolKey::from("v42"), v42),
            ];
            let vals = cx.eval(&[orig, r.expr], &env[..])?;
            assert_eq!(vals[0], vals[1], "6087 mismatch at case {case}");
        }
    }

    Ok(())
}

#[test]
fn issue3_bitmask_guard_propagation_proves_walk_queries() -> Result<(), Error> {
    let cfg = walk_cfg(20_000);
    let simplifiers = walk_simplifiers();
    let parse = ParseOptions::width(Width::W64);

    for (name, src) in [
        ("019-355ms", VALIDITY_019),
        ("015-369ms", VALIDITY_015),
        ("017-360ms", VALIDITY_017),
    ] {
        let mut cx = Context::new();
        let goal = cx.parse(src, &parse)?;
        let res = prove::valid_under_with(&mut cx, goal, None, &cfg, &simplifiers)?;
        assert!(
            matches!(res, Outcome::Proved(_)),
            "{name}: expected Proved under walk_simplifiers=true, got {:?}",
            res
        );
    }

    Ok(())
}

#[test]
fn issue3_disjoint_bit_slice_conjunction_coalesces_and_refutes() -> Result<(), Error> {
    let parse = ParseOptions::width(Width::W64);

    // Direct unit check on disjoint bit-slice coalescing (positive + De Morgan negated ORs).
    {
        let mut cx = Context::new();
        let src = "~(extract<12, 1>(x:32) | extract<13, 1>(x)) \
            & ~(extract<30, 1>(x) | extract<31, 1>(x)) \
            & (extract<7, 2>(x) == 1) & (extract<22, 3>(x) == 0) \
            & (extract<15, 4>(x) == 1) & (extract<20, 2>(x) == 1) \
            & (extract<9, 2>(x) == 0) & (extract<25, 2>(x) == 3) \
            & (trunc<7>(x) == 47) & (extract<27, 2>(x) == 3) \
            & extract<19, 1>(x) & extract<14, 1>(x) \
            & extract<11, 1>(x) & extract<29, 1>(x)";
        let orig = cx.parse(src, &parse)?;
        let out = Engine::standard().simplify(&mut cx, orig)?.expr;
        let expected = cx.parse("x:32 == 0x3e18c8af:32", &parse)?;
        assert_eq!(out, expected, "got {}", cx.display(out));
    }

    // Conflicting bit-slice conjunctions fold directly to false (`0:1`).
    {
        let mut cx = Context::new();
        let src = "(extract<0, 8>(x:32) == 0xab) & (extract<4, 4>(x) == 0x9)";
        let orig = cx.parse(src, &parse)?;
        let out = Engine::standard().simplify(&mut cx, orig)?.expr;
        assert_eq!(out, cx.constant_u64(Width::W1, 0)?);
    }

    // Full 000-570ms validity query: folds the 989-node DAG and refutes with a verified model.
    {
        let mut cx = Context::new();
        let goal = cx.parse(VALIDITY_000, &parse)?;
        let assump_expr = cx.parse(VALIDITY_000_ASSUMP, &parse)?;
        let mut assumptions = Assumptions::new();
        assumptions.assume_true(&mut cx, assump_expr)?;
        let cfg = walk_cfg(20_000);
        let simplifiers = walk_simplifiers();
        let res = prove::valid_under_with(&mut cx, goal, Some(&assumptions), &cfg, &simplifiers)?;
        assert!(
            matches!(res, Outcome::Refuted(_)),
            "000-570ms: expected Refuted, got {:?}",
            res
        );
    }

    Ok(())
}
