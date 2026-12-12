//! Compare the existing rotation fixtures with and without one consumer-side rewrite.
use bitwright::engine::{Engine, Rewrite, Run, Site, Strategy};
use bitwright::{BinOp, BitVec, Context, Expr, ParseOptions, View, Width};
use std::sync::Arc;

struct ScaledRotation;
impl Rewrite for ScaledRotation {
    fn name(&self) -> &str {
        "audit.scaled_rotation"
    }
    fn rewrite(&self, site: &mut Site<'_>, e: Expr) -> Option<Expr> {
        let View::Bin(BinOp::Mul, a, c) = site.view(e)? else {
            return None;
        };
        let View::Zext(y) = site.view(a)? else {
            return None;
        };
        let View::Extract { lo, src } = site.view(y)? else {
            return None;
        };
        let View::Bin(BinOp::RotL, v, k) = site.view(src)? else {
            return None;
        };
        let w = site.width(e)?.bits();
        // The extracted value equals v modulo 2^(w-lo). Multiplication by
        // a multiple of 2^lo erases the difference modulo 2^w.
        if w == site.width(src)?.bits()
            && lo + site.width(y)?.bits() == w
            && site.as_u64(k)? == u64::from(lo)
            && site.as_u64(c)?.trailing_zeros() >= u32::from(lo)
        {
            return site.bin(BinOp::Mul, v, c);
        }
        None
    }
}
pub fn run() -> crate::Result {
    let strategy = Strategy::deobfuscate().with_mba(Default::default());
    let stock = Engine::builder()
        .builtin()
        .strategy(strategy.clone())
        .build()?;
    let trial = Engine::builder()
        .builtin()
        .strategy(strategy.with_rule_groups(&["host"]))
        .allow_unproven(true)
        .rewrite(Arc::new(ScaledRotation))
        .build()?;
    let mut matched = [0; 2];
    let dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bitwright/tests/questions");
    for id in 8665..=8677 {
        let file = std::fs::read_to_string(dir.join(format!("rotate_mask_{id}.txt")))?
            .replace("\r\n", "\n");
        let text = file
            .lines()
            .find_map(|l| l.strip_prefix("# sampled: 0x"))
            .ok_or("missing value")?;
        let expected = u64::from_str_radix(text, 16)?;
        let (_, src) = file.split_once("## root 0\n").ok_or("missing root")?;
        for (i, engine) in [&stock, &trial].into_iter().enumerate() {
            let mut cx = Context::new();
            let input = cx.parse(src, &ParseOptions::width(Width::W64))?;
            let k = cx.constant(&BitVec::wrapping_from_u64(cx.width(input)?, expected))?;
            let out = engine.run(&mut cx, &[input], Run::default())?;
            let result = out.roots[0].expr;
            matched[i] += usize::from(result == k);
            if result != k || out.stats.host.changed != 0 || matches!(id, 8667 | 8675) {
                println!(
                    "rotation {id} trial={} matched={} nodes={} work={} hits={}",
                    i == 1,
                    result == k,
                    cx.post_order(&[result])?.len(),
                    out.stats.pass_work,
                    out.stats.host.changed
                );
            }
        }
    }
    println!(
        "rotation fixtures out of 13, stock {}  candidate {}",
        matched[0], matched[1]
    );
    if std::env::args().any(|a| a == "--verify-stock") {
        assert_eq!(matched[0], 13);
    }
    Ok(())
}
