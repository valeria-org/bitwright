//! Generate the held-out word-predicate inputs as TSV in stable case order.
//! From compare/, run `cargo run --release --example word_controls`.
//! Append `-- --near` or `-- --proof` to select the corresponding subset.
//! The hash is FNV-1a of the original text, before escaping TSV fields.
#[allow(dead_code)]
#[path = "../../bitwright-bench/src/workload.rs"]
mod workload;

use bitwright::{Context, Width};
use workload::{Dag, Rng};

fn main() {
    let (mut near, mut proof) = (false, false);
    for arg in std::env::args().skip(1) {
        match arg.as_str() {
            "--near" => near = true,
            "--proof" => proof = true,
            _ => panic!("expected --near or --proof"),
        }
    }
    println!("id\tgroup\twidth\tinput_hash\tinput");
    let mut next = 0usize;
    let mut emit = |group: &str, width: Width, s: String| {
        let id = next;
        next += 1;
        if (near && !group.starts_with("nonmatch_"))
            || (proof && (!id.is_multiple_of(7) || group == "rand120_w64"))
        {
            return;
        }
        let hash = s.bytes().fold(0xcbf29ce484222325u64, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x100000001b3)
        });
        let text = s
            .replace('\\', "\\\\")
            .replace('\n', "\\n")
            .replace('\t', "\\t");
        println!("{id}\t{group}\t{}\t{hash:016x}\t{text}", width.bits());
    };
    let mut rng = Rng::new(0x0125_25be_bcc6_91b2);
    for (width, nodes, heavy_ops, count, label) in [
        (Width::W8, 40, false, 192, "rand40_w8"),
        (Width::W64, 40, true, 192, "rand40_w64"),
        (Width::W64, 120, true, 128, "rand120_w64"),
    ] {
        let shape = Dag {
            width,
            symbols: 8,
            nodes,
            heavy_ops,
        };
        for _ in 0..count {
            let mut cx = Context::new();
            let e = workload::dag(&mut cx, rng.next(), shape);
            emit(label, width, cx.display(e).to_string());
        }
    }
    for text in workload::mba_corpus(rng.next(), 160) {
        emit("mba_linear", Width::W64, text);
    }
    for text in workload::nonlinear_mba_corpus(rng.next(), 160, 64) {
        emit("mba_nonlinear", Width::W64, text);
    }
    for i in 0..128 {
        let width = [Width::W8, Width::W16, Width::W32, Width::W64][i % 4];
        let k = 2 + rng.below(99);
        let c = 2 * (1 + rng.below(58));
        let m = 1 + rng.below(124);
        let h = 2 + rng.below(5);
        let a = format!("(x+{k})");
        let b = format!("(y^{m})");
        let z = format!("(z+{c})");
        let d = format!("(t^{c})");
        macro_rules! inputs {
            ($($group:literal => $expr:literal),+ $(,)?) => {
                $(emit($group, width, format!($expr));)+
            };
        }
        inputs! {
            "simple" => "{a} == {b}",
            "simple" => "({a}^{z}) <u ({b}^{z})",
            "simple" => "(({a}+{b}) == {z}) & (({a}-{b}) == {d})",
            "mixed" => "(({a} + {b}) * {d}) == (({a} ^ {z}) - {b})",
            "mixed" => "((({b} ^ {z}) * {d}) & {a}) != 0",
            "nonmatch_count" => "popcnt(({a} ^ {z}) & {d}) <=u popcnt(({b} & {z}) | {a})",
            "nonmatch_count" => "popcnt({a}^{z}) == popcnt({a}&{z})",
            "nonmatch_div" => "(udiv({a},{z})==udiv({b},{z})) & (urem({a},{z}+1)==urem({b},{z}+1))",
            "nonmatch_div" => "(srem({a},{z})!=srem({b},{z})) | (udiv({a},{z})!=udiv({b},{z}))",
            "nonmatch_odd" => "{a}*({a}+({z} & {c})) == {b}*({b}+({z} & {c}))",
            "nonmatch_odd" => "{a}*({a}+({z}|1)) == {b}*({b}+({d}|1))",
            "nonmatch_rot" => "(rotl({a},{z}) ^ rotr({a},{d}) ^ {b}) != 0",
            "nonmatch_rot" => "(rotl({a},{z}) ^ rotr({a},{d}) ^ {a} ^ rotl({a},{h})) != 0",
            "nonmatch_scale" => "({a}*{a} + {b}*{b} + {a}*{b}*{b}) == 0",
            "nonmatch_scale" => "({a}*{a} - {b}*{b}) == 0",
        }
    }
}
