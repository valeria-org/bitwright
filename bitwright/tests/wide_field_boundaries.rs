//! A field boundary may cut through a machine word. A carry out of the
//! retained field is immaterial, but even one incoming bit changes the result.

mod common;

use bitwright::engine::{Engine, Phase, Strategy};
use bitwright::{BinOp, BitVec, Context, Expr, Width};
use common::{Canonical, Rng, from_ref};

/// (storage width, retained field width), including both sides of limb edges.
const FIELDS: &[(u16, u16)] = &[
    (128, 63),
    (129, 64),
    (191, 127),
    (255, 128),
    (257, 129),
    (511, 255),
    (512, 257),
];

/// Place a second field just above x or let it overlap x's high bit. Extend
/// x with its sign first, then read the result as an unsigned field.
fn fields(cx: &mut Context, wide: Width, low: Width, overlap: bool) -> (Expr, Expr) {
    let high = Width::new(wide.bits() - low.bits()).unwrap();
    let x = cx.symbol("x", low).unwrap();
    let y = cx.symbol("y", high).unwrap();
    let signed = cx.sext(x, wide).unwrap();
    let upper = cx.zext(y, wide).unwrap();
    let shift = low.bits() - u16::from(overlap);
    let amount = cx
        .constant(&BitVec::wrapping_from_u64(wide, u64::from(shift)))
        .unwrap();
    let offset = cx.bin(BinOp::Shl, upper, amount).unwrap();
    let sum = cx.bin(BinOp::Add, signed, offset).unwrap();
    let slice = cx.trunc(sum, low).unwrap();
    (cx.zext(slice, wide).unwrap(), cx.zext(x, wide).unwrap())
}

#[test]
fn demanded_fields_and_facts_match_the_bit_serial_evaluator() {
    let demanded = Engine::builder()
        .builtin()
        .strategy(Strategy::new("fields", vec![Phase::Demanded]))
        .build()
        .unwrap();
    let standard = Engine::standard();
    let mut rng = Rng(0x7000_cafe);
    for &(bits, retained) in FIELDS {
        let wide = Width::new(bits).unwrap();
        let low = Width::new(retained).unwrap();
        let high = Width::new(bits - retained).unwrap();
        // Share symbols and subexpressions between the identity and near miss.
        let mut cx = Context::new();
        for overlap in [false, true] {
            let (field, base) = fields(&mut cx, wide, low, overlap);
            let facts = cx.facts(field).unwrap();
            for i in retained..bits {
                assert_eq!(facts.known().bit(i), Some(false));
            }
            let a = demanded.simplify(&mut cx, field).unwrap().expr;
            let b = standard.simplify(&mut cx, field).unwrap().expr;
            let roots = [field, base, a, b];
            let reference = Canonical::new(&mut cx, &roots);
            for (x, y) in [
                (BitVec::zero(low), BitVec::one(high)),
                (BitVec::ones(low), BitVec::zero(high)),
                (BitVec::smin(low), BitVec::ones(high)),
                (BitVec::smax(low), BitVec::smin(high)),
                (rng.bitvec(low), rng.bitvec(high)),
            ] {
                let env = [("x".into(), x), ("y".into(), y)];
                let v = reference.eval(&env, &[]);
                assert_eq!(v[0] != v[1], overlap && y.bit(0).unwrap());
                assert!(facts.contains(&from_ref(&v[0])));
                assert_eq!(v[0], v[2], "demanded {bits}/{retained}, overlap={overlap}");
                assert_eq!(v[0], v[3], "standard {bits}/{retained}, overlap={overlap}");
                let native = cx.eval(&roots, &env[..]).unwrap();
                for (value, expected) in native.iter().zip(&v) {
                    assert_eq!(*value, from_ref(expected));
                }
            }
        }
    }
}

#[cfg(feature = "prove")]
#[test]
fn proofs_and_counterexamples_distinguish_one_overlapping_bit() {
    use bitwright::CmpOp;
    use bitwright::prove::{self, Config, Outcome};
    // Exercise the bit circuit independently of the simplifier.
    let cfg = Config::default()
        .with_simplify(false)
        .with_escalation(false)
        .with_max_nodes(50_000)
        .with_max_conflicts(200)
        .with_max_propagations(20_000);
    for &(bits, retained) in FIELDS {
        let wide = Width::new(bits).unwrap();
        let low = Width::new(retained).unwrap();
        let mut cx = Context::new();
        for overlap in [false, true] {
            let (field, base) = fields(&mut cx, wide, low, overlap);
            let q = cx.cmp(CmpOp::Eq, field, base).unwrap();
            match prove::valid(&mut cx, q, &cfg).unwrap() {
                Outcome::Proved(_) if !overlap => {}
                Outcome::Refuted(model) if overlap => {
                    let v = Canonical::new(&mut cx, &[q]).eval(&model, &[]);
                    assert!(!v[0].bit(0), "invalid witness for {bits}/{retained}");
                }
                other => panic!("{bits}/{retained}, overlap={overlap}: {other:?}"),
            }
        }
    }
}
