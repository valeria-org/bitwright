//! Differential fixture. Compare stdout byte-for-byte between release and candidate.
use bitwright::engine::{Allowance, Budget, Engine, Run, minimize_interval_predicate};
use bitwright::{
    Assumptions, BitVec, Bounded, Context, Expr, FnEnv, ParseOptions, Reliance, SymbolKey, Width,
};

// All three-input functions as disjunctions of minterms over comparison predicates.
fn table(mask: u32) -> String {
    if mask == 0 {
        return "(x == x) & (x != x)".into();
    }
    let atoms = ["(x <s 0)", "(y == 0)", "(z <=u 1)"];
    (0..8)
        .filter(|i| mask >> i & 1 != 0)
        .map(|i| {
            let terms = atoms
                .iter()
                .enumerate()
                .map(|(j, a)| {
                    if i >> j & 1 == 0 {
                        format!("~{a}")
                    } else {
                        a.to_string()
                    }
                })
                .collect::<Vec<_>>();
            format!("({})", terms.join(" & "))
        })
        .collect::<Vec<_>>()
        .join(" | ")
}

fn assignments(bits: u16) -> Vec<[u64; 3]> {
    let sign = 1u64 << (bits - 1);
    let max = sign | (sign - 1);
    let values = if bits <= 4 {
        (0..=max).collect::<Vec<_>>()
    } else {
        vec![0, 1, 2, 3, sign - 1, sign, sign + 1, max - 1, max]
    };
    let mut out = Vec::new();
    for &x in &values {
        for &y in &values {
            for &z in &values {
                out.push([x, y, z]);
            }
        }
    }
    if bits > 4 {
        let mut state = 0xa39e_9736_db22_04d7_u64;
        let mut draw = || {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
            (state ^ state.rotate_right(19)) & max
        };
        for _ in 0..96 {
            out.push([draw(), draw(), draw()]);
        }
    }
    out
}

fn size(cx: &mut Context, e: Expr) -> u32 {
    let Bounded::Exact(n) = cx.dag_size(&[e], u32::MAX).unwrap() else {
        unreachable!()
    };
    n
}

fn case(engine: &Engine, bits: u16, name: &str, text: &str, samples: &[[u64; 3]]) {
    let mut cx = Context::new();
    let options = ParseOptions::width(Width::new(bits).unwrap());
    let mut parse = |s: &str| {
        cx.parse(s, &options)
            .unwrap_or_else(|e| panic!("{s} {e:?}"))
    };
    let root = parse(text);
    let mut exprs = vec![
        root,
        parse("x <u y"),
        parse("y >s 0"),
        parse("~((x <s 0) & (z == 0))"),
        parse("y != 0"),
        parse("x == z"),
        parse("x == 1"),
    ];
    let original = size(&mut cx, root);
    let mut rows = Vec::new();
    // Alternate paths in one context. Each index points to a concrete predicate above.
    for (path, indices) in [
        ("none", &[][..]),
        ("order", &[1, 2]),
        ("care", &[3, 4]),
        ("alias", &[5]),
        ("pin", &[6, 4]),
    ] {
        let mut assumptions = Assumptions::new();
        for (i, &slot) in indices.iter().enumerate() {
            let id = assumptions.assume_true(&mut cx, exprs[slot]).unwrap();
            assert_eq!(id.index() as usize, i);
        }
        assert!(!assumptions.is_infeasible());
        let a = (!indices.is_empty()).then_some(&assumptions);
        for cap in [0, 7, 8, 63, 64, 200_000] {
            let mut budget = Budget::default();
            budget.pass_work = cap;
            let direct = minimize_interval_predicate(&mut cx, root, a, budget).unwrap();
            let (reduced, relies) = direct.unwrap_or((root, Reliance::NONE));
            let mut allowance = Allowance::new(budget);
            let mut run = Run::default().with_allowance(&mut allowance);
            if let Some(a) = a {
                run = run.with_assumptions(a);
            }
            let r = engine.run(&mut cx, &[root], run).unwrap().roots[0];
            let work = allowance.spent();
            assert!(work.pass_work <= cap);
            for (method, result, reliance, end, used) in [
                (
                    "grid",
                    reduced,
                    relies,
                    if direct.is_some() {
                        "Reduced"
                    } else {
                        "NoResult"
                    }
                    .to_owned(),
                    String::from("NA"),
                ),
                (
                    "standard",
                    r.expr,
                    r.relies_on,
                    format!("{:?}", r.end),
                    work.pass_work.to_string(),
                ),
            ] {
                assert_eq!(cx.width(result).unwrap(), Width::W1);
                // Only constraints cited by the result may restrict the replay domain.
                let (ids, rest) = reliance.indices();
                assert!(!rest);
                let required = ids.fold(0u32, |m, i| m | (1 << indices[i as usize]));
                let slot = exprs.iter().position(|&e| e == result).unwrap_or_else(|| {
                    exprs.push(result);
                    exprs.len() - 1
                });
                let count = size(&mut cx, result);
                let hash = cx.structural_hash(result).unwrap();
                let changed = u8::from(result != root);
                let row = format!(
                    "{name},{bits},{path},{method},{cap},{original},{count},{changed},{required},{end},{used},{hash:016x}"
                );
                rows.push((row, slot, required, 0usize));
            }
        }
    }
    for &[x, y, z] in samples {
        let env = FnEnv(|key: &SymbolKey, w| {
            let SymbolKey::Str(s) = key else {
                unreachable!()
            };
            let v = match s.as_ref() {
                "x" => x,
                "y" => y,
                "z" => z,
                _ => unreachable!(),
            };
            Some(BitVec::wrapping_from_u64(w, v))
        });
        let values = cx.eval(&exprs, &env).unwrap();
        let held = (1..=6).fold(0u32, |m, i| m | (u32::from(!values[i].is_zero()) << i));
        for (row, slot, required, n) in &mut rows {
            if held & *required == *required {
                assert_eq!(
                    values[0], values[*slot],
                    "{row}, {text}, x={x}, y={y}, z={z}"
                );
                *n += 1;
            }
        }
    }
    for (row, _, _, n) in rows {
        assert!(n > 0, "vacuous replay for {row}");
        println!("{row},{n}");
    }
}

fn main() {
    let engine = Engine::standard();
    println!(
        "shape,bits,path,method,cap,original_nodes,result_nodes,changed,required_mask,end,pass_work,hash,checked"
    );
    for bits in [2, 3, 4, 8, 13, 16, 32, 63, 64] {
        let samples = assignments(bits);
        if matches!(bits, 3 | 13) {
            for mask in 0..256 {
                case(
                    &engine,
                    bits,
                    &format!("table_{mask}"),
                    &table(mask),
                    &samples,
                );
            }
        }
        let sign = 1_u64 << (bits - 1);
        let max = sign | (sign - 1);
        // Testing 1 and MAX induces the four classes 0, 1, [2, MAX-1], MAX.
        let cycle = format!(
            "((x == 1) & (y == {max})) | ((y == 1) & (z == {max})) | ((z == 1) & (x == {max}))"
        );
        for (name, text) in [
            ("grid64", cycle.clone()),
            ("larger", format!("({cycle}) | ((x == 3) & (z == 0))")),
            (
                "mixed",
                format!("((x <s 0) & (y <u {sign})) | ((x >=u {sign}) & (z >s 0))"),
            ),
            (
                "factor",
                format!(
                    "((x == {sign}) & (y != 1) & (z == 0)) | ((z != 0) & (x == {sign}) & (y != 1))"
                ),
            ),
            (
                "carry",
                format!("((x == {max}) & ((x + 1) == 0)) | ((y == 1) & (z == {max}))"),
            ),
            (
                "derived",
                format!("((x == 1) & ((x + y) == 1)) | ((y & z) == {sign})"),
            ),
            (
                "overlap",
                format!("((x <=u 1) & (y == 1)) | ((x >u 0) & (z != {sign}))"),
            ),
            (
                "wrapped",
                format!("(((x - {max}) <=u 1) & (y != 0)) | ((z == {sign}) & (x != 1))"),
            ),
            (
                "xor",
                format!("((x == 1) & (y == {max})) ^ ((x != 1) | (z == 0))"),
            ),
            (
                "absorbed",
                format!(
                    "((x == {max}) & (y == 0)) | ((x != {max}) & (z == 0)) | ((y == 0) & (z == 0))"
                ),
            ),
        ] {
            case(&engine, bits, name, &text, &samples);
        }
    }
}
