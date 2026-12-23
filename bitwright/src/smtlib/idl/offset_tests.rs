use super::*;

#[test]
fn guarded_indicator_counts_match_every_binary_assignment() {
    for k in 1..=5 {
        let mut sat = sat::Solver::new();
        let guard = Lit::pos(sat.new_var());
        let xs: Vec<_> = (0..k).map(|_| Lit::pos(sat.new_var())).collect();
        let vars: Vec<_> = std::iter::once(None)
            .chain(xs.iter().copied().map(Some))
            .collect();
        for mask in 0..8 {
            for b in -1..=7 {
                let atom = Atom {
                    row: (1..=k).map(|i| (i, Number::ONE)).collect(),
                    bound: Number::new(b, 2),
                    lower: mask & 1 != 0,
                    strict: mask & 2 != 0,
                };
                let neg = mask & 4 != 0;
                let mut encoded = sat.clone();
                if count(&mut encoded, guard, &atom, neg, &vars).is_none() {
                    // Only crossings after the second true input
                    // should fall outside the small encoding.
                    assert!(atom.bound >= Number::integer(2));
                    continue;
                }
                for bits in 0u32..1 << k {
                    for live in [false, true] {
                        let mut check = encoded.clone();
                        check.add_clause(&[if live { guard } else { !guard }]);
                        for (i, &x) in xs.iter().enumerate() {
                            check.add_clause(&[if bits & (1 << i) != 0 { x } else { !x }]);
                        }
                        let sum = Number::integer(i128::from(bits.count_ones()));
                        let valid = !live || atom.accepts(sum.cmp(&atom.bound)) != neg;
                        assert_eq!(matches!(check.solve(32), sat::Answer::Sat(_)), valid);
                    }
                }
            }
        }
    }
}

#[test]
fn removing_an_offset_respects_strictness_and_signs() {
    for fixed in 1..=3 {
        let mut plan = Plan {
            fixed: vec![0; 4],
            binary: vec![false; 4],
        };
        plan.fixed[fixed] = 2;
        for orient in 1..=3 {
            for mask in 0..4 {
                let atom = Atom {
                    row: (1..=3)
                        .map(|x| {
                            let negative = x > 1 && orient & (1 << (x - 2)) != 0;
                            (
                                x,
                                if negative {
                                    Number::MINUS_ONE
                                } else {
                                    Number::ONE
                                },
                            )
                        })
                        .collect(),
                    bound: Number::new(-1, 3),
                    lower: mask & 1 != 0,
                    strict: mask & 2 != 0,
                };
                assert!(plan.edge(&atom, 2).is_none());
                let Some(edge) = plan.edge(&atom, 3) else {
                    continue;
                };
                for i in -3..=3 {
                    for j in -3..=3 {
                        let mut point = [0, i, j, i + j];
                        point[fixed] = 6;
                        let exact = point.map(|x| Number::new(x, 3));
                        let truth = atom.holds(&exact).unwrap();
                        assert_eq!(edge.holds(&point), truth);
                        assert_ne!(edge.opposite().holds(&point), truth);
                    }
                }
            }
        }
    }
}

#[test]
fn shared_offsets_offer_only_verified_points_and_never_mutate_the_search() {
    use crate::{Context, Width};
    use Number as N;
    let expr = Context::new().one(Width::W1).unwrap();
    let mut rows = vec![Atom {
        row: vec![(1, N::ONE), (2, N::MINUS_ONE)].into(),
        bound: N::ZERO,
        lower: false,
        strict: true,
    }];
    for i in 0..48 {
        let x = 2 * i + 3;
        let y = x + 1;
        rows.push(Atom {
            row: vec![
                (1, N::ONE),
                (2, N::MINUS_ONE),
                (x, N::ONE),
                (y, N::MINUS_ONE),
            ]
            .into(),
            bound: N::new(-1, 3),
            lower: false,
            strict: true,
        });
        rows.push(Atom {
            row: vec![(x, N::ONE), (y, N::MINUS_ONE)].into(),
            bound: N::ZERO,
            lower: true,
            strict: false,
        });
    }
    for lower in [false, true] {
        rows.push(Atom {
            row: (99..102).map(|i| (i, N::ONE)).collect(),
            bound: N::ONE,
            lower,
            strict: false,
        });
    }
    let mut sat = sat::Solver::new();
    let mut bounds = vec![];
    for i in 0..rows.len() + 1 {
        let l = Lit::pos(sat.new_var());
        sat.add_clause(&[l]);
        bounds.extend([Some((i, false)), None]);
    }
    let enc = boolean::Encoding {
        sat,
        bounds,
        symbols: vec![],
    };
    for k in [1, -1, 1i128 << 92, 1] {
        rows.push(Atom {
            row: vec![(1, N::ONE)].into(),
            bound: N::integer(k),
            lower: false,
            strict: false,
        });
        let active: Vec<_> = rows.iter().map(|a| (a, expr)).collect();
        let mut work = Work::new(8_000_000, None);
        assert!(
            attempt(&enc, &active, 102, &mut work, 102, 4096)
                .unwrap()
                .is_none()
        );
        assert!(
            attempt(&enc, &active, 102, &mut work, 200, 1)
                .unwrap()
                .is_none()
        );
        let mut work = Work::new(8_000_000, None);
        let point = attempt(&enc, &active, 102, &mut work, 200, 4096).unwrap();
        if k == 1 {
            let (values, _) = point.unwrap();
            assert!(rows.iter().all(|a| a.holds(&values).unwrap()));
            assert_eq!(values[1], N::ONE);
            assert_eq!(values[2], N::integer(2));
        } else {
            // The negative upper bound rules out this particular guess.
            // Large integer distances exceed the checked edge range.
            assert!(point.is_none());
        }
        assert!(work.propagations > 0 && work.propagations <= 500_000);
        assert_eq!(enc.sat.num_vars(), 100);
        assert_eq!(enc.sat.num_clauses(), 0);
        rows.pop();
    }
}
