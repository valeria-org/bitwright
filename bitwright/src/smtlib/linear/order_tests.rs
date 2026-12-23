use super::*;

#[test]
fn signed_shifts_follow_every_strict_or_complemented_atom() {
    for s in 1..=3 {
        for mask in 0..8 {
            let atom = Atom {
                row: (1..=3)
                    .map(|i| {
                        (
                            i,
                            if i > 1 && s & (1 << (i - 2)) != 0 {
                                Number::MINUS_ONE
                            } else {
                                Number::ONE
                            },
                        )
                    })
                    .collect(),
                lower: mask & 1 != 0,
                strict: mask & 2 != 0,
                bound: Number::ZERO,
            };
            let neg = mask & 4 != 0;
            let row = shift(&atom, neg, Lit::pos(0)).unwrap();
            for seed in 0..125 {
                let v = [0, seed % 5 - 2, (seed / 5) % 5 - 2, seed / 25 - 2];
                if atom.holds(&v.map(Number::integer)).unwrap() != neg {
                    let delta = v[row.target] - v[row.base] - v[row.offset];
                    assert!(if row.upper { delta <= 0 } else { delta >= 0 });
                }
            }
        }
    }
}

#[test]
fn all_ties_and_signed_offsets_preserve_exact_models() {
    let mut order = Order::new(sat::Solver::new(), 7);
    let upper = Lit::pos(order.sat.new_var());
    let lower = Lit::pos(order.sat.new_var());
    let lhs = Shift {
        target: 5,
        base: 1,
        offset: 3,
        guard: upper,
        upper: true,
    };
    let rhs = Shift {
        target: 6,
        base: 2,
        offset: 4,
        guard: lower,
        upper: false,
    };
    let before = order.order(1, 2);
    let reverse = order.order(4, 3);
    let clash = order.order(6, 5);
    order.order(0, 4);
    let mut work = Work::new(1_000_000, None);
    assert!(order.connect([lhs, rhs].repeat(4), &mut work).unwrap());
    assert!(order.complete(200, &mut work).unwrap());
    let mut impossible = order.sat.clone();
    for unit in [upper, lower, before, !reverse, clash] {
        impossible.add_clause(&[unit]);
    }
    assert_eq!(impossible.solve(100), sat::Answer::Unsat);
    for seed in 0..729 {
        let v = |i: usize| {
            if i == 0 {
                0
            } else {
                seed / 3i32.pow(i as u32 - 1) % 3 - 1
            }
        };
        let mut s = order.sat.clone();
        let mut pin = |l: Lit, yes: bool| assert!(s.add_clause(&[if yes { l } else { !l }]));
        pin(upper, v(5) <= v(1) + v(3));
        pin(lower, v(6) >= v(2) + v(4));
        for (&(a, b), &l) in &order.le {
            pin(l, v(a) <= v(b));
        }
        assert!(matches!(s.solve(100), sat::Answer::Sat(_)));
    }
}

#[test]
fn dense_order_graphs_and_exhausted_trials_abstain() {
    let mut graph = Order::new(sat::Solver::new(), 24);
    for i in 0..24 {
        for j in 0..i {
            graph.order(i, j);
        }
    }
    assert!(graph.complete(usize::MAX, &mut Work::new(0, None)).is_err());
    assert!(
        !graph
            .complete(usize::MAX, &mut Work::new(500_000, None))
            .unwrap()
    );
}

#[test]
fn shift_hints_respect_polarity_and_leave_every_decision_available() {
    let mut sat = sat::Solver::new();
    let x = Lit::pos(sat.new_var());
    let y = Lit::pos(sat.new_var());
    let other = Lit::pos(sat.new_var());
    let upper = Lit::pos(sat.new_var());
    let lower = Lit::pos(sat.new_var());
    sat.add_clause(&[!x, upper]);
    sat.add_clause(&[y, !lower]);
    sat.add_clause(&[!other, upper]);
    let mut bounds = vec![None; 2 * sat.num_vars() as usize];
    for (i, l) in [other, upper, !lower].into_iter().enumerate() {
        bounds[l.0 as usize] = Some((i, false));
    }
    let encoding = boolean::Encoding {
        sat,
        bounds,
        symbols: Vec::new(),
    };
    let a = Shift {
        target: 3,
        base: 1,
        offset: 2,
        upper: true,
        guard: upper,
    };
    let shifts = [
        a,
        Shift {
            guard: !lower,
            upper: false,
            ..a
        },
    ];
    assert!(preferences(&encoding, &shifts, &mut Work::new(0, None)).is_err());
    let preferred = preferences(&encoding, &shifts, &mut Work::new(1000, None)).unwrap();
    // The third source is itself an arithmetic bound. The two
    // Boolean controls should be considered in reverse gate order.
    assert_eq!(preferred, [y, !x]);
    let mut trial = encoding.sat.clone();
    trial.add_clause(&[!y]);
    trial.add_clause(&[x]);
    let answer = trial
        .solve_guided(Limits::conflicts(100), |_, _, _, _, hint| {
            *hint = Some(preferred[0]);
            Ok::<_, ()>(None)
        })
        .unwrap();
    let sat::Answer::Sat(values) = answer else {
        panic!("forced branch must stay feasible")
    };
    assert!(values[x.var() as usize]);
    assert!(!values[y.var() as usize]);
}
