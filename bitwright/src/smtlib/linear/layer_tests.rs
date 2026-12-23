use super::*;

fn test(row: &[(u32, i128)], limit: i128, op: char) -> Test {
    Test {
        atom: Atom {
            row: row
                .iter()
                .map(|&(v, c)| (v, Number::integer(c)))
                .collect::<Vec<_>>()
                .into(),
            bound: Number::integer(limit),
            lower: op == '>',
            strict: false,
        },
        equality: op == '=',
    }
}

fn accept(clauses: &[Clause], values: &[Number]) -> bool {
    clauses.iter().all(|c| {
        c.iter().any(|b| {
            b.iter().all(|t| {
                let a = &t.atom;
                a.holds(values).unwrap()
                    && (!t.equality
                        || Atom {
                            lower: !a.lower,
                            ..a.clone()
                        }
                        .holds(values)
                        .unwrap())
            })
        })
    })
}

// Four independent guarded choices. The final row still reads the
// inputs of the first row, even when two middle values agree.
fn problem(limits: [i128; 3]) -> Vec<Clause> {
    let mut clauses = Vec::new();
    for x in 1..=4 {
        let y = x + 4;
        let z = x + 8;
        clauses.push(vec![
            vec![test(&[(x, 1)], -3, '=')],
            vec![test(&[(x, 1)], 2, '=')],
        ]);
        clauses.push(vec![
            vec![
                test(&[(x, 1), (y, -1)], -1, '='),
                test(&[(x, 1)], if x == 3 { 0 } else { 2 }, '<'),
            ],
            vec![test(&[(x, 1), (y, 2)], 1, '=')],
        ]);
        clauses.push(vec![vec![test(&[(x, 1), (y, -1), (z, -1)], 0, '=')]]);
    }
    for (i, &limit) in limits.iter().enumerate() {
        let x = 1 + (i as u32) * 4;
        clauses.push(vec![vec![test(
            &[(x, 2), (x + 1, -1), (x + 2, 1), (x + 3, 3)],
            limit,
            if i == 1 { '>' } else { '<' },
        )]]);
    }
    clauses
}

#[test]
fn guarded_paths_agree_with_exhaustive_enumeration() {
    let mut successes = 0;
    for a in -6..=1 {
        for b in 0..=7 {
            for c in -6..=-2 {
                let clauses = problem([4 * a, 3 * b, 6 * c]);
                let exists = (0..256).any(|code| {
                    let mut values = vec![Number::ZERO; 13];
                    for j in 0..4 {
                        let x = if code & (1 << (2 * j)) == 0 { -3 } else { 2 };
                        let y = if code & (2 << (2 * j)) == 0 {
                            x + 1
                        } else {
                            (1 - x) / 2
                        };
                        values[j + 1] = Number::integer(x);
                        values[j + 5] = Number::integer(y);
                        values[j + 9] = Number::integer(x - y);
                    }
                    accept(&clauses, &values)
                });
                let answer = run(
                    clauses.clone(),
                    13,
                    100_000,
                    1_000,
                    &mut Work::new(u64::MAX, None),
                );
                match answer {
                    Some(Outcome::Point(values)) => {
                        assert!(exists && accept(&clauses, &values));
                        successes += 1;
                    }
                    Some(Outcome::Infeasible) => assert!(!exists, "{a} {b} {c}"),
                    _ => panic!("small problem left open"),
                }
            }
        }
    }
    assert!(successes > 0 && successes < 320);
}

#[test]
fn dropping_a_column_or_exhausting_limits_cannot_prove_infeasibility() {
    let mut missing = problem([10, 1, 1]);
    missing.push(vec![vec![test(
        &[(1, 1), (2, 1), (3, 1), (13, 1)],
        -500,
        '<',
    )]]);
    let mut work = Work::new(u64::MAX, None);
    assert!(run(missing, 14, 1000, 1000, &mut work).is_none());
    assert!(
        run(
            problem([-1000, 1, 1]),
            13,
            1000,
            1000,
            &mut Work::new(0, None)
        )
        .is_none()
    );
    assert!(run(problem([-1000, 1, 1]), 13, 1, 1000, &mut work).is_none());
    assert!(run(problem([-1000, 1, 1]), 13, 1000, 0, &mut work).is_none());
}

#[test]
fn overflow_in_an_alternative_abandons_the_search() {
    let mut clauses = problem([0, 2, 1]);
    clauses[1][1][0] = test(&[(1, i128::MAX), (5, 1)], 0, '=');
    assert!(run(clauses, 13, 10000, 10000, &mut Work::new(u64::MAX, None)).is_none());
}

#[test]
fn aggregate_uses_unconditional_equalities_and_exact_endpoint_bounds() {
    // Summing these equations gives total cost + z = 9. The
    // intermediate states cancel even when the second bound is
    // expressed in the opposite direction.
    let mut rows = vec![
        test(&[(1, 1), (2, 1), (3, 1), (4, 1)], 3, '<').atom,
        test(&[(5, -1), (6, -1), (7, -1), (8, -1)], -4, '>').atom,
    ];
    let mut groups = vec![
        vec![
            vec![vec![test(&[(1, 1), (2, 1), (9, 1)], 4, '=')]],
            vec![vec![test(&[(5, 1), (6, 1), (9, -1), (11, 1)], 0, '=')]],
            vec![vec![test(&[(11, -1)], -1, '>')]],
        ],
        vec![
            vec![vec![test(&[(3, 1), (4, 1), (10, 1)], 5, '=')]],
            vec![vec![test(&[(7, 1), (8, 1), (10, -1)], 0, '=')]],
        ],
    ];
    let check = |rows: &[Atom], groups: &[Vec<Clause>], budget| {
        aggregate::infeasible(rows, groups, 12, &mut Work::new(budget, None))
    };
    assert_eq!(check(&rows, &groups, 0), None);
    assert_eq!(check(&rows, &groups, u64::MAX), Some(true));
    rows[0].bound = Number::integer(4);
    assert_eq!(check(&rows, &groups, u64::MAX), Some(false));
    rows[0].bound = Number::integer(3);
    groups[0][2].push(vec![test(&[(11, 1)], 2, '=')]);
    assert_eq!(check(&rows, &groups, u64::MAX), Some(false));
    groups[0][2].pop();
    groups[1][0].push(vec![test(&[(3, 1), (4, 1), (10, 1)], 4, '=')]);
    assert_eq!(check(&rows, &groups, u64::MAX), Some(false));
    rows[1].bound = Number::integer(i128::MIN);
    assert_eq!(check(&rows, &groups, u64::MAX), None);
}
