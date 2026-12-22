use super::super::Application;
use super::*;
use crate::engine::Budget;

const N: usize = 4;
const LABELS: [Var; N] = [2, 3, 4, 5];

fn variable(f: &mut Formula) -> Var {
    let id = f.constants.len();
    f.constants.push(false);
    id
}

fn apply(f: &mut Formula, op: u32, args: [Var; 2]) -> Var {
    let result = variable(f);
    f.applications.push(Application { op, args, result });
    result
}

fn binary(f: &mut Formula, x: Var, y: Var) -> Var {
    let key = apply(f, u32::MAX, [x, y]);
    apply(f, 20, [key, key])
}

fn bound(f: &mut Formula, v: Var) {
    let mut clause = crate::prove::aig::FALSE;
    for label in LABELS {
        let l = f.eq(label, v);
        clause = f.g.or(clause, l);
    }
    f.assertions.push(clause);
}

fn require(f: &mut Formula, x: Var, y: Var, equal: bool) {
    let l = f.eq(x, y);
    f.assertions.push(l ^ u32::from(!equal));
}

// A forced left projection on four distinct labels.
fn projection(distinct: bool, complete: bool) -> Formula {
    let mut f = Formula::new();
    for i in LABELS {
        assert_eq!(variable(&mut f), i);
    }
    for i in LABELS {
        for j in LABELS {
            if distinct && i < j {
                require(&mut f, i, j, false);
            }
            let t = binary(&mut f, i, j);
            if complete || i != LABELS[2] || j != LABELS[3] {
                bound(&mut f, t);
            }
            require(&mut f, t, i, true);
        }
    }
    f
}

fn check(f: &Formula) -> bool {
    refute(
        f,
        1_000_000,
        &mut sat::Limits::conflicts(100_000),
        &mut Meter::new(Budget::default(), None),
    )
}

#[test]
fn labels_need_coverage_distinctness_and_actual_symmetry() {
    let instance = |distinct, complete| {
        let mut f = projection(distinct, complete);
        let x = variable(&mut f);
        let y = variable(&mut f);
        let t = binary(&mut f, x, y);
        require(&mut f, t, x, false);
        bound(&mut f, y);
        (f, x)
    };
    let (mut f, x) = instance(true, true);
    // There may be an unlisted x even though all ground entries are bounded.
    assert!(!check(&f));
    bound(&mut f, x);
    assert!(check(&f));
    f.assertions.push(crate::prove::aig::TRUE);
    assert!(check(&f));
    for (cap, conflicts, propagations) in
        [(1, 100, 100_000), (100_000, 3, 100_000), (100_000, 100, 4)]
    {
        let mut allowance = sat::Limits {
            conflicts,
            propagations,
        };
        assert!(!refute(
            &f,
            cap,
            &mut allowance,
            &mut Meter::new(Budget::default(), None)
        ));
    }
    // The refuter requires all of these conditions even if another
    // deduction could prove some of the modified questions.
    require(&mut f, x, LABELS[3], true);
    assert!(!check(&f));
    for (distinct, complete) in [(true, false), (false, true)] {
        let (mut f, x) = instance(distinct, complete);
        bound(&mut f, x);
        assert!(!check(&f));
    }
}

#[test]
fn all_cycle_profiles_agree_with_enumerating_every_unary_table() {
    // At each distance from one to four, require all points to
    // return, require none to return, or leave the distance free.
    for pattern in 0..3_usize.pow(N as u32) {
        let mut f = projection(true, true);
        for i in LABELS {
            let mut term = i;
            for step in 0..N {
                term = apply(&mut f, 21, [term, term]);
                if step == 0 {
                    bound(&mut f, term);
                }
                match pattern / 3_usize.pow(step as u32) % 3 {
                    1 => require(&mut f, term, i, true),
                    2 => require(&mut f, term, i, false),
                    _ => {}
                }
            }
        }
        let feasible = (0..N.pow(N as u32)).any(|table| {
            (0..N).all(|i| {
                let mut v = i;
                (0..N).all(|step| {
                    v = table / N.pow(v as u32) % N;
                    match pattern / 3_usize.pow(step as u32) % 3 {
                        1 => v == i,
                        2 => v != i,
                        _ => true,
                    }
                })
            })
        });
        assert_eq!(check(&f), !feasible, "cycle profile {pattern}");
    }
}

#[test]
fn more_distinct_observations_than_allowed_inputs() {
    fn build(distinct: bool, extra: bool, shared: bool) -> Formula {
        let mut f = Formula::new();
        for i in LABELS {
            assert_eq!(variable(&mut f), i);
        }
        if distinct {
            for i in LABELS {
                for j in LABELS {
                    if i < j {
                        require(&mut f, i, j, false);
                    }
                }
            }
        }
        let x = variable(&mut f);
        let y = variable(&mut f);
        for i in LABELS {
            for j in LABELS {
                let v = variable(&mut f);
                // Only one column is bounded, plus one extra cell.
                if i == LABELS[0] || (extra && i == LABELS[1] && j == LABELS[0]) {
                    bound(&mut f, v);
                }
                let s = if shared { x } else { variable(&mut f) };
                let a = binary(&mut f, s, v);
                let b = binary(&mut f, v, y);
                require(&mut f, a, i, true);
                require(&mut f, b, j, true);
            }
        }
        f
    }
    assert!(check(&build(true, true, true)));
    assert!(!check(&build(false, true, true)));
    assert!(!check(&build(true, false, true)));
    assert!(!check(&build(true, true, false)));
}
