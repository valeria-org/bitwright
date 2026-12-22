//! Try a small grid of rational points when real refinement is inconclusive.
//! The numerator of each column is a signed word. Give sums a common
//! denominator and multiply denominators along product edges. Exhausting
//! the grid gives no information about solutions elsewhere on the reals.
//! Validate any point against the unscaled definitions and original roots.
use super::super::number::gcd;
use super::{
    Atom, Context, DecidedBy, Definition, Expr, Form, Number, Problem, Query, Rc, Solver, Theory,
    Trial, Work, bounds,
};

fn integer_form(f: &Form, scale: &[i128]) -> Option<(Form, i128)> {
    let mut row = Vec::with_capacity(f.row.len());
    let mut den = f.offset.den;
    for &(i, c) in f.row.iter() {
        let c = c.divide(Number::integer(scale[i as usize])).ok()?;
        den = den.checked_mul(c.den / gcd(den, c.den))?;
        row.push((i, c));
    }
    for (_, c) in &mut row {
        *c = Number::integer(c.num.checked_mul(den / c.den)?);
    }
    let offset = Number::integer(f.offset.num.checked_mul(den / f.offset.den)?);
    Some((
        Form {
            row: row.into(),
            offset,
        },
        den,
    ))
}

fn integer_test(a: &Atom, scale: &[i128]) -> Option<Atom> {
    let (form, _) = integer_form(
        &Form {
            row: a.row.clone(),
            offset: a.bound,
        },
        scale,
    )?;
    // lhs and rhs are integers after the same positive scaling.
    let mut bound = form.offset.num;
    if a.strict {
        bound = bound.checked_add(if a.lower { 1 } else { -1 })?;
    }
    Some(Atom {
        row: form.row,
        bound: Number::integer(bound),
        lower: a.lower,
        strict: false,
    })
}

#[derive(Clone, Copy)]
enum Domain {
    Signed,
    Nonnegative,
    FixZero(usize),
}

/// A scalar comparison against zero is a hint, regardless of polarity.
/// Nonnegative grids represent twice as many positive values per bit.
/// Retain the usual signed grids for every problem they covered before.
fn grids(query: &Query<'_>, probes: u32) -> Vec<(i128, u32, Domain)> {
    let n = query.bounds.len();
    let inputs = query.unbounded();
    let mut trials = Vec::new();
    if query.symbols.is_empty() && (12..=128).contains(&inputs) {
        let mut scalar = vec![false; n];
        let mut zero = vec![false; n];
        for &(a, _) in &query.active {
            if let [(i, _)] = *a.row {
                scalar[i as usize] = true;
                zero[i as usize] |= a.bound == Number::ZERO;
            }
        }
        let tested = query
            .plan
            .iter()
            .all(|(i, d)| !matches!(d, Definition::Input) || zero[*i]);
        if tested {
            let mut add = |step, bits| trials.push((step, bits, Domain::Nonnegative));
            add(1, 1);
            if probes >= 2 {
                add(2, 1);
                if n <= 96 {
                    add(2, 2);
                }
            }
            if probes >= 3 {
                add(2, 3);
            }
            if probes >= 4 && n <= 192 {
                add(4, 4);
                add(2, 4);
            }
        } else if n > 300 {
            // On larger systems limit the width. A common free factor
            // set to zero can simplify many products at once.
            if probes >= 2 {
                let mut uses = vec![0usize; n];
                for (_, d) in &query.plan {
                    if let Definition::Product(p) = d {
                        for &(i, _) in p.0.row.iter().chain(p.1.row.iter()) {
                            uses[i as usize] += 1;
                        }
                    }
                }
                if let Some(&(i, _)) = query
                    .plan
                    .iter()
                    .filter(|(i, d)| matches!(d, Definition::Input) && !scalar[*i])
                    .max_by_key(|(i, _)| uses[*i])
                    && uses[i] > 1
                {
                    trials.push((1, 2, Domain::FixZero(i)));
                }
            }
            trials.push((1, 2, Domain::Signed));
        }
    }
    if n <= 300 {
        trials.extend(
            [(1, 2), (2, 3), (3, 3), (4, 4)]
                .into_iter()
                .take(probes as usize)
                .chain((probes >= 4 && inputs <= 3).then_some((6, 5)))
                .map(|(d, bits)| (d, bits, Domain::Signed)),
        );
    }
    trials
}

fn sample(
    original: &Query<'_>,
    cx: &Context,
    (step, bits, domain): (i128, u32, Domain),
    limits: (usize, u64, u64),
    cfg: &crate::solve::Config,
    work: &mut Work<'_>,
) -> Option<(Vec<Number>, super::Assignment)> {
    let mut scale = vec![step; original.bounds.len()];
    let mut plan = original.plan.clone();
    for (i, d) in &mut plan {
        match d {
            Definition::Input => {}
            Definition::Sum(f) => (*f, scale[*i]) = integer_form(f, &scale)?,
            Definition::Product(pair) => {
                let (x, dx) = integer_form(&pair.0, &scale)?;
                let (y, dy) = integer_form(&pair.1, &scale)?;
                scale[*i] = dx.checked_mul(dy)?;
                *pair = Rc::new((x, y));
            }
        }
    }
    let atoms = original
        .active
        .iter()
        .map(|(a, _)| integer_test(a, &scale))
        .collect::<Option<Vec<_>>>()?;
    let mut bounds = original.bounds.clone();
    match domain {
        Domain::Signed => {}
        Domain::Nonnegative => bounds.fill(bounds::Bounds::sample_from_zero(None)),
        Domain::FixZero(i) => bounds[i] = bounds::Bounds::sample_from_zero(Some(0)),
    }
    let query = Query {
        roots: original.roots,
        active: atoms
            .iter()
            .zip(original.active.iter().map(|x| x.1))
            .collect(),
        plan,
        divisions: &[],
        symbols: original.symbols.clone(),
        bounds,
    };
    let mut trial = cfg.clone();
    trial.quick = None;
    // Keep each proposal within the remaining caller budget. Allow
    // larger circuits for the grids with many independent inputs.
    let (nodes, conflicts, propagations) = limits;
    trial.prove.max_nodes = trial.prove.max_nodes.min(nodes);
    trial.prove.max_conflicts = trial
        .prove
        .max_conflicts
        .saturating_sub(work.conflicts)
        .min(conflicts);
    trial.prove.max_propagations = trial.prove.max_propagations.min(propagations);
    if trial.prove.max_conflicts == 0 || trial.prove.max_propagations == 0 || work.expired() {
        return None;
    }
    let proposal = query
        .words(super::Search::RationalSample, cx, bits, trial.clone(), work)
        .ok()?;
    let (mut values, mut bools) = match proposal {
        Trial::Point(v, b) => (v, b),
        // A handful of small inputs can still produce enormous circuits.
        // In that case try word-level model construction without a second
        // full search. The resulting point has the same replay obligation.
        Trial::Limit(super::Unknown::TooLarge { .. })
            if step == 1
                && query.unbounded() <= 6
                && !work.expired()
                && work.conflicts < cfg.prove.max_conflicts =>
        {
            trial.prove.max_conflicts = 1;
            trial.minimize_cores = false;
            work.conflicts += 1;
            let Trial::Point(v, b) = query
                .words(super::Search::Integer, cx, bits, trial, work)
                .ok()?
            else {
                return None;
            };
            (v, b)
        }
        _ => return None,
    };
    for (v, d) in values.iter_mut().zip(scale) {
        *v = Number::new(v.num, d);
    }
    if work.expired() || !original.validate(cx, &values, &mut bools).ok()? {
        return None;
    }
    Some((values, bools))
}

pub(super) fn witness(
    cx: &mut Context,
    solver: &mut Solver,
    roots: &[Expr],
    t: &Theory,
    active: &[(&Atom, Expr)],
    live: &[bool],
    work: &mut Work<'_>,
) -> Option<Vec<Number>> {
    let cfg = solver.config().clone();
    if cfg.probes == 0
        || work.limit != u64::MAX
        || work.expired()
        || live.len() > 640
        || active.len() > 512
    {
        return None;
    }
    let plan = t
        .products
        .as_ref()?
        .plan(&Problem { cx, t }, roots, live, work)
        .ok()?;
    let mut symbols = Vec::new();
    for id in cx.symbols_in(roots).ok()? {
        if !t.by_symbol.contains_key(&id) {
            symbols.push((cx.symbol_key(id)?.clone(), cx.symbol_width(id)?));
        }
    }
    let query = Query {
        roots,
        active: active.to_vec(),
        plan,
        divisions: &[],
        symbols,
        bounds: vec![bounds::Bounds::default(); live.len()],
    };
    // The widened proposals overlap. Share one search allowance across
    // them so an inconclusive trial cannot spend the full allowance
    // again at every larger width. The original signed grids keep their
    // separate, smaller allowances. All probes obey the caller limits.
    let start = (work.conflicts, work.propagations);
    for proposal @ (step, _, domain) in grids(&query, cfg.probes) {
        if work.expired() || work.conflicts >= cfg.prove.max_conflicts {
            break;
        }
        let limits = if !matches!(domain, Domain::Signed) || live.len() > 300 {
            let left = 12_000u64.saturating_sub(work.conflicts - start.0);
            let budget = 4_000_000u64.saturating_sub(work.propagations - start.1);
            if left == 0 || budget == 0 {
                continue;
            }
            (96_000, left, budget)
        } else if step <= 2 {
            (32_000, 1_800, 1_200_000)
        } else {
            (32_000, 650, 400_000)
        };
        if let Some((values, bools)) = sample(&query, cx, proposal, limits, &cfg, work)
            && solver
                .arithmetic_decision(cx, roots, Ok(bools), DecidedBy::RealProducts)
                .ok()?
                .is_some()
        {
            return Some(values);
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::Error;
    use super::{Context, Definition, Form, Number, Query, Rc, bounds};

    #[test]
    fn replay_checks_each_unscaled_sum_and_product() -> Result<(), Error> {
        // With x=1/2 define s=x+1/3, p=s*(x-1/4) and y=2p-1/7.
        let affine = |i, a, b| Form {
            row: Rc::from([(i, Number::integer(a))]),
            offset: b,
        };
        let query = Query {
            roots: &[],
            active: Vec::new(),
            plan: vec![
                (1, Definition::Input),
                (2, Definition::Sum(affine(1, 1, Number::new(1, 3)))),
                (
                    3,
                    Definition::Product(Rc::new((
                        affine(2, 1, Number::ZERO),
                        affine(1, 1, Number::new(-1, 4)),
                    ))),
                ),
                (4, Definition::Sum(affine(3, 2, Number::new(-1, 7)))),
            ],
            divisions: &[],
            symbols: Vec::new(),
            bounds: vec![bounds::Bounds::default(); 5],
        };
        let cx = Context::new();
        let check = |s, p, y| {
            let values = [Number::ZERO, Number::new(1, 2), s, p, y];
            query.validate(&cx, &values, &mut Vec::new())
        };
        let s = Number::new(5, 6);
        let p = Number::new(5, 24);
        assert!(check(s, p, Number::new(23, 84))?);
        // Corrupt one definition at a time. Every later column is
        // consistent with the bad value it receives.
        let bad_y = Number::new(5, 14);
        assert!(!check(Number::ONE, Number::new(1, 4), bad_y)?);
        assert!(!check(s, Number::new(1, 4), bad_y)?);
        assert!(!check(s, p, bad_y)?);
        Ok(())
    }
}
