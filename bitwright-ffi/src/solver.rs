//! The solver: an assertion stack, checks with models and cores (bitwright.h, "solving").

use core::ffi::c_int;

use bw::solve::{CoreItem, Optimum, Solver, Status, Values};

use super::{
    BwContext, BwFacts, BwValue, Out, c_facts, expr, exprs, get_mut, invalid, run, run_new, slice,
    value,
};

/// `bw_solver`.
#[derive(Debug, Default)]
pub struct BwSolver {
    solver: Solver,
}

/// A check's answers, as `bitwright.h` numbers them.
const BW_UNSAT: c_int = 0;
const BW_SAT: c_int = 1;
const BW_UNKNOWN: c_int = 2;

/// In a core: an assumption's position, marked apart from an assertion's.
const BW_CORE_ASSUMPTION: u32 = 1 << 31;

#[unsafe(no_mangle)]
pub extern "C" fn bw_solver_new() -> *mut BwSolver {
    run_new(|| Ok(BwSolver::default()))
}

/// # Safety
/// `s` is NULL or a solver from `bw_solver_new`, not yet freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_free(s: *mut BwSolver) {
    if !s.is_null() {
        drop(unsafe { Box::from_raw(s) });
    }
}

/// # Safety
/// `s` and `cx` are live; `index` is NULL or valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_assert(
    s: *mut BwSolver,
    cx: *mut BwContext,
    p: u64,
    index: *mut u32,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &unsafe { get_mut(cx, "cx") }?.cx;
        let at = s.assert(cx, expr(p)?)?;
        if let Some(index) = unsafe { index.as_mut() } {
            *index = at as u32;
        }
        Ok(())
    })
}

/// # Safety
/// `s` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_push(s: *mut BwSolver) -> c_int {
    run(|| {
        unsafe { get_mut(s, "s") }?.solver.push();
        Ok(())
    })
}

/// # Safety
/// `s` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_pop(s: *mut BwSolver, scopes: u32) -> c_int {
    run(|| Ok(unsafe { get_mut(s, "s") }?.solver.pop(scopes as usize)?))
}

/// # Safety
/// `s` is live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_reset(s: *mut BwSolver) -> c_int {
    run(|| {
        unsafe { get_mut(s, "s") }?.solver.reset();
        Ok(())
    })
}

/// # Safety
/// `s` is NULL or live.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_depth(s: *const BwSolver) -> u32 {
    unsafe { s.as_ref() }.map_or(0, |s| s.solver.depth() as u32)
}

/// # Safety
/// `s` and `cx` are live, `assumptions` holds `n` handles, `answer` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_check(
    s: *mut BwSolver,
    cx: *mut BwContext,
    assumptions: *const u64,
    n: usize,
    answer: *mut c_int,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let assumptions = exprs(unsafe { slice(assumptions, n, "assumptions") }?)?;
        let answer = Out::new(answer, "answer")?;
        let status = match s.check_assuming(cx, &assumptions)? {
            Status::Sat => BW_SAT,
            Status::Unsat => BW_UNSAT,
            _ => BW_UNKNOWN,
        };
        unsafe { answer.set(status) };
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live, `out` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_value(
    s: *mut BwSolver,
    cx: *mut BwContext,
    e: u64,
    out: *mut BwValue,
) -> c_int {
    run(|| {
        let s = &unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let v = (s.value(cx, expr(e)?)?)
            .ok_or_else(|| invalid("no model: the last check did not answer BW_SAT"))?;
        unsafe { out.set(value(&v)) };
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live, `core` is valid for `capacity` writes (or NULL when it is 0), `len`
/// is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_core(
    s: *mut BwSolver,
    cx: *mut BwContext,
    core: *mut u32,
    capacity: usize,
    len: *mut usize,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let len = Out::new(len, "len")?;
        let items = (s.unsat_core(cx)?)
            .ok_or_else(|| invalid("no core: the last check did not answer BW_UNSAT"))?;
        if capacity > 0 && core.is_null() {
            return Err(invalid("`core` is NULL"));
        }
        for (k, item) in items.iter().take(capacity).enumerate() {
            let code = match *item {
                CoreItem::Assertion(i) => i as u32,
                CoreItem::Assumption(i) => i as u32 | BW_CORE_ASSUMPTION,
                _ => u32::MAX,
            };
            unsafe { core.add(k).write(code) };
        }
        unsafe { len.set(items.len()) };
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live, `values` is valid for `limit` writes (or NULL when `limit == 0`), and
/// `count`, `exact` and `answer` are valid for writes.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn bw_solver_enumerate(
    s: *mut BwSolver,
    cx: *mut BwContext,
    e: u64,
    limit: usize,
    values: *mut BwValue,
    count: *mut usize,
    exact: *mut bool,
    answer: *mut c_int,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let count = Out::new(count, "count")?;
        let exact = Out::new(exact, "exact")?;
        let answer = Out::new(answer, "answer")?;
        if limit > 0 && values.is_null() {
            return Err(invalid("`values` is NULL"));
        }
        let e = expr(e)?;
        match s.enumerate_values(cx, e, limit)? {
            Values::Exact(vs) => {
                for (k, v) in vs.iter().take(limit).enumerate() {
                    unsafe { values.add(k).write(value(v)) };
                }
                unsafe {
                    count.set(vs.len());
                    exact.set(true);
                    answer.set(if vs.is_empty() { BW_UNSAT } else { BW_SAT });
                }
            }
            Values::AtLeast(vs) => {
                for (k, v) in vs.iter().take(limit).enumerate() {
                    unsafe { values.add(k).write(value(v)) };
                }
                unsafe {
                    count.set(vs.len());
                    exact.set(false);
                    answer.set(BW_SAT);
                }
            }
            _ => unsafe {
                count.set(0);
                exact.set(false);
                answer.set(BW_UNKNOWN);
            },
        }
        Ok(())
    })
}

fn finish_optimum(opt: Optimum, out: Out<BwValue>, answer: Out<c_int>) {
    match opt {
        Optimum::Found(v) => unsafe {
            out.set(value(&v));
            answer.set(BW_SAT);
        },
        Optimum::Unsat => unsafe {
            answer.set(BW_UNSAT);
        },
        _ => unsafe {
            answer.set(BW_UNKNOWN);
        },
    }
}

/// # Safety
/// `s` and `cx` are live; `out` and `answer` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_minimize(
    s: *mut BwSolver,
    cx: *mut BwContext,
    e: u64,
    signed_cmp: bool,
    out: *mut BwValue,
    answer: *mut c_int,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let answer = Out::new(answer, "answer")?;
        let e = expr(e)?;
        let opt = if signed_cmp {
            s.minimize_signed(cx, e)?
        } else {
            s.minimize(cx, e)?
        };
        finish_optimum(opt, out, answer);
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live; `out` and `answer` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_maximize(
    s: *mut BwSolver,
    cx: *mut BwContext,
    e: u64,
    signed_cmp: bool,
    out: *mut BwValue,
    answer: *mut c_int,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let answer = Out::new(answer, "answer")?;
        let e = expr(e)?;
        let opt = if signed_cmp {
            s.maximize_signed(cx, e)?
        } else {
            s.maximize(cx, e)?
        };
        finish_optimum(opt, out, answer);
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live; `out` and `satisfiable` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_tighten_facts(
    s: *mut BwSolver,
    cx: *mut BwContext,
    e: u64,
    out: *mut BwFacts,
    satisfiable: *mut bool,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let satisfiable = Out::new(satisfiable, "satisfiable")?;
        let e = expr(e)?;
        match s.tighten_facts(cx, e)? {
            Some(f) => unsafe {
                out.set(c_facts(&f, 0));
                satisfiable.set(true);
            },
            None => unsafe {
                satisfiable.set(false);
            },
        }
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live, `inputs` holds `n` handles, `truth` is valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_is_determined_by(
    s: *mut BwSolver,
    cx: *mut BwContext,
    target: u64,
    inputs: *const u64,
    n: usize,
    truth: *mut c_int,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let truth = Out::new(truth, "truth")?;
        let target = expr(target)?;
        let inputs = exprs(unsafe { slice(inputs, n, "inputs") }?)?;
        let ans = match s.is_determined_by(cx, target, &inputs)? {
            bw::Truth::False => 0,
            bw::Truth::True => 1,
            bw::Truth::Unknown => 2,
        };
        unsafe { truth.set(ans) };
        Ok(())
    })
}

/// # Safety
/// `s` and `cx` are live, `inputs` holds `n` handles, `out` and `found` valid for writes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn bw_solver_functional_def(
    s: *mut BwSolver,
    cx: *mut BwContext,
    target: u64,
    inputs: *const u64,
    n: usize,
    out: *mut u64,
    found: *mut bool,
) -> c_int {
    run(|| {
        let s = &mut unsafe { get_mut(s, "s") }?.solver;
        let cx = &mut unsafe { get_mut(cx, "cx") }?.cx;
        let out = Out::new(out, "out")?;
        let found = Out::new(found, "found")?;
        let target = expr(target)?;
        let inputs = exprs(unsafe { slice(inputs, n, "inputs") }?)?;
        match s.functional_def(cx, target, &inputs)? {
            Some(def) => unsafe {
                out.set(def.to_bits());
                found.set(true);
            },
            None => unsafe {
                out.set(0);
                found.set(false);
            },
        }
        Ok(())
    })
}
