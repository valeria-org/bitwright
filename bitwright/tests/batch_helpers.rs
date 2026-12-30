//! Sessions that share helpers (`bitwright::batch::Helpers`), and calls that wait for their
//! turn: answers and costs that do not depend on either, and nothing that hangs.
#![cfg(all(feature = "prove", feature = "mba"))]

use std::collections::HashSet;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::thread::ThreadId;
use std::time::Duration;

use bitwright::batch::{
    Answer, Ask, Cancel, Config, Cost, Help, Helpers, Pool, Portfolio, Session, Split,
};
use bitwright::ext::{ExtOp, ExtSig, RegistryBuilder};
use bitwright::mba::{MbaAnswer, MbaBudget, MbaExpr, MbaSolver};
use bitwright::prove::{self, Simplifiers};
use bitwright::{BitVec, Context, ContextConfig, Error, Expr, ParseOptions, Width};

/// Long enough for any of these on a loaded machine: only a call that hangs takes it.
const LONG: Duration = Duration::from_secs(120);

/// What `f` returns, or a failure where it does not return.
fn within<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    let thread = std::thread::Builder::new().stack_size(Help::STACK);
    let running = thread.spawn(move || tx.send(f()).is_ok()).unwrap();
    match rx.recv_timeout(LONG) {
        Ok(out) => out,
        Err(mpsc::RecvTimeoutError::Timeout) => panic!("it hangs"),
        Err(mpsc::RecvTimeoutError::Disconnected) => {
            std::panic::resume_unwind(running.join().unwrap_err())
        }
    }
}

fn w64() -> ParseOptions {
    ParseOptions::width(Width::W64)
}

/// Constants hidden in noise, identities and claims that fail, most with parts in common.
fn questions(cx: &mut Context, from: usize, to: usize) -> Vec<Expr> {
    let text = |k: usize| {
        let (s, noise) = (k % 5, "((x ^ y) + 2 * (x & y) - x - y)");
        match k % 4 {
            0 => format!(
                "0x7000 + {noise} * z + (((p | q{s}) + (p & q{s}) - p - q{s}) ^ {k}) == 0x7000 + {k}"
            ),
            1 => format!("(x | y) + (x & y) + {k} == x + y + {k}"),
            2 => format!("(x ^ q{s}) + 2 * (x & q{s}) + {k} * {noise} == x + q{s}"),
            _ => format!("(x ^ y) + 2 * (x & y) == x + y + {k}"),
        }
    };
    let o = w64();
    (from..to)
        .map(|k| cx.parse(&text(k), &o).unwrap())
        .collect()
}

/// Every reply to the questions from `from` to `to`, answer and cost.
fn replies(session: &Session, from: usize, to: usize) -> Vec<(Answer, Cost)> {
    let mut cx = Context::new();
    let asks: Vec<Ask<'_>> = questions(&mut cx, from, to)
        .into_iter()
        .map(Ask::valid)
        .collect();
    let replies = session.run(&mut cx, &asks).unwrap();
    replies.into_iter().map(|r| (r.answer, r.cost)).collect()
}

fn small(split: Split) -> Config {
    let prove = prove::Config::default().with_max_conflicts(2_000);
    Config::default()
        .with_split(split)
        .with_prove(prove)
        .with_threads(8)
}

/// Runs what it is given on a thread of its own.
fn start(help: Help) {
    let thread = std::thread::Builder::new().stack_size(Help::STACK);
    thread.spawn(move || help.run()).unwrap();
}

/// A host that does something else with every offer, in an order that `seed` gives.
struct Moody {
    seed: AtomicUsize,
    kept: Mutex<Vec<Help>>,
}

impl Helpers for Moody {
    fn offer(&self, help: Help) {
        let k = self.seed.fetch_add(0x9e37_79b9, Ordering::Relaxed);
        match (k ^ (k >> 13)).wrapping_mul(0x5bd1_e995) >> 7 & 3 {
            0 => drop(help),
            1 => help.run(), // On this thread: not useful, but no harm.
            2 => start(help),
            _ => {
                // One offer late: often for a call that is over.
                let late = std::mem::replace(&mut *self.kept.lock().unwrap(), vec![help]);
                late.into_iter().for_each(start);
            }
        }
    }
}

struct Refuse;
impl Helpers for Refuse {
    fn offer(&self, _: Help) {}
}

#[test]
fn answers_and_costs_do_not_depend_on_where_helpers_run() {
    within(|| {
        for split in [Split::none(), Split::shared(), Split::eager()] {
            let alone = Session::new(small(split).with_threads(1));
            let expected = [(0, 40), (20, 60)].map(|(a, b)| replies(&alone, a, b));
            let mut hosts: Vec<Arc<dyn Helpers>> = vec![Arc::new(Refuse)];
            hosts.extend([0, 1, 3, 8].map(|n| Arc::new(Pool::new(n)) as Arc<dyn Helpers>));
            hosts.extend((0..20).map(|seed| {
                let (seed, kept) = (AtomicUsize::new(seed), Mutex::default());
                Arc::new(Moody { seed, kept }) as Arc<dyn Helpers>
            }));
            for (n, host) in hosts.iter().enumerate() {
                let session = Session::new(small(split)).with_helpers(host.clone());
                // (The second call finds a third of its answers in the store.)
                for (k, want) in expected.iter().enumerate() {
                    let got = replies(&session, 20 * k, 20 * k + 40);
                    assert_eq!(&got, want, "host {n}, {split:?}");
                }
            }
        }
    });
}

/// Takes the first offer and refuses every later one, those of its helper's next turns too.
struct Once(AtomicBool);
impl Helpers for Once {
    fn offer(&self, help: Help) {
        if !self.0.swap(true, Ordering::Relaxed) {
            start(help);
        }
    }
}

#[test]
fn a_call_goes_on_when_its_helper_is_not_taken_back() {
    within(|| {
        let expected = replies(&Session::new(small(Split::eager())), 0, 60);
        for _ in 0..30 {
            let host = Arc::new(Once(AtomicBool::new(false)));
            let session = Session::new(small(Split::eager())).with_helpers(host);
            assert_eq!(replies(&session, 0, 60), expected);
        }
    });
}

/// An MBA solver that decides nothing: it tells the test that a task runs.
struct Hook<F>(F);
impl<F: Fn() + Send + Sync> MbaSolver for Hook<F> {
    fn id(&self) -> &str {
        "test.hook"
    }
    fn solve(&self, _: &MbaExpr, _: &MbaBudget) -> MbaAnswer {
        (self.0)();
        MbaAnswer::Unsupported("a test".into())
    }
}

fn hooked(config: Config, hook: impl Fn() + Send + Sync + 'static) -> Session {
    let simplifiers = Simplifiers::new().with_mba_solver(Arc::new(Hook(hook)));
    Session::with_simplifiers(config, simplifiers)
}

/// Simplifications that each ask the MBA solver, told apart by `salt`.
fn mixed(cx: &mut Context, salt: usize, n: usize) -> Vec<Expr> {
    let text =
        |k| format!("((x{k} & y{k}) * (x{k} | y{k}) + (x{k} & ~y{k}) * (~x{k} & y{k})) ^ {salt}");
    (0..n)
        .map(|k| cx.parse(&text(k), &w64()).unwrap())
        .collect()
}

fn simplify(session: &Session, salt: usize, n: usize) {
    let mut cx = Context::new();
    let asks: Vec<Ask<'_>> = mixed(&mut cx, salt, n)
        .into_iter()
        .map(Ask::simplify)
        .collect();
    for r in session.run(&mut cx, &asks).unwrap() {
        assert!(matches!(r.answer, Answer::Simplified { .. }));
    }
}

#[test]
fn a_helper_of_the_pool_and_the_caller_work_at_the_same_time() {
    within(|| {
        // Each task waits until two have begun: with one thread at work it never ends.
        let met = Arc::new(std::sync::Barrier::new(2));
        let once = Arc::new(Mutex::new(HashSet::new()));
        let hook = move || {
            if once.lock().unwrap().insert(std::thread::current().id()) {
                met.wait();
            }
        };
        let config = Config::default().with_split(Split::none()).with_threads(2);
        let session = hooked(config, hook).with_helpers(Arc::new(Pool::new(1)));
        simplify(&session, 0, 8);
    });
}

#[test]
fn sessions_together_have_no_more_helpers_than_the_pool_has_threads() {
    let (most, seen) = within(|| {
        let pool = Arc::new(Pool::new(2));
        let callers: Arc<Mutex<HashSet<ThreadId>>> = Arc::default();
        let seen: Arc<Mutex<HashSet<ThreadId>>> = Arc::default();
        let (now, most) = (Arc::new(AtomicUsize::new(0)), Arc::new(AtomicUsize::new(0)));
        let threads: Vec<_> = (0..6)
            .map(|k| {
                let (seen, now, most) = (seen.clone(), now.clone(), most.clone());
                let hook = move || {
                    seen.lock().unwrap().insert(std::thread::current().id());
                    most.fetch_max(now.fetch_add(1, Ordering::SeqCst) + 1, Ordering::SeqCst);
                    std::thread::sleep(Duration::from_millis(2));
                    now.fetch_sub(1, Ordering::SeqCst);
                };
                let config = Config::default().with_split(Split::none()).with_threads(8);
                let session = hooked(config, hook).with_helpers(pool.clone());
                let callers = callers.clone();
                std::thread::Builder::new()
                    .stack_size(Help::STACK)
                    .spawn(move || {
                        callers.lock().unwrap().insert(std::thread::current().id());
                        simplify(&session, k, 24);
                        simplify(&session, 100 + k, 24);
                    })
            })
            .collect();
        for t in threads {
            t.unwrap().join().unwrap();
        }
        let helped = seen
            .lock()
            .unwrap()
            .difference(&callers.lock().unwrap())
            .count();
        (most.load(Ordering::SeqCst), helped)
    });
    // Six callers and two threads that every session got help from.
    assert!(most <= 8, "{most}");
    assert!((1..=2).contains(&seen), "{seen}");
}

#[test]
fn sessions_asked_from_tasks_finish_without_permits() {
    within(|| {
        for permits in [0, 1, 2, 5] {
            let pool = Arc::new(Pool::new(permits));
            let config = Config::default().with_split(Split::none()).with_threads(8);
            let asked = Arc::new(AtomicUsize::new(0));
            // Three deep: every task asks a session of its own, whose tasks do.
            let (count, helpers) = (asked.clone(), pool.clone());
            let middle = move || {
                let count = count.clone();
                let hook = move || {
                    let _ = count.fetch_add(1, Ordering::Relaxed);
                };
                simplify(&hooked(config, hook).with_helpers(helpers.clone()), 1, 3);
            };
            let (middle, helpers) = (Arc::new(middle), pool.clone());
            let outer = move || {
                let middle = middle.clone();
                simplify(
                    &hooked(config, move || middle()).with_helpers(helpers.clone()),
                    2,
                    3,
                );
            };
            simplify(&hooked(config, outer).with_helpers(pool), 3, 6);
            assert!(asked.load(Ordering::Relaxed) >= 6 * 3 * 3);
        }
    });
}

#[test]
fn a_pool_and_the_last_session_that_uses_it_end_in_any_order() {
    within(|| {
        for k in 0..300 {
            let pool = Arc::new(Pool::new(3));
            let config = Config::default().with_split(Split::none()).with_threads(4);
            let session = Session::new(config).with_helpers(pool.clone());
            if k % 2 == 0 {
                drop(pool);
            }
            simplify(&session, k, 6);
        }
    });
}

/// `x`, but first whatever the test wants.
struct Act(Arc<dyn Fn() + Send + Sync>);
impl ExtOp for Act {
    fn name(&self) -> &str {
        "test.act"
    }
    fn signature(&self, args: &[Width]) -> Result<ExtSig, String> {
        Ok(ExtSig::new(&[("out", args[0])]))
    }
    fn eval(&self, args: &[BitVec], out: &mut [BitVec]) {
        (self.0)();
        out[0] = args[0];
    }
}

fn acting(act: impl Fn() + Send + Sync + 'static) -> Context {
    let registry = RegistryBuilder::default().register_unchecked(Act(Arc::new(act)));
    Context::with_registry(
        ContextConfig::default(),
        Arc::new(registry.unwrap().build()),
    )
}

#[test]
fn a_call_after_a_caught_panic_answers() {
    for helpers in [None, Some(Arc::new(Pool::new(2)) as Arc<dyn Helpers>)] {
        let bad = Arc::new(AtomicBool::new(true));
        let flag = bad.clone();
        let mut cx = acting(move || assert!(!flag.load(Ordering::Relaxed), "the host's"));
        let e = cx.parse("@test.act(x) - x + 5", &w64()).unwrap();
        let mut session = Session::new(Config::default().with_threads(2));
        if let Some(h) = helpers {
            session = session.with_helpers(h);
        }
        let asks = [Ask::constant(e)];
        let panic = catch_unwind(AssertUnwindSafe(|| session.run(&mut cx, &asks))).unwrap_err();
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"the host's"));
        bad.store(false, Ordering::Relaxed);
        // The same as a session that never saw a panic.
        let fresh = Session::new(Config::default().with_threads(2)).run(&mut cx, &asks);
        assert_eq!(session.run(&mut cx, &asks).unwrap(), fresh.unwrap());
    }
}

/// Runs the first offer, and panics when the helper offers the rest of its turn.
struct Tired(AtomicBool);
impl Helpers for Tired {
    fn offer(&self, help: Help) {
        assert!(!self.0.swap(true, Ordering::Relaxed), "no more");
        start(help);
    }
}

#[test]
fn a_panic_of_the_host_reaches_the_caller_and_the_next_call_answers() {
    within(|| {
        let expected = replies(&Session::new(small(Split::eager())), 0, 60);
        // (Many: a helper can come at any point of a call that ends early.)
        for _ in 0..150 {
            let session = Session::new(small(Split::eager()))
                .with_helpers(Arc::new(Tired(AtomicBool::new(false))));
            let panic = catch_unwind(AssertUnwindSafe(|| replies(&session, 0, 60))).unwrap_err();
            assert_eq!(panic.downcast_ref::<&str>(), Some(&"no more"));
            let session = session.with_helpers(Arc::new(Pool::new(2)));
            assert_eq!(replies(&session, 0, 60), expected);
        }
    });
}

/// Keeps every offer for the test to run.
#[derive(Default)]
struct Keep(Mutex<Vec<Help>>);
impl Helpers for Keep {
    fn offer(&self, help: Help) {
        self.0.lock().unwrap().push(help);
    }
}

#[test]
fn a_helper_that_comes_after_its_call_does_not_join_the_next() {
    within(|| {
        // Whoever solves a task of the second call says so, and waits.
        let (began, begins) = mpsc::channel();
        let (end, ends) = mpsc::channel::<()>();
        let (second, ends) = (Arc::new(AtomicBool::new(false)), Mutex::new(ends));
        let flag = second.clone();
        let hook = move || {
            if flag.load(Ordering::SeqCst) {
                began.send(std::thread::current().id()).unwrap();
                let _ = ends.lock().unwrap().recv();
            }
        };
        let host = Arc::new(Keep::default());
        let config = Config::default().with_split(Split::none()).with_threads(4);
        let session = Arc::new(hooked(config, hook).with_helpers(host.clone()));
        simplify(&session, 0, 8);
        let late = std::mem::take(&mut *host.0.lock().unwrap());
        assert!(!late.is_empty());
        second.store(true, Ordering::SeqCst);
        let calls = session.clone();
        let call = std::thread::spawn(move || simplify(&calls, 1, 8));
        let caller = begins.recv().unwrap();
        assert_eq!(caller, call.thread().id());
        // These return at once, though the session has more to do.
        late.into_iter().for_each(Help::run);
        drop(end);
        call.join().unwrap();
        assert!(begins.try_iter().all(|by| by == caller));
        // And those of the second call, after the session itself.
        drop(session);
        let late = std::mem::take(&mut *host.0.lock().unwrap());
        late.into_iter().for_each(Help::run);
    });
}

/// Runs the first offer. Once its helper has begun a task, the caller's next one panics.
struct Fail {
    caller: ThreadId,
    first: AtomicBool,
    helped: Arc<AtomicBool>,
}
impl Helpers for Fail {
    fn offer(&self, help: Help) {
        if !self.first.swap(true, Ordering::SeqCst) {
            start(help);
        } else if self.helped.load(Ordering::SeqCst) && std::thread::current().id() == self.caller {
            panic!("no more");
        }
    }
}

#[test]
fn a_call_that_fails_leaves_no_helper_at_work() {
    within(|| {
        let caller = std::thread::current().id();
        // A helper's task takes long, and the caller's first one waits for it to begin.
        let (inside, helped) = (
            Arc::new(AtomicUsize::new(0)),
            Arc::new(AtomicBool::new(false)),
        );
        let (at_work, seen) = (inside.clone(), helped.clone());
        let hook = move || {
            if std::thread::current().id() == caller {
                while !seen.load(Ordering::SeqCst) {
                    std::thread::yield_now();
                }
            } else {
                at_work.fetch_add(1, Ordering::SeqCst);
                seen.store(true, Ordering::SeqCst);
                std::thread::sleep(Duration::from_millis(200));
                at_work.fetch_sub(1, Ordering::SeqCst);
            }
        };
        let config = Config::default().with_split(Split::none()).with_threads(8);
        let host = Fail {
            caller,
            first: AtomicBool::new(false),
            helped: helped.clone(),
        };
        let session = hooked(config, hook).with_helpers(Arc::new(host));
        let panic = catch_unwind(AssertUnwindSafe(|| simplify(&session, 0, 40))).unwrap_err();
        assert_eq!(panic.downcast_ref::<&str>(), Some(&"no more"));
        assert!(helped.load(Ordering::SeqCst));
        assert_eq!(inside.load(Ordering::SeqCst), 0);
        // (It would solve a task of a call that is over into this one.)
        simplify(&session.with_helpers(Arc::new(Refuse)), 1, 8);
    });
}

#[test]
fn a_portfolio_gives_its_helpers_to_stages_added_later() {
    struct Count(AtomicUsize);
    impl Helpers for Count {
        fn offer(&self, _: Help) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let count = Arc::new(Count(AtomicUsize::new(0)));
    let limits = prove::Config::default()
        .with_simplify(false)
        .with_samples(0)
        .with_algebra_work(0)
        .with_enumeration_work(0)
        .with_escalation(false)
        .with_sweeping(false);
    let nothing = Config::default()
        .with_threads(4)
        .with_split(Split::none())
        .with_prove(limits.with_max_conflicts(0));
    let ask = |portfolio: &Portfolio| {
        let mut cx = Context::new();
        let text = |k| format!("(x:8 + y:8) * {k} == y * {k} + x * {k}");
        let ps = [3, 5, 7].map(|k| cx.parse(&text(k), &ParseOptions::default()).unwrap());
        let replies = portfolio.run(&mut cx, &ps.map(Ask::valid)).unwrap();
        (
            replies[0].answer.clone(),
            count.0.swap(0, Ordering::Relaxed),
        )
    };
    let one = Portfolio::new(nothing).with_helpers(count.clone());
    let (answer, first) = ask(&one);
    assert!(matches!(answer, Answer::Unknown(_)), "{answer:?}");
    assert!(first > 0);
    let two = one.with_retry(nothing.with_prove(limits));
    two.forget();
    // The first stage offers what it did before, so the rest are the second's.
    let (answer, both) = ask(&two);
    assert_eq!(answer, Answer::Proved);
    assert!(both > first, "{both} after {first}");
}

/// A session inside a call that goes on until told: the call, what ends it, and the session.
fn busy() -> (
    Arc<Session>,
    mpsc::Sender<()>,
    std::thread::JoinHandle<Answer>,
) {
    let session = Arc::new(Session::new(Config::default()));
    let (began, begins) = mpsc::channel();
    let (end, ends) = mpsc::channel::<()>();
    let ends = Mutex::new(ends);
    let first = session.clone();
    let call = std::thread::spawn(move || {
        let mut cx = acting(move || {
            let _ = began.send(());
            let _ = ends.lock().unwrap().recv_timeout(LONG);
        });
        let e = cx.parse("@test.act(x) - x + 5", &w64()).unwrap();
        first
            .run(&mut cx, &[Ask::constant(e)])
            .unwrap()
            .remove(0)
            .answer
    });
    begins.recv_timeout(LONG).unwrap();
    (session, end, call)
}

#[test]
fn a_cancelled_call_returns_while_another_holds_the_session() {
    let (session, end, call) = busy();
    let waiting = session.clone();
    let (stop, other) = (Cancel::new(), Cancel::new());
    let (flags, (tx, rx)) = ((stop.clone(), other.clone()), mpsc::channel());
    std::thread::spawn(move || {
        let mut cx = Context::new();
        let es = questions(&mut cx, 0, 3);
        let asks = [
            Ask::valid(es[0]).cancellable(&flags.0),
            Ask::valid(es[1]).cancellable(&flags.1),
            Ask::valid(es[2]).cancellable(&flags.0),
        ];
        tx.send(waiting.run(&mut cx, &asks)).unwrap();
    });
    // One of its questions is still wanted.
    stop.cancel();
    let early = rx.recv_timeout(Duration::from_millis(200));
    assert!(matches!(early, Err(mpsc::RecvTimeoutError::Timeout)));
    other.cancel();
    let replies = rx.recv_timeout(LONG).expect("it waits for the other call");
    for r in replies.unwrap() {
        assert_eq!((r.answer, r.cost), (Answer::Cancelled, Cost::default()));
    }
    assert!(!call.is_finished());
    drop(end);
    // (No proof reads an operation of a host's, but its call came to its end.)
    assert!(matches!(call.join().unwrap(), Answer::Unknown(_)));
    // Nothing is left of the call that did not begin.
    assert_eq!(session.stats().asks, 1);
    assert_eq!(
        replies_of(&session),
        replies_of(&Session::new(Config::default()))
    );
}

fn replies_of(session: &Session) -> Vec<(Answer, Cost)> {
    replies(session, 0, 8)
}

#[test]
fn a_malformed_question_is_an_error_even_when_nobody_waits_for_it() {
    let (session, end, call) = busy();
    let stop = Cancel::new();
    stop.cancel();
    let (mut cx, mut other) = (Context::new(), Context::new());
    let (x, y) = (
        cx.parse("x", &w64()).unwrap(),
        other.parse("y:8", &w64()).unwrap(),
    );
    let narrow = cx.parse("z:8", &w64()).unwrap();
    // Each as a session that is free says it.
    let free = Session::new(Config::default());
    for ask in [Ask::valid(x), Ask::simplify(y), Ask::equal(x, narrow)] {
        let asks = [ask.cancellable(&stop)];
        let error: Error = session.run(&mut cx, &asks).unwrap_err();
        assert_eq!(error, free.run(&mut cx, &asks).unwrap_err());
    }
    drop(end);
    call.join().unwrap();
}

#[test]
fn callers_that_give_up_do_not_keep_others_from_their_turn() {
    within(|| {
        let expected = replies_of(&Session::new(Config::default()));
        let session = Arc::new(Session::new(Config::default().with_store_nodes(0)));
        let callers: Vec<_> = (0..12)
            .map(|k| {
                let session = session.clone();
                let expected = expected.clone();
                std::thread::spawn(move || {
                    for turn in 0..10 {
                        if (k + turn) % 3 != 0 {
                            assert_eq!(replies_of(&session), expected);
                            continue;
                        }
                        let stop = Cancel::new();
                        stop.cancel();
                        let mut cx = Context::new();
                        let e = questions(&mut cx, 0, 1)[0];
                        let asks = [Ask::valid(e).cancellable(&stop)];
                        assert_eq!(session.run(&mut cx, &asks).unwrap().len(), 1);
                    }
                })
            })
            .collect();
        callers.into_iter().for_each(|c| c.join().unwrap());
    });
}
