//! Where a call's helpers run: on threads of its own, or wherever a host puts them.
use std::any::Any;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, Weak};
use std::thread::JoinHandle;
use std::time::Duration;

use super::{Error, Inner, Place};

/// Where sessions get helpers from ([`Session::with_helpers`](super::Session::with_helpers)):
/// a [`Pool`], or a host's own executor. One value can serve any number of sessions, and is
/// then the budget they share.
///
/// A call does its work on the thread that made it, and offers a [`Help`] whenever there is
/// more to do at once. It never waits for an offer to be taken, so an offer refused, or taken
/// late, changes how long the call takes and nothing else.
///
/// Threads of another executor, as many at once as a semaphore has permits:
///
/// ```
/// use std::sync::Arc;
/// use std::sync::atomic::{AtomicUsize, Ordering};
/// use bitwright::batch::{Config, Help, Helpers, Session};
///
/// struct Permits(Arc<AtomicUsize>);
///
/// impl Helpers for Permits {
///     fn offer(&self, help: Help) {
///         let take = |n: usize| n.checked_sub(1);
///         if self.0.try_update(Ordering::AcqRel, Ordering::Acquire, take).is_err() {
///             return; // None left: the call goes on without.
///         }
///         let permits = self.0.clone();
///         let thread = std::thread::Builder::new().stack_size(Help::STACK);
///         let started = thread.spawn(move || {
///             help.run();
///             permits.fetch_add(1, Ordering::AcqRel);
///         });
///         if started.is_err() {
///             self.0.fetch_add(1, Ordering::AcqRel);
///         }
///     }
/// }
///
/// let permits = Arc::new(Permits(Arc::new(AtomicUsize::new(4))));
/// let one = Session::new(Config::default()).with_helpers(permits.clone());
/// let two = Session::new(Config::default()).with_helpers(permits);
/// # drop((one, two));
/// ```
pub trait Helpers: Send + Sync {
    /// Offers one helper: [run](Help::run) it on another thread, now or later, or drop it.
    /// This is called in the middle of a call's work, so it must not wait for anything.
    fn offer(&self, help: Help);
}

/// One helper's part in one call of a session. Dropped, it is a helper that never came.
pub struct Help {
    session: Weak<Inner>,
    /// Whether the call is over. Set with the session's store locked.
    over: Arc<AtomicBool>,
}

impl core::fmt::Debug for Help {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Help")
            .field("over", &self.over)
            .finish_non_exhaustive()
    }
}

impl Help {
    /// The stack that the thread which runs it needs: 512 MiB, or 16 MiB where addresses have
    /// 32 bits. It is reserved, and used only as deep as expressions are nested. On a smaller
    /// one a deep expression can overflow the stack, which ends the process.
    pub const STACK: usize = crate::threads::STACK;

    pub(super) fn new(session: &Arc<Inner>, host: &Host) -> Help {
        Help {
            session: Arc::downgrade(session),
            over: host.over.clone(),
        }
    }

    /// Works for the call until nothing of it is ready, or for a turn of several tasks: what
    /// is left is then offered again, behind what others have offered. Returns at once where
    /// the call is over. A panic of a task is the call's, and does not come out here.
    pub fn run(mut self) {
        // (Taken: dropping the rest of `self` declines nothing.)
        let Some(session) = std::mem::take(&mut self.session).upgrade() else {
            return;
        };
        let host = {
            let mut stores = session.lock();
            let host = stores.host.clone();
            match host {
                Some(host) if !self.over.load(Ordering::Relaxed) => {
                    stores.offers -= 1;
                    // From here on the call does not end without this helper.
                    stores.workers += 1;
                    host
                }
                _ => return,
            }
        };
        session.work(Place::Host {
            host: &host,
            guest: true,
        });
    }
}

impl Drop for Help {
    fn drop(&mut self) {
        // (Nothing is locked for a call that is over: its session may be busy with the next.)
        if !self.over.load(Ordering::Acquire)
            && let Some(session) = self.session.upgrade()
        {
            let mut stores = session.lock();
            if !self.over.load(Ordering::Relaxed) {
                stores.offers -= 1;
            }
        }
    }
}

/// The host of a call's helpers.
#[derive(Clone)]
pub(super) struct Host {
    pub(super) helpers: Arc<dyn Helpers>,
    /// Whether the call is over.
    pub(super) over: Arc<AtomicBool>,
    /// The workers it may have, the caller and those offered among them.
    pub(super) most: usize,
}

/// Why a call stopped before every task was done.
pub(super) enum Stop {
    Error(Error),
    /// A worker's, for the caller.
    Panic(Box<dyn Any + Send>),
}

/// How often a call that can be given up looks whether it was, while it waits for its turn.
const LOOK: Duration = Duration::from_millis(10);

/// One call of a session at a time.
#[derive(Default)]
pub(super) struct Gate {
    busy: Mutex<bool>,
    free: Condvar,
}

/// The turn of a call. Dropped, it is the next one's.
pub(super) struct Turn<'a>(&'a Gate);

impl Gate {
    fn lock(&self) -> MutexGuard<'_, bool> {
        self.busy.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// A turn, if no other call has it.
    pub(super) fn try_enter(&self) -> Option<Turn<'_>> {
        let mut busy = self.lock();
        // (Not `then_some`: a turn made only to be dropped would lock `busy` again.)
        (!std::mem::replace(&mut *busy, true)).then(|| Turn(self))
    }

    /// A turn, once no other call has it.
    pub(super) fn enter(&self) -> Turn<'_> {
        let mut busy = self.lock();
        while *busy {
            busy = self.free.wait(busy).unwrap_or_else(|e| e.into_inner());
        }
        *busy = true;
        Turn(self)
    }

    /// [`enter`](Self::enter), or `None` soon after `given_up` holds.
    pub(super) fn enter_unless(&self, given_up: impl Fn() -> bool) -> Option<Turn<'_>> {
        let mut busy = self.lock();
        while *busy {
            if given_up() {
                return None;
            }
            busy = (self.free.wait_timeout(busy, LOOK))
                .unwrap_or_else(|e| e.into_inner())
                .0;
        }
        *busy = true;
        Some(Turn(self))
    }
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        *self.0.lock() = false;
        self.0.free.notify_one();
    }
}

/// Threads that outlive calls, for any number of sessions: together they have at most so many
/// helpers at once. Offers are taken in the order made, whichever session made them.
///
/// ```
/// use std::sync::Arc;
/// use bitwright::batch::{Config, Pool, Session};
///
/// let pool = Arc::new(Pool::new(8));
/// let one = Session::new(Config::default()).with_helpers(pool.clone());
/// let two = Session::new(Config::default()).with_helpers(pool);
/// # drop((one, two));
/// ```
///
/// The threads that call sessions come on top of the pool's: with 4 of them and a pool of 8,
/// up to 12 threads work at once. Dropping the pool ends its threads.
pub struct Pool {
    shared: Arc<Shared>,
    threads: Mutex<Vec<JoinHandle<()>>>,
    most: usize,
}

#[derive(Default)]
struct Shared {
    queue: Mutex<Queue>,
    wake: Condvar,
}

#[derive(Default)]
struct Queue {
    offers: VecDeque<Help>,
    idle: usize,
    closed: bool,
}

impl core::fmt::Debug for Pool {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Pool")
            .field("threads", &self.most)
            .finish_non_exhaustive()
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// A thread of the pool.
    fn serve(&self) {
        let mut queue = self.lock();
        while !queue.closed {
            if let Some(help) = queue.offers.pop_front() {
                drop(queue);
                help.run();
                queue = self.lock();
            } else {
                queue.idle += 1;
                queue = self.wake.wait(queue).unwrap_or_else(|e| e.into_inner());
                queue.idle -= 1;
            }
        }
    }
}

impl Pool {
    /// At most `threads` threads, each started when an offer first finds none free. With 0
    /// every call works alone.
    pub fn new(threads: usize) -> Pool {
        Pool {
            shared: Arc::default(),
            threads: Mutex::default(),
            most: threads,
        }
    }
}

impl Helpers for Pool {
    fn offer(&self, help: Help) {
        if self.most == 0 {
            return;
        }
        let mut queue = self.shared.lock();
        if queue.offers.len() >= 64 + 4 * self.most {
            // Calls came and went while every thread was busy.
            queue.offers.retain(|h| !h.over.load(Ordering::Relaxed));
        }
        queue.offers.push_back(help);
        let enough = queue.idle >= queue.offers.len();
        drop(queue);
        if !enough {
            let mut threads = self.threads.lock().unwrap_or_else(|e| e.into_inner());
            if threads.len() < self.most {
                let shared = self.shared.clone();
                // (Where no thread can be started, calls work alone.)
                threads.extend(crate::threads::builder().spawn(move || shared.serve()));
                return;
            }
        }
        self.shared.wake.notify_one();
    }
}

impl Drop for Pool {
    fn drop(&mut self) {
        self.shared.lock().closed = true;
        self.shared.wake.notify_all();
        let threads = self.threads.get_mut().unwrap_or_else(|e| e.into_inner());
        for thread in threads.drain(..) {
            // (A helper can be the last to hold a session, and the session the pool.)
            if thread.thread().id() != std::thread::current().id() {
                // It ends without a panic: what a helper runs is caught.
                let _ = thread.join();
            }
        }
    }
}
