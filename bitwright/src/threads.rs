//! The threads Bitwright starts for itself.

/// The stack of a thread Bitwright starts (a batch's, a phase run's, an exhaustive sample's, a
/// solver's). Its passes recurse through expressions as deep as the caller builds them: the
/// demanded-bits pass went about 950 frames deep on a sum a VM built, past a spawned thread's
/// default 2 MiB. Reserved, and committed only as deep as a run goes; smaller where addresses
/// have 32 bits. A caller that runs Bitwright on threads of its own gives them as much.
pub(crate) const STACK: usize = if cfg!(target_pointer_width = "64") {
    512 << 20
} else {
    16 << 20
};

#[cfg(test)]
thread_local! {
    /// The threads this one has been about to start.
    pub(crate) static STARTED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// A thread with [`STACK`].
pub(crate) fn builder() -> std::thread::Builder {
    #[cfg(test)]
    STARTED.set(STARTED.get() + 1);
    std::thread::Builder::new().stack_size(STACK)
}

/// The threads that work on one question, or on one call of a batch, may start.
#[cfg(feature = "prove")]
#[derive(Clone, Debug)]
pub(crate) enum Threads {
    /// As many as the machine runs at once.
    All,
    /// None: the thread that asks does everything.
    One,
    /// So many more, whoever starts them.
    Left(std::sync::Arc<std::sync::atomic::AtomicUsize>),
}

#[cfg(feature = "prove")]
impl Threads {
    /// The thread that asks, and `others` besides.
    pub(crate) fn with_others(others: usize) -> Threads {
        Threads::Left(std::sync::Arc::new(others.into()))
    }

    /// At most `most` other threads, for as long as the result lives. Never waits for one.
    pub(crate) fn take(&self, most: usize) -> Taken<'_> {
        use std::sync::atomic::Ordering;
        let others = match self {
            Threads::All if most == 0 => 0,
            Threads::All => most.min(machine() - 1),
            Threads::One => 0,
            Threads::Left(left) => {
                let take = |n: usize| (n.min(most) > 0).then(|| n - n.min(most));
                (left.try_update(Ordering::Relaxed, Ordering::Relaxed, take))
                    .map_or(0, |n| n.min(most))
            }
        };
        Taken { of: self, others }
    }
}

/// Threads [taken](Threads::take), given back when this is dropped.
#[cfg(feature = "prove")]
#[derive(Debug)]
pub(crate) struct Taken<'a> {
    of: &'a Threads,
    pub(crate) others: usize,
}

#[cfg(feature = "prove")]
impl Drop for Taken<'_> {
    fn drop(&mut self) {
        if let Threads::Left(left) = self.of {
            left.fetch_add(self.others, std::sync::atomic::Ordering::Relaxed);
        }
    }
}

/// How many threads the machine runs at once.
#[cfg(feature = "prove")]
pub(crate) fn machine() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get())
}

#[cfg(test)]
mod tests {
    /// A frame as large as a demanded-bits step's, recursed far past a default stack.
    fn deep(n: u32) -> u64 {
        let pad = std::hint::black_box([u64::from(n); 256]);
        if n == 0 {
            pad[7]
        } else {
            deep(n - 1).wrapping_add(pad[n as usize % 256])
        }
    }

    #[test]
    fn a_started_thread_recurses_past_the_default_stack() {
        // 20,000 frames of 2 KiB or more: 40 MiB, twenty times a default thread's stack.
        let got = super::builder().spawn(|| deep(20_000)).map(|h| h.join());
        assert!(matches!(got, Ok(Ok(_))));
    }

    #[cfg(feature = "prove")]
    #[test]
    fn threads_taken_are_missing_until_they_are_given_back() {
        use super::Threads;
        let threads = Threads::with_others(5);
        let clone = threads.clone();
        let first = threads.take(3);
        let second = clone.take(9);
        assert_eq!((first.others, second.others), (3, 2));
        assert_eq!(threads.take(1).others, 0);
        drop(first);
        assert_eq!(clone.take(9).others, 3);
        drop(second);
        assert_eq!(threads.take(usize::MAX).others, 5);
        assert_eq!(threads.take(0).others, 0);
        assert_eq!(Threads::One.take(9).others, 0);
        assert_eq!(Threads::All.take(usize::MAX).others, super::machine() - 1);
    }
}
