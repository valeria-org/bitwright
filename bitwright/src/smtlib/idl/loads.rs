//! Start-time gaps on a resource with little idle time.
//!
//! Every possible start is the duration of a subset of other tasks
//! plus the idle time before this task. If the total slack is small,
//! entire ranges between these subset sums can be ruled out.

use super::{Packing, TASKS, Unknown, Work};

pub(super) struct Loads {
    idle: i32,
    bits: [usize; TASKS],
    // sums[mask] contains all subset sums of mask, in ascending order.
    sums: Vec<Vec<i32>>,
}

impl Loads {
    pub(super) fn build(
        d: &Packing,
        tasks: &[usize],
        work: &mut Work<'_>,
    ) -> Result<Option<Self>, Unknown> {
        if !(2..=10).contains(&tasks.len()) {
            return Ok(None);
        }
        let length = |i: usize| d.tasks[i].duration;
        let idle = d.horizon - tasks.iter().copied().map(length).sum::<i32>();
        // With at least this much idle time we can bridge every gap.
        if idle < 0 || tasks.iter().all(|&i| length(i) <= idle + 1) {
            return Ok(None);
        }
        // Each task can be outside the mask, excluded or included.
        // Leave most of a bounded budget for the search itself.
        let cost = 3usize.pow(tasks.len() as u32);
        if cost as u64 > work.limit.saturating_sub(work.propagations) / 64 {
            return Ok(None);
        }
        let mut bits = [0; TASKS];
        let mut sums = vec![vec![0]];
        for (i, &v) in tasks.iter().enumerate() {
            bits[v] = 1 << i;
            for k in 0..bits[v] {
                let base = &sums[k];
                work.charge(2 * base.len())?;
                let mut row = Vec::with_capacity(2 * base.len());
                let mut j = 0;
                for &t in base {
                    let end = t + length(v);
                    while j < base.len() && base[j] <= end {
                        row.push(base[j]);
                        j += 1;
                    }
                    row.push(end);
                }
                row.dedup();
                sums.push(row);
            }
        }
        Ok(Some(Self { idle, bits, sums }))
    }

    pub(super) fn bit(&self, v: usize) -> usize {
        self.bits[v]
    }

    /// The required tasks must be before v. Any subset of the
    /// optional tasks could join them. Even using all idle time,
    /// that load must reach the current lower bound.
    pub(super) fn earliest(&self, lower: i32, required: i32, optional: usize) -> Option<i32> {
        let need = lower - required - self.idle;
        if need <= 0 {
            return Some(lower.max(required));
        }
        let sums = &self.sums[optional];
        let index = sums.partition_point(|&t| t < need);
        sums.get(index).map(|&t| lower.max(required + t))
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::Task;
    use super::*;

    #[test]
    fn attainable_starts_agree_with_every_choice_of_predecessors_and_idle_time() {
        let times = [2, 3, 5, 5, 7, 11];
        let tasks: Vec<_> = (0..times.len()).collect();
        let mut d = Packing {
            tasks: times
                .iter()
                .enumerate()
                .map(|(var, &duration)| Task {
                    var,
                    duration,
                    release: 0,
                    latest: 0,
                    resources: vec![],
                })
                .collect(),
            resources: vec![],
            links: vec![],
            epoch: 0,
            horizon: times.iter().sum(),
        };
        let mut work = Work {
            conflicts: 0,
            propagations: 0,
            limit: 1_000_000,
            deadline: None,
        };
        assert!(
            Loads::build(&d, &tasks, &mut Work { limit: 10, ..work })
                .unwrap()
                .is_none()
        );
        for idle in 0..=4 {
            d.horizon = times.iter().sum::<i32>() + idle;
            let table = Loads::build(&d, &tasks, &mut work).unwrap().unwrap();
            for mut code in 0..3_usize.pow(times.len() as u32) {
                let mut required = 0;
                let mut optional = 0;
                let mut starts = vec![0];
                for (i, &duration) in times.iter().enumerate() {
                    match code % 3 {
                        1 => {
                            required += duration;
                            for s in &mut starts {
                                *s += duration;
                            }
                        }
                        2 => {
                            optional |= table.bit(i);
                            for j in 0..starts.len() {
                                starts.push(starts[j] + duration);
                            }
                        }
                        _ => {}
                    }
                    code /= 3;
                }
                for lo in 0..=d.horizon + 1 {
                    let expected = starts
                        .iter()
                        .filter(|&&s| s + idle >= lo)
                        .map(|&s| s.max(lo))
                        .min();
                    assert_eq!(table.earliest(lo, required, optional), expected);
                }
            }
        }
    }
}
