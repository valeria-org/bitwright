# Interval minimization benchmarks against Bitwright 0.34.0

The simplifier estimates comparison costs without allocating temporary
interval sets. It also checks a lower bound before synthesizing predicates
over small, fully specified tables. The bound accounts for most of the
cold savings on these tables. Combining both changes reduced direct
minimization time in all 16 trials and preserved simplifications and work
charges across the differential tests. Application performance depends
on the mix of predicates.

## Release results

Windows x86-64, Intel Core i5-9600KF, Rust 1.100.1 MSVC. Two runs of
eight trials used different build orders. Each cell below is the median
percentage change in time within matched trials against the base.
Negative numbers indicate less time. The last column counts trials in
which the combined version took less time than the base.

| Workload | Cost only | Bound only | Combined | Faster trials |
| --- | ---: | ---: | ---: | ---: |
| Direct interval minimization | −7.29% | −22.37% | **−25.90%** | 16/16 |
| Cold engine predicates | −4.08% | −13.78% | **−13.06%** | 14/16 |
| Cold without the two largest grid cases | −2.78% | −3.97% | **−3.98%** | 14/16 |
| Warm engine predicates | −3.21% | +0.77% | **−4.09%** | 13/16 |
| Mixed jobs, one worker | +0.70% | −8.60% | **−10.22%** | 15/16 |
| Mixed jobs, three workers | −4.42% | −10.51% | **−16.23%** | 11/16 |

[Scorecard](scorecard.csv) includes the medians and the results of each
eight-trial run. Each predicate shape gets equal weight within a trial.
The 13 direct and cold cases include the alternating paths and 128-bit
control. Warm means exclude alternating paths. The two mixed schedules
also include arithmetic, random DAGs and the workbench corpus.

- The cold signed division fault check improved in all 16 trials, with a
  median paired reduction of 10.37%. The two large grid examples improved
  by 30.14% and 19.91%. The larger root exceeds the bound's grid limit,
  but eligible subexpressions can still benefit during bottom-up traversal.
- Cold range checks took 1.40% longer and warm range checks 2.71% longer.
  The warm range difference was about 0.1 µs. Alternating assumptions
  showed little change at −1.16%. Pure arithmetic split evenly at 8/16.
- Serial mixed reductions were 10.6% and 9.2% in the two runs. Parallel
  reductions varied from 17.6% to 9.6%. The three-worker difference between
  the combined and bound-only versions is inconclusive. The controls also
  varied despite identical allocation counts. Treat small time differences
  cautiously and repeat on the deployment hardware.
- The combined build reduced mean allocation requests per direct predicate
  from 240.4 to 182.2 and requested bytes from 11,607 to 8,695. For cold
  engine predicates the respective changes were 1,174.6 to 1,014.5 and
  129,908 to 122,159 bytes. The bound alone added four allocation requests
  on the direct threshold example when synthesis still ran. The combined
  build saved 26 on that example. Median process peaks were close at
  18.19 MiB for base, 18.21 for cost, 18.13 for bound and 18.04 for both.

## Correctness and simplification quality

All four variants produced identical records on 36,120 requests and
passed 18,644,400 concrete result/input checks per build. These checks
include repeated assignments across policies and work budgets.
The standard engine stopped at the pass-work limit in exactly the same
12,694 cases. There were 15,097 outcomes with explicit assumption
dependencies across the two APIs. No changed reliance masks were observed.

At the largest allowance, the standard engine rewrote 2,942 of 3,010
predicates. Summed per-root reachable nodes fell from 59,285 to 19,158.
Direct minimization changed 2,825 and left 24,117 nodes. Both worker
schedules changed 634 of 960 roots with matching output digests.
No solver was enabled. This measures simplifier work only.

## Reproduce

From the Bitwright checkout containing this change, run the following
in a fresh output directory with Python 3.11, psutil and Rust.

```sh
python tools/interval-bench/build.py target/interval-runs
python tools/interval-bench/compare.py target/interval-runs target/interval-results 10
```

The build script exports the 0.34.0 sources at `d32b896` and the original
benchmark lockfile at `ba60969`. Both commits must be available locally.
It uses the local `intervals.rs` to derive four variants and checks for the two expected
changes. It leaves the working tree alone. Keep the candidate file unchanged
when reproducing this comparison. Cargo uses only `mba,eqsat` on Bitwright.
Two tests requiring `prove` in the local checkout have no effect on these
binaries. No optimization changes are applied to the installed package.

| Build | Interval cost | Synthesis lower bound |
| --- | --- | --- |
| base | Original | Off |
| cost | Avoid temporary sets and complements | Off |
| bound | Original | On |
| candidate | Avoid temporary sets and complements | On |

The bound applies only to a fully specified grid of at most 64 cells with
direct symbol inputs. For a variable with k unary tests, their truth
values distinguish at most 2^k functions of the remaining inputs. Count
distinct functions for each variable and sum the minimum number of tests.
A bound at least as large as the current cost rules out a cheaper expression.
The experiment retains the same work charge and handles partial tables
and derived inputs through the existing synthesis path.

### Semantic checks

[quality.rs](quality.rs) covers 602 expressions, including all 256 truth
tables over three comparisons at both 3 and 13 bits. Other cases include
signed and unsigned ranges, wrapped intervals, aliasing, arithmetic terms,
XOR, absorption and grids at and above the 64-cell boundary. Each expression
is checked under five successive assumption sets in one context. Each set
uses six pass-work limits (0, 7, 8, 63, 64 and 200,000) with the standalone
minimizer and standard engine.

Replay uses the original expression and its result on all triples of
2–4 bit inputs. At 8, 13, 16, 32, 63 and 64 bits it uses 729 boundary
triples plus 96 deterministic samples per expression. Only the assumptions
the result cites may restrict the replay. A result relying on no assumptions
must agree everywhere tested. An empty replay fails. The evaluator is
Bitwright's own concrete evaluator. Sampled wide values leave untested
inputs and bugs shared with the evaluator could go undetected.

The comparison requires byte-identical result records across builds,
including width, structural hash, reachable nodes, reliance mask, reported
stop reason, pass charges and number of successful replays. The standalone
API returns `None` both for no improvement and for insufficient work. Its
`NoResult` label makes no assertion about which occurred. Only the standard
engine exposes separate stop reasons and spent work here.

### Timing and memory

[bench.rs](bench.rs) uses six widths (4, 8, 13, 16, 32, 64), a 128-bit
signed division guard control, and byte-aligned widths from 8 to 128
for the existing random DAG generator, which includes byte swaps.
The workbench control cycles through all ten expressions from the
32-bit and 64-bit sample files.
Each group uses the same inputs in every variant.

- Direct times cover `minimize_interval_predicate`. Cold times cover
  `Engine::standard` on a fresh context. Both exclude fixture construction.
- Warm runs reuse each context for 24 calls after one untimed call
  (two repeats for generated DAGs). Repeated calls still perform work
  for some expressions. In the direct and cold columns, the alternating
  group switches between `x == 8` and `y != 0` for eight calls per fresh context.
- Mixed runs include construction, dispatch, expression hashing and
  destruction. One and three caller-owned workers run the same 960 jobs
  at scale 10. Their rewrite counts and order-independent digests must match.
- Four blocks of four process orders balance each build's position and
  the preceding build. The runner saves raw timings and process peaks to `trials.csv`.
  [summary.csv](summary.csv) reports the median of sixteen process means,
  range, median within-trial percentage change and count of faster trials.
  Negative changes mean less elapsed time. The median of ratios can
  differ from the ratio of medians.
- [meter.rs](meter.rs) counts allocation and reallocation requests in a
  separate single-threaded build. Reallocation counts the new requested
  size. These traffic figures exclude fixture setup. They do not measure
  live heap. Mixed schedules have no allocator counters. The uninstrumented
  process peak working set includes code, runtime, fixtures and both
  schedules. It is sampled every 5 ms through psutil.
