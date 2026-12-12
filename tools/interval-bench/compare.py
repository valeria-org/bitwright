"""Run saved release binaries with the same four input and ordering policies.

Usage: python compare.py BIN_DIR OUTPUT_DIR [scale]
Each of base, cost, bound and candidate needs a perf-, meter- and q- executable.
"""
import csv
import hashlib
import io
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

import psutil

BIN = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
OUT.mkdir(exist_ok=True, parents=True)
SCALE = int(sys.argv[3]) if len(sys.argv) > 3 else 10
ORDERS = [0, 1, 2, 3, 3, 2, 1, 0, 2, 0, 3, 1, 1, 3, 0, 2]
LABELS = ["base", "cost", "bound", "candidate"]
SUFFIX = ".exe" if os.name == "nt" else ""
median = statistics.median


def run(label, mode):
    args = [BIN / f"{mode}-{label}{SUFFIX}", str(SCALE)]
    with (OUT / f".{mode}-{label}.tmp").open("w+b") as output:
        p = subprocess.Popen(args, stdout=output)
        proc = psutil.Process(p.pid)
        peak = 0
        while p.poll() is None:
            try:
                info = proc.memory_info()
                peak = max(peak, getattr(info, "peak_wset", info.rss))
            except psutil.NoSuchProcess:
                break
            time.sleep(.005)
        if p.returncode:
            raise subprocess.CalledProcessError(p.returncode, args)
        output.seek(0)
        data = output.read()
    Path(output.name).unlink()
    return data, peak


def rows(raw):
    return list(csv.DictReader(io.StringIO(raw.decode())))


def signature(r):
    return tuple(r[k] for k in ("queries", "rewrites", "pass_work", "digest"))


def quality():
    baseline = None
    for label in LABELS:
        raw, _ = run(label, "q")
        if baseline is None:
            baseline = raw
        if raw != baseline:
            (OUT / f"quality-{label}.csv").write_bytes(raw)
            (OUT / "quality-base.csv").write_bytes(baseline)
            raise AssertionError(f"Check semantic and structural differences in {label}")
        print(f"{label} quality {hashlib.sha256(raw).hexdigest()}", flush=True)
    records = rows(baseline)
    print(f"{len(records)} outcomes, {sum(int(r['checked']) for r in records)} checked per build")
    assert len(records) == 36120


def main():
    quality()
    oracle = {}
    memory = {}
    for label in LABELS:
        data, _ = run(label, "meter")
        for r in rows(data):
            k = r["shape"], r["mode"]
            assert oracle.setdefault(k, signature(r)) == signature(r), (label, k)
            n = int(r["queries"])
            memory[label, k] = int(r["allocations"]) / n, int(r["requested_bytes"]) / n
        # Prime code and data files outside the trials.
        run(label, "perf")

    values = {}
    with (OUT / "trials.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow("trial,position,build,shape,mode,queries,ns,rewrites,pass_work,digest,process_peak_bytes".split(","))
        # Four-way Williams design. Balance position and preceding binary.
        for trial, offset in enumerate(ORDERS, 1):
            if trial == 9:
                for label in LABELS:
                    run(label, "perf")
            order = [LABELS[(offset + x) % 4] for x in (0, 1, 3, 2)]
            for pos, label in enumerate(order, 1):
                data, peak = run(label, "perf")
                seen = set()
                for r in rows(data):
                    k = r["shape"], r["mode"]
                    assert k not in seen
                    seen.add(k)
                    assert oracle.setdefault(k, signature(r)) == signature(r), (label, k)
                    assert int(r["allocations"]) == 0
                    writer.writerow([trial, pos, label, *k, r["queries"], r["ns"], r["rewrites"],
                                     r["pass_work"], r["digest"], peak])
                    values.setdefault((label, k), []).append(int(r["ns"]) / int(r["queries"]))
                assert seen == set(oracle)
                assert oracle["mixed", "serial"] == oracle["mixed", "parallel3"]
                out.flush()
            print(f"trial {trial} finished", flush=True)

    summarize(values, memory)
    scorecard(values)


def scorecard(values):
    # Equal weight per shape first, then compare builds within each trial.
    # Exclude controls from predicate means and avoid counting alternating
    # paths as warm cache hits.
    pred = [shape for label, (shape, mode) in values if label == "base" and mode == "direct"]
    groups = {
        "direct": [(s, "direct") for s in pred],
        "cold": [(s, "cold") for s in pred],
        "cold_without_grids": [(s, "cold") for s in pred if s not in ("grid64", "larger")],
        "warm": [(s, "warm") for s in pred if s != "alternating"],
        "serial": [("mixed", "serial")],
        "parallel3": [("mixed", "parallel3")],
    }
    with (OUT / "scorecard.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow("group,build,median_us,paired_delta_pct,faster_trials,first_half_pct,second_half_pct".split(","))
        for group, keys in groups.items():
            for label in LABELS:
                means = [statistics.mean(xs) for xs in zip(*(values[label, k] for k in keys))]
                if label == "base":
                    ref = means
                pairs = [100 * (t / b - 1) for t, b in zip(means, ref)]
                writer.writerow([group, label, round(median(means) / 1000, 3),
                                 round(median(pairs), 2), sum(x < 0 for x in pairs),
                                 round(median(pairs[:8]), 2), round(median(pairs[8:]), 2)])


def summarize(values, memory):
    with (OUT / "summary.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow("shape,mode,build,median_ns,min_ns,max_ns,paired_delta_pct,faster_trials,allocations,requested_bytes".split(",") +
                        [f"trial_{i+1}_ns" for i in range(len(ORDERS))])
        for k in dict.fromkeys(k for label, k in values):
            for label in LABELS:
                samples = values[label, k]
                ref = values["base", k]
                assert len(samples) == len(ORDERS)
                pairs = [100 * (t / b - 1) for t, b in zip(samples, ref)]
                mem = [round(x, 1) for x in memory.get((label, k), ())]
                writer.writerow([*k, label, round(median(samples), 1), round(min(samples), 1),
                                 round(max(samples), 1), round(median(pairs), 2),
                                 sum(d < 0 for d in pairs), *(mem or ["", ""]), *[round(t, 2) for t in samples]])


if __name__ == "__main__":
    main()
