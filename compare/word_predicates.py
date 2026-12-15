#!/usr/bin/env python3
"""Replay bitwright-bench --word-predicates exports as fresh solver processes.

Each row times startup, SMT-LIB parsing, solving and exit. Give every tool the
same file and the same wall limit. A timeout or unknown costs the full limit
in the capped total. Crashes, malformed replies and wrong answers fail the run.
"""
import argparse
import csv
import multiprocessing
import random
import resource
import subprocess
import sys
import time
from pathlib import Path


def child_seconds():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def run(cmd, path, limit):
    cpu = child_seconds()
    start = time.perf_counter_ns()
    with subprocess.Popen([*cmd, path], stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
        remaining = limit - (time.perf_counter_ns() - start)
        try:
            stdout, stderr = p.communicate(timeout=max(0, remaining) / 1e9)
        except subprocess.TimeoutExpired:
            p.kill()
            p.communicate()
            answer = "timeout"
        else:
            answer = stdout.strip().decode()
            if p.returncode != 0 or answer not in ("sat", "unsat", "unknown"):
                raise RuntimeError(f"{cmd} {path}: exit {p.returncode}, {stdout!r} {stderr!r}")
    elapsed = time.perf_counter_ns() - start
    cpu_ns = round((child_seconds() - cpu) * 1e9)
    return answer, elapsed, cpu_ns


def measure(job):
    repetition, path, group, expected, tools, limit = job
    rows = []
    for name, cmd in tools:
        answer, wall, cpu = run(cmd, path, limit)
        if answer not in (expected, "unknown", "timeout"):
            raise RuntimeError(f"{name} {path}: {answer}, expected {expected}")
        if wall > limit:
            answer = "timeout"
        score = wall if answer == expected else limit
        rows.append((repetition, path.stem, group, expected, name, answer, wall, cpu, score))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="directory of .smt2 files from the benchmark")
    parser.add_argument("manifest", type=Path, help="native benchmark TSV from the same export")
    parser.add_argument("--bitwright", default="target/release/bitwright")
    parser.add_argument("--baseline", help="previous Bitwright executable to include")
    parser.add_argument("--rewrites", action="store_true",
                        help="check actual changed simplifier outputs with the external solvers")
    parser.add_argument("--z3", default="z3")
    parser.add_argument("--bitwuzla", default="bitwuzla")
    parser.add_argument("--timeout-ms", type=int, default=1000)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent cases, one solver per case")
    parser.add_argument("--groups", nargs="+", help="restrict to these manifest groups")
    args = parser.parse_args()
    if min(args.runs, args.timeout_ms, args.jobs) <= 0:
        parser.error("runs, timeout-ms and jobs must be positive")
    tools = [("z3", [args.z3]), ("bitwuzla", [args.bitwuzla])]
    if args.rewrites:
        args.inputs /= "rewrites"
    else:
        tools.insert(0, ("bitwright", [args.bitwright, "solve"]))
        if args.baseline:
            tools.append(("baseline", [args.baseline, "solve"]))

    with args.manifest.open() as f:
        cases = [(r["case"], r["group"], "unsat" if args.rewrites else r["expected"])
                 for r in csv.DictReader(f, delimiter="\t")
                 if (not args.groups or r["group"] in args.groups)
                 and (not args.rewrites or r["changed"] == "true")]
    if not cases or len({case for case, _, _ in cases}) != len(cases):
        parser.error("empty or duplicate case list")
    rng = random.Random(0xB17)
    jobs = []
    for i in range(1, args.runs + 1):
        rng.shuffle(cases)
        for case, group, expected in cases:
            path = args.inputs / f"{case}.smt2"
            if expected not in ("sat", "unsat") or not path.is_file():
                parser.error(f"bad manifest entry {case}")
            # Keep each group of tools together, including on parallel runs.
            jobs.append((i, path, group, expected, rng.sample(tools, len(tools)),
                         args.timeout_ms * 1_000_000))
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("run", "case", "group", "expected", "tool", "answer",
                     "wall_ns", "cpu_ns", "capped_ns"))
    with multiprocessing.Pool(args.jobs) as pool:
        for rows in pool.imap(measure, jobs):
            writer.writerows(rows)
            sys.stdout.flush()


if __name__ == "__main__":
    main()
