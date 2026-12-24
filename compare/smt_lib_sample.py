#!/usr/bin/env python3
"""Compare `bitwright solve` with Bitwuzla on a random sample of SMT-LIB.

    smt_lib_sample.py draw ARCHIVES INPUTS --seed 1
    smt_lib_sample.py run INPUTS --bitwright target/release/bitwright --out results.jsonl

ARCHIVES holds the logic archives of an SMT-LIB release (QF_BV.tar.zst and so on). `draw`
takes the same number of files from every benchmark family, so that a large family weighs no
more than a small one, and none by what a solver does with it. Results of one seed say how a
version compares; to tune on, draw with another. `run` gives each solver the same CPU time on
each file and stops with status 1 if two answers contradict each other.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import random
import resource
import signal
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LOGICS = ("QF_BV", "QF_ABV", "QF_AUFBV", "QF_UFBV", "QF_BVFP", "QF_FP", "QF_ABVFP")
ANSWERS = ("sat", "unsat")


def family(path: str) -> str:
    """`QF_BV/uclid` of `QF_BV/uclid/catchconv/x.smt2`."""
    return "/".join(path.split("/")[:2])


def draw(args: argparse.Namespace) -> int:
    rng = random.Random(args.seed)
    args.inputs.mkdir(parents=True, exist_ok=True)
    kept = 0
    for logic in args.logics:
        archive = args.archives / f"{logic}.tar.zst"
        listed = subprocess.check_output(["tar", "--zstd", "-tf", archive], text=True)
        families = collections.defaultdict(list)
        for member in sorted(listed.splitlines()):
            if member.endswith(".smt2"):
                families[member.split("/")[2]].append(member)
        picked = [
            member
            for _, members in sorted(families.items())
            for member in rng.sample(members, min(args.per_family, len(members)))
        ]
        # Members are `non-incremental/LOGIC/FAMILY/...`.
        subprocess.run(
            ["tar", "--zstd", "-x", "--strip-components=1", "-f", archive]
            + ["-C", args.inputs, "--verbatim-files-from", "-T", "-"],
            input="".join(f"{member}\n" for member in picked),
            text=True,
            check=True,
        )
        for member in picked:
            path = args.inputs / member.split("/", 1)[1]
            if path.stat().st_size > args.max_mib << 20:
                path.unlink()
            else:
                kept += 1
        print(f"{logic}: {len(picked)} files of {len(families)} families", flush=True)
    print(f"{kept} files of at most {args.max_mib} MiB in {args.inputs}")
    return 0


def solve(command: list[str], limit: int, memory_gib: int) -> tuple[str, float]:
    """The answer and the CPU seconds of one run."""

    def bound() -> None:
        os.setsid()
        resource.setrlimit(resource.RLIMIT_CPU, (limit, limit + 1))
        resource.setrlimit(resource.RLIMIT_AS, (memory_gib << 30, memory_gib << 30))

    process = subprocess.Popen(
        command, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, preexec_fn=bound
    )
    assert process.stdout is not None
    # A process that sleeps uses no CPU time: a wall clock ends it.
    watch = threading.Timer(limit * 5, lambda: os.killpg(process.pid, signal.SIGKILL))
    watch.start()
    lines = process.stdout.read().splitlines()
    _, status, usage = os.wait4(process.pid, 0)
    watch.cancel()
    process.returncode = os.waitstatus_to_exitcode(status)
    cpu = usage.ru_utime + usage.ru_stime
    answer = next((line for line in lines if line in (*ANSWERS, "unknown")), None)
    if answer is None:
        answer = "timeout" if process.returncode in (-signal.SIGKILL, -signal.SIGXCPU) else "error"
    return answer, cpu


def run(args: argparse.Namespace) -> int:
    solvers = {"bitwuzla": [args.bitwuzla], "bitwright": [args.bitwright, "solve", *args.option]}
    files = sorted(str(p.relative_to(args.inputs)) for p in args.inputs.rglob("*.smt2"))

    def one(path: str) -> dict[str, object]:
        row: dict[str, object] = {"path": path}
        for name, command in solvers.items():
            answer, cpu = solve([*command, str(args.inputs / path)], args.limit, args.memory_gib)
            row[name] = {"answer": answer, "cpu": round(cpu, 3)}
        return row

    with ThreadPoolExecutor(args.jobs) as pool:
        rows = list(pool.map(one, files))
    if args.out:
        args.out.write_text("".join(json.dumps(row) + "\n" for row in rows))
    return report(rows)


def report(rows: list[dict]) -> int:
    def solved(row: dict, name: str) -> bool:
        return row[name]["answer"] in ANSWERS

    groups = collections.defaultdict(list)
    for row in rows:
        groups[family(row["path"])].append(row)
    print("| family | files | Bitwuzla | bitwright | only Bitwuzla | only bitwright |")
    print("|---|---:|---:|---:|---:|---:|")
    for name, group in [*sorted(groups.items()), ("**all**", rows)]:
        ours, theirs = ([solved(r, s) for r in group] for s in ("bitwright", "bitwuzla"))
        only_theirs = sum(b and not a for a, b in zip(ours, theirs))
        only_ours = sum(a and not b for a, b in zip(ours, theirs))
        print(f"| {name} | {len(group)} | {sum(theirs)} | {sum(ours)}", end=" | ")
        print(f"{only_theirs} | {only_ours} |")
    both = [r for r in rows if solved(r, "bitwright") and solved(r, "bitwuzla")]
    cpu = {s: sum(r[s]["cpu"] for r in both) for s in ("bitwuzla", "bitwright")}
    print(
        f"\n{len(both)} files solved by both: {cpu['bitwuzla']:.1f} s of CPU time for Bitwuzla, "
        f"{cpu['bitwright']:.1f} s for bitwright"
    )
    wrong = [r["path"] for r in both if r["bitwright"]["answer"] != r["bitwuzla"]["answer"]]
    for path in wrong:
        print(f"CONTRADICTION: {path}")
    return 1 if wrong else 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    commands = parser.add_subparsers(required=True)
    p = commands.add_parser("draw", help="take a random sample out of the archives")
    p.add_argument("archives", type=Path)
    p.add_argument("inputs", type=Path)
    p.add_argument("--seed", type=int, required=True)
    p.add_argument("--per-family", type=int, default=12)
    p.add_argument("--max-mib", type=int, default=32)
    p.add_argument("--logics", nargs="+", default=LOGICS)
    p.set_defaults(action=draw)
    p = commands.add_parser("run", help="run both solvers on a sample")
    p.add_argument("inputs", type=Path)
    p.add_argument("--bitwright", required=True)
    p.add_argument("--bitwuzla", default="bitwuzla")
    p.add_argument("--option", action="append", default=[], help="passed to `bitwright solve`")
    p.add_argument("--limit", type=int, default=10, help="CPU seconds (default 10)")
    p.add_argument("--memory-gib", type=int, default=6)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--out", type=Path)
    p.set_defaults(action=run)
    args = parser.parse_args()
    return args.action(args)


if __name__ == "__main__":
    sys.exit(main())
