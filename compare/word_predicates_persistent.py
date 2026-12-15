#!/usr/bin/env python3
"""Replay --word-predicates exports in persistent SMT-LIB sessions.

One tool at a time, one scoped request per case. Time the pipe exchange
from the first write through the echo after pop. Exclude process startup,
the warmup check and shutdown. A timeout retires only that tool's process.
"""
import argparse
import asyncio
import csv
import random
import re
import sys
import time
from pathlib import Path


WARMUP = (
    b"(set-logic QF_BV)\n(push 1)\n"
    b"(declare-const boot_probe (_ BitVec 8))\n"
    b"(assert (= boot_probe #x55))\n(check-sat)\n(pop 1)\n"
)


def one_command(line):
    """Check the boundaries of one line in the benchmark exporter's subset."""
    if not line.startswith((b"(declare-const ", b"(define-fun ", b"(assert ")):
        return False
    # Parentheses inside quoted symbols are data. The exporter does not
    # emit strings, comments or multi-line commands.
    line = re.sub(rb"\|[^|\\]*\|", b"x", line.rstrip())
    if b"|" in line or b'"' in line or b";" in line or not line.endswith(b")"):
        return False
    depth = 0
    for byte in line[:-1]:
        if byte == ord("("):
            depth += 1
        elif byte == ord(")"):
            depth -= 1
            if depth == 0:
                return False
    return depth == 1


def request(path):
    # The benchmark exporter writes one command per line. Only the common
    # set-logic moves outside the scope. Reject embedded scope changes.
    logic, _, body = path.read_bytes().partition(b"\n")
    # Exporters can leave a blank line between definitions and assertions.
    # Skip it for validation only. Send the original body to every solver.
    lines = [line for line in body.splitlines() if line.strip()]
    if (logic.rstrip() != b"(set-logic QF_BV)" or not lines
            or lines[-1] != b"(check-sat)"
            or not any(line.startswith(b"(assert ") for line in lines)
            or not all(one_command(line) for line in lines[:-1])):
        raise ValueError(f"{path}: expected a single QF_BV benchmark query")
    return b"(push 1)\n" + body.rstrip(b"\r\n") + b"\n(pop 1)\n"


async def exchange(process, payload, marker):
    process.stdin.write(payload)
    await process.stdin.drain()
    answer = (await process.stdout.readline()).rstrip(b"\r\n")
    if answer not in (b"sat", b"unsat", b"unknown"):
        raise RuntimeError(f"invalid solver response: {answer!r}")
    end = (await process.stdout.readline()).rstrip(b"\r\n")
    # Z3 prints an unquoted echo and the other tools retain the quotes.
    if end not in (marker, b'"' + marker + b'"'):
        raise RuntimeError(f"expected echo {marker!r}, received {end!r}")
    return answer.decode()


async def kill(process):
    if process.returncode is None:
        try:
            process.kill()
        except ProcessLookupError:
            pass
    await process.communicate()


class Session:
    def __init__(self, command):
        self.command = command
        self.process = None
        self.generation = 0

    async def open(self):
        self.process = await asyncio.create_subprocess_exec(
            *self.command, stdin=asyncio.subprocess.PIPE, stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.STDOUT,
        )
        self.generation += 1
        self.ordinal = 0
        answer = await asyncio.wait_for(
            exchange(self.process, WARMUP + b'(echo "ready")\n', b"ready"), 10)
        if answer != "sat":
            raise RuntimeError(f"warmup returned {answer}")

    async def close(self, abort=False):
        process, self.process = self.process, None
        if process is None:
            return
        if abort:
            await kill(process)
            return
        try:
            extra, _ = await asyncio.wait_for(process.communicate(b"(exit)\n"), 10)
        except BaseException:
            await kill(process)
            raise
        if process.returncode != 0 or extra:
            raise RuntimeError(f"{self.command}: exit {process.returncode}, {extra!r}")

    async def measure(self, body, marker, expected, limit):
        if self.process is None:
            await self.open()
        self.ordinal += 1
        pid = self.process.pid
        payload = body + b'(echo "' + marker + b'")\n'
        start = time.perf_counter_ns()
        try:
            answer = await asyncio.wait_for(
                exchange(self.process, payload, marker), limit / 1e9)
        except asyncio.TimeoutError:
            answer = "timeout"
        elapsed = time.perf_counter_ns() - start
        if answer not in (expected, "unknown", "timeout"):
            raise RuntimeError(f"{answer}, expected {expected}")
        # The event loop can resume after the deadline with a buffered reply.
        if answer == "timeout" or elapsed > limit:
            await self.close(abort=True)
            answer = "timeout"
        return answer, elapsed, pid


async def replay(args, cases):
    tools = [("bitwright", [args.bitwright, "solve", "-"])]
    if args.baseline:
        tools.append(("baseline", [args.baseline, "solve", "-"]))
    tools.extend([("z3", [args.z3, "-in", "-smt2"]),
                  ("bitwuzla", [args.bitwuzla, "--lang", "smt2"])])
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("run", "case", "group", "expected", "tool", "answer",
                     "wall_ns", "capped_ns", "pid", "generation", "ordinal"))
    limit = args.timeout_ms * 1_000_000
    # Use the same case order as word_predicates.py and shuffle tools for each case.
    rng = random.Random(0xB17)
    for run in range(1, args.runs + 1):
        sessions = {name: Session(cmd) for name, cmd in tools}
        try:
            for session in sessions.values():
                await session.open()
            rng.shuffle(cases)
            for position, (case, group, expected, body) in enumerate(cases, 1):
                marker = f"bench_end_{run}_{position}".encode()
                for name, _ in rng.sample(tools, len(tools)):
                    session = sessions[name]
                    try:
                        answer, wall, pid = await session.measure(body, marker, expected, limit)
                    except Exception as error:
                        raise RuntimeError(f"{name} {case}: {error}") from error
                    score = wall if answer == expected else limit
                    writer.writerow((run, case, group, expected, name, answer, wall, score,
                                     pid, session.generation, session.ordinal))
                sys.stdout.flush()
            for session in sessions.values():
                await session.close()
        finally:
            for session in sessions.values():
                await session.close(abort=True)


def partition(cases, index, count):
    """Partition a validated manifest before generating any timed sessions."""
    if not 0 <= index < count <= len(cases):
        raise ValueError("need a zero-based shard index and no more shards than cases")
    if count == 1:
        return cases
    order = list(cases)
    random.Random(0xB17).shuffle(order)
    return order[index::count]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, help="directory of .smt2 benchmark exports")
    parser.add_argument("manifest", type=Path, help="native benchmark TSV from that export")
    parser.add_argument("--bitwright", default="target/release/bitwright")
    parser.add_argument("--baseline", help="previous Bitwright executable to include")
    parser.add_argument("--z3", default="z3")
    parser.add_argument("--bitwuzla", default="bitwuzla")
    parser.add_argument("--timeout-ms", type=int, default=1000)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--groups", nargs="+", help="restrict to these manifest groups")
    parser.add_argument("--shard", type=int, nargs=2, metavar=("INDEX", "COUNT"), default=(0, 1),
                        help="run one disjoint partition of the manifest (zero-based)")
    args = parser.parse_args()
    if min(args.runs, args.timeout_ms) <= 0:
        parser.error("runs and timeout-ms must be positive")

    cases = []
    with args.manifest.open(encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if args.groups and row["group"] not in args.groups:
                continue
            case, expected = row["case"], row["expected"]
            path = args.inputs / f"{case}.smt2"
            if (not case or Path(case).name != case
                    or expected not in ("sat", "unsat") or not path.is_file()):
                parser.error(f"bad manifest entry {case}")
            cases.append((case, row["group"], expected, request(path)))
    if not cases or len({case for case, _, _, _ in cases}) != len(cases):
        parser.error("empty or duplicate case list")
    try:
        cases = partition(cases, *args.shard)
    except ValueError as error:
        parser.error(str(error))
    asyncio.run(replay(args, cases))


if __name__ == "__main__":
    main()
