#!/usr/bin/env python3
"""Check one Bitwright CLI against the frozen strict-limit panel in fresh processes."""

import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile
from time import monotonic_ns

from word_holdouts import materialize

FLAGS = "--strict --gates 1 --conflicts 1 --quick-conflicts 1"
FIELDS = ("tier", "decided-by", "reason-unknown")
TRAILER = "".join(f"(get-info :{key})\n" for key in FIELDS).encode("ascii")
HEAD = "run position case group width expected answer tier decided_by reason_unknown cli_sha256 query_sha256 sent_sha256 options outer_s".split()
CUTOFF = 20


def parse(data, expected):
    lines = data.decode("utf-8").splitlines()
    if len(lines) != 4 or lines[0] not in {expected, "unknown"}:
        raise ValueError(f"expected {expected} or unknown, received {lines!r}")
    fields = []
    for key, line in zip(FIELDS, lines[1:], strict=True):
        match = re.fullmatch(r"\(:" + key + r' "((?:[^"]|"")*)"\)', line)
        if not match:
            raise ValueError(f"invalid metadata {line!r}")
        fields.append(match[1].replace('""', '"'))
    if lines[0] == "unknown":
        if not fields[2]:
            raise ValueError("missing unknown reason")
    elif fields[2] or not all(fields[:2]):
        raise ValueError("missing provenance or stray unknown reason")
    return (lines[0], *fields)


def solve(executable, path, expected):
    start = monotonic_ns()
    try:
        job = subprocess.run(
            [executable, "solve", path, *FLAGS.split()], capture_output=True, timeout=CUTOFF
        )
    except subprocess.TimeoutExpired:
        return ("external-timeout", "", "", "")
    if monotonic_ns() - start > CUTOFF * 10**9:
        return ("external-timeout", "", "", "")
    if job.returncode or job.stderr.strip():
        raise ValueError(f"CLI failure ({job.returncode}) {job.stderr[:200]!r}")
    return parse(job.stdout, expected)


def run(directory, binary, report):
    files = materialize(directory, check=True)
    records = list(csv.DictReader(files["labels.tsv"].decode("ascii").splitlines(), delimiter="\t"))
    exe = binary.resolve()
    identity = sha256(exe.read_bytes()).hexdigest()
    first = {}
    changed = []
    with (
        tempfile.TemporaryDirectory() as tmp,
        report.open("x", encoding="utf-8", newline="") as stream,
    ):
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(HEAD)
        path = Path(tmp) / "query.smt2"
        for rep in (1, 2):
            counts = Counter()
            for position, row in enumerate(records, 1):
                name = row["case"]
                data = files[f"inputs/{name}.smt2"] + TRAILER
                path.write_bytes(data)
                try:
                    result = solve(exe, path, row["expected"])
                except ValueError as err:
                    raise ValueError(f"{name} {err}") from err
                if first.setdefault(name, result) != result:
                    changed.append(name)
                counts[result[0]] += 1
                writer.writerow(
                    (
                        rep,
                        position,
                        name,
                        row["group"],
                        row["width"],
                        row["expected"],
                        *result,
                        identity,
                        row["sha256"],
                        sha256(data).hexdigest(),
                        FLAGS,
                        CUTOFF,
                    )
                )
            print(f"Run {rep} {dict(counts)}")
    if sha256(exe.read_bytes()).hexdigest() != identity:
        raise ValueError("executable changed during replay")
    if changed:
        print("Changed signatures", *changed)
    print("CLI SHA-256", identity)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("binary", type=Path)
    parser.add_argument("report", type=Path, help="new TSV path for this binary")
    args = parser.parse_args()
    try:
        run(args.directory, args.binary, args.report)
    except (OSError, ValueError) as err:
        parser.error(str(err))
