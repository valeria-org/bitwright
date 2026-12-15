#!/usr/bin/env python3
"""Summarize seven pairs of --word-batches TSVs named 1-old.tsv through 7-new.tsv.

Sum the three-replica medians per group, then take medians of the seven totals
and within-pair changes. Missing instruction counters leave the CPU results usable.
"""
import argparse
import csv
from collections import defaultdict
from itertools import product
from pathlib import Path
from statistics import median


PROFILES = {"standard": "Standard", "linear+compares": "Linear + Compares"}
GROUPS = {"single": "Single, mixed", "miss": "Independent misses",
          "hit": "Independent hits", "shared": "Retained intermediates"}
HEADER = ("profile case group groups roots retained_at preheat rep call cpu_ns wall_ns "
          "ins visits work memo changed before after digest").split()


def expected_rows():
    for case in ("offset", "view", "even", "quadratic", "count", "div", "linear", "counts", "packed"):
        size = {"linear": 2, "counts": 2, "packed": 3}.get(case, 1)
        group = "miss" if case in ("offset", "view", "even") else "hit"
        counts = (1, 8, 24, 96) if case in ("offset", "quadratic") else (1, 8, 24)
        places = range(1, size + 1) if size > 1 else (0,)
        warm = ("false", "true") if size > 1 else ("false",)
        for profile, n, pos, hot, rep, call in product(PROFILES, counts, places, warm, "123", "12"):
            yield (profile, case, "shared" if pos else group, str(n), str(n * size),
                   str(pos), hot, rep, call)


def totals(path):
    missing = set(expected_rows())
    cells = defaultdict(list)
    with path.open(newline="") as stream:
        rows = csv.reader(stream, delimiter="\t", strict=True)
        if next(rows, []) != HEADER:
            raise ValueError(f"{path}: expected --word-batches header")
        for line, row in enumerate(rows, 2):
            key = tuple(row[:9])
            if len(row) != len(HEADER) or key not in missing:
                raise ValueError(f"{path}:{line}: duplicate or invalid sample {key}")
            missing.remove(key)
            group = "single" if row[4] == "1" else row[2]
            fields = (row[11] or "0", row[9], row[17])
            if not all(s.isdecimal() for s in fields) or min(map(int, fields[1:])) == 0:
                raise ValueError(f"{path}:{line}: invalid instruction, CPU or node count")
            cells[row[0], group, key[:7], row[8]].append(tuple(map(int, fields)))
    if missing:
        raise ValueError(f"{path}: missing samples ({len(missing)}), including {min(missing)}")
    sums = defaultdict(list)
    for (profile, group, _, _), samples in cells.items():
        sums[profile, group].append([median(v) if min(v) else None for v in zip(*samples)])
    return {k: (len(v), *(sum(t) if None not in t else None for t in zip(*v)))
            for k, v in sums.items()}


def report(directory):
    runs = range(1, 8)
    expected = {f"{i}-{v}.tsv" for i in runs for v in ("old", "new")}
    found = {p.name for p in directory.glob("*.tsv")}
    if found != expected:
        raise ValueError(f"missing files {sorted(expected - found)}, bad run labels {sorted(found - expected)}")
    data = [[totals(directory / f"{i}-{v}.tsv") for i in runs] for v in ("old", "new")]
    print("| Strategy | Outputs | Cells | Instructions | Thread CPU | CPU sum, μs | Result DAG nodes |")
    print("|---|---|---:|---:|---:|---:|---:|")
    for profile, group in product(PROFILES, GROUPS):
        old, new = [list(zip(*(run[profile, group] for run in side))) for side in data]

        def change(j):
            if None in old[j] or None in new[j]:
                return "n/a"
            return f"{median((b / a - 1) * 100 for a, b in zip(old[j], new[j])):+.2f}%".replace("-", "−")

        print(f"| {PROFILES[profile]} | {GROUPS[group]} | {old[0][0]} | {change(1)} | {change(2)} | "
              f"{median(old[2])/1000:,.0f} → {median(new[2])/1000:,.0f} | "
              f"{median(old[3]):,} → {median(new[3]):,} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing only the 14 result TSVs")
    try:
        report(parser.parse_args().directory)
    except (OSError, ValueError, csv.Error) as error:
        parser.error(str(error))
