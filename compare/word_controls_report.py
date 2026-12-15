#!/usr/bin/env python3
"""Summarize paired word_control_bench runs over one full word_controls TSV.

ROOT/inputs.tsv is the generator output. Save the candidate as ROOT/I-MODE.tsv
and the baseline as ROOT/before/I-MODE.tsv, with I = 0, 1, 2. Run the baseline
first in even pairs and second in odd pairs. Use a fresh process for each file.
Percentages are medians of paired changes in sums, never ratios of medians.
"""
import argparse
import csv
import sys
from collections import Counter
from pathlib import Path
from statistics import median


def load(path):
    rows = {}
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            i = int(row["id"])
            if i in rows or None in row or None in row.values():
                raise ValueError(f"{path}: duplicate or malformed case {i}")
            rows[i] = row
    if not rows:
        raise ValueError(f"{path}: empty table")
    return rows


def signature(row):
    return row["verdict"], row["after"], row["output_hash"]


def read_run(path, inputs, ids, reference):
    rows = load(path)
    if rows.keys() != ids:
        raise ValueError(f"{path}: unexpected or missing case IDs")
    for i, row in rows.items():
        if any(row[k] != inputs[i][k] for k in ("group", "width", "input_hash")):
            raise ValueError(f"{path}: input mismatch for case {i}")
        if reference:
            other = reference[i]
            if signature(row) != signature(other) or any(row[k] != other[k] for k in ("before", "passwork")):
                raise ValueError(f"{path}: inconsistent repeats for case {i}")
        for key in ("ins", "cpu_ns"):
            if not (key == "ins" and row[key] == "") and int(row[key]) <= 0:
                raise ValueError(f"{path}: invalid {key} for case {i}")
    return rows


def metrics(pairs, ids, field):
    if any(not arm[i][field] for pair in pairs for arm in pair for i in ids):
        return ["NA"] * 5
    totals = [[sum(int(arm[i][field]) for i in ids) for arm in pair] for pair in pairs]
    changes = [100 * (y / x - 1) for x, y in totals]
    return [median(v) for v in zip(*totals)] + [f"{v:+.3f}" for v in (median(changes), min(changes), max(changes))]


def tails(pairs, ids):
    values = []
    for i in ids:
        samples = [(int(x[i]["ins"]), int(y[i]["ins"])) for x, y in pairs]
        values.append((median(100 * (b / a - 1) for a, b in samples), i))
    values.sort()
    return f"{values[99 * len(ids) // 100][0]:+.3f}", f"{values[-1][0]:+.3f}", values[-1][1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    root = parser.parse_args().root
    inputs = load(root / "inputs.tsv")
    if set(inputs) != set(range(len(inputs))):
        raise ValueError("use the complete generator output, without --near or --proof")
    near = {i for i, r in inputs.items() if r["group"].startswith("nonmatch_")}
    changed, runs = set(), {}
    for mode in ("compares", "standard", "compile", "mba", "proof"):
        ids = {i for i, r in inputs.items() if mode != "proof" or (i % 7 == 0 and r["group"] != "rand120_w64")}
        pairs = []
        for n in range(3):
            pairs.append([read_run(base / f"{n}-{mode}.tsv", inputs, ids, pairs[0][j] if pairs else None)
                          for j, base in enumerate((root / "before", root))])
        a, b = pairs[0]
        diff = {i for i in ids if signature(a[i]) != signature(b[i])}
        changed.update(diff)
        runs[mode] = pairs
        print(mode, "end counts", *(dict(Counter(r["verdict"] for r in arm.values())) for arm in (a, b)),
              "changed IDs", sorted(diff), file=sys.stderr)
    print("rows", len(inputs), "distinct", len({(r["width"], r["input"]) for r in inputs.values()}),
          "changed near misses", sorted(near & changed), file=sys.stderr)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(["mode", "population", "cases", "before_ins", "after_ins", "ins_pct", "ins_min_pct", "ins_max_pct",
                     "before_cpu_ns", "after_cpu_ns", "cpu_pct", "cpu_min_pct", "cpu_max_pct",
                     "p99_ins_pct", "max_ins_pct", "worst_id"])
    for mode, pairs in runs.items():
        ids = set(pairs[0][0])
        groups = {"all": ids, "unchanged": ids - changed, "near": ids & near}
        for i in sorted(ids & near):
            groups.setdefault(inputs[i]["group"], set()).add(i)
        for group, members in groups.items():
            if members:
                ins = metrics(pairs, members, "ins")
                tail = tails(pairs, members) if ins[0] != "NA" else ["NA"] * 3
                writer.writerow([mode, group, len(members), *ins, *metrics(pairs, members, "cpu_ns"), *tail])


if __name__ == "__main__":
    main()
