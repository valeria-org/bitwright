#!/usr/bin/env python3
"""Verify and summarize one solver comparison on the extra word predicates."""
import argparse
import csv
from collections import Counter
from pathlib import Path

from word_predicates_report import TOOLS, exchange, read


def report(directory, runs, timeout_ms, output, *, persistent=False, variants=False, bridges=False):
    manifest = read(directory / "manifest.tsv", "case")
    if variants and bridges:
        raise ValueError("choose one paired panel")
    if variants or bridges:
        from word_variants import export

        if (directory / "manifest.tsv").read_bytes() != export(bridges=bridges)["manifest.tsv"]:
            raise ValueError("unexpected word variant manifest")
        groups = tuple(dict.fromkeys(r["group"] for r in manifest.values()))
    else:
        groups = ("quadratic", "elimination", "inclusion")
        counts = Counter((r["group"], r["expected"]) for r in manifest.values())
        if counts != {("inclusion", "sat"): 128, ("inclusion", "unsat"): 96,
                      ("elimination", "sat"): 10, ("elimination", "unsat"): 30,
                      ("quadratic", "unsat"): 81}:
            raise ValueError(f"unexpected question inventory {counts}")
    trials = "persistent.tsv" if persistent else "cli.tsv"
    scores = exchange(directory / trials, manifest, runs, timeout_ms * 1_000_000)
    if output:
        with output.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            columns = [f"{tool}_{field}" for tool in TOOLS for field in ("hits", "median_ns")]
            writer.writerow(["case", "group", "expected", *columns])
            for (case,), row in manifest.items():
                values = [v for tool in TOOLS for v in scores[case, tool]]
                writer.writerow([case, row["group"], row["expected"], *values])
    print("group\tcases\ttool\tdecisions\ttimely_trials\tcapped_seconds")
    for group in (*groups, "all"):
        cases = [k for (k,), row in manifest.items() if group == "all" or row["group"] == group]
        for tool in TOOLS:
            hits, costs = zip(*(scores[case, tool] for case in cases))
            majority = sum(2 * hit > runs for hit in hits)
            print(f"{group}\t{len(cases)}\t{tool}\t{majority}\t{sum(hits)}\t{sum(costs) / 1e9:.5f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with manifest.tsv and the trial log")
    panel = parser.add_mutually_exclusive_group()
    panel.add_argument("--variants", action="store_true", help="report the 40 paired word variants")
    panel.add_argument("--bridges", action="store_true", help="report the 32 paired bridge cases")
    parser.add_argument("--persistent", action="store_true", help="read persistent.tsv instead of cli.tsv")
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=1000)
    parser.add_argument("--tsv", type=Path, help="write the per-question table")
    args = parser.parse_args()
    if args.runs < 1 or args.timeout_ms < 1:
        parser.error("positive repeat count and timeout required")
    report(args.directory, args.runs, args.timeout_ms, args.tsv,
           persistent=args.persistent, variants=args.variants, bridges=args.bridges)
