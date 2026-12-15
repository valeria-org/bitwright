#!/usr/bin/env python3
"""Check word-predicate replays and summarize native, cold and persistent runs.

See docs/word-predicates.md for the layout and timing protocol. All inputs
are TSV files, including one pair of native measurements per repetition.
"""
import argparse
import csv
import math
from collections import Counter
from pathlib import Path
from statistics import median


TOOLS = ("baseline", "bitwright", "z3", "bitwuzla")
FIELDS = ("simp_ins", "proof_ins", "simp_cpu_ns", "proof_cpu_ns")


def read(path, *keys):
    with path.open() as stream:
        result = {}
        reader = csv.DictReader(stream, delimiter="\t")
        columns = reader.fieldnames or []
        if not columns or len(set(columns)) != len(columns) or not all(columns):
            raise ValueError(f"{path}: missing or duplicate column name")
        for row in reader:
            if None in row or None in row.values():
                raise ValueError(f"{path}:{reader.line_num}: malformed row")
            key = tuple(row[k] for k in keys)
            if not all(key):
                raise ValueError(f"{path}:{reader.line_num}: empty identifier")
            if key in result:
                raise ValueError(f"{path}: duplicate {key}")
            result[key] = row
        if not result:
            raise ValueError(f"{path}: no measurements")
        return result


def native(root, label, pairs, bundled):
    runs = [read(root / "paired" / f"{i}-{label}.tsv", "case") for i in range(1, pairs + 1)]
    reference = runs[0]
    for run in runs:
        if run.keys() != reference.keys():
            raise ValueError(f"{label}: different workloads between repeats")
        for key, row in run.items():
            detail = ("guards", "simp_end") if bundled else ("target", "exact")
            for field in ("group", "expected", "verdict", "before", "after", "answer", "changed", *detail):
                if row[field] != reference[key][field]:
                    raise ValueError(f"{label}: unstable {field} on {key}")
            if row["verdict"] not in (row["expected"], "unknown") or (
                row["expected"] == "word" and row["verdict"] != "word"
            ):
                raise ValueError(f"{label}: wrong native decision on {key}")
            labels = ("sat", "unsat", "word") if bundled else ("sat", "unsat")
            if (row["expected"] not in labels or row["changed"] not in ("true", "false")
                    or (not bundled and row["exact"] not in ("true", "false"))):
                raise ValueError(f"{label}: invalid label or flag on {key}")
            for field in FIELDS:
                if row["expected"] == "word" and field.startswith("proof_"):
                    continue
                # Hardware counters are optional. Never count an unavailable
                # counter as zero instructions in an otherwise complete total.
                if field.endswith("_ins") and row[field] in ("", "0"):
                    continue
                if int(row[field]) <= 0:
                    raise ValueError(f"{label}: invalid {field} on {key}")
    return runs


def checked_cost(row, expected, group, limit):
    if row["expected"] != expected or row["group"] != group:
        raise ValueError(f"mismatched question {row['case']}")
    if row["answer"] not in (expected, "unknown", "timeout"):
        raise ValueError(f"wrong answer by {row['tool']} on {row['case']}")
    elapsed = int(row["wall_ns"])
    cost = int(row["capped_ns"])
    if "cpu_ns" in row and int(row["cpu_ns"]) < 0:
        raise ValueError(f"invalid CPU time on {row['case']}")
    if row["answer"] == "timeout" and elapsed < limit:
        raise ValueError(f"early timeout on {row['case']}")
    if elapsed <= 0 or cost != (elapsed if row["answer"] == expected else limit) or not 0 < cost <= limit:
        raise ValueError(f"invalid timing on {row['case']}")
    return cost


def exchange(path, manifest, repeats, limit):
    rows = read(path, "case", "tool", "run")
    if len(rows) != len(manifest) * len(TOOLS) * repeats:
        raise ValueError(f"{path}: incomplete or unexpected workload")
    results = {}
    for (case,), ref in manifest.items():
        for tool in TOOLS:
            durations = []
            solved = 0
            for i in range(1, repeats + 1):
                row = rows[case, tool, str(i)]
                expected = ref["expected"]
                durations.append(checked_cost(row, expected, ref["group"], limit))
                solved += row["answer"] == expected
            results[case, tool] = solved, int(median(durations))
    return results


def describe(label, cases, data, repeats):
    before, after, sessions = data
    print(f"\n{label} ({len(cases)} queries)")
    predicates = [c for c in cases if after[0][c,]["expected"] != "word"]
    for name, runs in (("before", before), ("after", after)):
        native_rows = [runs[0][c,] for c in cases]
        print(name, "decisions", sum(r["verdict"] in ("sat", "unsat") for r in native_rows),
              "exact targets", sum(r["exact"] == "true" for r in native_rows) if "exact" in native_rows[0] else "-",
              "nodes", sum(int(r["after"]) for r in native_rows))
    for field in FIELDS:
        used = predicates if field.startswith("proof_") else cases
        if not used or any(run[c,][field] in ("", "0") for run in before + after for c in used):
            print(field, "unavailable")
            continue
        a, b = [[sum(int(run[c,][field]) for c in used) for run in runs]
                for runs in (before, after)]
        ds = [100 * (y / x - 1) for x, y in zip(a, b)]
        print(f"{field} {median(a):,.0f} -> {median(b):,.0f} "
              f"{median(ds):+.3f}% [{min(ds):+.3f}%, {max(ds):+.3f}%]")
    for mode, observations in sessions.items():
        common = [c for c in predicates if all(2 * observations[c, t][0] > repeats for t in TOOLS)]
        print(mode, "common", len(common))
        for tool in TOOLS:
            solved = [c for c in predicates if 2 * observations[c, tool][0] > repeats]
            total = sum(observations[c, tool][1] for c in predicates) / 1e9
            shared = sum(observations[c, tool][1] for c in common) / 1e9
            print(f"  {tool} {len(solved)}/{len(predicates)} capped {total:.5f}s common {shared:.5f}s")
            if len(predicates) - len(solved) <= 10:
                print("    unresolved", ", ".join(sorted(set(predicates) - set(solved))) or "none")


def terms(args, groups, selected):
    """Aggregate only like-for-like imported terms. Native DAG sizes differ."""
    modes = ("before", args.candidate) if args.bundled else ("stock", "fast", "standard", "deobf")
    tools = ("bitwright", "z3", "Bitwuzla")
    keys = {(c, tool) for c in groups for tool in tools}
    sizes = {}
    for mode in modes:
        runs = [read(args.directory / "paired" / f"{i}-{mode}-terms.tsv", "case", "tool")
                for i in range(1, args.runs + 1)]
        if any(run.keys() != keys for run in runs):
            raise ValueError(f"{mode}: unexpected term inventory")
        for tool in tools if mode == modes[-1] else tools[:1]:
            outputs, times = {}, {}
            for case in groups:
                samples = [run[case, tool] for run in runs]
                shapes = {(int(r["before"]), int(r["after"])) for r in samples}
                if len(shapes) != 1:
                    raise ValueError(f"{mode}: unstable size on {case}")
                before, after = shapes.pop()
                if min(before, after) <= 0 or sizes.setdefault(case, before) != before:
                    raise ValueError(f"{mode}: inconsistent input size on {case}")
                costs = [float(r["micros"]) for r in samples]
                if not all(math.isfinite(x) and x >= 0 for x in costs):
                    raise ValueError(f"{mode}: invalid time on {case}")
                outputs[case], times[case] = after, median(costs)
            for cases in (groups, selected):
                if cases:
                    print(mode, tool, len(cases), "terms", sum(sizes[c] for c in cases),
                          "->", sum(outputs[c] for c in cases), "smaller",
                          sum(outputs[c] < sizes[c] for c in cases),
                          f"{sum(times[c] for c in cases) / 1000:.4f}ms")


def report(args):
    root = args.directory
    old = native(root, "before", args.pairs, args.bundled)
    new = native(root, args.candidate, args.pairs, args.bundled)
    ref = new[0]
    if old[0].keys() != ref.keys():
        raise ValueError("the two native runs have different questions")
    predicates = {k: row for k, row in ref.items() if row["expected"] != "word"}
    sessions = {mode: exchange(root / f"{mode}.tsv", predicates, args.runs, args.timeout_ms * 1_000_000)
                for mode in ("cli", "persistent")}
    rewrites = read(root / "rewrites.tsv", "case", "tool")
    checked = {(c, tool) for (c,), row in ref.items() if row["changed"] == "true"
               for tool in ("z3", "bitwuzla")}
    if rewrites.keys() != checked or any(r["run"] != "1" for r in rewrites.values()):
        raise ValueError("missing or unexpected equivalence checks")
    for (case, _), row in rewrites.items():
        checked_cost(row, "unsat", ref[case,]["group"], args.timeout_ms * 1_000_000)
    by_count = Counter()
    output = []
    for (case,), row in ref.items():
        earlier = old[0][case,]
        fields = ("expected", "before", "group", "guards" if args.bundled else "target")
        if any(earlier[k] != row[k] for k in fields):
            raise ValueError(f"{case}: different input or label")
        result = {"case": case, "group": row["group"], "expected": row["expected"],
                  "old": earlier["verdict"], "new": row["verdict"], "input_nodes": row["before"],
                  "old_nodes": earlier["after"], "new_nodes": row["after"], "exact": row.get("exact", "-"),
                  "old_expression": earlier["answer"], "new_expression": row["answer"]}
        if args.bundled:
            result.update(guards=row["guards"], old_end=earlier["simp_end"], new_end=row["simp_end"])
        for side, runs in (("old", old), ("new", new)):
            for field in FIELDS:
                costs = [int(run[case,][field] or 0) for run in runs]
                result[f"{side}_{field}_median"] = median(costs) if all(costs) else "-"
        for mode, obs in sessions.items():
            for tool in TOOLS:
                hits, cost = obs[case, tool] if (case,) in predicates else ("-", "-")
                result[f"{mode}_{tool}_hits"] = hits
                result[f"{mode}_{tool}_median_ns"] = cost
        answers = [rewrites.get((case, tool), {}).get("answer", "-") for tool in ("z3", "bitwuzla")]
        result["rewrite_z3"], result["rewrite_bitwuzla"] = answers
        if row["changed"] == "true":
            by_count[answers.count("unsat")] += 1
        output.append(result)
    print("Changed outputs by number of external proofs", dict(sorted(by_count.items())))
    groups = {r["case"]: r["group"] for r in output}
    selected = [c for c, g in groups.items() if g not in ("near", "other", "replay", "bundled")]
    for title, cases in (("All", list(groups)), ("Targeted identities", selected),
                         ("Near misses", [c for c, g in groups.items() if g == "near"]),
                         ("Other", [c for c, g in groups.items() if g == "other"]),
                         ("Refutable variants", [c for c, g in groups.items() if g == "replay"])):
        if cases:
            describe(title, cases, (old, new, sessions), args.runs)
    if args.terms:
        terms(args, groups, selected)
    if args.tsv:
        with args.tsv.open("w") as stream:
            writer = csv.DictWriter(stream, fieldnames=output[0].keys(), delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--candidate", default="ship", help="native file suffix")
    parser.add_argument("--pairs", type=int, default=7)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--timeout-ms", type=int, default=1000)
    parser.add_argument("--bundled", action="store_true", help="use the word_corpus example's manifest")
    parser.add_argument("--terms", action="store_true", help="also read the in-process simplification runs")
    parser.add_argument("--tsv", type=Path, help="write one row per query")
    args = parser.parse_args()
    if min(args.runs, args.pairs, args.timeout_ms) <= 0:
        parser.error("positive repeat counts and timeout required")
    try:
        report(args)
    except (OSError, ValueError, KeyError, csv.Error) as error:
        parser.error(str(error))
