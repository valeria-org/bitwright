"""Offline regression checks for the strict holdout reproducer."""

from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from run_word_holdouts import TRAILER, parse
from word_holdout_labels import validate
from word_holdouts import export, materialize


class WordHoldouts(unittest.TestCase):
    def test_inventory_and_algebra(self):
        files = export()
        validate(files)
        rows = list(csv.DictReader(files["manifest.tsv"].decode().splitlines(), delimiter="\t"))
        self.assertEqual(Counter(r["expected"] for r in rows), {"sat": 245, "unsat": 230})
        digests = [sha256(files[f'inputs/{r["case"]}.smt2'] + TRAILER).hexdigest() for r in rows]
        self.assertEqual(
            sha256(("\n".join(digests) + "\n").encode()).hexdigest(),
            "31007e1fd44b152ae4913c6e8b7d3b97c1b23a359ba69d9e970d31465cef8ed3",
        )

    def test_bad_point_and_rehashed_false_contradiction(self):
        files = export()
        labels = files["labels.tsv"]
        files["labels.tsv"] = labels.replace(b'{"x":1,"y":1,"z":0}', b'{"x":0,"y":0,"z":0}', 1)
        with self.assertRaisesRegex(ValueError, "ind-wide-vacuous-false-7"):
            validate(files)
        path = "inputs/ind-shell-plain-5.smt2"
        before = sha256(files[path]).hexdigest()
        files[path] = files["inputs/ind-shell-lost-5.smt2"]
        after = sha256(files[path]).hexdigest()
        files["labels.tsv"] = labels.replace(before.encode(), after.encode())
        with self.assertRaisesRegex(ValueError, "ind-shell-plain-5"):
            validate(files)

    def test_read_only_check_rejects_stale_input_and_edited_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            materialize(directory, check=False)
            stale = directory / "inputs" / "old.smt2"
            stale.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "unexpected input"):
                materialize(directory, check=True)
            stale.unlink()
            path = directory / "manifest.tsv"
            path.write_bytes(path.read_bytes().replace(b"\tsat\n", b"\tunsat\n", 1))
            with self.assertRaisesRegex(ValueError, "manifest.tsv"):
                materialize(directory, check=True)

    def test_wrong_decision_and_missing_reason_are_errors(self):
        sat = b'sat\n(:tier "model")\n(:decided-by "Probe")\n(:reason-unknown "")\n'
        self.assertEqual(parse(sat, "sat"), ("sat", "model", "Probe", ""))
        with self.assertRaises(ValueError):
            parse(sat, "unsat")
        with self.assertRaises(ValueError):
            parse(sat.replace(b"sat", b"unknown", 1), "sat")
