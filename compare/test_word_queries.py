"""Run with python3 -m unittest discover -s compare."""
import tempfile
import unittest
from pathlib import Path

from word_predicates_persistent import partition, request


class SessionPartitions(unittest.TestCase):
    def test_disjoint_reproducible_splits_keep_the_default_order(self):
        cases = list(range(345))
        groups = [partition(cases, i, 4) for i in range(4)]
        self.assertEqual([len(g) for g in groups], [87, 86, 86, 86])
        self.assertEqual(sorted(x for g in groups for x in g), list(range(345)))
        self.assertEqual(partition(cases, 2, 4), groups[2])
        self.assertEqual(partition(cases, 0, 1), list(range(345)))

    def test_rejects_empty_or_out_of_range_partitions(self):
        for index, count in ((-1, 1), (2, 2), (0, 0), (0, 4)):
            with self.subTest(index=index, count=count), self.assertRaises(ValueError):
                partition([1, 2, 3], index, count)


class PersistentRequest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "query.smt2"

    def frame(self, body):
        self.path.write_bytes(b"(set-logic QF_BV)\n" + body + b"(check-sat)\n")
        return request(self.path)

    def test_scoped_body_preserves_blank_lines_and_quoted_symbols(self):
        body = (b"(declare-const |x) (y| (_ BitVec 1))\n"
                b"(define-fun root0 () (_ BitVec 1) |x) (y|)\n\n"
                b"(assert (= root0 #b0))\n")
        self.assertEqual(self.frame(body), b"(push 1)\n" + body + b"(check-sat)\n(pop 1)\n")

    def test_rejects_extra_commands_and_incomplete_terms(self):
        for body in (b"(assert true) (push 1)", b"(assert true)\n\n(pop 1)",
                     b"(assert true)\n(check-sat)", b"(assert true) (assert true)",
                     b"(assert (= |missing #b0))", b"(assert true", b"(assert true))",
                     b"(assert true) ; (pop 1)", b"(define-fun f () Bool true)"):
            with self.subTest(body=body), self.assertRaises(ValueError):
                self.frame(body + b"\n")
