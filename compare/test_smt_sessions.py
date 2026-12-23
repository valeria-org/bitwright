"""Regression checks for the CLI comparison. No external solver required."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from smt_sessions import (
    Session, arithmetic_sessions, array_sessions, capacity_sessions, closure_sessions, datatype_sessions,
    string_sessions, circuit_sessions, extension_sessions, ufdt_sessions, root_sessions, layout_sessions,
    row_sessions, rounded_sessions,
    discrete_sessions, division_sessions,
    function_sessions, measure, memory_sessions, mixed_sessions, nonlinear_sessions,
    numeric_sessions, quadratic_sessions, real_product_sessions, scheduling_sessions, sessions, trial,
)


class SmtSessions(unittest.TestCase):
    def test_every_check_has_a_known_answer(self):
        cases = list(sessions())
        self.assertEqual(len(cases), 16)
        self.assertEqual(len({case.name for case in cases}), len(cases))
        for case in cases:
            self.assertLessEqual(set(case.answers), {"s", "u"})
            self.assertEqual(case.text().count("(check-sat)"), len(case.expected()))

    def test_numeric_workloads_include_every_assumption(self):
        cases = list(arithmetic_sessions())
        self.assertEqual(len(cases), 20)
        self.assertEqual(len({case.name for case in cases}), len(cases))
        for case in cases:
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
        one = Session("assuming", "QF_LIA", ["(check-sat-assuming (true))"])
        self.assertNotIn("(check-sat)", one.text())

    def test_function_workloads_have_distinct_names_and_known_answers(self):
        cases = list(function_sessions())
        self.assertEqual(len(cases), 15)
        all_cases = [*sessions(), *arithmetic_sessions(), *cases]
        self.assertEqual(len({case.name for case in all_cases}), len(all_cases))
        for case in cases:
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
            self.assertLessEqual(set(case.answers), {"s", "u"})

    def test_array_workloads_count_scopes_and_assumptions(self):
        cases = list(array_sessions())
        self.assertEqual(len(cases), 8)
        all_cases = [*sessions(), *arithmetic_sessions(), *function_sessions(), *cases]
        self.assertEqual(len({case.name for case in all_cases}), len(all_cases))
        for case in cases:
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
            self.assertLessEqual(set(case.answers), {"s", "u"})

    def test_real_extensions_restore_witnesses_after_contradictions(self):
        cases = list(extension_sessions())
        self.assertEqual(len({case.name for case in cases}), 20)
        for case in cases:
            self.assertEqual(case.logic, "QF_NRA")
            self.assertEqual(case.expected(), ["sat", "unsat", "sat"])
            self.assertEqual(case.text().count("(check-sat"), 3)

    def test_circuits_cover_word_equivalence_and_payload_patterns(self):
        cases = list(circuit_sessions())
        self.assertEqual(len({case.name for case in cases}), 12)
        self.assertEqual(sum(len(case.answers) for case in cases), 24)
        for case in cases:
            self.assertEqual(case.logic, "QF_ABV")
            self.assertEqual(case.text().count("(check-sat)"), len(case.answers))
            if case.name.startswith("payload-"):
                self.assertEqual(case.expected(), ["sat", "unsat", "sat"])
                self.assertIn("(pop 1)", case.text())
            else:
                self.assertEqual(case.expected(), ["sat" if "mismatch" in case.name else "unsat"])

    def test_string_sessions_exercise_text_and_length_constraints(self):
        new = list(string_sessions())
        self.assertEqual(len(new), 20)
        self.assertEqual(len({case.name for case in new}), len(new))
        self.assertEqual({case.logic for case in new}, {"QF_S", "QF_SLIA"})
        for case in new:
            text = case.text()
            self.assertTrue(case.name.startswith("string-"))
            self.assertEqual(case.expected(), ["sat", "unsat", "sat"])
            self.assertEqual(text.count("(check-sat"), 3)
            self.assertEqual(text.count("(push 1)"), text.count("(pop 1)"))


    def test_root_sessions_restore_an_exact_solution(self):
        cases = list(root_sessions())
        self.assertEqual(len(cases), 16)
        self.assertEqual(len({case.name for case in cases}), len(cases))
        for case in cases:
            self.assertEqual((case.logic, case.answers), ("QF_NRA", "sus"))
            self.assertEqual(case.text().count("(check-sat"), 3)
            self.assertEqual(case.text().count("(push 1)"), case.text().count("(pop 1)"))

    def test_row_and_rounding_sessions_restore_the_original_problem(self):
        for suite, count in [(row_sessions, 16), (rounded_sessions, 20)]:
            cases = list(suite())
            self.assertEqual(len(cases), count)
            self.assertEqual(len({case.name for case in cases}), len(cases))
            for case in cases:
                self.assertEqual(case.expected(), ["sat", "unsat", "sat"])
                self.assertEqual(case.text().count("(check-sat)"), 3)
                self.assertEqual(case.text().count("(push 1)"), 1)
                self.assertEqual(case.text().count("(pop 1)"), 1)

    def test_layout_sessions_cover_rotations_and_fixed_gaps(self):
        cases = list(layout_sessions())
        self.assertEqual(len(cases), 8)
        self.assertEqual(len({case.name for case in cases}), len(cases))
        for case in cases:
            self.assertEqual((case.logic, case.answers), ("QF_S", "us"))
            self.assertEqual(case.text().count("(check-sat)"), 2)
            self.assertEqual(case.text().count("(pop 1)"), 1)

    def test_ufdt_sessions_cover_models_and_scoped_congruence(self):
        cases = list(ufdt_sessions())
        self.assertEqual(len(cases), 16)
        self.assertEqual(len({case.name for case in cases}), len(cases))
        for case in cases:
            self.assertEqual(case.logic, "QF_UFDT")
            self.assertEqual(case.text().count("(check-sat)"), len(case.expected()))
            self.assertEqual(len(case.expected()), 3)
            self.assertEqual(set(case.expected()), {"sat", "unsat"})
            self.assertEqual(case.text().count("(push 1)"), case.text().count("(pop 1)"))

    def test_datatype_workloads_cover_recursion_selectors_and_cardinality(self):
        new = list(datatype_sessions())
        self.assertEqual(len(new), 16)
        self.assertEqual(len({case.name for case in new}), len(new))
        self.assertEqual(sum(len(case.answers) for case in new), 44)
        for case in new:
            text = case.text()
            self.assertTrue(case.name.startswith("datatype-"))
            self.assertEqual(case.logic, "QF_DT")
            self.assertEqual(text.count("(check-sat"), len(case.expected()))
            self.assertEqual(text.count("(push 1)"), text.count("(pop 1)"))
            self.assertEqual(set(case.expected()), {"sat", "unsat"})


    def test_quadratic_workloads_cover_both_signs_and_boundaries(self):
        new = list(quadratic_sessions())
        self.assertEqual(len(new), 16)
        self.assertEqual(len({case.name for case in new}), len(new))
        self.assertEqual(sum(len(case.answers) for case in new), 56)
        for case in new:
            text = case.text()
            self.assertTrue(case.name.startswith("quadratic-"))
            self.assertEqual(case.logic, "QF_NRA")
            self.assertEqual(text.count("(check-sat"), len(case.expected()))
            self.assertEqual(text.count("(push 1)"), text.count("(pop 1)"))
            self.assertEqual(set(case.expected()), {"sat", "unsat"})

    def test_numeric_workloads_include_wide_addresses_and_float_scopes(self):
        new = list(numeric_sessions())
        self.assertEqual(len(new), 18)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions(),
                 *scheduling_sessions(), *discrete_sessions(), *closure_sessions(), *memory_sessions(),
                 *real_product_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        self.assertEqual(sum(len(case.answers) for case in new), 30)
        for case in new:
            text = case.text()
            self.assertEqual(text.count("(check-sat"), len(case.expected()))
            self.assertEqual(text.count("(push 1)"), text.count("(pop 1)"))
            self.assertIn(case.logic, {"QF_FP", "QF_ABV", "QF_AUFBV"})
            if case.name.startswith(("wide-address-", "linear-float-")):
                self.assertEqual(case.expected(), ["sat", "unsat", "sat"])

    def test_real_product_workloads_have_matching_scopes_and_answers(self):
        new = list(real_product_sessions())
        self.assertEqual(len(new), 14)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions(),
                 *scheduling_sessions(), *discrete_sessions(), *closure_sessions(), *memory_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        for case in new:
            text = case.text()
            self.assertEqual(text.count("(check-sat"), len(case.expected()))
            self.assertEqual(text.count("(push 1)"), text.count("(pop 1)"))
            self.assertIn("unsat", case.expected())
            self.assertEqual(case.logic, "QF_UFNRA" if case.name == "real-functions" else "QF_NRA")

    def test_memory_workloads_keep_modular_read_guards_scoped(self):
        new = list(memory_sessions())
        self.assertEqual(len(new), 12)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions(),
                 *scheduling_sessions(), *discrete_sessions(), *closure_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        for case in new:
            expected = ["sat", "unsat", "sat"] if case.name.startswith("read-") else ["unsat"]
            self.assertEqual(case.expected(), expected)
            self.assertEqual(case.text().count("(check-sat)"), len(expected))
            self.assertEqual(case.logic, "QF_ABV")

    def test_closure_workloads_restore_the_original_interpretation(self):
        new = list(closure_sessions())
        self.assertEqual(len(new), 12)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions(),
                 *scheduling_sessions(), *discrete_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        for case in new[:3]:
            self.assertEqual(case.text().count("(check-sat"), 3)
            self.assertEqual(case.expected(), ["sat", "unsat", "sat"])
        for case in new[3:]:
            self.assertEqual(case.text().count("(check-sat)"), 4)
            self.assertEqual(case.expected(), ["sat", "unsat", "unsat", "sat"])

    def test_discrete_workloads_restore_a_feasible_assignment(self):
        new = list(discrete_sessions())
        self.assertEqual(len(new), 9)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions(),
                 *scheduling_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        for case in new:
            self.assertEqual(case.logic, "QF_LIA")
            self.assertEqual(case.text().count("(check-sat)"), 3)
            self.assertEqual(case.expected(), ["sat", "unsat", "sat"])

    def test_scheduling_workloads_tighten_and_restore_a_horizon(self):
        new = list(scheduling_sessions())
        self.assertEqual(len(new), 7)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions(), *division_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        self.assertEqual({case.logic for case in new}, {"QF_IDL", "QF_RDL"})
        for case in new:
            self.assertEqual(case.text().count("(check-sat)"), 3)
            self.assertEqual(case.expected(), ["sat", "unsat", "sat"])

    def test_division_workloads_cover_both_nonlinear_logics(self):
        new = list(division_sessions())
        self.assertEqual(len(new), 9)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions(), *nonlinear_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        self.assertEqual({case.logic for case in new}, {"QF_NIA", "QF_UFNIA"})
        for case in new:
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
            self.assertEqual(set(case.answers), {"s", "u"})

    def test_nonlinear_workloads_cover_integer_products(self):
        new = list(nonlinear_sessions())
        self.assertEqual(len(new), 8)
        prior = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(),
                 *mixed_sessions(), *capacity_sessions()]
        self.assertEqual(len({case.name for case in prior + new}), len(prior + new))
        for case in new:
            self.assertEqual(case.logic, "QF_NIA")
            self.assertIn("(* ", case.text())
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
            self.assertEqual(set(case.answers), {"s", "u"})

    def test_mixed_and_capacity_workloads_have_complete_expectations(self):
        new = [*mixed_sessions(), *capacity_sessions()]
        self.assertEqual(len(new), 11)
        all_cases = [*sessions(), *arithmetic_sessions(), *function_sessions(), *array_sessions(), *new]
        self.assertEqual(len({case.name for case in all_cases}), len(all_cases))
        for case in new:
            self.assertEqual(case.text().count("(check-sat"), len(case.expected()))
            self.assertLessEqual(set(case.answers), {"s", "u"})

    @unittest.skipUnless(sys.platform.startswith("linux"), "uses the Linux process timer")
    def test_cpu_timeout_and_complete_answer(self):
        cmd = [sys.executable, "-c"]
        done = trial([*cmd, "print('sat')"], ["sat"], 5, cpu=True)
        self.assertEqual(done["result"], "ok")
        self.assertGreater(done["ms"], 0)
        self.assertGreater(done["wall_ms"], 0)
        limit = trial([*cmd, "while True: pass"], ["sat"], 0.05, cpu=True)
        self.assertEqual(limit, {"result": "timeout"})

    @patch("smt_sessions.subprocess.run")
    def test_only_complete_answers_get_times(self, run):
        for text, expected in [
            ("sat\nunsat\n", "ok"),
            ("unknown\nunsat\n", "unknown"),
            ("sat\n", "mismatch"),
            ("unsat\nsat\n", "mismatch"),
            ('(error "unsupported")\nsat\nunsat\n', "error"),
        ]:
            run.return_value = subprocess.CompletedProcess([], 0, text, "")
            result = trial([], ["sat", "unsat"], 1)
            self.assertEqual(result["result"], expected)
            self.assertEqual("ms" in result, expected == "ok")

    @patch("smt_sessions.subprocess.run")
    def test_timeout_keeps_other_executable_running(self, run):
        ok = subprocess.CompletedProcess([], 0, "sat\n", "")
        run.side_effect = [ok, ok, subprocess.TimeoutExpired([], 1), ok, ok]
        with tempfile.TemporaryDirectory() as tmp:
            case = Session("empty", "QF_BV", [])
            commands = {"candidate": ["one"], "baseline": ["two"]}
            a, b = measure(case, Path(tmp, "input.smt2"), commands, 3, 1)
        self.assertEqual([call.args[0][0] for call in run.call_args_list],
                         ["one", "two", "two", "one", "one"])
        self.assertEqual(a["result"], "ok")
        self.assertEqual(len(a["trials"]), 3)
        self.assertEqual(b["result"], "timeout")
        self.assertIsNone(b["median_ms"])
