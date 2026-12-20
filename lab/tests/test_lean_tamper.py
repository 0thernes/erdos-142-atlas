# SPDX-License-Identifier: Apache-2.0
"""The Lean controls must reject the right claims for the right reasons."""

import json
import subprocess
import unittest

from scripts import check_lean_tamper as check


MIRROR = "neon4-dossier/lean/NegativeTamperTest.lean"
ROOT = "lean/NegativeTamperTest.lean"
ERROR = {
    "fileName": "NegativeTamperTest.lean",
    "pos": {"line": 12, "column": 2},
    "severity": "error",
    "data": "Tactic `decide` proved that the proposition\n"
            "  Neon4Erdos142.checkSatCertBool 17 Neon4Erdos142.satWitness16 "
            "Neon4Erdos142.cert16 = true\nis false",
}


def result(*messages, code=1, stderr=""):
    stdout = "\n".join(json.dumps(m) for m in messages)
    return subprocess.CompletedProcess([], code, stdout, stderr)


class LeanTamperTests(unittest.TestCase):
    def test_generic_omega_failure_requires_original_input(self):
        self.assertEqual(set(check.OMEGA_INPUTS), {
            fixture for fixture, messages in check.EXPECTED.items() if check.OMEGA in messages.values()
        })
        for fixture in check.OMEGA_INPUTS:
            with self.subTest(fixture=fixture):
                source = (check.ROOT / fixture).read_bytes().replace(b"\r\n", b"\n")
                check.validate_source(fixture, source)
                check.validate_source(fixture, source.replace(b"\n", b"\r\n"))
                changed = source.replace(b"= 17 := by", b"= 18 := by").replace(b"= 43 := by", b"= 44 := by")
                with self.assertRaises(ValueError):
                    check.validate_source(fixture, changed)

    def test_correct_rejection_and_distinct_projects(self):
        check.validate(MIRROR, result(ERROR))
        with self.assertRaises(ValueError):
            check.validate(ROOT, result(ERROR))

    def test_unexpected_exit_or_output(self):
        for bad in (
            result(ERROR, code=0), result(ERROR, code=2), result(ERROR, code=-9),
            result(ERROR, stderr="out of memory"), result(), result(ERROR, ERROR),
            result(ERROR, None), result(ERROR, {"severity": "warning"}),
            subprocess.CompletedProcess([], 1, "lake failed", ""),
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check.validate(MIRROR, bad)

    def test_unrelated_error_or_wrong_location(self):
        for change in (
            {"fileName": "Other.lean"}, {"pos": {"line": 12, "column": 3}},
            {"pos": {"line": 11, "column": 2}}, {"pos": None},
            {"severity": "warning"}, {"data": "unknown module prefix"},
            {"data": "deterministic timeout"}, {"data": "unexpected token"},
            {"data": ERROR["data"].replace("17", "18")},
        ):
            bad = {**ERROR, **change}
            with self.subTest(change=change):
                with self.assertRaises(ValueError):
                    check.validate(MIRROR, result(bad))
                with self.assertRaises(ValueError):
                    check.validate(MIRROR, result(ERROR, bad))

    def test_every_error_is_required_in_each_project(self):
        for fixture, expected in check.EXPECTED.items():
            messages = [
                dict(ERROR, fileName=fixture.split("/")[-1], pos={"line": row, "column": col},
                     data=text)
                for (row, col), text in expected.items()
            ]
            with self.subTest(fixture=fixture):
                check.validate(fixture, result(*reversed(messages)))
                for i in range(len(messages)):
                    with self.assertRaises(ValueError):
                        check.validate(fixture, result(*messages[:i], *messages[i + 1:]))
                    bad = messages.copy()
                    bad[i] = dict(bad[i], data="unknown identifier")
                    with self.assertRaises(ValueError):
                        check.validate(fixture, result(*bad))
                    if messages[i]["data"] == check.OMEGA:
                        bad[i] = dict(bad[i], data="omega could not prove the goal:\nunrelated failure")
                        with self.assertRaises(ValueError):
                            check.validate(fixture, result(*bad))


if __name__ == "__main__":
    unittest.main()
