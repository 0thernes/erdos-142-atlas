# SPDX-License-Identifier: Apache-2.0
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location("lrat_replay", Path(__file__).with_name("lrat_replay.py"))
assert SPEC and SPEC.loader
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)

SOURCE = dict(k=3, N=4, claimed_r=3, cnf_sha256="0" * 64, proof_sha256="1" * 64)
TOOLS = dict(drat_trim="2" * 64, cake_lpr="3" * 64)
RECEIPT = dict(SOURCE, threshold=4, cnf_sha256_match=True, drup_sha256_match=True,
               drat_trim="VERIFIED", cake_lpr="s VERIFIED UNSAT", lrat_sha256="4" * 64,
               lrat_bytes=1, tool_hashes=TOOLS)
CASES = {replay.key(SOURCE): SOURCE}


class TestReplay(unittest.TestCase):
    def test_drup_bytes_for_empty_and_nonempty_proofs(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "proof.drup"
            replay.write_drup(path, [])
            self.assertEqual(path.read_bytes(), b"\n")
            self.assertEqual(replay.sha(path), replay.rows()[(3, 4, 3)]["proof_sha256"])
            replay.write_drup(path, ["2 0", "0"])
            self.assertEqual(path.read_bytes(), b"2 0\n0\n")

    def test_exact_success_status_only(self):
        for code, status in [(1, "s VERIFIED"), (0, "s VERIFIED UNSAT"),
                             (0, "s NOT VERIFIED"), (0, "s VERIFIED\ns ERROR"),
                             (0, "s VERIFIED\n  s\tERROR"),
                             (0, "prefix s VERIFIED")]:
            with self.subTest(code=code, status=status), patch.object(
                replay.subprocess, "run", return_value=subprocess.CompletedProcess([], code, status, "")
            ), self.assertRaises(ValueError):
                replay.verified_call(["checker"], "s VERIFIED", 1)
        with patch.object(replay.subprocess, "run", return_value=subprocess.CompletedProcess(
            [], 0, "c stats\ns VERIFIED\nc done\n", ""
        )):
            replay.verified_call(["checker"], "s VERIFIED", 1)
        with patch.object(replay.subprocess, "run", side_effect=subprocess.TimeoutExpired("checker", 1)):
            with self.assertRaises(subprocess.TimeoutExpired):
                replay.verified_call(["checker"], "s VERIFIED", 1)

    def test_checkpoint_only_reuses_current_invariants(self):
        rejected = [dict(cnf_sha256_match=False), dict(drup_sha256_match=1),
                    dict(proof_sha256="9" * 64), dict(cake_lpr="s ERROR"),
                    dict(tool_hashes={}), dict(lrat_bytes=0), dict(threshold=3)]
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "receipts.jsonl"
            for change in rejected:
                with self.subTest(change=change):
                    p.write_text(json.dumps(dict(RECEIPT, **change)) + "\n", encoding="utf-8")
                    self.assertEqual(replay.matching_checkpoints(p, CASES, TOOLS), set())
            p.write_text(json.dumps(RECEIPT) + "\n", encoding="utf-8")
            self.assertEqual(replay.matching_checkpoints(p, CASES, TOOLS), set(CASES))
            with p.open("a", encoding="utf-8") as stream:
                stream.write(json.dumps(RECEIPT) + "\n")
            with self.assertRaisesRegex(ValueError, "duplicate"):
                replay.matching_checkpoints(p, CASES, TOOLS)

    def test_archive_exact_coverage(self):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            replay.main(["--check-archive"])
        self.assertIn("312 archived receipt records", out.getvalue())
        with tempfile.TemporaryDirectory() as temp:
            p = Path(temp) / "receipts.jsonl"
            p.write_text("", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing"):
                replay.archival_receipts(p, CASES)
            p.write_text(json.dumps(dict(RECEIPT, cnf_sha256_match=False)) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "invalid"):
                replay.archival_receipts(p, CASES)
            for change in (dict(proof_sha256="8" * 64), dict(lrat_sha256=int("9" * 64))):
                p.write_text(json.dumps(dict(RECEIPT, **change)) + "\n", encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "invalid"):
                    replay.archival_receipts(p, CASES)


    def test_balanced_shards_cover_archive_without_duplicates(self):
        cases = replay.rows()
        for workers in (1, 2, 4, 8):
            shards = replay.shard_cases(cases, workers)
            ids = [ident for shard in shards for ident, _ in shard]
            self.assertEqual(len(ids), len(set(ids)))
            self.assertEqual(set(ids), set(cases))
            historical = sorted(cases.values(), key=replay.historical_cost)
            old_peak = max(sum(map(replay.historical_cost, historical[i::workers]))
                           for i in range(workers))
            new_peak = max(sum(replay.historical_cost(row) for _, row in shard) for shard in shards)
            self.assertLessEqual(new_peak, old_peak + 1e-8)

    def test_small_cnf_semantics(self):
        """Exact projection onto point variables for independent small-instance oracle."""
        import importlib.util
        from itertools import combinations
        from unittest import SkipTest

        if importlib.util.find_spec("pysat") is None:
            raise SkipTest("PySAT is required for the small CNF semantics test")
        from pysat.solvers import Solver

        enc_path = Path(__file__).resolve().parents[1] / "g2_sat_cert.py"
        spec = importlib.util.spec_from_file_location("g2_sat_cert", enc_path)
        assert spec and spec.loader
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        for k, n in ((3, 4), (3, 7), (4, 6), (5, 6), (6, 6)):
            for threshold in range(n + 1):
                with Solver(name="glucose4", bootstrap_with=module.cnf(k, n, threshold).clauses) as solver:
                    for mask in range(1 << n):
                        chosen = [i for i in range(1, n + 1) if (mask >> (i - 1)) & 1]
                        ap_free = all(
                            any(ys[i + 1] - ys[i] != ys[1] - ys[0] for i in range(1, k - 1))
                            for ys in combinations(chosen, k)
                        )
                        pinned = [i if i in chosen else -i for i in range(1, n + 1)]
                        self.assertEqual(solver.solve(assumptions=pinned), len(chosen) >= threshold and ap_free,
                                         (k, n, threshold, chosen))


if __name__ == "__main__":
    unittest.main()
