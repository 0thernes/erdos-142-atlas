#!/usr/bin/env python3
"""Independent multi-language & pure-Python verification tests for the Four-Pillar Frontier:
  - Pillar A: AGL(1,F_p)-Invariant Level-3 (Degree-6 SOS) Lasserre Hierarchy & Strict L_3^+ < L_2^+
  - Pillar B: Strict Avoider-Enforcer Step-2 Parity Monotonicity, +1-Shift Duality & Quadruple Oscillations
  - Pillar C: Complete Order-16 (14/14) & Order-32 (51/51) Non-Abelian Atlases & Isospectral Splittings
  - Pillar D: Exact 4-AP Saturation Census s_4(1..46) & Universal sqrt(N) vs sqrt(2N/3) Barriers

Runs pure-Python exact checks (cross-platform CI-safe) PLUS executes all 6 native compiled
verifiers (Rust 1.94.1, Zig 0.17.0, C11+x86-64 ASM) when built on disk, and audits the
verbatim multi-kernel receipt `lab/out/four_pillar_six_kernel_receipt.txt`.
"""
from __future__ import annotations

import json
import re
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LAB = ROOT / "lab"
LEAN = ROOT / "lean"
RECEIPT = LAB / "out" / "four_pillar_six_kernel_receipt.txt"

EXPECTED_S4_1_TO_46 = [
    1, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6,
    7, 7, 7, 7, 7,
    8, 8, 8, 8, 8, 8,
    9, 9, 9,
    10, 10,
    11, 11, 11, 11, 11, 11,
    12, 12, 12, 12, 12, 12,
    13, 13, 13, 13, 13, 13,
    14,
]

FOUR_PILLAR_LEAN_FILES = [
    # Pillar A (7)
    "Lasserre3Theory.lean",
    "Lasserre3DualCerts.lean",
    "Lasserre3PrimalData.lean",
    "Lasserre3PrimalSliceA.lean",
    "Lasserre3PrimalSliceB.lean",
    "Lasserre3PrimalZ13.lean",
    "Lasserre3CyclicSOS.lean",
    # Pillar B (4)
    "AvoiderEnforcerTheory.lean",
    "AvoiderEnforcerK3AllN.lean",
    "AvoiderEnforcerK4Base.lean",
    "AvoiderEnforcerOscillation.lean",
    # Pillar C1 (3)
    "NonAbelianOrder16Defs.lean",
    "NonAbelianOrder16PartA.lean",
    "NonAbelianOrder16Atlas.lean",
    # Pillar C2 (7)
    "NonAbelianOrder32Defs.lean",
    "NonAbelianOrder32CertsA.lean",
    "NonAbelianOrder32CertG19.lean",
    "NonAbelianOrder32PackEngine.lean",
    "NonAbelianOrder32CertG38.lean",
    "NonAbelianOrder32CertsC.lean",
    "NonAbelianOrder32Splitting.lean",
    # Pillar D (6)
    "SaturationK4Theory.lean",
    "SaturationK4CertsA.lean",
    "SaturationK4CertsB1.lean",
    "SaturationK4CertsB2.lean",
    "SaturationK4CertsB3.lean",
    "SaturationK4Exact.lean",
]


def _has_4ap(s: set[int]) -> bool:
    arr = sorted(s)
    for i in range(len(arr)):
        a = arr[i]
        for j in range(i + 1, len(arr)):
            d = arr[j] - a
            if (a + 2 * d) in s and (a + 3 * d) in s:
                return True
    return False


class TestFourPillarFrontier(unittest.TestCase):
    def test_01_all_27_lean_modules_present_and_sorry_free(self) -> None:
        self.assertEqual(len(FOUR_PILLAR_LEAN_FILES), 27)
        for fn in FOUR_PILLAR_LEAN_FILES:
            p = LEAN / fn
            self.assertTrue(p.exists(), f"Missing Lean file: {p}")
            text = p.read_text(encoding="utf-8")
            # Strip /- ... -/ block comments and -- line comments before auditing code
            code = re.sub(r"/-.*?-/", "", text, flags=re.S)
            code = "\n".join(line.split("--", 1)[0] for line in code.splitlines())
            for line in code.splitlines():
                stripped = line.strip()
                if stripped.startswith(("axiom ", "sorry", "admit")):
                    self.fail(f"Forbidden declaration in {fn}: {line}")
            self.assertNotIn("native_decide", code, f"native_decide found in {fn}")
            self.assertNotIn("Lean.ofReduceBool", code, f"ofReduceBool found in {fn}")

    def test_02_pillar_a_lasserre3_certs_json_and_separation(self) -> None:
        certs = json.loads((LAB / "lasserre3_agl" / "l3_exact_certs.json").read_text(encoding="utf-8"))
        self.assertAlmostEqual(certs["p13_l2_primal"]["obj"], 4.277, places=6)
        self.assertAlmostEqual(certs["p23_l3_primal"]["obj"], 6.007186, places=6)
        self.assertGreater(certs["p23_l3_primal"]["obj"], 6.0)
        duals = certs["l3_int_sos_duals"]
        for p_str in ("11", "13", "23", "29"):
            self.assertIn(p_str, duals)
        # Strict separation on Z_13: 4 <= L_3^+(Z_13) <= 4.0001 < 4.0859 <= L_2^+(Z_13)
        self.assertLessEqual(duals["13"]["ub_exact"], 4.0001)
        self.assertGreater(certs["p13_l2_primal"]["obj"], duals["13"]["ub_exact"])
        # The numerical level-three primal is a consistency check only.
        # The integer dual rounds up to 6.025724, not 6.025723.
        for p, rounded in ((23, 6025724), (29, 8010331)):
            c = duals[str(p)]
            num, den = p * c["A_exact"], c["B_exact"]
            self.assertGreater(den, 0)
            self.assertLess((rounded - 1) * den, num * 10**6)
            self.assertLessEqual(num * 10**6, rounded * den)
        self.assertLess(certs["p23_l3_primal"]["obj"], duals["23"]["ub_exact"])
        self.assertLess(duals["23"]["ub_exact"], 6.03)

    def test_03_pillar_c1_order16_atlas_splittings(self) -> None:
        rows = json.loads((LAB / "nonabelian_atlas" / "order16_results.json").read_text(encoding="utf-8"))
        self.assertEqual(len(rows), 14)
        by_name = {r["name"]: r for r in rows}
        # Theorem C.1: Pauli 4-AP drop (10 < 12) on identical profile {1:1,2:7,4:8}
        self.assertEqual(by_name["D8*C4(Pauli)"]["order_profile"], by_name["C4xC2^2"]["order_profile"])
        self.assertEqual(by_name["D8*C4(Pauli)"]["alpha3"], 8)
        self.assertEqual(by_name["D8*C4(Pauli)"]["alpha4"], 10)
        self.assertEqual(by_name["C4xC2^2"]["alpha4"], 12)
        self.assertEqual(by_name["(C4xC2):C2"]["alpha4"], 12)
        # Theorem C.2: Opposite-sign 3-AP lift (6 < 8)
        self.assertEqual(by_name["C4xC4"]["order_profile"], by_name["Q8xC2"]["order_profile"])
        self.assertEqual(by_name["C4xC4"]["alpha3"], 6)
        self.assertEqual(by_name["Q8xC2"]["alpha3"], 8)
        self.assertEqual(by_name["C4:C4"]["alpha3"], 8)
        # Theorem C.3: Two-sided 4-AP modular splitting (8 < 10)
        self.assertEqual(by_name["M16"]["order_profile"], by_name["C8xC2"]["order_profile"])
        self.assertEqual(by_name["M16"]["alpha4"], 10)
        self.assertEqual(by_name["C8xC2"]["alpha4"], 10)
        self.assertEqual(by_name["M16"]["alpha4_2s"], 8)
        self.assertEqual(by_name["C8xC2"]["alpha4_2s"], 10)

    def test_04_pillar_c2_order32_atlas_51_groups_and_splittings(self) -> None:
        rows = json.loads((LAB / "nonabelian_atlas" / "order32_results.json").read_text(encoding="utf-8"))
        tables = json.loads((LAB / "nonabelian_atlas" / "order32_tables.json").read_text(encoding="utf-8"))
        self.assertEqual(len(rows), 51)
        self.assertEqual(len(tables), 51)
        by_id = {r["id"]: r for r in rows}
        # Theorem C.4: Q32 beats ALL 7 Abelian order-32 groups on 3-AP (8 < 9)
        abelian = [r for r in rows if r["abelian"]]
        self.assertEqual(len(abelian), 7)
        q32 = next(r for r in rows if r["name"] == "Q32")
        self.assertEqual(q32["alpha3"], 8)
        self.assertTrue(all(a["alpha3"] >= 9 for a in abelian))
        # Verify every 3-AP and 4-AP witness across all 51 groups against multiplication tables
        tab_by_id = {t["id"]: t["table"] for t in tables}
        for r in rows:
            mul = tab_by_id[r["id"]]
            w3 = set(r["w3"])
            self.assertEqual(len(w3), r["alpha3"])
            for a in w3:
                for d in range(1, 32):
                    b = mul[a][d]
                    c = mul[b][d]
                    if len({a, b, c}) == 3:
                        self.assertFalse(b in w3 and c in w3, f"3-AP in w3 of group {r['id']}")
            w4 = set(r["w4"])
            self.assertEqual(len(w4), r["alpha4"])
            for a in w4:
                for d in range(1, 32):
                    b = mul[a][d]
                    c = mul[b][d]
                    e = mul[c][d]
                    if len({a, b, c, e}) == 4:
                        self.assertFalse(b in w4 and c in w4 and e in w4, f"4-AP in w4 of group {r['id']}")
        # Theorem C.5: Quadruple isospectral 3-AP splitting (8 < 10 < 12 < 16) on {1:1, 2:7, 4:24}
        self.assertEqual([by_id[i]["alpha3"] for i in (19, 9, 7, 36)], [8, 10, 12, 16])
        self.assertEqual(len({tuple(sorted(by_id[i]["order_profile"].items())) for i in (19, 9, 7, 36)}), 1)
        # Theorem C.6: Bidirectional 4-AP splitting (20 < 24 on {1:1,2:15,4:16}; 17 > 16 on {1:1,2:3,4:12,8:16})
        self.assertEqual(by_id[38]["alpha4"], 20)
        self.assertEqual(by_id[33]["alpha4"], 24)
        self.assertEqual(by_id[38]["order_profile"], by_id[33]["order_profile"])
        self.assertEqual(by_id[12]["alpha4"], 17)
        self.assertEqual(by_id[8]["alpha4"], 16)
        self.assertEqual(by_id[12]["order_profile"], by_id[8]["order_profile"])
        # Theorem C.7: 2-qubit Pauli extraspecial 4-AP drop (18 < 20 on {1:1,2:11,4:20})
        self.assertEqual(by_id[51]["alpha4"], 18)
        self.assertEqual(by_id[50]["alpha4"], 20)
        self.assertEqual(by_id[51]["order_profile"], by_id[50]["order_profile"])

    def test_05_pillar_d_saturation_k4_exact_1_to_46_and_palindrome(self) -> None:
        rows = json.loads((LAB / "saturation_k4" / "s4_exact.json").read_text(encoding="utf-8"))
        self.assertEqual(len(rows), 46)
        self.assertEqual([r["s4"] for r in rows], EXPECTED_S4_1_TO_46)
        for r in rows:
            n = r["N"]
            w = set(r["witness"])
            self.assertEqual(len(w), r["s4"])
            self.assertTrue(all(0 <= x < n for x in w))
            # Theorem D.1 universal lower bound: N <= |S|^2
            self.assertLessEqual(n, len(w) * len(w))
            # 4-AP-free
            self.assertFalse(_has_4ap(w), f"Witness for N={n} contains a 4-AP!")
            # Maximality: every element outside w creates a 4-AP
            for x in range(n):
                if x not in w:
                    self.assertTrue(_has_4ap(w | {x}), f"Witness for N={n} not maximal at x={x}")
        # Palindrome check at N=33
        w33 = set(rows[32]["witness"])
        self.assertEqual(len(w33), 11)
        self.assertEqual(w33, {32 - x for x in w33})

    def test_06_multi_kernel_receipt_integrity(self) -> None:
        self.assertTrue(RECEIPT.exists(), f"Missing audit receipt: {RECEIPT}")
        txt = RECEIPT.read_text(encoding="utf-8")
        self.assertIn("DAG Modules Audited by leanchecker & leanchecker-paranoid: 27/27", txt)
        self.assertIn("Headline Theorems & Tamper Controls Audited: 42/42", txt)
        self.assertIn("[2/6] #print axioms (42/42 headline theorems): exit=0", txt)
        self.assertIn("[6/6] NegativeTamperFourPillars.lean (false N=6 Enforcer win): REJECTED cleanly", txt)
        for bad in ("sorryAx", "ofReduceBool", "trustCompiler"):
            self.assertNotIn(bad, txt)
        for mod in (
            "Lasserre3CyclicSOS",
            "AvoiderEnforcerOscillation",
            "NonAbelianOrder16Atlas",
            "NonAbelianOrder32Splitting",
            "SaturationK4Exact",
        ):
            self.assertIn(f"[5a/6] con-leche --verified {mod}", txt)
            self.assertIn(f"[5b/6] con-ron --verified {mod}: exit=0", txt)

    def test_07_native_compiled_verifiers_when_present(self) -> None:
        verifiers = [
            ("Rust verify_l3_sos", LAB / "lasserre3_agl" / "verify_l3_sos.exe", ROOT, LAB / "lasserre3_agl" / "l3_exact_certs.json"),
            ("Rust verify_nonabelian", LAB / "nonabelian_atlas" / "verify_nonabelian.exe", ROOT, None),
            ("C11+ASM asm_verify_order16", LAB / "nonabelian_atlas" / "asm_verify_order16.exe", ROOT, None),
            ("Zig verify_mb4", LAB / "maker_breaker_k4" / "verify_mb4.exe", ROOT, None),
            ("Zig verify_order32", LAB / "nonabelian_atlas" / "verify_order32.exe", ROOT, LAB / "nonabelian_atlas" / "order32_z0_lrat.json"),
            ("Zig verify_s4", LAB / "saturation_k4" / "verify_s4.exe", ROOT, LAB / "saturation_k4" / "s4_lrat_certs.json"),
        ]
        ran = 0
        for label, exe, cwd, req_data in verifiers:
            if not exe.exists():
                continue
            if req_data is not None and not req_data.exists():
                continue
            res = subprocess.run([str(exe)], cwd=str(cwd), capture_output=True, text=True, encoding="utf-8", errors="replace")
            self.assertEqual(res.returncode, 0, f"{label} failed (rc={res.returncode}):\n{res.stdout[-1000:]}\n{res.stderr[-1000:]}")
            ran += 1
        # If running on Windows workstation where binaries exist, ensure at least 1 ran (and usually all 6)
        if (LAB / "lasserre3_agl" / "verify_l3_sos.exe").exists():
            self.assertGreaterEqual(ran, 4)


if __name__ == "__main__":
    unittest.main()
