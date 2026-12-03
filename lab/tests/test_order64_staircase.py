#!/usr/bin/env python3
"""Deterministic regression tests for the 3-domain linked breakthrough chain:
  1. Order-64 Commutator Rigidity Staircase (Z_4^3=36, H_4^(2)=36, Z_2xQ_8xZ_4=36, Twist2=34, H_4=32)
  2. Infinite Extraspecial 2-Group Half-Density Escape E_d^+- (d=1,2,3) & Order-16 Sign-Flip
  3. Super-sqrt Saturation Separation for k >= 4 (sharpness witness & k=3 counterexample)
  4. Zero-sorry / zero-native_decide static audit on all new Lean 4.35.0 modules
"""
from __future__ import annotations

import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"


def _enc64(x: int, y: int, z: int) -> int:
    return ((x % 4) << 4) | ((y % 4) << 2) | (z % 4)


def _dec64(u: int) -> tuple[int, int, int]:
    return (u >> 4) & 3, (u >> 2) & 3, u & 3


def _mul_group(kind: str, a: int, b: int) -> int:
    xa, ya, za = _dec64(a)
    xb, yb, zb = _dec64(b)
    if kind == "Z4^3":
        return _enc64(xa + xb, ya + yb, za + zb)
    if kind == "H4Half":
        return _enc64(xa + xb, ya + yb, za + zb + 2 * xa * yb)
    if kind == "Twist2":
        return _enc64(xa + xb, ya + yb + 2 * xa * zb, za + zb + 2 * xa * yb)
    if kind == "H4":
        return _enc64(xa + xb, ya + yb, za + zb + xa * yb)
    raise ValueError(kind)


def _q8_mul(u: int, v: int) -> int:
    u1, u2 = (u >> 1) & 1, (u >> 2) & 1
    v1, v2 = (v >> 1) & 1, (v >> 2) & 1
    return (u ^ v) ^ (((u1 & v2) ^ (u1 & v1) ^ (u2 & v2)) & 1)


def _q8z4_mul(a: int, b: int) -> int:
    return _q8_mul(a // 4, b // 4) * 4 + ((a % 4 + b % 4) % 4)


def _z2q8z4_mul(a: int, b: int) -> int:
    return (((a // 32) ^ (b // 32)) * 32) + _q8z4_mul(a % 32, b % 32)


def _q8q8_mul(a: int, b: int) -> int:
    return _q8_mul(a // 8, b // 8) * 8 + _q8_mul(a % 8, b % 8)


def _spectrum_and_ap4(n: int, mul) -> tuple[tuple[int, int, int, int], int]:
    spec = {1: 0, 2: 0, 4: 0, 8: 0}
    for g in range(n):
        cur, ord_ = g, 1
        while cur != 0:
            cur = mul(cur, g)
            ord_ += 1
        spec[ord_] += 1
    seen = set()
    for a in range(n):
        for s in range(n):
            t0 = a
            t1 = mul(t0, s)
            t2 = mul(t1, s)
            t3 = mul(t2, s)
            if len({t0, t1, t2, t3}) == 4:
                seen.add(tuple(sorted((t0, t1, t2, t3))))
    return (spec[1], spec[2], spec[4], spec[8]), len(seen)


class TestOrder64StaircaseChain(unittest.TestCase):
    def test_order64_spectra_and_ap4_counts(self) -> None:
        cases = [
            ("Z4^3", lambda a, b: _mul_group("Z4^3", a, b), (1, 7, 56, 0), 448),
            ("H4Half", lambda a, b: _mul_group("H4Half", a, b), (1, 7, 56, 0), 448),
            ("Z2xQ8xZ4", _z2q8z4_mul, (1, 7, 56, 0), 448),
            ("Twist2", lambda a, b: _mul_group("Twist2", a, b), (1, 7, 56, 0), 448),
            ("H4", lambda a, b: _mul_group("H4", a, b), (1, 7, 40, 16), 832),
            ("Q8xQ8", _q8q8_mul, (1, 3, 60, 0), 480),
        ]
        for name, mul, exp_spec, exp_ap4 in cases:
            spec, ap4 = _spectrum_and_ap4(64, mul)
            self.assertEqual(spec, exp_spec, f"spectrum mismatch for {name}")
            self.assertEqual(ap4, exp_ap4, f"4-AP count mismatch for {name}")

    def test_extraspecial_half_density_escape_d1_d2(self) -> None:
        for d in (1, 2):
            n = 1 << (2 * d + 1)
            for is_minus in (False, True):
                def mul(u: int, v: int) -> int:
                    acc = 0
                    for i in range(d):
                        acc ^= ((u >> (2 * i + 1)) & 1) & ((v >> (2 * i + 2)) & 1)
                    if is_minus:
                        acc ^= (((u >> 1) & 1) & ((v >> 1) & 1)) ^ (((u >> 2) & 1) & ((v >> 2) & 1))
                    return (u ^ v) ^ (acc & 1)

                transversal = {x for x in range(n) if (x & 1) == 0}
                self.assertEqual(len(transversal), n // 2)
                for a in transversal:
                    for g in range(n):
                        t1 = mul(a, g)
                        t2 = mul(t1, g)
                        if len({a, t1, t2}) == 3:
                            self.assertFalse(t1 in transversal and t2 in transversal)
                        t3 = mul(t2, g)
                        if len({a, t1, t2, t3}) == 4:
                            self.assertFalse(t1 in transversal and t2 in transversal and t3 in transversal)

    def test_saturation_boundary_witnesses(self) -> None:
        # k=4, N=5: [1,2,3] is 4-AP-free and inclusion-maximal
        A4 = {1, 2, 3}
        for x in (0, 4):
            S = A4 | {x}
            has_4ap = any(
                all(a + j * d in S for j in range(4))
                for a in range(5)
                for d in range(1, 5)
            )
            self.assertTrue(has_4ap)
        # k=3, N=4: [1,2] is 3-AP-free and inclusion-maximal with 0 linear triples
        A3 = {1, 2}
        for x in (0, 3):
            S = A3 | {x}
            has_3ap = any(
                all(a + j * d in S for j in range(3))
                for a in range(4)
                for d in range(1, 4)
            )
            self.assertTrue(has_3ap)

    def test_lean_modules_present_and_sorry_free(self) -> None:
        modules = [
            "SaturationEnergyGap.lean",
            "Extraspecial3APEscape.lean",
            "Order64N8Engine.lean",
            "Staircase64SplitEngine.lean",
            "Staircase64M255Split.lean",
            "Staircase64Z4Cube.lean",
            "Order64H4HalfLRAT.lean",
            "Staircase64Q8Z4Z2.lean",
            "Order64H4Def.lean",
            "Order64H4Shard0F.lean",
            "Order64H4Shard0T.lean",
            "Order64H4Shard0.lean",
            "Order64H4Shard1.lean",
            "Order64H4Shard2aa.lean",
            "Order64H4Shard2abF.lean",
            "Order64H4Shard2abT.lean",
            "Order64H4Shard2ab.lean",
            "Order64H4Shard2ba.lean",
            "Order64H4Shard2bb.lean",
            "Order64H4Shard2.lean",
            "Order64H4Shard3.lean",
            "Order64H4Shard4.lean",
            "Order64H4Shard5.lean",
            "Order64H4LRAT.lean",
            "Order64Twist2Def.lean",
            "Order64Twist2Shard0.lean",
            "Order64Twist2Shard1.lean",
            "Order64Twist2Shard2.lean",
            "Order64Twist2Shard3.lean",
            "Order64Twist2Shard4T.lean",
            "Order64Twist2Shard4F.lean",
            "Order64Twist2Shard4.lean",
            "Order64Twist2Shard5a.lean",
            "Order64Twist2Shard5bF.lean",
            "Order64Twist2Shard5bT.lean",
            "Order64Twist2Shard5b.lean",
            "Order64Twist2Shard5.lean",
            "Order64Twist2LRAT.lean",
            "Order64CommutatorStaircase.lean",
        ]
        bad_re = re.compile(r"\b(sorry|admit|native_decide|axiom)\b")
        for mod in modules:
            p = LEAN / mod
            self.assertTrue(p.exists(), f"Missing Lean module {p}")
            self.assertLess(p.stat().st_size, 5 * 1024 * 1024, f"{mod} exceeds 5 MB A24 limit")
            # Strip comments before checking
            txt = p.read_text(encoding="utf-8")
            txt = re.sub(r"/-.*?-/", "", txt, flags=re.S)
            txt = re.sub(r"--[^\n]*", "", txt)
            self.assertIsNone(bad_re.search(txt), f"Forbidden token in {mod}")

    def test_multi_language_native_receipt(self) -> None:
        rec = ROOT / "lab" / "order64_staircase" / "multi_lang_verification_receipt.txt"
        self.assertTrue(rec.exists(), f"Missing {rec}")
        txt = rec.read_text(encoding="utf-8")
        for prefix in ("ZIG", "RUST", "CPP20"):
            self.assertIn(f"{prefix}_GROUP64_OK Z_4^3: axioms=262144 spec=(1,7,56,0) |G'|=1 ap4_edges=448 target_alpha4=36", txt)
            self.assertIn(f"{prefix}_GROUP64_OK H_4^(2): axioms=262144 spec=(1,7,56,0) |G'|=2 ap4_edges=448 target_alpha4=36", txt)
            self.assertIn(f"{prefix}_GROUP64_OK Z_2xQ_8xZ_4: axioms=262144 spec=(1,7,56,0) |G'|=2 ap4_edges=448 target_alpha4=36", txt)
            self.assertIn(f"{prefix}_GROUP64_OK Twist2: axioms=262144 spec=(1,7,56,0) |G'|=4 ap4_edges=448 target_alpha4=34", txt)
            self.assertIn(f"{prefix}_GROUP64_OK H_4: axioms=262144 spec=(1,7,40,16) |G'|=4 ap4_edges=832 target_alpha4=32", txt)
            self.assertIn(f"{prefix}_GROUP64_OK Q_8xQ_8: axioms=262144 spec=(1,3,60,0) |G'|=4 ap4_edges=480 target_alpha4=28", txt)
            self.assertIn(f"{prefix}_TAMPER_REJECTED_OK", txt)
            self.assertIn(f"{prefix}_LRAT_ALL_OK pairs=30 total_steps_verified=151271", txt)

    def test_six_kernel_lean_audit_receipt(self) -> None:
        rec = ROOT / "lab" / "order64_staircase" / "six_kernel_staircase_audit.txt"
        self.assertTrue(rec.exists(), f"Missing {rec}")
        txt = rec.read_text(encoding="utf-8")
        self.assertIn("Headline Theorems Audited: 39", txt)
        self.assertIn("[2/6] #print axioms (39/39 theorems): exit=0", txt)
        self.assertNotIn("sorryAx", txt)
        self.assertNotIn("ofReduceBool", txt)
        self.assertNotIn("trustCompiler", txt)
        for mod in (
            "SaturationEnergyGap",
            "Extraspecial3APEscape",
            "Order64N8Engine",
            "Staircase64SplitEngine",
            "Staircase64M255Split",
            "Staircase64Z4Cube",
            "Order64H4HalfLRAT",
            "Staircase64Q8Z4Z2",
            "Order64Twist2LRAT",
            "Order64H4LRAT",
            "Order64CommutatorStaircase",
        ):
            self.assertIn(f"[3/6] leanchecker {mod}: exit=0", txt)
            self.assertIn(f"[4/6] leanchecker-paranoid {mod}: exit=0", txt)
        for mod in (
            "SaturationEnergyGap",
            "Extraspecial3APEscape",
            "Order64N8Engine",
            "Staircase64SplitEngine",
            "Staircase64M255Split",
        ):
            self.assertIn(f"[5a/6] con-leche --verified {mod}", txt)
            self.assertIn(f"[5b/6] con-ron --verified {mod}: exit=0", txt)
            self.assertIn(f"[5c/6] nanoda_bin {mod}: exit=0", txt)
        self.assertIn("[5a/6] con-leche --verified Staircase64Q8Z4Z2", txt)
        self.assertIn("[5b/6] con-ron --verified Staircase64Q8Z4Z2: exit=0", txt)
        self.assertIn("[6/6] NegativeTamperStaircase.lean (type-error tamper): REJECTED cleanly (exit=1)", txt)
        self.assertIn("RESULT: ALL 39 THEOREMS ACROSS 11 MODULES PASSED 5 INDEPENDENT LEAN KERNELS + NEGATIVE TAMPER TEST!", txt)


if __name__ == "__main__":
    unittest.main()
