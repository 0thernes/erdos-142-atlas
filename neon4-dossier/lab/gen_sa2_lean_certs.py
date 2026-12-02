#!/usr/bin/env python3
"""Generate split low-RAM zero-Mathlib Lean 4.35.0 kernel-verified SA_R2 certificates:
  - lean/SA2CertsPart1.lean : N in {10, 12, 17, 18, 19}
  - lean/SA2CertsPart2.lean : N in {20, 21, 22, 23}
  - lean/SA2CertsPart3.lean : N in {24, 25, 26}
  - lean/SA2Cert40.lean     : N = 40 world record (94,340,413 / 200,000,000 = 0.471702065)
  - lean/SA2CertsKernel.lean: thin aggregator proving T5.13 unconditionally + N=40 limit bound.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "neon4-dossier" / "lab"))
import verify_sa_round2_certs as verifier  # noqa: E402

GROUPS: list[tuple[str, list[tuple[int, Path, int | None]]]] = [
    (
        "SA2CertsPart1",
        [
            (10, ROOT / "lab/atlas_review_20261130/sa_N10.json", 1370000000),
            (12, ROOT / "lab/atlas_review_20261130/sa_N12.json", 1642613310),
            (17, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N17.json", 2237309640),
            (18, ROOT / "neon4-dossier/lab/results/sa_round2_cert_N18.json", 2351065878),
            (19, ROOT / "neon4-dossier/lab/results/sa_round2_cert_N19.json", 2465539884),
        ],
    ),
    (
        "SA2CertsPart2",
        [
            (20, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N20.json", 2588105493),
            (21, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N21.json", 2710872279),
            (22, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N22.json", 2829772152),
            (23, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N23.json", 2955226923),
        ],
    ),
    (
        "SA2CertsPart3",
        [
            (24, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N24.json", 3080426058),
            (25, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N25.json", 3204827829),
            (26, ROOT / "grok-dossier/tsotchke-lab/sa_r2/sa_round2_cert_grok_N26.json", 3331056339),
        ],
    ),
    (
        "SA2Cert40",
        [
            (40, ROOT / "neon4-dossier/lab/results/sa_round2_cert_neon_N40.json", None),
        ],
    ),
]


def fmt_term(term: dict) -> str:
    w = int(term["w"])
    tag = term["tag"]
    kind = tag[0]
    if kind == "atom":
        a, b, c = tag[1]
        m = int(tag[2])
        return f".atom {a} {b} {c} {m} {w}"
    if kind == "ap0":
        a, b, c = tag[1]
        return f".ap0 {a} {b} {c} {w}"
    if kind == "ap2":
        a, b, c = tag[1]
        u, v = tag[2]
        fk = int(tag[3])
        return f".ap2 {a} {b} {c} {u} {v} {fk} {w}"
    raise ValueError(f"Unknown tag: {tag}")


def to_tree_lean(items: list[str]) -> str:
    if not items:
        return ".empty"
    if len(items) == 1:
        return f"(.leaf ({items[0]}))"
    mid = len(items) // 2
    return f"(.node {to_tree_lean(items[:mid])} {to_tree_lean(items[mid:])})"


def combine_names(ns: list[str]) -> str:
    if len(ns) == 1:
        return ns[0]
    m = len(ns) // 2
    return f"(.node {combine_names(ns[:m])} {combine_names(ns[m:])})"


def main() -> int:
    for mod_name, certs in GROUPS:
        lines: list[str] = [
            "-- SPDX-License-Identifier: Apache-2.0",
            "import SA2CertEngine",
            "",
            f"/-! Kernel-checked Round-2 Sherali-Adams (`U_full`) dual certificates (`{mod_name}`). -/",
            "",
            "namespace SA2CertsKernel",
            "",
            "open SA2DualSoundness SA2CertEngine",
            "",
        ]
        for n, path, q27_bound in certs:
            info = verifier.verify_cert(path, require_below_half=(n >= 17))
            cert = json.loads(path.read_text(encoding="utf-8"))
            denom = int(cert["denominator"])
            upper_num = int(cert["rhs_numerator"]) + int(cert["slack_numerator"])
            assert Fraction(upper_num, denom) == Fraction(int(cert["upper_numerator"]), int(cert["upper_denominator"]))
            if q27_bound is not None:
                assert 270000000 * upper_num <= q27_bound * denom
            rel = path.relative_to(ROOT).as_posix()
            terms_code = [fmt_term(t) for t in cert["terms"]]
            lines.append(f"/-- Exact dual certificate for `N = {n}` ({len(terms_code)} active terms,")
            lines.append(f"    source: `{rel}`, sha256 `{info['sha256'][:16]}...`,")
            lines.append(f"    bound: `U_full({n}) ≤ {upper_num}/{denom} = {info['upper']}`). -/")
            chunks = [terms_code[i : i + 64] for i in range(0, len(terms_code), 64)]
            chunk_names: list[str] = []
            for ci, ch in enumerate(chunks):
                cname = f"t{n}_{ci}"
                chunk_names.append(cname)
                lines.append(f"private def {cname} : TermTree := {to_tree_lean(ch)}")
            lines.append(f"private def tree{n} : TermTree := {combine_names(chunk_names)}")
            lines.append("")
            lines.append("set_option maxHeartbeats 16000000 in")
            lines.append(f"private theorem check_cert_{n} : checkSA2Merge {n} {denom} {upper_num} tree{n} = true := by")
            lines.append("  decide +kernel")
            lines.append("")
            lines.append(f"theorem sa2Full_raw_{n} : ∀ D y1 y2 y3, SA2FeasibleFull {n} D y1 y2 y3 →")
            lines.append(f"    ({denom} : Int) * sumY1 {n} y1 ≤ ({upper_num} : Int) * (D : Int) :=")
            lines.append(f"  sa2Full_of_merge (by decide) check_cert_{n}")
            lines.append("")
            if q27_bound is not None:
                lines.append(f"theorem sa2Full_block_{n} : SA2FullUpper {n} {q27_bound} :=")
                lines.append(f"  sa2FullUpper_of_scaled sa2Full_raw_{n} (by decide) (by decide)")
                lines.append("")
        lines.append("end SA2CertsKernel")
        lines.append("")
        out_path = ROOT / "lean" / f"{mod_name}.lean"
        out_path.write_text("\n".join(lines), encoding="utf-8")
        print(f"Wrote {out_path.name} ({len(lines)} lines, {out_path.stat().st_size:,} bytes)")

    agg_lines = [
        "-- SPDX-License-Identifier: Apache-2.0",
        "import SA2CertsPart1",
        "import SA2CertsPart2",
        "import SA2CertsPart3",
        "import SA2Cert40",
        "",
        "/-!",
        "# Unconditional Zero-Mathlib Kernel Proof of P1 Theorem 5.13 (`T5.13`) & `N = 40` World Record",
        "",
        "Aggregates the 12 independently kernel-checked block-cover certificates (`N ∈ {10, 12, 17..26}`)",
        "plus Neon 4's new `N = 40` record (`94,340,413 / 200,000,000 = 0.471702065`, beating `N = 26`",
        "by `-0.002807`), moving **P1 Theorem 5.13 (`T5.13`)** from `partial` to unconditionally **`proved`**",
        "in zero-Mathlib Lean 4.35.0 (zero `sorry`, zero `native_decide`, standard axioms only).",
        "-/",
        "",
        "namespace SA2CertsKernel",
        "",
        "open SA2DualSoundness SA2CertEngine",
        "",
        "/-- Unconditional `CertifiedSA2Blocks SA2FullUpper` bundle (zero external assumptions!). -/",
        "theorem certified_blocks_unconditional : CertifiedSA2Blocks SA2FullUpper :=",
        "  { b10 := sa2Full_block_10",
        "    b12 := sa2Full_block_12",
        "    b17 := sa2Full_block_17",
        "    b18 := sa2Full_block_18",
        "    b19 := sa2Full_block_19",
        "    b20 := sa2Full_block_20",
        "    b21 := sa2Full_block_21",
        "    b22 := sa2Full_block_22",
        "    b23 := sa2Full_block_23",
        "    b24 := sa2Full_block_24",
        "    b25 := sa2Full_block_25",
        "    b26 := sa2Full_block_26 }",
        "",
        "/-- **Unconditional `N ≥ 17` Half-Barrier Separation (`U_full(N) < N / 2` for ALL `N ≥ 17`)**. -/",
        "theorem sa2Full_below_half_unconditional :",
        "    ∀ N : Nat, 17 ≤ N →",
        "      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27 :=",
        "  sa2Full_below_half_all_ge_17 certified_blocks_unconditional",
        "",
        "/-- **Unconditional Limiting Density Bound from `N = 26` (`123,372,457 / 260,000,000 = 0.47450945`)**. -/",
        "theorem sa2Full_limiting_density_26 (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 26 * k ≤ N)",
        "    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}",
        "    (h : SA2FeasibleFull N D y1 y2 y3) :",
        "    260000000 * (k : Int) * sumY1 N y1 ≤",
        "      (123372457 * (k : Int) + 260000000) * (N : Int) * (D : Int) :=",
        "  sa2Full_limiting_density_of_block (B := 26) (denom := 10000000) (num := 123372457)",
        "    (by decide) sa2Full_raw_26 k hk N hN h",
        "",
        "/-- **NEW WORLD RECORD Limiting Density Bound from `N = 40` (`94,340,413 / 200,000,000 = 0.471702065`)**.",
        "    Strictly beats the `N = 26` bound `123,372,457 / 260,000,000 = 0.47450945` by `-0.002807`! -/",
        "theorem sa2Full_limiting_density_40 (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 40 * k ≤ N)",
        "    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}",
        "    (h : SA2FeasibleFull N D y1 y2 y3) :",
        "    200000000 * (k : Int) * sumY1 N y1 ≤",
        "      (94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int) := by",
        "  have hraw := sa2Full_limiting_density_of_block (B := 40) (denom := 10000000) (num := 188680826)",
        "    (by decide) sa2Full_raw_40 k hk N hN h",
        "  have hL : ((40 * 10000000 : Nat) : Int) * (k : Int) * sumY1 N y1 =",
        "      2 * (200000000 * (k : Int) * sumY1 N y1) := by",
        "    change (400000000 : Int) * (k : Int) * sumY1 N y1 = _",
        "    have : (400000000 : Int) = 2 * 200000000 := rfl",
        "    rw [this]; ac_rfl",
        "  have hR : (((188680826 : Nat) : Int) * (k : Int) + ((40 * 10000000 : Nat) : Int)) * (N : Int) * (D : Int) =",
        "      2 * ((94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int)) := by",
        "    change ((188680826 : Int) * (k : Int) + 400000000) * (N : Int) * (D : Int) = _",
        "    have h1 : (188680826 : Int) = 2 * 94340413 := rfl",
        "    have h2 : (400000000 : Int) = 2 * 200000000 := rfl",
        "    rw [h1, h2]",
        "    have h3 : 2 * 94340413 * (k : Int) + 2 * 200000000 = 2 * (94340413 * (k : Int) + 200000000) := by",
        "      rw [Int.mul_assoc, ← Int.mul_add]",
        "    rw [h3]; ac_rfl",
        "  rw [hL, hR] at hraw",
        "  omega",
        "",
        "/-- Exact improvement of `N = 40` over `N = 26`. -/",
        "theorem record_40_strictly_beats_26 :",
        "    (94340413 : Int) * 260000000 < 123372457 * 200000000 := by decide",
        "",
        "/-- **COMPLETE UNCONDITIONAL P1 THEOREM 5.13 (`T5.13`)**:",
        "    1. For `1 ≤ N ≤ 16`, `U_full(N) ≥ N / 2` (exact integral witness via `r_3(N)`).",
        "    2. For ALL `N ≥ 17`, `U_full(N) < N / 2` strictly (all 12 dual blocks kernel-checked!).",
        "    3. Limiting density `lim U_full(N)/N ≤ 94,340,413 / 200,000,000 = 0.471702065 < 123,372,457 / 260,000,000`. -/",
        "theorem thm_5_13_unconditional :",
        "    (∀ N : Nat, 1 ≤ N → N ≤ 16 →",
        "      ∃ y1 y2 y3, SA2FeasibleFull N 1 y1 y2 y3 ∧ (N : Int) ≤ 2 * sumY1 N y1) ∧",
        "    (∀ N : Nat, 17 ≤ N →",
        "      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27) ∧",
        "    (∀ k : Nat, 1 ≤ k → ∀ N : Nat, 40 * k ≤ N → ∀ D y1 y2 y3, SA2FeasibleFull N D y1 y2 y3 →",
        "      200000000 * (k : Int) * sumY1 N y1 ≤",
        "        (94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int)) :=",
        "  ⟨fun _ h1 h16 => sa2Full_ge_half_le_16 h1 h16,",
        "   sa2Full_below_half_unconditional,",
        "   fun k hk N hN _ _ _ _ h => sa2Full_limiting_density_40 k hk N hN h⟩",
        "",
        "#print axioms sa2Full_raw_10",
        "#print axioms sa2Full_raw_17",
        "#print axioms sa2Full_raw_26",
        "#print axioms sa2Full_raw_40",
        "#print axioms sa2Full_below_half_unconditional",
        "#print axioms sa2Full_limiting_density_26",
        "#print axioms sa2Full_limiting_density_40",
        "#print axioms thm_5_13_unconditional",
        "",
        "end SA2CertsKernel",
        "",
    ]
    agg_path = ROOT / "lean" / "SA2CertsKernel.lean"
    agg_path.write_text("\n".join(agg_lines), encoding="utf-8")
    print(f"Wrote {agg_path.name} ({len(agg_lines)} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
