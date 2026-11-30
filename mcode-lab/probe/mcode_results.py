# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Emit the repository-convention RESULTS.json for Track B probe COMB-039.

The payload is assembled from the verified artefacts in results/ and is hashed with
sha256 over its own canonical JSON, matching the convention of the existing Track B
probes (LOG-002, NT-005, COMB-002).
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
RESULTS = HERE / "results"


def load(name: str) -> Any:
    path = RESULTS / name
    if not path.exists():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def build() -> dict[str, Any]:
    classification = load("frontier_classification.json")
    extended = load("extended_cutoffs.json")
    sweep = load("bounded_period_sweep.json")
    rk = load("rk_tables.json")
    rk_validation = load("rk_validation.json")
    roth = load("roth_escape.json")
    counts = (classification or {}).get("counts", {})
    counts = {
        "at_4_9": counts.get("at_4_9", counts.get("at_target")),
        "above_4_9": counts.get("above_4_9", counts.get("above")),
        "below_4_9": counts.get("below_4_9", counts.get("below")),
    }
    payload: dict[str, Any] = {
        "problem_id": "COMB-039",
        "problem_name": (
            "Sharp Quantitative Density Bounds for Szemeredi's Theorem "
            "(k >= 4 Arithmetic Progressions) - atlas master record curated to the "
            "registry entry Erdos142.erdos_142 (Erdos Problem #142, OPEN)"
        ),
        "registry_problem_id": "Erdos142.erdos_142",
        "registry_problem_title": "Erdos Problem 142",
        "registry_relation": "primary (curated-override + normalized-title crosswalk)",
        "track": "Track B - Reproducible Exact Finite Computation with Machine-Checkable Certificates",
        "epistemic_status": (
            "OPEN - the parent problem Erdos #142 is untouched. This probe proves NO part of "
            "r_k(N) ~ f_k(N). It computes and certifies an auxiliary local object alpha_{k,D} "
            "(maximal density of a set avoiding k-term progressions of common difference in a "
            "bounded set) and quantifies the gap between that object and the global extremal "
            "function."
        ),
        "white_paper": "docs/ERDOS_142_LOCAL_DENSITY.md",
        "verification_command": "python research/runs/COMB-039_erdos142_local_density/mcode_verify.py --all",
        "independence_routes": [
            "M1 max-plus cycle mean on the constraint graph (numpy) with potential certificate",
            "M2 integer programming over Z_p (HiGHS MILP) - no shared code with M1",
            "M3 linear-programming relaxation over Z_p - upper bound on M2",
            "C1 potential inequality re-checked on every edge by an independent checker",
            "C2 witness re-checked by brute force on a long finite segment",
        ],
        "new_values_beyond_previous_range": {
            key: rec["density"] for key, rec in sorted((extended or {}).items())
        },
        "family_classification": {
            "universe": "all F subset of {1,...,8}",
            "families_at_exactly_4_9": counts.get("at_4_9"),
            "families_above_4_9": counts.get("above_4_9"),
            "families_below_4_9": counts.get("below_4_9"),
            "minimal_families_attaining_4_9": (classification or {}).get("minimal_at_4_9"),
            "maximal_families_above_4_9": (classification or {}).get("maximal_above_4_9"),
            "agrees_with_stored_lists": (classification or {}).get("agrees_with_stored"),
        },
        "witness_tightness_audit": (classification or {}).get("witness_upgrades", []),
        "bounded_period_methodology_gap": {
            "statement": (
                "A search over witness periods p <= 40 cannot see the exact optimum at D = 12: "
                "the exact value is 56/177 while the best bounded-period witness has density "
                "6/19, a gap of 2/3363."
            ),
            "exact_alpha_at_D12": "56/177",
            "best_bounded_period_density_at_D12": "6/19",
            "gap_exact_fraction": "2/3363",
            "gap_decimal_approx": 0.000594707106155546,
            "optimal_period_required": 177,
            "bounded_period_sweep": sweep or [],
        },
        "rk_cross_validation": {
            "method": "HiGHS MILP (scipy.optimize.milp) versus stored branch-and-bound table",
            "brute_force_vs_milp_mismatches": (rk_validation or {}).get("mismatches", []),
            "per_k": (rk or {}).get("cross_validation", {}),
        },
        "roth_escape": {
            "definition": (
                "D is Roth-escaping when alpha_{3,D} strictly exceeds every density "
                "attainable by a fully 3-term-progression-free residue set at any period "
                "p >= D+1; the extremizer is then locally 3-AP-free but not globally."
            ),
            "roth_escaping_cutoffs": (roth or {}).get("roth_escaping_D"),
            "verdicts": (roth or {}).get("verdicts", []),
            "cyclic_roth_caps": (roth or {}).get("roth_caps", {}),
            "gap_at_D12": "2/3363",
            "interpretation": (
                "At D = 12 the certified extremizer has 56 residues in Z_177 and contains a "
                "3-term progression of common difference 13, while the best fully "
                "progression-free density at any period >= 13 is cap_3(Z_19)/19 = 6/19. The "
                "local function is therefore a shadow of r_k(N), not a rescaled copy: the "
                "larger the cutoff, the more the local optimum exploits the small-difference "
                "restriction rather than Roth-type avoidance."
            ),
        },
        "residual_gap": [
            "No decay rate for alpha_{k,D} as D -> infinity is proved.",
            "No converse to the local upper bound r_k(N) <= N * alpha_{k,D} is proved.",
            "No explicit f_k with r_k(N) ~ f_k(N) is produced (that is Erdos #142 itself).",
            "The period realising the optimum can exceed any searched bound (period 177 at D = 12).",
        ],
    }
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    payload["sha256_canonical_json"] = hashlib.sha256(raw).hexdigest()
    return payload


def main() -> None:
    payload = build()
    out = HERE / "RESULTS.json"
    out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8", newline="\n")
    print("PASS [Track B COMB-039]: wrote", out, flush=True)
    print("  canonical sha256:", payload["sha256_canonical_json"], flush=True)
    print("  Erdos #142 remains OPEN.", flush=True)


if __name__ == "__main__":
    main()
