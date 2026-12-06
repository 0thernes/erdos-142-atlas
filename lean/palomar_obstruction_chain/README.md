# Palomar Registry Package — Algebraic & Polynomial Obstruction Chain

Standalone, zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean `4.35.0` submission package (standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`) following the Palomar Registry contract (`Challenge.lean`, `Solution.lean`, `NonVacuity.lean`, `Falsify/NegControls.lean`, `comparator.json`, `formalization.yaml`, `STATEMENT_FIDELITY.md`).

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`, Independent Researcher, Spokane, WA, USA)
- **License:** Apache-2.0

## Formalized 2026 Frontier Theorems

1. **Karingula–Lovett (`arXiv:2609.27044v1`, External Track 3):** Maximal slice rank (`≥ |G|`, and `≥ |G| - 1` on nontrivial progressions) for every `k ≥ 4` arithmetic-progression tensor over every finite abelian group `G` and every field `F` (including characteristic 2).
2. **Csajbók–Nagy (`arXiv:2606.30186v1`, External Track 8):** Universal all-modulus cyclic 3-AP saturation `|A|^2 < 4m` (`s_3(Z/mZ) < 2√m`) for every integer `m ≥ 1`, plus the exact `|A| = √m` subsequence at `m = 4^a`.
3. **Sabatini (`arXiv:2611.14464v1`, External Track 6):** Exact even- and odd-order class-2 nilpotent Baer abelianization on `H_0 = G^2 Z(G)` preserving every `k`-AP identically and transferring abelian `k`-AP upper bounds via `|H_0| * |S| ≤ |G| * M`, plus full-group zero-loss Baer abelianization for odd-order class-2 nilpotent groups.

## Reproducible Verification

```powershell
py -3.12 lean/palomar_obstruction_chain/run_palomar_5kernel_audit.py
```

Outputs verbatim six-check multi-kernel certification (`lean 4.35.0 -DwarningAsError=true`, `leanchecker`, `leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, `nanoda_bin`, plus live negative tamper rejection) to `six_kernel_palomar_receipt.json`.
