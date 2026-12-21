# End-to-End Lean 4 Formalization of $r_3(N) \ge N \cdot 2^{-2.5053376\sqrt{\log_2 N}}$ (`SignedTowerBehrend`)

**Author:** Alexander Stephen Donahue — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [0thernes](https://github.com/0thernes) · **Contact:** `0_0@0thernes.art`  
**License:** Apache-2.0

## Summary

`SignedTowerBehrend` is a complete, unconditional, **end-to-end Lean 4.34.1 + Mathlib** formalization of a dated 15 December 2026 candidate bound, proved directly on **verbatim Mathlib definitions** (`rothNumberNat`, `ThreeAPFree`, `Finset.Icc`, `ZMod`) with **zero `sorry`, zero custom `axiom`, and zero `native_decide`/`bv_decide`**. The later [row-memory formalization](../omni_end_to_end_row_memory_behrend_2505332611/README.md) records a smaller exponent. The live [Tao 4c table](https://github.com/teorth/optimizationproblems/blob/main/constants/4c.md) accessed 21 December 2026 UTC lists later starred smaller candidates. Starred table entries are not refereed world records. Erdős #142 remains open.

| Theorem (`SignedTowerBehrend.Main`) | Verbatim Statement | Historical comparison |
|---|---|---|
| `behrend_signed_tower_rothNumberNat` | `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ rothNumberNat N` | Beats `dhrstrijker` (`2.50735`, Lean 4) and `ZachL111` (`2.5053379476`, Python `M=32000`) |
| `behrend_signed_tower_Icc_ThreeAPFree` | `∃ N₀, ∀ N ≥ N₀, ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ A.card` | Verbatim `{1,…,N}` `ThreeAPFree` form |
| `behrend_signed_tower_natLog` | `∃ N₀, ∀ N ≥ N₀, N * Real.exp (-2.0858304 * √(Real.log N)) ≤ rothNumberNat N` | Beats `ZachL111` (`2.08583067`) |
| `behrend_signed_tower_asymptotic` | `∀ C > 2.5053376, ∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-C * √(log₂ N)) ≤ rothNumberNat N` | Full strict asymptotic family |
| `behrend_signed_tower_odd_modulus` | `∀ odd m ≥ 3, ∃ N₀, ∀ n ≥ N₀, ∃ A ⊆ (ZMod m)^n, ThreeAPFreeZMod m n A ∧ (0.580517 * m)^n ≤ A.card` | Beats `dhrstrijker` (`0.58002 * m`) |
| `beats_strijker_250735_asymptotic` | `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.50735 * √(log₂ N)) < rothNumberNat N` | Strict asymptotic domination |

## Key Formalization Innovations

1. **Seam-free shifted torus coordinates** (`X = Y + 1/10 ∈ (0, 1)` with reflected doubling `u ↦ Int.fract (4/5 - 2*u)`), eliminating modular boundary wraparound.
2. **Compactness-free Lemma 4** (`exists_trimTower_potential_family`): direct structural induction on depth `d` carrying explicit `(η_d, c_d, M_d, F_d)` with zero compactness/topology.
3. **Explicit linear margin stability** (`volume_inTower_sdiff_inTrimTower_le`): `volume (inTower d z σ \ inTrimTower δ d z σ) ≤ ofReal (7 * (d + 1) * δ)` with zero Dominated Convergence.
4. **Derivative-free chord error + sharp `4/5` four-regime curvature factor** (`prim_chord_error`, `towerOp_inactive_chord`): $6.25\times$ sharper than the prior factor `5`, allowing a compact $M = 8192 = 2^{13}$ balanced binary tree (`NTree`) to beat $M = 32{,}000$ completely inside the Lean 4 kernel (`decide`, zero `native_decide`, zero `Nat.gcd`).

## Verification & Size

- **Lean 4.34.1 + Mathlib `d13f23b7`:** 14 `.lean` files, **5,694 lines**, `autoImplicit = false`, `relaxedAutoImplicit = false`.
- **Axiom Audit (`AXIOMS.txt`):** All **18/18** audited declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Independent Rational Oracle (`verify_signed_tower_8192.py`):** Zero-float `fractions.Fraction` check confirming `witness_8192.json` (SHA-256 `1b74e17a03b94ed97c59d108ea0c5c4a003704fb6ad5cce9a3e7d9b556a44827`), all 16,384 table checks, all 10,994 inactive checks, all 5,398 active checks, and the exact rational Taylor bounds (`status: PASS`).
- **White Paper:** `paper/main.pdf` (AMS-LaTeX, compiled via Tectonic and visually audited).

## Honest Scope

Erdős Problem #142 remains **OPEN**. This directory records a dated machine-checked lower bound for the $k = 3$ case (`rothNumberNat`). It does not resolve Erdős Problem #142, and it is not a current refereed record.
