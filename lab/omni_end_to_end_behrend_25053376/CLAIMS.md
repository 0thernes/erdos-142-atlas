# Claims Matrix — `SignedTowerBehrend` (Breakthrough VI)

| Claim ID | Statement | Verification Tier | Exact Artifact |
|---|---|---|---|
| **B6-C1** | `∃ N₀, ∀ N ≥ N₀, N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ rothNumberNat N` | **Machine-checked Lean 4.34.1 + Mathlib (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)** | `SignedTowerBehrend/Main.lean` (`behrend_signed_tower_rothNumberNat`) |
| **B6-C2** | `∃ N₀, ∀ N ≥ N₀, ∃ A ⊆ Finset.Icc 1 N, ThreeAPFree (A : Set ℕ) ∧ N * 2 ^ (-2.5053376 * √(log₂ N)) ≤ A.card` | **Machine-checked Lean 4.34.1 + Mathlib** | `SignedTowerBehrend/Main.lean` (`behrend_signed_tower_Icc_ThreeAPFree`) |
| **B6-C3** | `∃ N₀, ∀ N ≥ N₀, N * Real.exp (-2.0858304 * √(Real.log N)) ≤ rothNumberNat N` | **Machine-checked Lean 4.34.1 + Mathlib** | `SignedTowerBehrend/Main.lean` (`behrend_signed_tower_natLog`) |
| **B6-C4** | `∀ odd m ≥ 3, ∃ N₀, ∀ n ≥ N₀, ∃ A ⊆ (ZMod m)^n, ThreeAPFreeZMod m n A ∧ (0.580517 * m)^n ≤ A.card` | **Machine-checked Lean 4.34.1 + Mathlib** | `SignedTowerBehrend/Main.lean` (`behrend_signed_tower_odd_modulus`) |
| **B6-C5** | Compactness-free `IsLatticeBlock (2^d)` potential on `inTrimTower δ d 0 0` and explicit `7(d+1)δ` trimming bound | **Machine-checked Lean 4.34.1 + Mathlib** | `SignedTowerBehrend/TowerGeom.lean` (`exists_trimTower_isLatticeBlock`, `volume_inTower_sdiff_inTrimTower_le`) |
| **B6-C6** | Derivative-free chord error + `4/5` four-regime curvature bound + 32,776 exact pure-`Int` checks for `certRate = 5805171/10^7` | **Machine-checked Lean 4.34.1 (`decide`, zero `native_decide`) + independent zero-float Python `Fraction` oracle** | `SignedTowerBehrend/PiecewiseLinear.lean`, `WitnessData.lean`, `Cert0..Cert5.lean`, `verify_signed_tower_8192.py` |
| **B6-C7** | Strict domination over `2.50735` (`dhrstrijker`) and `2.5053379476` (`ZachL111`) | **Machine-checked Lean 4.34.1** | `SignedTowerBehrend/Main.lean` (`beats_strijker_250735_asymptotic`, `beats_zachl111_25053379476`) |
| **B6-NON** | Resolution of Erdős Problem #142 | **NOT CLAIMED** | Erdős Problem #142 remains OPEN. |
