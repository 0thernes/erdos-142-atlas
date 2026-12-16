import RowMemoryBehrend.Main

/-!
# Axiom & Statement-Fidelity Audit (`RowMemoryBehrend.VerifyAxioms`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
License: Apache-2.0

Prints the exact kernel axiom footprint of every headline theorem and key intermediate theorem
in `RowMemoryBehrend` and pins definitional alignment with verbatim Mathlib `rothNumberNat`,
`ThreeAPFree`, `Finset.Icc`, and `ZMod`.
-/

-- Verbatim Mathlib statement-fidelity pins (definitional checks):
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (rothNumberNat N : ℝ) :=
  @RowMemoryBehrend.behrend_row_memory_rothNumberNat

example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
        (N : ℝ) * (2 : ℝ) ^ (-(2.505332611 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) :=
  @RowMemoryBehrend.behrend_row_memory_Icc_ThreeAPFree

example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(2.085826218 : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) :=
  @RowMemoryBehrend.behrend_row_memory_natLog

example :
    ∀ C : ℝ, (2.505332611 : ℝ) < C →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        (N : ℝ) * (2 : ℝ) ^ (-C * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (rothNumberNat N : ℝ) :=
  @RowMemoryBehrend.behrend_row_memory_asymptotic

example :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ A : Finset (Fin n → ZMod m), RowMemoryBehrend.ThreeAPFreeZMod m n A ∧
          ((0.58051834 : ℝ) * (m : ℝ)) ^ n ≤ (A.card : ℝ) :=
  @RowMemoryBehrend.behrend_row_memory_odd_modulus

#print axioms RowMemoryBehrend.exists_closedTrimTower_isLatticeBlock
#print axioms RowMemoryBehrend.exists_rowTower_latticeBlock
#print axioms RowMemoryBehrend.prop2A_shift_bound
#print axioms RowMemoryBehrend.prop2B_zero_h_bound
#print axioms RowMemoryBehrend.ord_Rstar_ge_lam_W
#print axioms RowMemoryBehrend.mark_GHat_ge_lam_H
#print axioms RowMemoryBehrend.subEigenNorm_valid
#print axioms RowMemoryBehrend.witnessHyp_cert
#print axioms RowMemoryBehrend.exists_rowMemory_latticeBlock
#print axioms RowMemoryBehrend.rowMemory_const_lt_2505332611
#print axioms RowMemoryBehrend.rowMemory_natLog_lt_2085826218
#print axioms RowMemoryBehrend.behrend_row_memory_rothNumberNat
#print axioms RowMemoryBehrend.behrend_row_memory_Icc_ThreeAPFree
#print axioms RowMemoryBehrend.behrend_row_memory_natLog
#print axioms RowMemoryBehrend.behrend_row_memory_asymptotic
#print axioms RowMemoryBehrend.behrend_row_memory_odd_modulus
#print axioms RowMemoryBehrend.beats_behrend4c_2505332615
#print axioms RowMemoryBehrend.beats_gu_pr840_2505333822
#print axioms RowMemoryBehrend.beats_signed_tower_25053376
#print axioms RowMemoryBehrend.beats_zachl111_25053379476
#print axioms RowMemoryBehrend.beats_strijker_250735
#print axioms RowMemoryBehrend.beats_signed_tower_25053376_asymptotic
#print axioms RowMemoryBehrend.beats_behrend4c_2505332615_asymptotic
