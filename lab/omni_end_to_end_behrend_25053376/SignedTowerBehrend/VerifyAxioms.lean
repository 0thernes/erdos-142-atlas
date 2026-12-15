import SignedTowerBehrend.Main

/-!
# Axiom & Statement-Fidelity Audit (`SignedTowerBehrend.VerifyAxioms`)

Prints the exact kernel axiom footprint of every headline theorem in `SignedTowerBehrend`
and verifies definitional alignment with verbatim Mathlib `rothNumberNat` and `ThreeAPFree`.
-/

-- Verbatim Mathlib statement-fidelity pins (definitional checks):
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        (rothNumberNat N : ℝ) :=
  @SignedTowerBehrend.behrend_signed_tower_rothNumberNat

example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ThreeAPFree (A : Set ℕ) ∧
        (N : ℝ) * (2 : ℝ) ^ (-(2.5053376 : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) :=
  @SignedTowerBehrend.behrend_signed_tower_Icc_ThreeAPFree

example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) * Real.exp (-(2.0858304 : ℝ) * Real.sqrt (Real.log (N : ℝ))) ≤
        (rothNumberNat N : ℝ) :=
  @SignedTowerBehrend.behrend_signed_tower_natLog

example :
    ∀ m : ℕ, Odd m → 3 ≤ m →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ A : Finset (Fin n → ZMod m), SignedTowerBehrend.ThreeAPFreeZMod m n A ∧
          ((0.580517 : ℝ) * (m : ℝ)) ^ n ≤ (A.card : ℝ) :=
  @SignedTowerBehrend.behrend_signed_tower_odd_modulus

#print axioms SignedTowerBehrend.lemma2_triple_sum_exclusion
#print axioms SignedTowerBehrend.corollary3_reflected_triple_excluded
#print axioms SignedTowerBehrend.exists_trimTower_isLatticeBlock
#print axioms SignedTowerBehrend.volume_inTower_eq
#print axioms SignedTowerBehrend.volume_inTower_sdiff_inTrimTower_le
#print axioms SignedTowerBehrend.prim_chord_error
#print axioms SignedTowerBehrend.witnessF_subeig
#print axioms SignedTowerBehrend.exists_signedTower_latticeBlock
#print axioms SignedTowerBehrend.signedTower_const_lt_25053376
#print axioms SignedTowerBehrend.signedTower_natLog_lt_20858304
#print axioms SignedTowerBehrend.behrend_signed_tower_rothNumberNat
#print axioms SignedTowerBehrend.behrend_signed_tower_Icc_ThreeAPFree
#print axioms SignedTowerBehrend.behrend_signed_tower_natLog
#print axioms SignedTowerBehrend.behrend_signed_tower_asymptotic
#print axioms SignedTowerBehrend.behrend_signed_tower_odd_modulus
#print axioms SignedTowerBehrend.beats_strijker_250735
#print axioms SignedTowerBehrend.beats_zachl111_25053379476
#print axioms SignedTowerBehrend.beats_strijker_250735_asymptotic
