import FV142BridgeB

open FV142B

namespace ExactThree

/-- The draft's proposed threshold N ≥ 3 only applies when k = 3. -/
theorem maxCard_lt_self_iff {k N : ℕ} (hk : 2 ≤ k) : maxCard k N < N ↔ k ≤ N := by
  constructor
  · intro h
    by_contra hkn
    have hf : OAI.APFree (↑(Finset.Icc 1 N) : Set ℕ) k := by
      rintro ⟨a,d,hd,H⟩
      have h₁ := Finset.mem_Icc.mp (H 0 (by omega))
      have h₂ := Finset.mem_Icc.mp (H (k-1) (by omega))
      have h₃ := Nat.mul_le_mul_left (k-1) hd
      omega
    have hle : (Finset.Icc 1 N).card ≤ maxCard k N :=
      le_csSup (maxCard_bddAbove k N)
        ⟨_, Finset.Subset.refl _, isAPOfLengthFree_of_apFree hk hf, rfl⟩
    simp at hle
    omega
  · intro hkN
    suffices h : maxCard k N ≤ N - 1 by omega
    apply csSup_le'
    rintro x ⟨S,hS,hfree,rfl⟩
    have neq : S ≠ Finset.Icc 1 N := by
      intro h
      subst S
      apply apFree_of_isAPOfLengthFree hk hfree
      refine ⟨1,1,by decide,?_⟩
      intro i hi
      apply Finset.mem_Icc.mpr
      omega
    have H := Finset.card_lt_card (show S ⊂ Finset.Icc 1 N from
      ⟨hS, fun h => neq (Finset.Subset.antisymm hS h)⟩)
    simp at H
    omega

/-- A singleton is available even at the left endpoint. -/
theorem one_le_maxCard {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    1 ≤ maxCard k N := by
  have hf : OAI.APFree (↑({1} : Finset ℕ) : Set ℕ) k := by
    rintro ⟨a,d,hd,H⟩
    have hz := H 0 (by omega)
    have ht := H 1 (by omega)
    simp at hz ht
    omega
  exact le_csSup (maxCard_bddAbove k N)
    ⟨{1}, by simp [hN], isAPOfLengthFree_of_apFree hk hf, Finset.card_singleton _⟩

/-- Sharp domain for positivity of the logarithmic defect. -/
theorem defect_pos_iff {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    0 < Real.log ((N : ℝ) / maxCard k N) ↔ k ≤ N := by
  have hm : 0 < (maxCard k N : ℝ) := by
    exact_mod_cast Nat.lt_of_succ_le (one_le_maxCard hk hN)
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hN
  rw [Real.log_pos_iff (div_nonneg hn.le hm.le), one_lt_div hm]
  exact_mod_cast maxCard_lt_self_iff (N := N) hk

/-- Explicit counterexample to the original threshold. -/
theorem four_three : maxCard 4 3 = 3 := by
  exact le_antisymm (maxCard_le _ _) (le_of_not_gt
    (mt (maxCard_lt_self_iff (by decide : 2 ≤ 4)).mp (by decide : ¬ 4 ≤ 3)))

end ExactThree

#print axioms ExactThree.maxCard_lt_self_iff
#print axioms ExactThree.one_le_maxCard
#print axioms ExactThree.defect_pos_iff
#print axioms ExactThree.four_three
