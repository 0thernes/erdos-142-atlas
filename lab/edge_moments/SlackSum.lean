import Weights

/-! Total slack on the punctured Boolean cube. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

/-- Deleting a marked site identifies the subsets containing it with
the full cube on the remaining sites. -/
private theorem bit_total {E : Site} {i : ℕ} (hi : i ∈ E) :
    (∑ S ∈ E.powerset, bit i S) = (2 : ℝ)^(E.card - 1) := by
  unfold bit
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _S ∈ (E.erase i).powerset, (1 : ℝ) := by
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ (by intros; rfl)
      · intro S hS
        exact Finset.mem_powerset.mpr
          (Finset.erase_subset_erase i (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1))
      · intro S hS T hT he
        have hs := (Finset.mem_filter.mp hS).2
        have ht := (Finset.mem_filter.mp hT).2
        simpa only [Finset.insert_erase hs, Finset.insert_erase ht] using
          congrArg (insert i) he
      · intro T hT
        have sub := Finset.mem_powerset.mp hT
        have miss : i ∉ T := fun h => Finset.notMem_erase i E (sub h)
        refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by simp⟩,
          Finset.erase_insert miss⟩
        exact Finset.insert_subset_iff.mpr ⟨hi, sub.trans (Finset.erase_subset _ _)⟩
    _ = _ := by simp [Finset.card_powerset, Finset.card_erase_of_mem hi]

/-- The top vertex has slack −1, so its removal adds one to the sum. -/
theorem slack_total {E : Site} (hk : 3 ≤ E.card) :
    (∑ S ∈ proper E, slack E S) = amplitude E - 1 := by
  have ht : (∑ S ∈ proper E, slack E S) + slack E E =
      ∑ S ∈ E.powerset, slack E S :=
    Finset.sum_erase_add _ _ (Finset.mem_powerset.mpr (by rfl))
  rw [slack_full] at ht
  have hp : (2 : ℝ)^E.card = 2^(E.card - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have full : (∑ S ∈ E.powerset, slack E S) =
      ((E.card : ℝ) - 2) * 2^(E.card - 1) := by
    unfold slack
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := E.powerset) (t := E)]
    rw [Finset.sum_congr (s₁ := E) (s₂ := E) rfl (fun i hi => bit_total hi)]
    simp only [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, hp]
    ring
  rw [full] at ht
  unfold amplitude
  linarith

end
end EdgeTransfer

#print axioms EdgeTransfer.slack_total
