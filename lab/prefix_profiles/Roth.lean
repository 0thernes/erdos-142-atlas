import Shifts
import Mathlib.Combinatorics.Additive.Corner.Roth

set_option autoImplicit false

namespace Peak

private theorem finset_free {T : List Nat} (hf : Free T) :
    ThreeAPFree (T.toFinset : Set ℕ) := by
  intro x hx y hy z hz heq
  simp only [Finset.mem_coe, List.mem_toFinset] at hx hy hz
  have f := hf x hx y hy z hz
  have b := hf z hz y hy x hx
  omega

/-- The density estimate needed by the extension construction, in integer form. -/
theorem sparse (r : Nat → Nat) (att : ∀ n, ∃ T : List Nat, Good T n ∧ T.length = r n) :
    ∀ a : Nat, ∃ n₀, ∀ n ≥ n₀, a * r n ≤ n := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, fun _ _ => by simp [ha]⟩
  have hp : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  refine ⟨cornersTheoremBound ((a : ℝ)⁻¹ / 3), ?_⟩
  intro n hn
  obtain ⟨T, hT, he⟩ := att n
  have hsub : T.toFinset ⊆ Finset.range n := by
    intro x hx
    exact Finset.mem_range.mpr (hT.2.1 x (List.mem_toFinset.mp hx))
  by_contra h
  have hc : n ≤ a * T.toFinset.card := by
    rw [List.toFinset_card_of_nodup hT.1, he]
    omega
  have hden : (a : ℝ)⁻¹ * n ≤ T.toFinset.card := by
    apply (inv_mul_le_iff₀ hp).mpr
    exact_mod_cast hc
  exact roth_3ap_theorem_nat _ (inv_pos.mpr hp) hn _ hsub hden (finset_free hT.2.2)

#print axioms sparse

end Peak
