import Alternating
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Monomial bounds, total mass and vanishing on forbidden supports. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

variable {E Y T : Site}

theorem gate_bounds (T S : Site) : 0 ≤ gate T S ∧ gate T S ≤ 1 := by
  unfold gate
  split <;> simp

/-- The alternating part of a moment is either zero or one. -/
theorem signed_gate (E Y T : Site) :
    (∑ S ∈ proper E, signAt E S * gate T (S ∪ Y)) = gate (T \ Y) E *
      (if E ⊆ T \ Y then (0 : ℝ) else 1) := by
  let B := T \ Y
  have eq (S : Site) : gate T (S ∪ Y) = gate B S := by
    have iff : T ⊆ S ∪ Y ↔ B ⊆ S := by
      constructor
      · intro h i hi
        obtain ⟨ht, hy⟩ := Finset.mem_sdiff.mp hi
        exact (Finset.mem_union.mp (h ht)).resolve_right hy
      · intro h i hi
        by_cases hY : i ∈ Y
        · exact Finset.mem_union_right _ hY
        · exact Finset.mem_union_left _ (h (Finset.mem_sdiff.mpr ⟨hi, hY⟩))
    simp only [gate, iff]
  simp_rw [eq]
  by_cases sub : B ⊂ E
  · rw [signed_eval (gate_deg B) (Finset.card_lt_card sub), ite_eq_right sub.2, mul_one]
  · rw [Finset.sum_eq_zero]
    · by_cases b : E ⊆ B
      · rw [ite_eq_left b, mul_zero]
      · have miss : ¬ B ⊆ E := fun a => sub ⟨a, b⟩
        rw [gate, ite_eq_right miss, zero_mul]
    · intro S hs
      have h : ¬ B ⊆ S := fun a => sub (lt_of_le_of_lt a (mem_proper.mp hs))
      rw [gate, ite_eq_right h, mul_zero]

def baseWeight (E Y : Site) (f : Fn) : ℝ :=
  ∑ S ∈ proper E, (f (S ∪ Y) + background E Y * ∑ U ∈ proper Y, f (S ∪ U))

theorem split_weight (E Y : Site) (f : Fn) :
    witness E Y f = baseWeight E Y f +
    amplitude E * ∑ S ∈ proper E, signAt E S * f (S ∪ Y) := by
  rw [witness, baseWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun S _ => by ring)

theorem base_mono (hk : 3 ≤ E.card) {f g : Fn} (h : ∀ S, f S ≤ g S) :
    baseWeight E Y f ≤ baseWeight E Y g := by
  have a := amplitude_pos hk
  have b : 0 ≤ background E Y := by unfold background; positivity
  exact Finset.sum_le_sum fun S _ => add_le_add (h _) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun U _ => h _) b)

theorem mass_moments (hk : 3 ≤ E.card) (Y : Site) :
    0 < witness E Y (fun _ => 1) ∧ ∀ T : Site, 0 ≤ witness E Y (gate T) ∧
      witness E Y (gate T) ≤ witness E Y (fun _ => 1) := by
  have zero : baseWeight E Y (fun _ => 0) = 0 := by simp [baseWeight]
  have ha := amplitude_pos hk
  have top : witness E Y (fun _ => 1) = baseWeight E Y (fun _ => 1) + amplitude E := by
    rw [split_weight, signed_eval (E := E) (Deg.const 0 1) (by omega), mul_one]
  rw [top]
  constructor
  · exact add_pos_of_nonneg_of_pos (zero ▸ base_mono (Y := Y) hk
      (fun _ => (zero_le_one : (0 : ℝ) ≤ 1))) ha
  · intro T
    rw [split_weight, signed_gate E Y T]
    have h₁ := base_mono (Y := Y) hk (fun S => (gate_bounds T S).1)
    have h₂ := base_mono (Y := Y) hk (fun S => (gate_bounds T S).2)
    rw [zero] at h₁
    have h₃ := gate_bounds (T \ Y) E
    split
    · simp only [mul_zero, add_zero]
      exact ⟨h₁, le_trans h₂ (le_add_of_nonneg_right ha.le)⟩
    · simp only [mul_one]
      exact ⟨add_nonneg h₁ (mul_nonneg ha.le h₃.1),
        add_le_add h₂ (mul_le_of_le_one_right ha.le h₃.2)⟩

theorem support_zero {ok : Site → Prop}
    (iso : ∀ S : Site, S ⊂ E → ∀ U : Site, U ⊆ Y → ok (S ∪ U))
    {f : Fn} (van : ∀ S : Site, ok S → f S = 0) :
    witness E Y f = 0 := by
  apply Finset.sum_eq_zero
  intro S hs
  have s := iso S (mem_proper.mp hs)
  rw [van _ (s Y (by rfl)), Finset.sum_eq_zero (fun U hu => van _ (s U (mem_proper.mp hu).1))]
  ring

end
end EdgeTransfer
