import Three
import Energy

/-!
# Normalized endpoint allowances and the worst split in a closed shell
-/

namespace Triple
open Extremal
noncomputable section
variable {k : ℕ}

def b (hk : 3 ≤ k) (j : ℕ) : ℝ :=
  (budget hk (2^j) : ℝ) / r k (2^j)

theorem b_bounds (hk : 3 ≤ k) (j : ℕ) : 0 ≤ b hk j ∧ b hk j ≤ 1 := by
  unfold b
  refine ⟨by positivity, (div_le_iff₀ (Moment.pos hk j)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast cap hk (2^j)

theorem nat_step (hk : 3 ≤ k) (j : ℕ) :
    budget hk (2^(j+1)) + 2 * r k (2^(j+1)) ≤
    budget hk (2^j) + 4 * r k (2^j) := by
  rw [pow_succ']
  have := recurrence hk (2^j)
  have := doubled k (2^j)
  omega

theorem normalized (hk : 3 ≤ k) (j : ℕ) :
    (2 - Moment.d k j) * b hk (j+1) ≤ b hk j + 2 * Moment.d k j := by
  have x := Moment.pos hk j
  have y := Moment.pos hk (j+1)
  have h : (budget hk (2^(j+1)) : ℝ) + 2*r k (2^(j+1)) ≤
      budget hk (2^j) + 4*(r k (2^j) : ℝ) := by exact_mod_cast nat_step hk j
  unfold b Moment.d
  rw [sub_sub_cancel, div_mul_div_comm, mul_comm (r k (2^(j+1)) : ℝ),
      mul_div_mul_right _ _ y.ne']
  field_simp
  linarith only [h]

theorem envelope (hk : 3 ≤ k) (j : ℕ) :
    Energy.L k j ≤ 1 ∧ Energy.L k j ≤ b hk j + Moment.d k j := by
  obtain ⟨x,y,lo,hi,eq⟩ := Energy.attains k j
  have hx : (r k x : ℝ) ≤ r k (x+y) :=
    Nat.cast_le.mpr (Extremal.mono k x (x+y) (by omega))
  have hy : (r k y : ℝ) ≤ r k (x+y) :=
    Nat.cast_le.mpr (Extremal.mono k y (x+y) (by omega))
  have hm : (r k (2^j) : ℝ) ≤ r k (x+y) := Nat.cast_le.mpr (Extremal.mono k _ _ lo)
  have hn := lt_of_lt_of_le (Moment.pos hk j) hm
  rw [eq]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hn]
    linarith only [hx,hy]
  · have nn := add_nonneg (b_bounds hk j).1 (Moment.d_nonneg hk j)
    have hm' := mul_le_mul_of_nonneg_left hm nn
    have hs : (r k x : ℝ) + r k y + r k (2^(j+1)) ≤
        (r k (x+y) : ℝ) + 2 * r k (2^j) + budget hk (2^j) := by
      rw [pow_succ'] at hi ⊢
      exact_mod_cast split hk (2^j) x y hi
    have eq' : (b hk j + Moment.d k j) * r k (2^j) =
        (budget hk (2^j) : ℝ) + (2 * (r k (2^j) : ℝ) - r k (2^(j+1))) := by
      unfold b Moment.d
      rw [add_mul, sub_mul, div_mul_cancel₀ _ (Moment.pos hk j).ne',
        div_mul_cancel₀ _ (Moment.pos hk j).ne']
    rw [sub_le_iff_le_add, div_le_iff₀ hn]
    linarith only [hm',hs,eq']

#print axioms b_bounds
#print axioms normalized
#print axioms envelope
end
end Triple
