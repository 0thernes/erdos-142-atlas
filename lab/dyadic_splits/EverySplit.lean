import Interval
import Moment

/-! A single exceptional set per tolerance works for all lengths and cuts. -/
namespace EverySplit
open Extremal Moment Finset
open scoped Classical
variable {k : ℕ}

def Bad (k j : ℕ) (ε : ℝ) : Prop :=
  ∃ x y : ℕ, 2^j ≤ x+y ∧ x+y ≤ 2^(j+1) ∧
    (1+ε) * (r k (x+y) : ℝ) ≤ (r k x : ℝ) + r k y

noncomputable def exceptions (k a h : ℕ) (ε : ℝ) : Finset ℕ :=
  (range (h+1)).filter (fun i => Bad k (a+i) ε)

theorem envelope (hk : 3 ≤ k) (j x y : ℕ) (lo : 2^j ≤ x+y) (hi : x+y ≤ 2^(j+1)) :
    (r k x : ℝ) + r k y ≤ (1 + cost k j) * r k (x+y) := by
  have b := Cuts.triangle (zero k) (sub k) j x y hi
  have c := Cuts.accounting (sub k) j
  unfold Cuts.F at c
  have b' : (r k x : ℝ) + r k y ≤
      r k (x+y) + 2 * (Cuts.error (r k) j : ℝ) + Cuts.loss (r k) j := by exact_mod_cast b
  have c' : (r k (2^(j+1)) : ℝ) + Cuts.loss (r k) j = 2 * (r k (2^j) : ℝ) := by
    exact_mod_cast c
  have hp : 0 < (r k (2^j) : ℝ) := by exact_mod_cast Extremal.positive hk _ (by positivity)
  have eq : cost k j * (r k (2^j) : ℝ) =
      2 * (Cuts.error (r k) j : ℝ) + Cuts.loss (r k) j := by
    unfold cost e d
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  have m : (r k (2^j) : ℝ) ≤ r k (x+y) := by exact_mod_cast Extremal.mono k _ _ lo
  have le := mul_le_mul_of_nonneg_left m (cost_nonneg hk j)
  rw [eq] at le
  rw [add_mul, one_mul]
  linarith

theorem exceptional_count (hk : 3 ≤ k) (a h : ℕ) (ε : ℝ) :
    ε * ((exceptions k a h ε).card : ℝ) ≤
      8 + 14 * (Real.log 2 + 4 * Real.sqrt (h * Real.log 2)) := by
  have lo : ∀ i ∈ exceptions k a h ε, ε ≤ cost k (a+i) := by
    intro i hi
    obtain ⟨x,y,hx,hy,hb⟩ := (mem_filter.mp hi).2
    have pos : 0 < (r k (x+y) : ℝ) := by
      exact_mod_cast Extremal.positive hk (x+y) (lt_of_lt_of_le (by positivity) hx)
    have le := (mul_le_mul_iff_left₀ pos).mp (hb.trans (envelope hk _ x y hx hy))
    linarith
  calc
    _ = ∑ _i ∈ exceptions k a h ε, ε := by simp [mul_comm]
    _ ≤ ∑ i ∈ exceptions k a h ε, cost k (a+i) := sum_le_sum lo
    _ ≤ ∑ i ∈ range (h+1), cost k (a+i) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => cost_nonneg hk (a+i))
    _ ≤ _ := Moment.bound hk a h

end EverySplit

#print axioms EverySplit.envelope
#print axioms EverySplit.exceptional_count
