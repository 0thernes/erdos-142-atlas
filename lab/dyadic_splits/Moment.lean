import LogBudget
import Cuts

/-!
# A uniform first moment for the relative two-cut error

Use the accumulated-loss recurrence of the companion dyadic oscillation
calculation (frontier-direct/Budget.lean), with natural-number losses from
Cuts. Pairing it with the local error 2e+d gives constants 4 and 7 before
telescoping. The block estimate is uniform in the starting exponent.
-/

namespace Moment

noncomputable section

open Extremal

def e (k j : ℕ) : ℝ := (Cuts.error (r k) j : ℝ) / r k (2^j)
def d (k j : ℕ) : ℝ := 2 - (r k (2^(j+1)) : ℝ) / r k (2^j)
def cost (k j : ℕ) : ℝ := 2 * e k j + d k j

variable {k : ℕ}

theorem two (hk : 3 ≤ k) : r k 2 = 2 := by
  have free : Free k (Finset.range 2) := by
    rw [free_iff (by omega)]
    intro a t ht hm
    have h := Finset.mem_range.mp (hm 2 (by omega))
    omega
  exact le_antisymm (le_length k 2) (by simpa using free.card_le (N := 2) (by exact le_rfl))

theorem growth (hk : 3 ≤ k) (j : ℕ) :
    2 * Cuts.F (r k) j ≤ Cuts.F (r k) (j+2) := by
  have hg := Extremal.product k 2 (2^j)
  rw [two hk, show 2 * 2 * 2^j = (2:ℕ)^(j+2) by rw [pow_add, mul_comm]; rfl] at hg
  exact hg

theorem error_le (hk : 3 ≤ k) (j : ℕ) :
    Cuts.error (r k) j ≤ 2 * Cuts.F (r k) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [Cuts.error]
    | 1 =>
      have hm : Cuts.F (r k) 0 ≤ Cuts.F (r k) 1 := Extremal.mono k _ _ (by decide)
      rw [Cuts.error, Cuts.error, Cuts.loss]
      omega
    | t+2 =>
      have hi := ih t (by omega)
      have hg := growth hk t
      have h1 := Cuts.accounting (Extremal.sub k) t
      have h2 := Cuts.accounting (Extremal.sub k) (t+1)
      rw [Nat.add_assoc t 1 1, show (1:ℕ)+1 = 2 by rfl] at h2
      rw [Cuts.error, Cuts.error]
      omega

theorem pos (hk : 3 ≤ k) (j : ℕ) : 0 < (r k (2^j) : ℝ) :=
  Nat.cast_pos.mpr (Extremal.positive hk _ (by positivity))

theorem e_nonneg (k j : ℕ) : 0 ≤ e k j := by
  unfold e
  positivity

theorem e_le (hk : 3 ≤ k) (j : ℕ) : e k j ≤ 2 := by
  apply (div_le_iff₀ (pos hk j)).mpr
  have h := error_le hk j
  unfold Cuts.F at h
  exact_mod_cast h

theorem d_nonneg (hk : 3 ≤ k) (j : ℕ) : 0 ≤ d k j := by
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (pos hk j)).mpr
  have h := Cuts.step (Extremal.sub k) j
  unfold Cuts.F at h
  exact_mod_cast h

theorem cost_nonneg (hk : 3 ≤ k) (j : ℕ) : 0 ≤ cost k j :=
  add_nonneg (mul_nonneg (by norm_num) (e_nonneg k j)) (d_nonneg hk j)

theorem identity (hk : 3 ≤ k) (j : ℕ) :
    2 * e k (j+1) = e k j + d k j * (1 + e k (j+1)) := by
  have ha := pos hk j
  have hb := pos hk (j+1)
  have hs : (Cuts.error (r k) (j+1) : ℝ) + r k (2^(j+1)) =
      (Cuts.error (r k) j : ℝ) + 2 * r k (2^j) := by
    have hn := Cuts.accounting (Extremal.sub k) j
    unfold Cuts.F at hn
    exact_mod_cast (show Cuts.error (r k) (j+1) + r k (2^(j+1)) =
      Cuts.error (r k) j + 2 * r k (2^j) by rw [Cuts.error]; omega)
  unfold e d
  rw [eq_sub_of_add_eq hs]
  field_simp
  ring

theorem step (hk : 3 ≤ k) (j : ℕ) :
    cost k j ≤ 4 * (e k j - e k (j+1)) + 7 * d k j := by
  have ht := mul_le_mul_of_nonneg_left (e_le hk (j+1)) (d_nonneg hk j)
  unfold cost
  linarith only [ht, identity hk j]

theorem telescope (hk : 3 ≤ k) (a t : ℕ) :
    ∑ i ∈ Finset.range t, cost k (a+i) ≤
      4 * (e k a - e k (a+t)) + 7 * ∑ i ∈ Finset.range t, d k (a+i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Nat.add_assoc]
    linarith only [ih, step hk (a+t)]

/-- The starting shell a is arbitrary. The h+1 terms include the last shell a+h. -/
theorem bound (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ Finset.range (h+1), cost k (a+i) ≤
      8 + 14 * (Real.log 2 + 4 * Real.sqrt (h * Real.log 2)) := by
  have hd : ∑ i ∈ Finset.range (h+1), d k (a+i) ≤
      2 * (Real.log 2 + 4 * Real.sqrt (h * Real.log 2)) := LogBudget.bound hk a h
  linarith only [telescope hk a (h+1), e_le hk a, e_nonneg k (a+(h+1)), hd]

#print axioms bound

end
end Moment
