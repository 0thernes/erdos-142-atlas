import Smooth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Accumulated smoothing losses in translated windows

A geometric recurrence and telescoping give a uniform bound on all
translated windows under a bound on the loss at their endpoints.
-/

open Finset
noncomputable section
namespace APBudget

def b (r : ℕ → ℝ) (j : ℕ) := B r (3^j)

def loss (r : ℕ → ℝ) (j : ℕ) := Real.log (b r j) - Real.log (b r (j+1))

def carry (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (3/4:ℝ) * carry r j + 6 * loss r j

def cost (r : ℕ → ℝ) (j L : ℕ) :=
  carry r j + 2 * (Real.log (b r j) - Real.log (b r (j+L))) +
    12 * (Real.log (b r (j+L)) - Real.log (b r (j+L+2)))

variable {r : ℕ → ℝ}

private theorem carryPos (p : Profile r) (j : ℕ) : 0 ≤ carry r j := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    have hpos : 0 < b r (j+1) := by
      have hn : 0 < (3:ℕ)^(j+1) := by positivity
      have hs := (p.pos _ hn).trans_le (upper p hn)
      exact pos_of_mul_pos_right hs (by positivity)
    have hdec : b r (j+1) ≤ b r j :=
      anti p (by positivity) (by rw [pow_succ]; omega)
    have h : 0 ≤ loss r j := sub_nonneg.mpr (Real.log_le_log hpos hdec)
    rw [carry]
    positivity

private theorem singleLoss (r : ℕ → ℝ) (J H : ℕ) :
    ∑ i ∈ range H, loss r (J+i) =
      Real.log (b r J) - Real.log (b r (J+H)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, loss, Nat.add_succ J H]
    ring

private theorem advance (r : ℕ → ℝ) (J H : ℕ) :
    (∑ i ∈ range H, carry r (J+1+i)) =
      3/4 * (∑ i ∈ range H, carry r (J+i)) +
        6 * (Real.log (b r J) - Real.log (b r (J+H))) := by
  rw [← singleLoss, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show J + 1 + i = J+i+1 by omega, carry]

private theorem carryBound (p : Profile r) (H : ℕ) (A : ℝ)
    (bound : ∀ J, Real.log (b r J) - Real.log (b r (J+H)) ≤ A) (J : ℕ) :
    (∑ i ∈ range H, carry r (J+i)) ≤ 24*A := by
  induction J with
  | zero =>
    have ha := advance r 0 H
    have hb := bound 0
    have hs := sum_range_succ' (carry r) H
    rw [sum_range_succ, show carry r 0 = 0 by rfl, add_zero] at hs
    simp only [zero_add, add_comm 1] at ha hb ⊢
    linarith only [ha, hb, hs, carryPos p H]
  | succ J ih =>
    rw [advance]
    linarith only [ih, bound J]

private theorem slideBound (H : ℕ) (A : ℝ)
    (bound : ∀ J, Real.log (b r J) - Real.log (b r (J+H)) ≤ A) (J L : ℕ) :
    (∑ i ∈ range H, (Real.log (b r (J+i)) - Real.log (b r (J+i+L)))) ≤ (L:ℝ)*A := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : (∑ i ∈ range H, (Real.log (b r (J+i)) - Real.log (b r (J+i+(L+1))))) =
        (∑ i ∈ range H, (Real.log (b r (J+i)) - Real.log (b r (J+i+L)))) +
          ∑ i ∈ range H, loss r (J+L+i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [loss, show J+L+i = J+i+L by omega, ← Nat.add_assoc (J+i) L 1]
      ring
    rw [hs, singleLoss, Nat.cast_succ]
    linarith only [ih, bound (J+L)]

/-- A bound on each H-step loss controls every H-term sum of costs. -/
theorem budget (p : Profile r) (H : ℕ) (A : ℝ)
    (bound : ∀ J, Real.log (b r J) - Real.log (b r (J+H)) ≤ A) (J L : ℕ) :
    (∑ i ∈ range H, cost r (J+i) L) ≤ (2*(L:ℝ)+48)*A := by
  have hs := slideBound H A bound (J+L) 2
  rw [Nat.cast_ofNat] at hs
  simp only [cost, sum_add_distrib, ← mul_sum]
  have he : (∑ i ∈ range H, (Real.log (b r (J+i+L)) - Real.log (b r (J+i+L+2)))) =
      ∑ i ∈ range H, (Real.log (b r (J+L+i)) - Real.log (b r (J+L+i+2))) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show J+i+L = J+L+i by omega]
  rw [he]
  linarith only [carryBound p H A bound J, slideBound H A bound J L, hs]

#print axioms budget

end APBudget
