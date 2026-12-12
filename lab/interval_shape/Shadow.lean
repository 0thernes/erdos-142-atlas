/- Finite shadow argument for the upper tail of the 3-AP-free triangle.
The paper supplies a colex segment and compares shadow sizes via
Kruskal-Katona. This file proves the incidence and descent steps. -/
import Init

namespace IntervalShadow

/-- Sum over indices 0 through n-1. -/
def total (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | i+1 => total i f + f i

private theorem splitTotal (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [total, ih]
    omega

theorem swapTotals (m n : Nat) (a : Nat → Nat → Nat) :
    total m (fun i => total n (a i)) =
      total n (fun j => total m (fun i => a i j)) := by
  induction m with
  | zero =>
    change 0 = total n (fun _ => 0)
    induction n with
    | zero => rfl
    | succ j ih => exact ih
  | succ i ih =>
    change total i (fun t => total n (a t)) + total n (a i) =
      total n (fun j => total i (fun t => a t j) + a i j)
    rw [ih, splitTotal]

private theorem exactTotal (n k : Nat) (f : Nat → Nat)
    (h : ∀ i, i < n → f i = k) : total n f = k*n := by
  induction n with
  | zero => simp [total]
  | succ i ih =>
    rw [total, ih (fun t ht => h t (by omega)), h i (by omega), Nat.mul_succ]

private theorem boundTotal (n d : Nat) (f : Nat → Nat)
    (h : ∀ j, j < n → f j ≤ d) : total n f ≤ d*n := by
  induction n with
  | zero => simp [total]
  | succ j ih =>
    rw [total, Nat.mul_succ]
    exact Nat.add_le_add (ih (fun t ht => h t (by omega))) (h j (by omega))

/-- m counts k-sets in a comparison family on U points and s counts
its shadow. The incidence matrix has row sums k and column sums at
most U-k+1. The external shadow comparison bounds s by the previous
coefficient p. No condition on matrix entries beyond these sums is needed. -/
theorem incidence (U k m s p : Nat) (a : Nat → Nat → Nat)
    (row : ∀ i, i < m → total s (a i) = k)
    (col : ∀ j, j < s → total m (fun i => a i j) ≤ U-k+1)
    (shadow : s ≤ p) : k*m ≤ (U-k+1)*p := by
  calc
    k*m = total m (fun i => total s (a i)) := (exactTotal m k _ row).symm
    _ = total s (fun j => total m (fun i => a i j)) := swapTotals m s a
    _ ≤ (U-k+1)*s := boundTotal s _ _ col
    _ ≤ (U-k+1)*p := Nat.mul_le_mul_left _ shadow

/-- p is the preceding coefficient, m the current one.
The integer lower bound gives strict descent above (U+1)/2. -/
theorem descent {U k m p : Nat} (level : k ≤ U) (positive : 0 < m)
    (above : U+1 < 2*k) (bound : k*m ≤ (U-k+1)*p) :
    m < p ∧ (2*k-(U+1))*m ≤ (U-k+1)*(p-m) := by
  have h : (U-k+1)*m < (U-k+1)*p :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) positive) bound
  have lt : m < p := by
    apply Nat.lt_of_not_le
    intro le
    exact (Nat.not_le_of_lt h) (Nat.mul_le_mul_left _ le)
  refine ⟨lt, ?_⟩
  rw [show 2*k-(U+1) = k-(U-k+1) by omega, Nat.sub_mul, Nat.mul_sub]
  exact Nat.sub_le_sub_right bound _

#print axioms swapTotals
#print axioms incidence
#print axioms descent

end IntervalShadow
