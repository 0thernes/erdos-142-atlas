-- SPDX-License-Identifier: Apache-2.0
import SubadditiveLimit

/-!
# A rational window for a subadditive sequence

The denominator may depend on the length. All inequalities below are
cross-multiplied. No real limit, LP optimizer or density is an input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Angle14Limit

/-- A nonempty set of natural numbers has a least element.
    The proof searches downwards from a supplied witness. -/
private theorem leastWitness (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ k, P k ∧ ∀ j, P j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j, hj, hp⟩ := h
      exact ih j hj hp
    · refine ⟨n, hn, fun j hj => ?_⟩
      exact Nat.le_of_not_lt (fun lt => h ⟨j, lt, hj⟩)

/-- At mesh 1/q the least occupied grid level k gives a lower
    numerator k-1 (truncated at zero) and a witnessing block B. -/
theorem grid_block (A : Nat → Nat) (q : Nat) :
    ∃ p B, 1 ≤ B ∧ (∀ n, 1 ≤ n → p * n ≤ q * A n) ∧
      q * A B ≤ (p + 1) * B := by
  let P := fun k => ∃ n, 1 ≤ n ∧ q * A n ≤ k * n
  obtain ⟨k, ⟨B, hB, hb⟩, hmin⟩ :=
    leastWitness P (q * A 1) ⟨1, by decide, by simp⟩
  refine ⟨k - 1, B, hB, ?_, Nat.le_trans hb (Nat.mul_le_mul_right B (by omega))⟩
  intro n hn
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    apply Nat.le_of_not_lt
    intro hc
    have z := hmin k ⟨n, hn, Nat.le_of_lt hc⟩
    omega

/-- For each m, one interval of width 1/m contains every sufficiently
    late normalized value. No near-infimum block is assumed. -/
theorem integer_window (A : Nat → Nat) (h0 : A 0 = 0)
    (hsub : ∀ i j, A (i+j) ≤ A i + A j) (m : Nat) (hm : 1 ≤ m) :
    ∃ p B, 1 ≤ B ∧ ∀ N, 1 ≤ N → A 1 * B * B * (2*m) ≤ N →
      p * N ≤ 2*m * A N ∧ 2*m * A N ≤ (p+2) * N := by
  obtain ⟨p,B,hB,lo,hi⟩ := grid_block A (2*m)
  have lin : ∀ n, A n ≤ A 1 * n := by
    intro n
    simpa [Nat.mul_comm] using subadditive_mul h0 hsub n 1
  have near : 2*m * (2*m) * A B ≤ (2*m*p + 2*m) * B := by
    have h := Nat.mul_le_mul_left (2*m) hi
    simpa only [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one] using h
  refine ⟨p,B,hB,fun N hn hc => ?_⟩
  obtain ⟨lower,upper⟩ := fekete_window_around_inf h0 hsub lin (by omega) lo B hB m hm near N hn hc
  refine ⟨lower, Nat.le_of_mul_le_mul_left ?_ hm⟩
  rw [← Nat.mul_assoc m (2*m) (A N), ← Nat.mul_assoc m (p+2) N, Nat.mul_add m p 2, Nat.mul_comm m 2]
  exact upper

/-- Existence of a least integer upper bound and its rounding error. -/
private theorem ceiling_spec (x d : Nat) (hd : 0 < d) :
    ∃ a, x ≤ a*d ∧ a*d ≤ x+d ∧ ∀ j, x ≤ j*d → a ≤ j := by
  have hx : x ≤ x*d := by simpa using Nat.mul_le_mul_left x hd
  obtain ⟨a,h,hl⟩ := leastWitness (fun a => x ≤ a*d) x hx
  refine ⟨a,h,?_,hl⟩
  cases a with
  | zero => simp
  | succ a =>
    have lt : a*d < x := Nat.lt_of_not_ge (fun l => Nat.not_succ_le_self a (hl a l))
    rw [Nat.succ_mul]
    omega

/-- A subadditive sequence F/G of nonnegative rationals admits
    subadditive integer majorants with rounding error at most one. -/
theorem rounded_subadditive (F G : Nat → Nat) (h0 : F 0 = 0)
    (hg : ∀ n, 0 < G n)
    (hs : ∀ i j, F (i+j) * (G i * G j) ≤ (F i * G j + F j * G i) * G (i+j)) :
    ∃ A : Nat → Nat, A 0 = 0 ∧ (∀ i j, A (i+j) ≤ A i + A j) ∧
      ∀ n, F n ≤ A n * G n ∧ A n * G n ≤ F n + G n := by
  let A := fun n => Classical.choose (ceiling_spec (F n) (G n) (hg n))
  have h : ∀ n, F n ≤ A n * G n ∧ A n * G n ≤ F n + G n ∧
      ∀ j, F n ≤ j * G n → A n ≤ j :=
    fun n => Classical.choose_spec (ceiling_spec (F n) (G n) (hg n))
  refine ⟨A, Nat.eq_zero_of_le_zero ((h 0).2.2 0 (by simp [h0])), ?_,
    fun n => ⟨(h n).1, (h n).2.1⟩⟩
  intro i j
  apply (h (i+j)).2.2
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (hg i) (hg j))
  apply Nat.le_trans (hs i j)
  have hab := Nat.add_le_add (Nat.mul_le_mul_right (G j) (h i).1)
    (Nat.mul_le_mul_right (G i) (h j).1)
  have hh := Nat.mul_le_mul_right (G (i+j)) hab
  apply Nat.le_trans hh
  apply Nat.le_of_eq
  simp only [Nat.add_mul]
  ac_rfl

/-- A mesh of step 1/(4m) and a window of width 1/m suffice
    for every nonnegative rational subadditive sequence F/G with F(0)=0.
    The denominator G may vary arbitrarily with n. -/
theorem rational_window (F G : Nat → Nat) (h0 : F 0 = 0)
    (hg : ∀ n, 0 < G n)
    (hs : ∀ i j, F (i+j) * (G i * G j) ≤ (F i * G j + F j * G i) * G (i+j))
    (m : Nat) (hm : 1 ≤ m) :
    ∃ p T, 1 ≤ T ∧ ∀ n, T ≤ n →
      p * n * G n ≤ 4*m * F n ∧ 4*m * F n ≤ (p+4) * n * G n := by
  obtain ⟨A,ha,sub,bounds⟩ := rounded_subadditive F G h0 hg hs
  obtain ⟨k,B,_,window⟩ := integer_window A ha sub (2*m) (by omega)
  refine ⟨k-1, max (4*m) (A 1 * B * B * (2*(2*m))), by omega, ?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := window n (by omega) (by omega)
  rw [show 2*(2*m) = 4*m by omega] at lo hi
  obtain ⟨h1,h2⟩ := bounds n
  constructor
  · cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one]
      have h3 := Nat.le_trans (Nat.mul_le_mul_right (G n) lo)
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (4*m) h2 :
          4*m*A n*G n ≤ 4*m*(F n+G n))
      rw [Nat.succ_mul, Nat.add_mul, Nat.mul_add] at h3
      have hn' : 4*m*G n ≤ n*G n := Nat.mul_le_mul_right (G n) (by omega)
      omega
  · have h4 := Nat.mul_le_mul_left (4*m) h1
    rw [← Nat.mul_assoc] at h4
    exact Nat.le_trans h4 (Nat.mul_le_mul_right (G n)
      (Nat.le_trans hi (Nat.mul_le_mul_right n (by omega))))

/-- Cauchy estimate for normalized values. Swap n and l for the other sign. -/
theorem rational_cauchy (F G : Nat → Nat) (h0 : F 0 = 0)
    (hg : ∀ n, 0 < G n)
    (hs : ∀ i j, F (i+j) * (G i * G j) ≤ (F i * G j + F j * G i) * G (i+j))
    (m : Nat) (hm : 1 ≤ m) :
    ∃ T, 1 ≤ T ∧ ∀ n l, T ≤ n → T ≤ l →
      m * F n * (l * G l) ≤ m * F l * (n * G n) + (n * G n) * (l * G l) := by
  obtain ⟨p,T,hT,window⟩ := rational_window F G h0 hg hs m hm
  refine ⟨T, hT, fun n l hn hl => ?_⟩
  have hn' := Nat.mul_le_mul_right (l * G l) (window n hn).2
  have hl' := Nat.mul_le_mul_right (n * G n) (window l hl).1
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    4 * (m * F n * (l * G l)) = 4*m * F n * (l * G l) := by ac_rfl
    _ ≤ (p+4) * n * G n * (l * G l) := hn'
    _ = p*l*G l*(n*G n) + 4*((n*G n)*(l*G l)) := by
      simp only [Nat.add_mul]
      ac_rfl
    _ ≤ 4*m*F l*(n*G n) + 4*((n*G n)*(l*G l)) := Nat.add_le_add_right hl' _
    _ = 4 * (m * F l * (n * G n) + (n * G n) * (l * G l)) := by
      rw [Nat.mul_add]
      ac_rfl

#print axioms rational_cauchy
#print axioms grid_block
#print axioms integer_window
#print axioms rounded_subadditive
#print axioms rational_window
end Angle14Limit

