import Std

/-!
A combinatorial lemma for rank cuts with a single scalar export.
The list contains one positive weight for each dimension of the
retained rational value spaces. Ambient slots persist when a rank is cut.
This file does not assume or verify any analytic density increment.
-/

namespace UpperBounds.PersistentRank

def excess : List Nat → Nat
  | [] => 0
  | a :: rest => (a - 1) + excess rest

theorem excess_perm {u v : List Nat} (p : u.Perm v) : excess u = excess v := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [excess, ih]
  | swap a b rest => simp only [excess]; omega
  | trans _ _ h j => exact h.trans j

theorem sum_perm {u v : List Nat} (p : u.Perm v) : u.sum = v.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b rest => simp only [List.sum_cons]; omega
  | trans _ _ h j => exact h.trans j

/-- Parameters are depth, live weights, fresh count, sum of all fresh
weights, ambient count and number of cuts. Permutations allow a cut
at any live coordinate, independently of order. -/
inductive Run (D : Nat) : List Nat → Nat → Nat → Nat → Nat → Prop
  | empty : Run D [] 0 0 0 0
  | add {l f w a c h} : Run D l f w a c → 1 ≤ h → h ≤ D →
      Run D (h :: l) (f + 1) (w + h) (a + 1) c
  | reorder {l f w a c l'} : Run D l f w a c → l.Perm l' →
      Run D l' f w a c
  | cut {l f w a c h} : Run D ((h + 2) :: l) f w a c →
      Run D ((h + 1) :: l) f w (a + 1) (c + 1)
  | stop {l f w a c} : Run D (1 :: l) f w a c →
      Run D l f w a (c + 1)

variable {D f w a c : Nat} {l : List Nat}

theorem conservation (p : Run D l f w a c) :
    a + excess l = w ∧ c + l.sum = w ∧ w ≤ D * f := by
  induction p with
  | empty => simp [excess]
  | add p hpos hD ih =>
    simp only [excess, List.sum_cons, Nat.mul_add, Nat.mul_one]
    omega
  | reorder p perm ih =>
    rw [← excess_perm perm, ← sum_perm perm]
    exact ih
  | cut p ih =>
    simp only [excess, List.sum_cons] at ih ⊢
    omega
  | stop p ih =>
    simp only [excess, List.sum_cons] at ih
    omega

theorem horizon (p : Run D l f w a c) {T d₀ : Nat} (budget : f ≤ T * d₀) :
    max a c ≤ D * T * d₀ := by
  obtain ⟨ha, hc, hw⟩ := conservation p
  have h : w ≤ D * T * d₀ := by
    rw [Nat.mul_assoc]
    exact Nat.le_trans hw (Nat.mul_le_mul_left D budget)
  omega

#print axioms conservation
#print axioms horizon

end UpperBounds.PersistentRank


namespace UpperBounds.PersistentRank

/-- Upper exponents for one uniform majorant at the width levels,
then the last root cost. -/
def degree (b x : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => 1 + b * degree b x n

theorem majorant {P b x n : Nat} {v : Nat → Nat} (start : v 0 ≤ P ^ x)
    (next : ∀ i, i < n → v (i + 1) ≤ P * (v i) ^ b) :
    v n ≤ P ^ degree b x n := by
  induction n with
  | zero => exact start
  | succ n ih =>
    have prev := ih (fun i h => next i (by omega))
    have step := Nat.le_trans (next n (by omega))
      (Nat.mul_le_mul_left P (Nat.pow_le_pow_left prev b))
    rw [degree, Nat.pow_add, Nat.pow_one, Nat.mul_comm b, Nat.pow_mul]
    exact step

theorem degree_strict {b x y : Nat} (bpos : 0 < b) (lt : x < y) (n : Nat) :
    degree b x n < degree b y n := by
  induction n with
  | zero => exact lt
  | succ n ih =>
    rw [degree, degree]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ih bpos) 1

theorem beats_reset (a D b : Nat) (bpos : 0 < b) (depth : 2 ≤ D) :
    degree b (a + 1) (D + 1) < degree b (a + D) (D + 1) :=
  degree_strict bpos (by omega) _

#print axioms majorant
#print axioms beats_reset

end UpperBounds.PersistentRank
