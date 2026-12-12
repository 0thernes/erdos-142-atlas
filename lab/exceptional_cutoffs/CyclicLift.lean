/-!
Finite cyclic lifts for the cutoff progression problem.

All words are indexed from zero. Neither period is required to be minimal.
The cyclic convention forbids every nonzero step, including steps of small
order for which two or more terms of the progression coincide.
-/

set_option autoImplicit false

namespace CyclicLift

def Admissible (k D : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → d ≤ D → (∀ i < k, A (a + i*d) = true) → False

def CyclicFree (k m : Nat) (B : Nat → Bool) : Prop :=
  ∀ a d : Nat, (∀ i < k, B ((a + i*d) % m) = true) → d % m = 0

def Periodic (T : Nat) (A : Nat → Bool) : Prop :=
  0 < T ∧ ∀ x, A (x + T) = A x

def count (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count A n + (if A n then 1 else 0)

def lift (m : Nat) (A B : Nat → Bool) (x : Nat) : Bool :=
  A (x / m) && B (x % m)

variable {k D m T : Nat} {A B : Nat → Bool}

/-- Every surviving step is a multiple of m. Its quotient lies in [1,D]. -/
theorem admissible_lift (hm : 0 < m) (hA : Admissible k D A) (hB : CyclicFree k m B) :
    Admissible k (m * (D + 1) - 1) (lift m A B) := by
  intro a d hd hlim hall
  have pair (i : Nat) (hi : i < k) :
      A ((a + i*d) / m) = true ∧ B ((a + i*d) % m) = true :=
    Bool.and_eq_true_iff.mp (hall i hi)
  have hz := hB a d (fun i hi => (pair i hi).2)
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hz
  have hq : 0 < q := by
    by_cases h : q = 0
    · simp [h] at hd
    · omega
  have hlt : m*q < m*(D+1) := by omega
  have hle := Nat.lt_of_mul_lt_mul_left hlt
  apply hA (a / m) q hq (by omega)
  intro i hi
  have hiA := (pair i hi).1
  rw [Nat.mul_left_comm i m q, Nat.add_mul_div_left _ _ hm] at hiA
  exact hiA

theorem periodic_lift (hm : 0 < m) (hA : Periodic T A) :
    Periodic (m*T) (lift m A B) := by
  refine ⟨Nat.mul_pos hm hA.1, ?_⟩
  intro x
  unfold lift
  rw [Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left, hA.2]

private theorem block_count (hm : 0 < m) (t r : Nat) (hr : r ≤ m) :
    count (lift m A B) (m*t + r) =
      count (lift m A B) (m*t) + (if A t then count B r else 0) := by
  induction r with
  | zero => simp [count]
  | succ r ih =>
    have h : r < m := hr
    have bit : lift m A B (m*t + r) = (A t && B r) := by
      unfold lift
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt h, Nat.add_zero, Nat.add_comm (m*t),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [Nat.add_succ, count, ih (by omega), bit, count.eq_2 B r]
    cases A t <;> simp [Nat.add_assoc]

theorem count_lift (hm : 0 < m) (A B : Nat → Bool) (T : Nat) :
    count (lift m A B) (m*T) = count A T * count B m := by
  induction T with
  | zero => simp [count]
  | succ t ih =>
    rw [Nat.mul_succ, block_count hm t m (Nat.le_refl m), ih, count.eq_2 A t, Nat.add_mul]
    cases A t <;> simp

/-- An exact finite witness giving the product of the two densities. -/
theorem lift_witness (hm : 0 < m) (hT : Periodic T A)
    (hA : Admissible k D A) (hB : CyclicFree k m B) :
    Periodic (m*T) (lift m A B) ∧
    Admissible k (m*(D+1)-1) (lift m A B) ∧
    count (lift m A B) (m*T) = count A T * count B m :=
  ⟨periodic_lift hm hT, admissible_lift hm hA hB, count_lift hm A B T⟩

#print axioms lift_witness

def pair3 (i : Nat) : Bool := decide (i < 2)

theorem free_pair3 : CyclicFree 3 3 pair3 := by
  intro a d all
  have x := all 0 (by decide)
  have y := all 1 (by decide)
  have z := all 2 (by decide)
  simp [pair3] at x y z
  rw [Nat.add_mod] at y z
  rw [Nat.mul_mod] at z
  have ha : a % 3 = 0 ∨ a % 3 = 1 := by omega
  have hd : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases ha with ha | ha <;> rcases hd with hd | hd | hd <;>
    simp [ha, hd] at y z ⊢

theorem triple_lift (hT : Periodic T A) (hA : Admissible 3 D A) :
    Periodic (3*T) (lift 3 A pair3) ∧
    Admissible 3 (3*D+2) (lift 3 A pair3) ∧
    count (lift 3 A pair3) (3*T) = count A T * 2 := by
  have h := lift_witness (by decide : 0 < 3) hT hA free_pair3
  rw [show 3*(D+1)-1 = 3*D+2 by omega, show count pair3 3 = 2 by rfl] at h
  exact h

#print axioms triple_lift
end CyclicLift
