-- SPDX-License-Identifier: Apache-2.0
-- Standalone Lean 4.35.0. All convolutions use counting measure.
-- On a singleton the uniform probability mass is its indicator.
import Std

namespace P9

abbrev G := Fin 3
abbrev Fn := G → Nat

def point (a : G) : Fn := fun x => if x = a then 1 else 0

def conv (f g : Fn) (x : G) : Nat :=
  f 0 * g (x - 0) + f 1 * g (x - 1) + f 2 * g (x - 2)

def reflect (f : Fn) : Fn := fun x => f (0 - x)

def power (f : Fn) : Nat → Fn
  | 0 => point 0
  | n + 1 => conv f (power f n)

-- A=M=L={0}, S={1}. The image of addition has one element, K=1, eta=1.
theorem sumset (t : G) :
    (∃ a s : G, a = 0 ∧ s = 1 ∧ a + s = t) ↔ t = 1 := by
  revert t
  decide

def base : Fn := conv (conv (point 0) (point 0)) (point 0)

-- A candidate is an indicator. Nonempty and supported on S forces unit mass.
def mass (X : G → Bool) : Fn := fun t => if X t then 1 else 0

theorem forced (X : G → Bool) (hne : ∃ t, X t = true)
    (hsub : ∀ t, X t = true → t = 1) : mass X = point 1 := by
  obtain ⟨t, ht⟩ := hne
  have he := hsub t ht
  subst t
  funext x
  by_cases hx : x = 1
  · subst x
    simp [mass, point, ht]
  · have hn : X x ≠ true := fun h => hx (hsub x h)
    simp [mass, point, hx, hn]

-- Compare at 0 with epsilon=1/2. The error is 1 for EVERY eligible X.
theorem literal_failure (X : G → Bool) (hne : ∃ t, X t = true)
    (hsub : ∀ t, X t = true → t = 1) :
    2 * conv (power (mass X) 1) base 0 + 1 < 2 * base 0 := by
  rw [forced X hne hsub]
  decide

theorem balanced_exact (q : Nat) :
    conv (power (conv (point 1) (reflect (point 1))) q) base = base := by
  have h : conv (point 1) (reflect (point 1)) = point 0 := by
    funext x
    revert x
    decide
  have h0 : conv (point 0) (point 0) = point 0 := by
    funext x
    revert x
    decide
  have hp : power (point 0) q = point 0 := by
    induction q with
    | zero => rfl
    | succ i ih => rw [power, ih, h0]
  rw [h, hp]
  unfold base
  rw [h0, h0, h0]

-- Cleared denominators for the two disjoint spectral estimates and increment.
-- The second comparison also shows q=8 fails this uniform tail budget.
theorem spectral_budget :
    2^8 * 2^9 ≤ (2^17 : Nat) ∧
    2^8 * 2 * 2^9 ≤ (2^(2*9) : Nat) ∧
    2^8 * 2 * 2^9 > (2^(2*8) : Nat) := by decide

theorem density_budget :
    (2^10 - 1) * (2^11 - 1) * 2^9 ≥ (2^9 - 1) * (2^10 * 2^11 : Nat) ∧
    (2^8 - 1) * (2^11 - 1) * (2^7 + 1) * 2^10 ≥
      (2^10 + 1) * (2^8 * 2^11 * 2^7 : Nat) := by decide

-- Numerical upper bounds after dividing out powers of L (L >= 1).
theorem sampling_budget :
    6 * (18 * 4096)^2 * (2^18 + 4) + 1 < (2^53 : Nat) ∧
    16 * (3 + 2^53 * (2^18 + 1)) + 1 < (2^76 : Nat) ∧
    1 + 4097 * 2^76 < (2^89 : Nat) := by decide

theorem final_budget :
    1286 * 4097 + 366 * 8 + 244 < (2^23 : Nat) ∧
    8 + 2 * 2^89 * (2^23 + 3) < (2^114 : Nat) ∧
    11 * 33 * 12^5 < (4 * 16 * 17^5 : Nat) ∧
    2^114 * 6^6 * 3 < (2^(22*6) : Nat) := by decide

theorem triple_blocks (n : Nat) (h : n ≥ 16) : 5 * n ≤ 17 * (n / 3) := by
  omega

#print axioms sampling_budget
#print axioms final_budget
#print axioms triple_blocks
#print axioms sumset
#print axioms literal_failure
#print axioms balanced_exact
#print axioms spectral_budget
#print axioms density_budget
end P9
