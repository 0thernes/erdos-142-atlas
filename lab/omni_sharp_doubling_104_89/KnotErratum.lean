/-!
Two counterexamples to the printed finite vertex criteria in the
December 2026 first edition of the 104/89 note. Lean 4.35.0, core only.

Here M = 2 and G i = i % 4. The printed hypotheses and the corrected
hypotheses use knot indices i. Multiply the knot increment A by d
when returning to the unnormalised model. Nothing in this file claims
that the profile with M = 54 fails its Lean tests.
-/
set_option autoImplicit false
namespace KnotErratum

def G (i : Nat) : Nat := i % 4

/-- The first-edition formula specialized to M = 2. -/
def extra (d u : Nat) : Nat :=
  let i := 2 * u / d
  let r := 2 * u % d
  (d - r) * G i + r * G (i + 1)

def F (A d x : Nat) : Nat := A * (2 * x) + extra d (x % (2*d))

def printedMono (A : Nat) : Prop := ∀ i : Nat, i < 4 → G i ≤ G (i+1) + A*2
def correctedMono (A : Nat) : Prop := ∀ i : Nat, i < 4 → G i ≤ G (i+1) + A

def printedCap (A n m : Nat) : Prop :=
  ∀ i : Nat, i ≤ 4 → m * (A * 2 * i + G i) ≤ n * (A * 2 * i)
def correctedCap (A n m : Nat) : Prop :=
  ∀ i : Nat, i ≤ 4 → m * (A * i + G i) ≤ n * (A * i)

theorem print_mono_fails :
    G 0 = 0 ∧ G 4 = 0 ∧ printedMono 2 ∧ ¬correctedMono 2 ∧
    0 < (2 : Nat) ∧ 3 < (4 : Nat) ∧ F 2 2 3 = 18 ∧ F 2 2 4 = 16 ∧
    F 2 2 4 < F 2 2 3 := by
  refine ⟨rfl, rfl, ?_, ?_, by decide, by decide, rfl, rfl, by decide⟩
  · intro i hi
    unfold G
    omega
  · intro h
    have h3 := h 3 (by decide)
    exact (by decide : ¬(G 3 ≤ G (3+1) + 2)) h3

theorem print_cap_fails :
    G 0 = 0 ∧ G 4 = 0 ∧ correctedMono 3 ∧ printedCap 3 7 6 ∧
    ¬correctedCap 3 7 6 ∧ 7*10 ≤ (6*12 : Nat) ∧ F 3 2 1 = 8 ∧
    F 3 2 12 = 72 ∧ F 3 2 (12*1) < 10 * F 3 2 1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, by decide, rfl, rfl, by decide⟩
  · intro i hi
    unfold G
    omega
  · intro i hi
    unfold G
    omega
  · intro h
    have h1 := h 1 (by decide)
    exact (by decide : ¬(6 * (3 * 1 + G 1) ≤ 7 * (3 * 1))) h1

/-- Exact scaled tent formula for all positive denominators. -/
theorem tent {d u : Nat} (hd : 0 < d) (hu : u < 2*d) :
    extra d u = min (2*u) (6*(2*d-u)) := by
  have hv := Nat.mod_add_div (2*u) d
  have hr := Nat.mod_lt (2*u) hd
  have hi : 2*u / d < 4 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  have hq : 2*u/d = 0 ∨ 2*u/d = 1 ∨ 2*u/d = 2 ∨ 2*u/d = 3 := by
    generalize 2*u/d = k at hi ⊢
    omega
  unfold extra
  rcases hq with h | h | h | h <;>
    simp only [h, G] at hv ⊢ <;> simp at hv ⊢ <;> omega

def E (d x : Nat) : Nat := extra d (x % (2*d))

theorem E_bound {d : Nat} (hd : 0 < d) (x : Nat) : E d x ≤ 2*x := by
  unfold E
  rw [tent hd (Nat.mod_lt _ (by omega : 0 < 2*d))]
  have := Nat.mod_le x (2*d)
  omega

theorem gluing {d A x y : Nat} (hd : 0 < d) (ha : 2 ≤ A) (hyx : y ≤ x) :
    F A d x + F A d y ≤ F A d (2*x+y) := by
  have hx := E_bound hd x
  have hy := E_bound hd y
  have hg := Nat.mul_le_mul_right (2*x) ha
  change A * (2*x) + E d x + (A * (2*y) + E d y) ≤
         A * (2*(2*x+y)) + E d (2*x+y)
  rw [show 2*(2*x+y) = 2*x+2*x+2*y by omega, Nat.mul_add, Nat.mul_add]
  omega

theorem E_sub {d : Nat} (hd : 0 < d) (x y : Nat) :
    E d (x+y) ≤ E d x + E d y := by
  have hp : 0 < 2*d := by omega
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  unfold E
  rw [tent hd (Nat.mod_lt (x+y) hp), tent hd hx, tent hd hy, Nat.add_mod]
  by_cases h : x % (2*d) + y % (2*d) < 2*d
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*d ≤ x % (2*d) + y % (2*d)),
        Nat.mod_eq_of_lt (by omega : x % (2*d) + y % (2*d) - 2*d < 2*d)]
    omega

theorem subadditive {d : Nat} (hd : 0 < d) (A x y : Nat) :
    F A d (x+y) ≤ F A d x + F A d y := by
  have h := E_sub hd x y
  change A * (2*(x+y)) + E d (x+y) ≤ A * (2*x) + E d x + (A * (2*y) + E d y)
  rw [Nat.mul_add, Nat.mul_add]
  omega

theorem cap_example_mono {d x y : Nat} (hd : 0 < d) (hxy : x ≤ y) :
    F 3 d x ≤ F 3 d y := by
  have hp : 0 < 2*d := by omega
  have hx := Nat.mod_lt x hp
  have hy := Nat.mod_lt y hp
  have hq := Nat.div_le_div_right hxy (c := 2*d)
  have hs := Nat.mul_le_mul_left (2*d) hq
  have he := Nat.mod_add_div x (2*d)
  have hf := Nat.mod_add_div y (2*d)
  unfold F
  rw [tent hd hx, tent hd hy]
  by_cases h : x / (2*d) = y / (2*d)
  · rw [h] at he
    omega
  · have hm := Nat.mul_le_mul_left (2*d) (by omega : x / (2*d) + 1 ≤ y / (2*d))
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

#print axioms print_mono_fails
#print axioms print_cap_fails
#print axioms tent
#print axioms gluing
#print axioms subadditive
#print axioms cap_example_mono
end KnotErratum
