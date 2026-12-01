import Std

/-! A rational specification for the interval cutoff densities. A length-`n`
Boolean word represents an occupied subset of the sites 0 through n-1. -/
namespace CutoffDensity

def Admissible (k D : Nat) (w : List Bool) : Prop :=
  ∀ start d : Nat, 0 < d → d ≤ D →
    ¬ (∀ j : Fin k, w[start + j.val * d]? = some true)

theorem admissible_smaller_cutoff {k d D : Nat} {w : List Bool}
    (h : Admissible k D w) (le : d ≤ D) : Admissible k d w := by
  intro start step positive bounded
  exact h start step positive (Nat.le_trans bounded le)

/-- The limiting maximum occupied fraction is `a/b`. At precision `1/t`, all
sufficiently large lengths have an upper bound for every admissible word and
an admissible witness for the lower bound. Both inequalities are cross-multiplied. -/
def IsDensity (k D a b : Nat) : Prop :=
  0 < b ∧ ∀ t : Nat, 0 < t → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (∀ w : List Bool, w.length = n → Admissible k D w →
      t * (b * w.count true) ≤ t * (a * n) + b * n) ∧
    (∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      t * (a * n) ≤ t * (b * w.count true) + b * n)

/-- Uniform additive errors on the two sides vanish after division by length.
The lower witness and the upper proof are independent hypotheses. -/
theorem of_finite_bounds {k D a b upperError lowerError : Nat} (hb : 0 < b)
    (upper : ∀ w, Admissible k D w → b * w.count true ≤ a * w.length + upperError)
    (lower : ∀ n, ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      a * n ≤ b * w.count true + lowerError) : IsDensity k D a b := by
  refine ⟨hb, fun t _ => ⟨t * max upperError lowerError, ?_⟩⟩
  intro n hn
  have hbn : n ≤ b * n := by
    simpa using Nat.mul_le_mul_right n (show 1 ≤ b by omega)
  have err (c : Nat) (hc : c ≤ max upperError lowerError) : t * c ≤ b * n :=
    Nat.le_trans (Nat.mul_le_mul_left t hc) (Nat.le_trans hn hbn)
  constructor
  · intro w hw legal
    have scaled := Nat.mul_le_mul_left t (upper w legal)
    rw [hw, Nat.mul_add] at scaled
    exact Nat.le_trans scaled (Nat.add_le_add_left (err _ (Nat.le_max_left _ _)) _)
  · obtain ⟨w, hw, legal, h⟩ := lower n
    have scaled := Nat.mul_le_mul_left t h
    rw [Nat.mul_add] at scaled
    exact ⟨w, hw, legal, Nat.le_trans scaled
      (Nat.add_le_add_left (err _ (Nat.le_max_right _ _)) _)⟩

private theorem compare_densities {k D a b c d : Nat}
    (first : IsDensity k D a b) (second : IsDensity k D c d) : c*b ≤ a*d := by
  let t := 2 * (b*d) + 1
  obtain ⟨N, u⟩ := first.2 t (by dsimp [t]; omega)
  obtain ⟨M, v⟩ := second.2 t (by dsimp [t]; omega)
  let n := max N M + 1
  have hn : 0 < n := by dsimp [n]; omega
  obtain ⟨w, len, legal, low⟩ := (v n (by dsimp [n]; omega)).2
  have high := (u n (by dsimp [n]; omega)).1 w len legal
  have both : (t*(c*b))*n ≤ (t*(a*d) + 2*(b*d))*n := calc
    (t*(c*b))*n = b*(t*(c*n)) := by ac_rfl
    _ ≤ b*(t*(d*w.count true) + d*n) := Nat.mul_le_mul_left b low
    _ = d*(t*(b*w.count true)) + (b*d)*n := by rw [Nat.mul_add]; ac_rfl
    _ ≤ d*(t*(a*n) + b*n) + (b*d)*n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left d high) _
    _ = (t*(a*d) + 2*(b*d))*n := by
      simp only [Nat.mul_add, Nat.two_mul, Nat.add_mul]
      ac_rfl
  have canceled := Nat.le_of_mul_le_mul_right both hn
  by_cases smaller : c*b ≤ a*d
  · exact smaller
  have inc := Nat.mul_le_mul_left t (show a*d+1 ≤ c*b by omega)
  rw [Nat.mul_succ] at inc
  dsimp [t] at canceled inc
  omega

/-- Any two accepted rational answers for the same cutoff agree in value. -/
theorem density_unique {k D a b c d : Nat}
    (first : IsDensity k D a b) (second : IsDensity k D c d) : a*d = c*b :=
  Nat.le_antisymm (compare_densities second first) (compare_densities first second)

/-- Each open target calls for an explicit numerator and positive denominator
along with both the upper proof and the attaining lower-density argument. -/
def Triple52 (a b : Nat) := IsDensity 3 52 a b
def Four22 (a b : Nat) := IsDensity 4 22 a b
def Five25 (a b : Nat) := IsDensity 5 25 a b

theorem zero_denominator_excluded (k D a : Nat) : ¬ IsDensity k D a 0 :=
  fun h => Nat.lt_irrefl 0 h.1

/-- The last site of a window counts. Sites beyond the word are absent. -/
example : ¬ Admissible 3 1 [true, true, true] := by
  intro h
  exact h 0 1 (by decide) (by decide) (by decide)

#print axioms admissible_smaller_cutoff
#print axioms of_finite_bounds
#print axioms density_unique
#print axioms zero_denominator_excluded
end CutoffDensity
