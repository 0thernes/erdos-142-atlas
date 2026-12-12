import Obstruction

/-! The relative loss forced by the pair of prefixes is attained.
All positions use zero-based indexing. -/

namespace ScaleGrowth
set_option maxHeartbeats 2000000

/-- Delete the central site from the short interval and the first
three sites from the additional interval. -/
theorem obstruction_attained {k t : Nat} (ht : 1 ≤ t) (eq : k = 6*t+3) :
    ∃ f : Nat → Bool, Free k f ∧ count f (2*k-1) = 2*k-2 ∧
      count f (3*k-1) = 3*k-5 := by
  let f := fun x : Nat => decide (x < 3*k-1 ∧ x ≠ k-1 ∧
      x ≠ 2*k-1 ∧ x ≠ 2*k ∧ x ≠ 2*k+1)
  have hf : Free k f := by
    intro a d hd hit
    have ok (i : Nat) (hi : i < k) :
        a+i*d < 3*k-1 ∧ a+i*d ≠ k-1 ∧ a+i*d ≠ 2*k-1 ∧
        a+i*d ≠ 2*k ∧ a+i*d ≠ 2*k+1 := of_decide_eq_true (hit i hi)
    have fin := (ok (k-1) (by omega)).1
    have bd : d < 4 := by
      by_cases h : 4 ≤ d
      · have u := Nat.mul_le_mul_left (k-1) h
        omega
      · omega
    by_cases h : d = 1
    · subst d
      by_cases e : a ≤ k-1
      · have z := ok (k-1-a) (by omega)
        omega
      have z := ok (2*k-1-a) (by omega)
      omega
    by_cases h' : d = 2
    · subst d
      by_cases e : a%2 = 0
      · have z := ok ((k-1-a)/2) (by omega)
        omega
      have z := ok ((2*k-1-a)/2) (by omega)
      omega
    have h'' : d = 3 := by omega
    subst d
    have z := ok (4*t+2) (by
      have e := Nat.mul_le_mul_left 2 ht
      omega)
    omega
  have c₀ : count f (k-1) = k-1 := by
    apply initial
    intro i hi
    exact decide_eq_true (by omega)
  have c₁ : count f k = k-1 := by
    have e : f (k-1) = false := decide_eq_false (by omega)
    have a := count.eq_2 f (k-1)
    rw [show (k-1).succ = k by omega,c₀,e] at a
    exact a
  have c₂ : count f (2*k-1) = 2*k-2 := by
    have a := cut f k (k-1)
    rw [show k+(k-1) = 2*k-1 by omega,c₁,initial (k-1) _ (by
      intro i hi
      exact decide_eq_true (by omega))] at a
    omega
  have c₃ : count f (2*k+2) = 2*k-2 := by
    have e₀ : f (2*k-1) = false := decide_eq_false (by omega)
    have e₁ : f (2*k) = false := decide_eq_false (by omega)
    have e₂ : f (2*k+1) = false := decide_eq_false (by omega)
    have a := count.eq_2 f (2*k-1)
    rw [show (2*k-1).succ = 2*k by omega,c₂,e₀] at a
    rw [count,count,a,e₁,e₂]
    rfl
  refine ⟨f,hf,c₂,?_⟩
  have a := cut f (2*k+2) (k-3)
  rw [show 2*k+2+(k-3) = 3*k-1 by omega,c₃,initial (k-3) _ (by
    intro i hi
    exact decide_eq_true (by omega))] at a
  omega

#print axioms obstruction_attained
end ScaleGrowth
