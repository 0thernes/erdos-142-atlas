import Cutoff19Layer
import Cutoff19Steps

/-! The three persistent maximizers are prefixes of words of period 27.
Any progression in a prefix with nonzero step modulo 27 would give a
progression of step at most 26 in that same prefix. -/
namespace Cutoff19Layer
open Cutoff19Steps CutoffDensity

private theorem pad_copies (v z : List Bool) (q : Nat) :
    (v ++ copies (z ++ v) q) ++ z = copies (v ++ z) (q+1) := by
  induction q with
  | zero => simp [copies]
  | succ q ih =>
    rw [copies, copies, ← ih]
    simp only [List.append_assoc]

private theorem at_residue {u : List Bool} (hu : u.length = 27)
    (k n : Nat) (inside : n < (copies u k).length) :
    (copies u k)[n]? = u[n % 27]? := by
  induction k with
  | zero => simp [copies] at inside
  | succ k ih =>
    rw [copies]
    by_cases h : n < (copies u k).length
    · rw [List.getElem?_append_left h]
      exact ih h
    rw [List.getElem?_append_right (by omega)]
    rw [copies_length, hu] at h inside ⊢
    rw [show n - k*27 = n % 27 by omega]

private theorem safe_prefix {S : Nat → Prop} {q : Nat}
    (clean : ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t))
    {w z v : List Bool} (legal : Family 26 q w)
    (pad : w ++ z = copies v (q+1)) (hv : v.length = 27) :
    Avoids S w := by
  intro a d pos forbidden hits
  have inside (i : Fin 3) : a + i.val*d < w.length := by
    apply Nat.lt_of_not_ge
    intro bad
    have h := hits i
    rw [List.getElem?_eq_none bad] at h
    contradiction
  by_cases zero : d % 27 = 0
  · have last : a + 2*d < w.length := inside 2
    have len := (dimensions legal).1
    have eq : 27*(d / 27) = d := by omega
    exact clean (d / 27) (by omega) (by omega) (by rwa [eq])
  have at_site (n : Nat) (h : n < w.length) : w[n]? = v[n % 27]? := by
    rw [← List.getElem?_append_left (l₂ := z) h, pad]
    exact at_residue hv _ _ (by rw [← pad, List.length_append]; omega)
  apply class_legal (Nat.le_refl 26) legal a (d % 27) (by omega) (by omega)
  intro i
  have small := Nat.lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left i.val (Nat.mod_le d 27)) a) (inside i)
  rw [at_site _ small, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
    ← Nat.add_mod, ← at_site _ (inside i)]
  exact hits i

theorem persistent (S : Nat → Prop) (q : Nat)
    (clean : ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t)) :
    Avoids S (leftWord q) ∧ Avoids S (rightWord q) ∧ Avoids S (echo q) := by
  constructor
  · apply safe_prefix clean (z := Z 12) (v := ([false] ++ T) ++ Z 12) (.inl rfl)
    · rw [leftWord, standard, ← List.append_assoc]
      exact pad_copies ([false] ++ T) (Z 12) q
    · decide
  constructor
  · apply safe_prefix clean (z := Z 12) (v := T ++ Z 13) (.inr (.inl rfl))
    · rw [rightWord, List.append_assoc]
      exact pad_copies T (Z 13) q
    · decide
  · exact safe_prefix clean (.inr (.inr (.inl rfl))) (pad_copies E (Z 12) q) (by decide)

#print axioms persistent
end Cutoff19Layer
