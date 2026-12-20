import Guard
import Burst

set_option autoImplicit false
namespace Strict
open Uniform

/-- Cover a length by blocks of length h, including a final partial block. -/
theorem rounded_upper {h : Nat} (hh : 0 < h) (x : Nat) :
    h * r x ≤ r h * x + h * r h := by
  have lo : h * (x / h) ≤ x := by have := Nat.div_add_mod x h; omega
  have hi : x ≤ (x / h + 1) * h := by
    rw [Nat.succ_mul, Nat.mul_comm (x / h)]
    have := Nat.div_add_mod x h
    have := Nat.mod_lt x hh
    omega
  calc
    h * r x ≤ h * ((x / h + 1) * r h) :=
      Nat.mul_le_mul_left h (Nat.le_trans (mono hi) (Burst.mul_le _ _))
    _ = r h * (h * (x / h)) + h * r h := by
      rw [Nat.succ_mul, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (h * (x / h))]
    _ ≤ r h * x + h * r h := Nat.add_le_add_right (Nat.mul_le_mul_left _ lo) _

/-- A single offset controls both orientations for every permitted length. -/
theorem offsets {m h G : Nat} (hm : 0 < m) (hh : 0 < h)
    (hs : 10000 * r h ≤ G) (hs2 : G ≤ r m) (hdiv : h * r m ≤ m * r h)
    (hslope : 100000 * (m * r h) ≤ 100001 * (h * r m))
    (tight : 10000 * (18 * r m - r (18*m)) ≤ r m)
    (p : Bool → Nat → Nat) (hz : ∀ rev, p rev 0 = 0)
    (hend : ∀ rev, p rev (18*m) = r (18*m))
    (hu : ∀ rev a b, p rev b ≤ p rev a + r (b-a)) :
    ∃ v, v < m ∧ ∀ (rev : Bool) (a x : Nat),
      (if rev then 18*m-a else a) % m = v → a+x ≤ 18*m →
      100 * r x ≤ 400 * (p rev (a+x) - p rev a) + G := by
  have hc := r_pos h hh
  have he : 1000 * (h * r h) ≤ r h * m := by
    have hhg := Nat.mul_le_mul_left h (Nat.le_trans hs hs2)
    rw [Nat.mul_left_comm h 10000] at hhg
    rw [Nat.mul_comm (r h)]
    omega
  have h0 (rev : Bool) : h * p rev 0 = 0 := by rw [hz, Nat.mul_zero]
  have hup (rev : Bool) (a b : Nat) (_ : a ≤ b) (_ : b ≤ 18*m) :
      h * p rev b ≤ h * p rev a + r h * (b-a) + h * r h := by
    have upper := Nat.mul_le_mul_left h (hu rev a b)
    rw [Nat.mul_add] at upper
    have := rounded_upper hh (b-a)
    omega
  have hn (rev : Bool) :
      1000 * (r h * (18*m)) ≤ 1000 * (h * p rev (18*m)) + r h * m := by
    have loss := Nat.mul_le_mul_left h tight
    rw [Nat.mul_left_comm h 10000, Nat.mul_sub, Nat.mul_left_comm h 18] at loss
    rw [hend, Nat.mul_left_comm (r h) 18, Nat.mul_comm (r h) m]
    omega
  obtain ⟨v, hv, hf, hg⟩ := clean_shift
    (f := fun t => h * p false t) (g := fun t => h * p true t)
    hm hc he (h0 false) (hup false) (hn false) (h0 true) (hup true) (hn true)
  refine ⟨v, hv, ?_⟩
  intro rev a x ha hx
  have good : ¬ BadStart (fun t => h * p rev t) (18*m) (r h) (h*r h) a := by
    cases rev
    · exact hf a ha
    · exact hg a ha
  have upper := rounded_upper hh x
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [Nat.mul_left_comm h 100, Nat.mul_add, Nat.mul_left_comm h 400, Nat.mul_sub]
  by_cases small : r h * x < 10 * (h * r h)
  · have debt := Nat.mul_le_mul_left h hs
    rw [Nat.mul_left_comm h 10000] at debt
    omega
  · have xpos : 0 < x := by
      have := Nat.mul_pos hh hc
      apply Nat.lt_of_not_ge
      intro hx0
      rw [show x = 0 by omega, Nat.mul_zero] at small
      omega
    have mass : r h * x < 2 * (h * p rev (a+x) - h * p rev a) := by
      apply Nat.lt_of_not_ge
      intro low
      apply good
      refine ⟨a+x, by omega, hx, ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left]
        exact low
      · rw [Nat.add_sub_cancel_left]
        omega
    omega

#print axioms offsets
end Strict
