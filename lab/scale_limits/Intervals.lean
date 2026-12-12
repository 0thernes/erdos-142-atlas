import Mesh

/-!
# Two fixed ratios suffice

Use y = floor(k / (d+3)) with y large enough to absorb both the additive
error C and the entire Euclidean remainder. One prime in each of
(dy,(d+1)y] and ((d+2)y,(d+3)y] provides the two required separations.
-/
namespace ScaleGrowth

def FixedIntervals : Prop :=
  ∀ d : Nat, 0 < d → ∃ Y : Nat, ∀ y : Nat, Y ≤ y →
    ∃ p : Nat, IsPrime p ∧ d*y < p ∧ p ≤ (d+1)*y

theorem supply_of_intervals (h : FixedIntervals) (C t : Nat) : Supply C t := by
  let d := 3*((2*t+2)*C) + 8*t + 4
  have hd : 0 < d := by unfold d; omega
  have hnear : (2*t+1)*(d+4) ≤ (2*t+2)*d := by
    have : 8*t+4 ≤ d := by unfold d; omega
    grind only
  have hfine : (2*t+2)*C*3 ≤ d+2 := by unfold d; grind only
  obtain ⟨Y,hy⟩ := h d hd
  obtain ⟨Z,hz⟩ := h (d+2) (by omega)
  refine ⟨(Y+Z+C+d+3)*(d+3), ?_⟩
  intro k hk
  let y := k/(d+3)
  have big : Y+Z+C+d+3 ≤ y := (Nat.le_div_iff_mul_le (by omega)).2 hk
  obtain ⟨q,hq,lq,uq⟩ := hy y (by omega)
  obtain ⟨p,hp,lp,up⟩ := hz y (by omega)
  have low : (d+3)*y ≤ k := Nat.mul_div_le k (d+3)
  have high : k ≤ (d+4)*y := by
    have rm := Nat.mod_lt k (show 0 < d+3 by omega)
    have a : (d+3)*y + k%(d+3) = k := Nat.div_add_mod k (d+3)
    grind only
  refine ⟨p,q,hp,hq,Nat.le_trans up low,?_,?_,?_⟩
  · grind only
  · have b : d*y ≤ q-1 := by omega
    have u := Nat.mul_le_mul_left (2*t+1) high
    have v := Nat.mul_le_mul_left (2*t+2) b
    have w := Nat.mul_le_mul_right y hnear
    grind only
  · have b : p-q ≤ 3*y := by grind only
    have u := Nat.mul_le_mul_left ((2*t+2)*C) b
    have v := Nat.mul_le_mul_right y hfine
    grind only

#print axioms supply_of_intervals
end ScaleGrowth
