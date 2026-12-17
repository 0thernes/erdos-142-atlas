import Cutoff19LayerBase
import StrictPrefixReduction

/-! Necessity on the length class 27q + 15. Only the two reduction
hypotheses depend on the score certificate. All other obstructions are
explicit progressions involving the final two or three occupied blocks. -/
namespace Cutoff19Layer
open CutoffDensity StrictPrefixReduction

private theorem end_standard (q : Nat) : ∃ p, standard q = p ++ T := by
  cases q with
  | zero => exact ⟨[], by simp [standard, copies]⟩
  | succ n =>
    exact ⟨standard n ++ Z 13, by simp only [standard, copies, X, List.append_assoc]⟩

private theorem end_echo (q : Nat) : ∃ p, echo q = p ++ E := by
  cases q with
  | zero => exact ⟨[], by simp [echo, copies]⟩
  | succ n =>
    exact ⟨echo n ++ Z 12, by simp only [echo, copies, Y, List.append_assoc]⟩

private theorem left_next (q : Nat) : leftWord q ++ X = leftWord (q+1) := by
  simp only [leftWord, standard, copies, List.append_assoc]

private theorem mid_next (i j : Nat) : middle i j ++ X = middle i (j+1) := by
  simp only [middle, copies, List.append_assoc]

/-- Every word ending in X has the same terminal fifteen sites as the
left-shifted boundary pattern. Appending Y would occupy sites 1,14,27. -/
private theorem forbid_XY {D : Nat} (lo : 19 ≤ D) (v : List Bool) :
    ¬ Admissible 3 D (v ++ X ++ Y) := by
  intro h
  rw [List.append_assoc] at h
  have ht : Admissible 3 D (Z 12 ++ ([false] ++ T ++ Y)) := admissible_suffix h
  exact (admissible_suffix ht) 1 13 (by decide) (by omega) (by decide)

private theorem forbid_left_Y {D : Nat} (lo : 19 ≤ D) (q : Nat) :
    ¬ Admissible 3 D (leftWord q ++ Y) := by
  cases q with
  | zero => exact fun h => h 1 13 (by decide) (by omega) (by decide)
  | succ n =>
    rw [← left_next]
    exact forbid_XY lo _

/-- For a right boundary the obstructing sites are 13,27,41. -/
private theorem forbid_right_Y {D : Nat} (lo : 19 ≤ D) (q : Nat) :
    ¬ Admissible 3 D (rightWord q ++ Y) := by
  intro h
  obtain ⟨p, hp⟩ := end_standard q
  rw [rightWord, hp, List.append_assoc, List.append_assoc] at h
  exact (admissible_suffix h) 13 14 (by decide) (by omega) (by decide)

private theorem forbid_echo_X {D : Nat} (lo : 19 ≤ D) (q : Nat) :
    ¬ Admissible 3 D (echo q ++ X) := by
  intro h
  obtain ⟨p, hp⟩ := end_echo q
  rw [hp, List.append_assoc] at h
  exact (admissible_suffix h) 0 14 (by decide) (by omega) (by decide)

/-- A stretched gap following an ordinary gap creates the triple
13,36,59 at step 23. A single stretched gap alone is still possible. -/
private theorem first_stretch {D q : Nat} (h : Admissible 3 D (rightWord q ++ X)) :
    D ≤ 22 ∨ q+1 = 1 := by
  cases q with
  | zero => exact Or.inr rfl
  | succ n =>
    left
    obtain ⟨p, hp⟩ := end_standard n
    have hs : standard (n+1) = standard n ++ X := by
      simp only [standard, copies, List.append_assoc]
    rw [rightWord, hs, hp, List.append_assoc, List.append_assoc, List.append_assoc] at h
    apply Nat.le_of_not_gt
    intro large
    exact (admissible_suffix h) 13 23 (by decide) (by omega) (by decide)

/-- If a stretched gap is followed by an ordinary gap, step 23 now
uses the sites 9,32,55. For longer words the earlier obstruction persists. -/
private theorem later_stretch {D i j : Nat} (bound : D ≤ 22 ∨ i+j+1 = 1)
    (h : Admissible 3 D (middle i j ++ X)) : D ≤ 22 := by
  rcases bound with small | short
  · exact small
  have hi : i = 0 := by omega
  have hj : j = 0 := by omega
  subst i
  subst j
  apply Nat.le_of_not_gt
  intro large
  exact h 9 23 (by decide) (by omega) (by decide)

private theorem extend_X {D q : Nat} {v : List Bool} (lo : 19 ≤ D)
    (hv : Family D q v) (h : Admissible 3 D (v ++ X)) : Family D (q+1) (v ++ X) := by
  rcases hv with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨i,j,rfl,b,rfl⟩
  · exact Or.inl (left_next q)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q,0,rfl,first_stretch h,rfl⟩)))
  · exact (forbid_echo_X lo q h).elim
  · exact (h 0 14 (by decide) (by omega) (by decide)).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i,j+1,by omega,Or.inl (later_stretch b h),mid_next i j⟩)))

private theorem extend_Y {D q : Nat} {v : List Bool} (lo : 19 ≤ D)
    (hv : Family D q v) (h : Admissible 3 D (v ++ Y)) : Family D (q+1) (v ++ Y) := by
  rcases hv with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨i,j,rfl,_,rfl⟩
  · exact (forbid_left_Y lo q h).elim
  · exact (forbid_right_Y lo q h).elim
  · exact Or.inr (Or.inr (Or.inl (by simp only [echo, copies, List.append_assoc])))
  · exact (h 1 13 (by decide) (by omega) (by decide)).elim
  · have hm : middle i j = (rightWord i ++ copies X j) ++ X := by
      simp only [middle, copies, List.append_assoc]
    rw [hm] at h
    exact (forbid_XY lo _ h).elim

/-- The one-block classification and the two possible tails imply the
complete family on every interval of length 27q + 15. -/
theorem classify {D : Nat} (lo : 19 ≤ D) (_hi : D ≤ 26)
    (start : ∀ w : List Bool, Admissible 3 D w → w.length = 15 → w.count true = 8 → Family D 0 w)
    (peel : ∀ (q : Nat) (w : List Bool), Admissible 3 D w → w.length = 27*(q+1)+15 →
      w.count true = 8*(q+2) → w = rightWord (q+1) ∨
        ∃ v : List Bool, Admissible 3 D v ∧ v.length = 27*q+15 ∧ v.count true = 8*(q+1) ∧
          (w = v ++ X ∨ w = v ++ Y))
    (q : Nat) (w : List Bool) (ha : Admissible 3 D w)
    (len : w.length = 27*q+15) (cnt : w.count true = 8*(q+1)) : Family D q w := by
  -- The reductions consume the upper endpoint. Necessity only uses the lower one.
  induction q generalizing w with
  | zero => exact start w ha len cnt
  | succ q ih =>
    rcases peel q w ha len cnt with eq | ⟨v,hv,l,c,endings⟩
    · exact Or.inr (Or.inl eq)
    have prev := ih v hv l c
    rcases endings with rfl | rfl
    · exact extend_X lo prev ha
    · exact extend_Y lo prev ha

end Cutoff19Layer
