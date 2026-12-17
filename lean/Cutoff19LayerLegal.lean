import Cutoff19LayerBase
import StrictPrefixCertEngine

/-!
Admissibility of the entire second layer. Any forbidden three-term
progression spans at most 2D sites from its first to last index.
Two common blocks of length 27 suffice to extend either side of
the exceptional gap, with no restriction on the repetition counts.
-/

namespace Cutoff19Layer
open CutoffDensity StrictPrefixReduction StrictPrefixCertEngine

private theorem glue {D : Nat} {l m r : List Bool}
    (len : 2*D ≤ m.length)
    (hl : Admissible 3 D (l ++ m)) (hr : Admissible 3 D (m ++ r)) :
    Admissible 3 D (l ++ m ++ r) := by
  intro a d hd hD bad
  by_cases left : a < l.length
  · apply hl a d hd hD
    intro j
    have jd : j.val * d ≤ 2 * D := Nat.mul_le_mul (by omega) hD
    have inside : a + j.val * d < (l ++ m).length := by
      rw [List.length_append]
      omega
    have hit := bad j
    rw [List.getElem?_append_left inside] at hit
    exact hit
  · apply hr (a - l.length) d hd hD
    intro j
    have hit := bad j
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show a + j.val*d - l.length = a - l.length + j.val*d by omega] at hit
    exact hit

private theorem growRight {D : Nat} {l a : List Bool}
    (span : 2*D ≤ (a ++ a).length)
    (tile : Admissible 3 D (a ++ a ++ a))
    (seed : Admissible 3 D (l ++ (a ++ a))) (n : Nat) :
    Admissible 3 D (l ++ copies a n) := by
  have large : ∀ k, Admissible 3 D (l ++ copies a (k+2)) := by
    intro k
    induction k with
    | zero => simpa only [copies, List.nil_append] using seed
    | succ k ih =>
      rw [copies_add a k 2, show copies a 2 = a ++ a by simp [copies],
        ← List.append_assoc] at ih
      have h := glue span ih tile
      simpa only [Nat.succ_add, copies, List.append_assoc] using h
  match n with
  | 0 => simpa only [copies, List.append_nil] using admissible_prefix seed
  | 1 =>
    rw [← List.append_assoc] at seed
    simpa only [copies, List.nil_append] using admissible_prefix seed
  | k+2 => exact large k

private theorem growLeft {D : Nat} {a r : List Bool}
    (span : 2*D ≤ (a ++ a).length)
    (tile : Admissible 3 D (a ++ a ++ a))
    (seed : Admissible 3 D (a ++ a ++ r)) (n : Nat) :
    Admissible 3 D (copies a n ++ r) := by
  have large : ∀ k, Admissible 3 D (copies a (2+k) ++ r) := by
    intro k
    induction k with
    | zero => simpa only [copies, List.nil_append] using seed
    | succ k ih =>
      rw [copies_add a 2 k, show copies a 2 = a ++ a by simp [copies],
        List.append_assoc (a ++ a)] at ih
      rw [List.append_assoc] at tile
      have h := glue span tile ih
      rw [show 2 + (k+1) = 1 + (2 + k) by omega, copies_add a 1 (2+k), copies_add a 2 k]
      simpa only [copies, List.nil_append, List.append_assoc] using h
  match n with
  | 0 => simpa only [copies, List.nil_append] using admissible_suffix seed
  | 1 =>
    rw [List.append_assoc] at seed
    simpa only [copies, List.nil_append] using admissible_suffix seed
  | k+2 => rw [Nat.add_comm k 2]; exact large k

private def noTriples (w : List Bool) (D : Nat) : Bool :=
  (List.range w.length).all fun i =>
    !(w[i]? == some true) || (List.range D).all fun j =>
      !(w[i + (j+1)]? == some true && w[i + 2 * (j+1)]? == some true)

private theorem checked {w : List Bool} {D : Nat}
    (h : noTriples w D = true) : Admissible 3 D w := by
  intro i d hd hD bad
  have a := bad ⟨0, by decide⟩
  have b := bad ⟨1, by decide⟩
  have c := bad ⟨2, by decide⟩
  simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at a b c
  have room : i < w.length := by
    apply Nat.lt_of_not_ge
    intro hshort
    rw [List.getElem?_eq_none (by omega)] at a
    cases a
  unfold noTriples at h
  rw [List.all_eq_true] at h
  have row := h i (List.mem_range.mpr room)
  simp only [a, beq_self_eq_true, Bool.not_true, Bool.false_or, List.all_eq_true,
    List.mem_range] at row
  have pair := row (d-1) (by omega)
  rw [show d-1+1=d by omega, b, c] at pair
  contradiction

private abbrev P := T ++ Z 13

private theorem standard_left (n : Nat) : standard n = copies P n ++ T := by
  unfold standard
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies, ← List.append_assoc, ih, copies]
    simp only [P, X, List.append_assoc]

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private theorem tileP : Admissible 3 26 (P ++ P ++ P) := checked (by decide +kernel)
private theorem tileX : Admissible 3 26 (X ++ X ++ X) := checked (by decide +kernel)
private theorem tileY : Admissible 3 26 (Y ++ Y ++ Y) := checked (by decide +kernel)

private theorem left_legal (n : Nat) : Admissible 3 26 (leftWord n) := by
  unfold leftWord standard
  rw [← List.append_assoc]
  exact growRight (by decide) tileX (checked (by decide +kernel)) n

private theorem right_legal (n : Nat) : Admissible 3 26 (rightWord n) := by
  unfold rightWord
  rw [standard_left, List.append_assoc]
  exact growLeft (by decide) tileP (checked (by decide +kernel)) n

private theorem echo_legal (n : Nat) : Admissible 3 26 (echo n) :=
  growRight (by decide) tileY (checked (by decide +kernel)) n

private theorem middle_legal (i j : Nat) : Admissible 3 22 (middle i j) := by
  have seed : Admissible 3 22 ((P ++ P ++ (T ++ [false])) ++ (X ++ X)) :=
    checked (by decide +kernel)
  have right := growRight (by decide) (admissible_smaller_cutoff tileX (by decide : 22 ≤ 26))
    seed (j+1)
  rw [List.append_assoc (P ++ P)] at right
  unfold middle rightWord
  rw [standard_left, List.append_assoc, List.append_assoc]
  exact growLeft (by decide) (admissible_smaller_cutoff tileP (by decide : 22 ≤ 26)) right i

/-- Every word in the classified family obeys all forbidden steps through D. -/
theorem class_legal {D q : Nat} {w : List Bool} (hi : D ≤ 26)
    (h : Family D q w) : Admissible 3 D w := by
  rcases h with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨i,j,len,cut,rfl⟩
  · exact admissible_smaller_cutoff (left_legal q) hi
  · exact admissible_smaller_cutoff (right_legal q) hi
  · exact admissible_smaller_cutoff (echo_legal q) hi
  · exact admissible_smaller_cutoff (checked (by decide +kernel) : Admissible 3 26 C) hi
  · rcases cut with low | short
    · exact admissible_smaller_cutoff (middle_legal i j) low
    · have i0 : i = 0 := by omega
      have j0 : j = 0 := by omega
      rw [i0, j0]
      exact admissible_smaller_cutoff
        (checked (by decide +kernel) : Admissible 3 26 (middle 0 0)) hi

end Cutoff19Layer

#print axioms Cutoff19Layer.class_legal
