import Cutoff19Layer
import Cutoff19Steps

/-! Which additional steps force a strictly smaller maximum? -/
namespace Cutoff19Layer
open CutoffDensity Cutoff19Steps

/-- A column contains an occupied site at the same offset in every block. -/
private def Column (w : List Bool) (q r : Nat) : Prop :=
  ∀ k : Nat, k ≤ q → w[27*k+r]? = some true

private theorem grow {v tile : List Bool} {q r m : Nat}
    (h : Column v q r) (len : v.length = 27*q + m)
    (hr : r < m) (hm : m ≤ 27) (ht : tile[27+r-m]? = some true) :
    Column (v ++ tile) (q+1) r := by
  intro k hk
  by_cases le : k ≤ q
  · rw [List.getElem?_append_left (by omega)]
    exact h k le
  · rw [List.getElem?_append_right (by omega), show 27*k+r-v.length = 27+r-m by omega]
    exact ht

private theorem std_column (q : Nat) (r : Nat) (hr : r ≤ 1) : Column (standard q) q r := by
  induction q with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst k
    rcases Nat.lt_or_eq_of_le hr with h | h
    · rw [show r = 0 by omega]; decide
    · rw [h]; decide
  | succ q ih =>
    rw [show standard (q+1) = standard q ++ X by simp only [standard, copies, List.append_assoc]]
    apply grow ih (m := 14) (by simp [standard, Z]; omega) (by omega) (by decide)
    rcases Nat.lt_or_eq_of_le hr with h | h
    · rw [show r = 0 by omega]; decide
    · rw [h]; decide

private theorem right_column (q : Nat) : Column (rightWord q) q 1 := by
  intro k hk
  have len : (standard q).length = 27*q+14 := by simp [standard, Z]; omega
  rw [rightWord, List.getElem?_append_left (by omega)]
  exact std_column q 1 (by decide) k hk

private theorem middle_column (i j : Nat) : Column (middle i j) (i+j+1) 1 := by
  induction j with
  | zero =>
    rw [show middle i 0 = rightWord i ++ X by simp [middle, copies], Nat.add_zero]
    exact grow (right_column i) (m := 15) (by simp [rightWord, standard, Z]; omega)
      (by decide) (by decide) (by decide)
  | succ j ih =>
    rw [show middle i (j+1) = middle i j ++ X by simp only [middle, copies, List.append_assoc],
      ← Nat.add_assoc]
    exact grow ih (m := 15) (by simp [middle, rightWord, standard, Z]; omega)
      (by decide) (by decide) (by decide)

private theorem echo_column (q : Nat) : Column (echo q) q 0 := by
  induction q with
  | zero =>
    intro k hk
    rw [show k = 0 by omega]
    decide
  | succ q ih =>
    rw [show echo (q+1) = echo q ++ Y by simp only [echo, copies, List.append_assoc]]
    exact grow ih (m := 15) (by simp [echo, Z]; omega) (by decide) (by decide) (by decide)

private theorem common_column {q : Nat} {w : List Bool} (fam : Family 19 q w) :
    ∃ r, r ≤ 1 ∧ Column w q r := by
  rcases fam with rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨i,j,rfl,_,rfl⟩
  · refine ⟨1, by decide, ?_⟩
    intro k hk
    rw [leftWord, List.getElem?_append_right (by simp)]
    simpa using std_column q 0 (by decide) k hk
  · exact ⟨1, by decide, right_column q⟩
  · exact ⟨0, by decide, echo_column q⟩
  · refine ⟨0, by decide, ?_⟩
    intro k hk
    rw [show k = 0 by omega]
    decide
  · exact ⟨1, by decide, middle_column i j⟩

/-- For an arbitrary set of additional forbidden steps the original optimum
survives exactly when no positive multiple of 27 fits and is forbidden. -/
theorem unrestricted (S : Nat → Prop) (core : ∀ d, 0 < d → d ≤ 19 → S d) (q : Nat) :
    (∃ w, List.length w = 27*q+15 ∧ Avoids S w ∧ 8*(q+1) ≤ w.count true) ↔
      ∀ t, 0 < t → 2*t ≤ q → ¬ S (27*t) := by
  constructor
  · rintro ⟨w, len, legal, lb⟩ t pos fits hit
    have h19 : Admissible 3 19 w := fun a d hd h => legal a d hd (core d hd h)
    have best : Maximizer 19 q w := ⟨len, h19, fun u lu au =>
      Nat.le_trans (optimal (by decide : 19 ≤ 19) q u lu au) lb⟩
    obtain ⟨r, _, col⟩ := common_column (mem_candidates.mp
      ((maximizer_iff (by decide : 19 ≤ 19) (by decide) q w).mp best))
    apply legal r (27*t) (by omega) hit
    intro i
    have le : i.val ≤ 2 := by omega
    have eq : r + i.val*(27*t) = 27*(i.val*t)+r := by
      rw [← Nat.mul_assoc, Nat.mul_comm i.val 27, Nat.mul_assoc, Nat.add_comm]
    rw [eq]
    exact col _ (Nat.le_trans (Nat.mul_le_mul_right t le) fits)
  · intro clean
    obtain ⟨w, len, legal, lb⟩ := (sensitivity S core q).mpr clean
    refine ⟨w ++ [false], by simp [len], ?_, by simpa using lb⟩
    intro a d pos inc hits
    apply legal a d pos inc
    intro i
    have h := hits i
    by_cases fit : a + i.val*d < w.length
    · rwa [List.getElem?_append_left fit] at h
    · rw [List.getElem?_append_right (by omega)] at h
      have bad : ∀ z : Nat, [false][z]? ≠ some true := by
        intro z
        cases z <;> simp
      exact (bad _ h).elim

#print axioms unrestricted
end Cutoff19Layer
