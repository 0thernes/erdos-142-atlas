-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026
import MRST.SmallPrimesCore
namespace MRST.Eleven

def words (n : Nat) : List (List Nat) :=
  if n < 4 then
    let rec build : Nat → Nat → List (List Nat)
      | 0, _ => [[]]
      | k+1, m => (List.range m).flatMap (fun i => (build k (i+1)).map (fun w => (i+1)::w))
    (build n 11).filter (isLocalValidWord 11)
  else (List.range 11).map (fun i => List.replicate n (i+1))

private theorem pair {w : List Nat} (hv : isLocalValidWord 11 w = true)
    {j i : Nat} (hji : j < i) (hi : i < w.length) :
    w.getD i 0 ≤ w.getD j 0 ∧
    (w.getD j 0 - w.getD i 0) % (i-j) = 0 ∧
    ∀ d : Nat, i - j < d → d ≤ w.length →
    ((i-j)*11 + w.getD i 0 - w.getD j 0) % d ≠ 0 := by
  unfold isLocalValidWord at hv
  have a := List.all_eq_true.mp hv j (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a i (List.mem_range.mpr hi)
  simp only [hji, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at b
  refine ⟨b.1.1, b.1.2, ?_⟩
  intro d hjd hd
  have c := List.all_eq_true.mp b.2 d (List.mem_range.mpr (by omega))
  simpa [hjd, hd] using c

private theorem small2 {x y : Nat} (h : y ≤ x) (h6 : x ≤ y + 6)
    (h2 : (x-y) % 2 = 0) (h3 : (22+y-x)%3 ≠ 0) (h4 : (22+y-x)%4 ≠ 0) :
    x = y := by
  have : x-y = 0 ∨ x-y = 2 ∨ x-y = 4 ∨ x-y = 6 := by omega
  rcases this with h | h | h | h <;> omega

theorem four {w : List Nat} (hv : isLocalValidWord 11 w = true)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 11) {j : Nat} (hj : j+3 < w.length) :
    w.getD j 0 = w.getD (j+3) 0 := by
  have bnd : ∀ i < w.length, 1 ≤ w.getD i 0 ∧ w.getD i 0 ≤ 11 := by
    intro i hi
    simpa [List.getD, hi] using hb w[i] (List.getElem_mem hi)
  have t := pair hv (show j < j+3 by omega) hj
  have r := t.2.2 4 (by omega) (by omega)
  have z := t.2.1
  rw [show j+3-j = 3 by omega] at r z
  have h0 := bnd j (by omega)
  have h3 := bnd (j+3) hj
  have h6 : w.getD j 0 ≤ w.getD (j+3) 0 + 6 := by
    apply Classical.byContradiction
    intro h
    have : w.getD j 0 - w.getD (j+3) 0 = 9 := by omega
    omega
  have dist : ∀ i, j ≤ i → i ≤ j+1 → w.getD i 0 = w.getD (i+2) 0 := by
    intro i hil hiu
    have a := pair hv (show i < i+2 by omega) (by omega)
    have left : w.getD i 0 ≤ w.getD j 0 := by
      rcases Nat.eq_or_lt_of_le hil with e|e
      · exact e ▸ Nat.le_refl _
      · exact (pair hv e (by omega)).1
    have right : w.getD (j+3) 0 ≤ w.getD (i+2) 0 := by
      rcases Nat.eq_or_lt_of_le (show i+2 ≤ j+3 by omega) with e|e
      · rw [e]; exact Nat.le_refl _
      · exact (pair hv e hj).1
    have a3 := a.2.2 3 (by omega) (by omega)
    have a4 := a.2.2 4 (by omega) (by omega)
    have a2 := a.2.1
    rw [show i+2-i = 2 by omega] at a2 a3 a4
    exact small2 a.1 (by omega) a2 a3 a4
  have d1 := dist j (by omega) (by omega)
  have d2 := dist (j+1) (by omega) (by omega)
  change w.getD (j+1) 0 = w.getD (j+3) 0 at d2
  have mid := (pair hv (show j+1 < j+2 by omega) (by omega)).1
  have := t.1
  omega

theorem longConstant {w : List Nat} (hv : isLocalValidWord 11 w = true)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ 11) (hl : 4 ≤ w.length) :
    w ∈ words w.length := by
  have same : ∀ i < w.length, w.getD i 0 = w.getD 0 0 := by
    intro i
    induction i with
    | zero => intro; rfl
    | succ i ih =>
      intro hi
      let j := min i (w.length - 4)
      have hj : j+3 < w.length ∧ j ≤ i ∧ i+1 ≤ j+3 := by unfold j; omega
      have bound := four hv hb hj.1
      have lo : w.getD i 0 ≤ w.getD j 0 := by
        rcases Nat.eq_or_lt_of_le hj.2.1 with e|e
        · rw [e]; exact Nat.le_refl _
        · exact (pair hv e (by omega)).1
      have up : w.getD (j+3) 0 ≤ w.getD (i+1) 0 := by
        rcases Nat.eq_or_lt_of_le hj.2.2 with e|e
        · rw [e]; exact Nat.le_refl _
        · exact (pair hv e hj.1).1
      have mid := (pair hv (show i < i+1 by omega) hi).1
      have := ih (by omega)
      omega
  have hzero : 0 < w.length := by omega
  have x := hb w[0] (List.getElem_mem hzero)
  rw [words, ite_eq_right (by omega)]
  apply List.mem_map.mpr
  refine ⟨w[0]-1, List.mem_range.mpr (by omega), ?_⟩
  rw [show w[0] - 1 + 1 = w[0] by omega]
  apply List.ext_getElem
  · simp
  intro i _ hi
  simpa [List.getD, hi, hzero] using (same i hi).symm

theorem complete (u : Nat) (hl : 1 ≤ u) (hu : u < 11) :
    checkSinglesComplete 11 u (words u) = true := by
  by_cases h : u < 4
  · rcases (show u=1 ∨ u=2 ∨ u=3 by omega) with rfl|rfl|rfl <;> decide +kernel
  unfold checkSinglesComplete
  suffices aux : ∀ m n (acc : List Nat), m ≤ 11 → acc.length+n=u →
      (∀ x ∈ acc, 1 ≤ x ∧ x ≤ 11) →
      allNoninc m n acc (fun w => !isLocalValidWord 11 w || (words u).contains w) = true by
    exact aux 11 u [] (by decide) (by simp) (by simp)
  intro m n
  induction n generalizing m with
  | zero =>
    intro acc _ ha hb
    simp only [allNoninc]
    cases hv : isLocalValidWord 11 acc.reverse
    · simp
    have le : acc.reverse.length = u := by simp; omega
    have hc := longConstant hv (by simpa using hb) (by omega)
    rw [le] at hc
    simp [hc]
  | succ n ih =>
    intro acc hm ha hb
    rw [allNoninc, List.all_eq_true]
    intro i hi
    have hi' := List.mem_range.mp hi
    apply ih (i+1) ((i+1) :: acc) (by omega) (by simp; omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · exact hb x hx'

#print axioms four
#print axioms complete
end MRST.Eleven
