-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue, 2026. Based on MRST.SmallPrimesCore and Words11.
import MRST.SmallPrimesCore
namespace MRST.Middle

def consistent (p u i x y : Nat) : Bool :=
  decide (y ≤ x) && decide ((x - y) % i = 0) &&
  (List.range (u + 1)).all (fun d =>
    if !(decide (i < d ∧ d ≤ u)) then true
    else decide ((i*p + y - x) % d ≠ 0))

def extendible (p u x : Nat) (w : List Nat) : Bool :=
  (List.range w.length).all (fun i => consistent p u (i+1) x (w.getD i 0))

/-- Build from the right. Only suffixes passing all necessary constraints
    for the full length u are considered. -/
def generate (p u : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (generate p u n).flatMap (fun w =>
      ((List.range p).filter (fun i => extendible p u (i+1) w)).map (fun i => (i+1) :: w))

def words (p u : Nat) := generate p u u

private theorem generated {p u : Nat} (w : List Nat)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ p)
    (hc : ∀ i j, i < j → j < w.length →
      consistent p u (j-i) (w.getD i 0) (w.getD j 0) = true) :
    w ∈ generate p u w.length := by
  induction w with
  | nil => simp [generate]
  | cons x w ih =>
    have hx := hb x (by simp)
    have ha : w ∈ generate p u w.length := by
      apply ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
      intro i j hi hj
      have h := hc (i+1) (j+1) (by omega) (by simp [hj])
      simpa [List.getD] using h
    rw [List.length_cons, generate]
    apply List.mem_flatMap.mpr
    refine ⟨w,ha,List.mem_map.mpr ⟨x-1,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩, by simp [Nat.sub_add_cancel hx.1]⟩⟩
    rw [Nat.sub_add_cancel hx.1, extendible,List.all_eq_true]
    intro i hi
    have h := hc 0 (i+1) (by omega) (by simp [List.mem_range.mp hi])
    simpa [List.getD] using h

theorem allWords {p : Nat} (w : List Nat)
    (hb : ∀ x ∈ w, 1 ≤ x ∧ x ≤ p)
    (hv : isLocalValidWord p w = true) :
    w ∈ words p w.length := by
  apply generated w hb
  intro i j hlt hj
  unfold isLocalValidWord at hv
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp hv i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr hj)
  simpa only [hlt,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,consistent] using h

theorem complete (p u : Nat) :
    checkSinglesComplete p u (words p u) = true := by
  unfold checkSinglesComplete
  suffices aux : ∀ m n (acc : List Nat), m ≤ p → acc.length+n=u →
      (∀ x ∈ acc, 1 ≤ x ∧ x ≤ p) →
      allNoninc m n acc (fun w => !isLocalValidWord p w || (words p u).contains w) = true by
    exact aux p u [] (by omega) (by simp) (by simp)
  intro m n
  induction n generalizing m with
  | zero =>
    intro acc _ ha hb
    simp only [allNoninc]
    cases hv : isLocalValidWord p acc.reverse
    · simp
    have hc := allWords _ (by simpa using hb) hv
    have le : acc.reverse.length = u := by simp; omega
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

#print axioms complete
end MRST.Middle
