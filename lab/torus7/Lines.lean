-- SPDX-License-Identifier: Apache-2.0
import Plane
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Ring

namespace R7

open scoped Fin.CommRing

/-- Counts selected indices. For an injective parametrization this counts points. -/
def lineCount (A : Pt → Prop) [DecidablePred A] (l : F → Pt) : ℕ :=
  ∑ x : F, if A (l x) then 1 else 0

/-- A free member of a nonempty trace allows at most one of each of the
three complementary pairs under reflection in its index. -/
theorem line_bound (A : Pt → Prop) [DecidablePred A] (hA : Reducible A)
    (l : F → Pt) (hl : Function.Injective l)
    (hpair : ∀ x y z : F, x + y = z + z → l x + l y = l z + l z) :
    lineCount A l ≤ 4 := by
  by_cases hn : ∃ i, A (l i)
  · let B : Pt → Prop := fun p => ∃ i, l i = p ∧ A p
    have hsub : ∀ p, B p → A p := fun _ ⟨_, _, h⟩ => h
    obtain ⟨i, hi⟩ := hn
    obtain ⟨p, ⟨z, rfl, _⟩, hf⟩ := hA B hsub ⟨l i, i, rfl, hi⟩
    have hinv : ∀ u v : F, v + v - (v + v - u) = u := by decide
    have hmid : ∀ u v : F, u + (v + v - u) = v + v := by decide
    have hfix : ∀ u v : F, u = v + v - u → u = v := by decide
    let e : F ≃ F := ⟨fun u => z + z - u, fun u => z + z - u,
      fun u => hinv u z, fun u => hinv u z⟩
    let f : F → ℕ := fun u => if A (l u) then 1 else 0
    have cap (u : F) : f u + f (e u) ≤ 1 + (if u = z then 1 else 0) := by
      by_cases hu : A (l u)
      · by_cases hv : A (l (e u))
        · have he := hf (l u) (l (e u)) ⟨u, rfl, hu⟩ ⟨e u, rfl, hv⟩
            (hpair u (e u) z (hmid u z))
          have hz : u = z := hfix u z (hl he)
          simp only [f, ite_eq_left hu, ite_eq_left hv, ite_eq_left hz, le_refl]
        · simp only [f, ite_eq_left hu, ite_eq_right hv]
          split <;> decide
      · simp only [f, ite_eq_right hu]
        split <;> split <;> decide
    have h := Finset.sum_le_sum (s := Finset.univ) (fun u _ => cap u)
    rw [Finset.sum_add_distrib, e.sum_comp, Finset.sum_add_distrib] at h
    have h' : (∑ u, f u) + (∑ u, f u) ≤ 8 := by simpa [F] using h
    change (∑ u, f u) ≤ 4
    omega
  · have hempty : ∀ u, ¬ A (l u) := fun u h => hn ⟨u, h⟩
    simp [lineCount, hempty]

theorem horizontal_bound (A : Pt → Prop) [DecidablePred A] (hA : Reducible A) (c : F) :
    lineCount A (fun i => (i, c)) ≤ 4 := by
  apply line_bound A hA _ (fun _ _ h => congrArg Prod.fst h)
  intro x y z h
  exact Prod.ext h rfl

theorem sloped_bound (A : Pt → Prop) [DecidablePred A] (hA : Reducible A) (k c : F) :
    lineCount A (fun i => (c - k*i, i)) ≤ 4 := by
  apply line_bound A hA _ (fun _ _ h => congrArg Prod.snd h)
  intro x y z h
  refine Prod.ext ?_ h
  change c - k*x + (c - k*y) = c - k*z + (c - k*z)
  calc
    _ = c + c - k * (x + y) := by ring
    _ = c + c - k * (z + z) := by rw [h]
    _ = _ := by ring

/-- Every head is tested against its entire remaining suffix, including itself. -/
def peelCheck : List Pt → Bool
  | [] => true
  | p :: ps =>
    ((p :: ps).all fun x => (p :: ps).all fun y =>
      decide (x + y = p + p → x = y)) && peelCheck ps

/-- The earliest member of any nonempty subset is free in that subset. -/
theorem peel_sound (ps : List Pt) (h : peelCheck ps = true) :
    Reducible (fun p => p ∈ ps) := by
  induction ps with
  | nil =>
    intro B hsub hn
    obtain ⟨x, hx⟩ := hn
    exact False.elim (List.not_mem_nil (hsub x hx))
  | cons p ps ih =>
    simp only [peelCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro B hsub hn
    by_cases hp : B p
    · exact ⟨p, hp, fun x y hx hy => h.1 x (hsub x hx) y (hsub y hy)⟩
    · refine ih h.2 B ?_ hn
      intro x hx
      exact (List.mem_cons.mp (hsub x hx)).resolve_left (fun he => hp (he ▸ hx))

def witnessOrder : List Pt :=
  [(0,0), (1,0), (4,3), (0,6), (1,6), (2,6), (3,5), (3,2), (5,5),
   (3,6), (2,3), (0,5), (2,5), (3,0), (1,4), (2,4), (1,2), (4,4), (6,4)]

set_option maxHeartbeats 4000000 in
theorem witness : ∃ A : Finset Pt, A.card = 19 ∧ Reducible (fun p => p ∈ A) := by
  have hn : witnessOrder.Nodup := by decide +kernel
  have h : peelCheck witnessOrder = true := by decide +kernel
  refine ⟨witnessOrder.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hn]
    rfl
  · simpa only [List.mem_toFinset] using peel_sound witnessOrder h

end R7

#print axioms R7.line_bound
#print axioms R7.horizontal_bound
#print axioms R7.sloped_bound
#print axioms R7.peel_sound
#print axioms R7.witness
