-- SPDX-License-Identifier: Apache-2.0
import Lines

namespace R7

open scoped Fin.CommRing

private def count (f : F → Bool) : ℕ :=
  (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat +
    (f 4).toNat + (f 5).toNat + (f 6).toNat

private def row (a b c d e f g : Bool) (x : F) : Bool :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | _ => g

/-- Positions on the other line not obstructed by the three anchors. -/
private def possible (X : F → Bool) (c t : F) : Bool :=
  !(X (0 - t) || X (1 + 1 - t) || X (c + c - t))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem row_table : ∀ a b d e f g h : Bool, ∀ c : F, c ≠ 0 → c ≠ 1 →
    count (row a b d e f g h) ≤ 4 → 2 ≤ count (row a b d e f g h) →
    count (row a b d e f g h) + count (possible (row a b d e f g h) c) ≤ 5 := by
  decide +kernel

private theorem sum_seven (f : F → ℕ) : (∑ x, f x) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  have he : (Finset.univ : Finset F) = {0,1,2,3,4,5,6} := by decide
  rw [he]
  simp only [Finset.sum_insert (by decide : (0 : F) ∉ ({1,2,3,4,5,6} : Finset F)),
    Finset.sum_insert (by decide : (1 : F) ∉ ({2,3,4,5,6} : Finset F)),
    Finset.sum_insert (by decide : (2 : F) ∉ ({3,4,5,6} : Finset F)),
    Finset.sum_insert (by decide : (3 : F) ∉ ({4,5,6} : Finset F)),
    Finset.sum_insert (by decide : (4 : F) ∉ ({5,6} : Finset F)),
    Finset.sum_insert (by decide : (5 : F) ∉ ({6} : Finset F)), Finset.sum_singleton, Nat.add_assoc]

private theorem count_eq (X : F → Bool) : count X = ∑ i, (X i).toNat :=
  (sum_seven fun i => (X i).toNat).symm

private theorem row_cap (X : F → Bool) (c : F) (hc : c ≠ 0) (hc' : c ≠ 1)
    (hx : count X ≤ 4) (hl : 2 ≤ count X) :
    count X + count (possible X c) ≤ 5 := by
  have he : row (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) = X := by
    funext i
    have hi : ∀ t : F, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by decide
    rcases hi i with h|h|h|h|h|h|h <;> subst i <;> rfl
  have ht := row_table (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6) c hc hc'
  rw [he] at ht
  exact ht hx hl


/-- The three reflected traces obstruct all except at most five combined slots.
No condition on the deleted row is used beyond the three free-point tests. -/
private theorem opposite (A : Pt → Prop) [DecidablePred A] (hA : Reducible A)
    (s0 : A (0,0) ∧ Free A (0,0)) (s1 : A (1,0) ∧ Free (fun x => A x ∧ x ≠ (0,0)) (1,0))
    (c : F) (hc : c ≠ 0) (hc' : c ≠ 1)
    (sp : A (c,0) ∧ Free (fun x => A x ∧ x ≠ (0,0) ∧ x ≠ (1,0)) (c,0))
    (y z : F) (hy : y ≠ 0) (hz : z ≠ 0) (hne : y ≠ z) (hp : y + z = 0) :
    lineCount A (fun i => (i,y)) + lineCount A (fun i => (i,z)) ≤ 5 := by
  let X : F → Bool := fun i => decide (A (i,y))
  have he : count X = lineCount A (fun i => (i,y)) := by
    rw [count_eq, lineCount]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : A (i,y) <;> simp [X, hi]
  have hx := horizontal_bound A hA y
  have hz' := horizontal_bound A hA z
  by_cases hsmall : count X < 2
  · omega
  have ht := row_cap X c hc hc' (he.trans_le hx) (Nat.le_of_not_lt hsmall)
  have hcap : lineCount A (fun i => (i,z)) ≤ count (possible X c) := by
    rw [count_eq, lineCount]
    refine Finset.sum_le_sum ?_
    intro t _
    by_cases ha : A (t,z)
    · have noY (i j : F) : (i,y) ≠ (j,0) := fun eq => hy (congrArg Prod.snd eq)
      have noZ (j : F) : (t,z) ≠ (j,0) := fun eq => hz (congrArg Prod.snd eq)
      have diff (i : F) : (i,y) ≠ (t,z) := fun eq => hne (congrArg Prod.snd eq)
      have mid (u : F) : (u + u - t,y) + (t,z) = ((u,0) : Pt) + (u,0) :=
        Prod.ext (sub_add_cancel (u + u) t) (hp.trans (zero_add (0 : F)).symm)
      have n0 : ¬ A (0 - t,y) := fun h => diff _ (s0.2 _ _ h ha (mid 0))
      have n1 : ¬ A (1 + 1 - t,y) := fun h =>
        diff _ (s1.2 _ _ ⟨h, noY _ _⟩ ⟨ha, noZ _⟩ (mid 1))
      have nc : ¬ A (c + c - t,y) := fun h =>
        diff _ (sp.2 _ _ ⟨h, noY _ _, noY _ _⟩ ⟨ha, noZ _, noZ _⟩ (mid c))
      simp only [ha, possible, X, n0, n1, nc, decide_false, ite_true]
      decide
    · simp [ha]
  omega

/-- The anchor row contributes at most four. The three opposite pairs of rows
each contribute at most five. -/
theorem collinear (A : Pt → Prop) [DecidablePred A] (hA : Reducible A)
    (h0 : A (0,0)) (h1 : A (1,0)) (f0 : Free A (0,0))
    (f1 : Free (fun x => A x ∧ x ≠ (0,0)) (1,0)) (c : F)
    (hc : c ≠ 0) (hc' : c ≠ 1) (hp : A (c,0))
    (fp : Free (fun x => A x ∧ x ≠ (0,0) ∧ x ≠ (1,0)) (c,0)) :
    (Finset.univ.filter A).card ≤ 19 := by
  have top := horizontal_bound A hA 0
  have pair := opposite A hA ⟨h0,f0⟩ ⟨h1,f1⟩ c hc hc' ⟨hp,fp⟩
  have p1 := pair 1 6 (by decide) (by decide) (by decide) (by decide)
  have p2 := pair 2 5 (by decide) (by decide) (by decide) (by decide)
  have p3 := pair 3 4 (by decide) (by decide) (by decide) (by decide)
  rw [Finset.card_filter, Fintype.sum_prod_type_right, sum_seven]
  let m := fun j : F => lineCount A (fun i => (i,j))
  change m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 ≤ 19
  change m 0 ≤ 4 at top
  change m 1 + m 6 ≤ 5 at p1
  change m 2 + m 5 ≤ 5 at p2
  change m 3 + m 4 ≤ 5 at p3
  omega

end R7

#print axioms R7.collinear
