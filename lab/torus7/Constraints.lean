-- SPDX-License-Identifier: Apache-2.0
import Lines
import Mathlib.Algebra.BigOperators.Fin

namespace R7
open scoped Classical Fin.CommRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

theorem bits (p : Prop) [Decidable p] :
    BitVec.ofNat 6 (if p then 1 else 0) = (BitVec.ofBool (decide p) |>.zeroExtend 6) := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false, decide_true, decide_false] <;> rfl

theorem seven (f : F → ℕ) : (∑ i, f i) =
    (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + f 6)))))) := by
  simp only [F, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
  rfl

theorem lineBits (A : Pt → Prop) [DecidablePred A] (l : F → Pt)
    (h : lineCount A l ≤ 4) :
    ((BitVec.ofBool (decide (A (l 0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (l 1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (l 2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (l 3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (l 4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (l 5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (l 6))) |>.zeroExtend 6))))))) ≤ 4 := by
  have t : BitVec.ofNat 6 (lineCount A l) ≤ 4 := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show lineCount A l < 2^6 by omega)]
    exact h
  rw [lineCount, seven] at t
  simp only [BitVec.ofNat_add, bits] at t
  exact t

theorem totalBits (A : Pt → Prop) [DecidablePred A]
    (h : 20 ≤ (Finset.univ.filter A).card) :
    20 ≤ (((BitVec.ofBool (decide (A (0,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (0,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (0,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (0,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (0,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (0,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (0,6))) |>.zeroExtend 6))))))) + (((BitVec.ofBool (decide (A (1,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (1,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (1,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (1,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (1,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (1,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (1,6))) |>.zeroExtend 6))))))) + (((BitVec.ofBool (decide (A (2,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (2,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (2,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (2,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (2,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (2,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (2,6))) |>.zeroExtend 6))))))) + (((BitVec.ofBool (decide (A (3,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (3,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (3,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (3,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (3,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (3,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (3,6))) |>.zeroExtend 6))))))) + (((BitVec.ofBool (decide (A (4,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (4,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (4,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (4,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (4,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (4,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (4,6))) |>.zeroExtend 6))))))) + (((BitVec.ofBool (decide (A (5,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (5,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (5,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (5,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (5,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (5,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (5,6))) |>.zeroExtend 6))))))) + ((BitVec.ofBool (decide (A (6,0))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (6,1))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (6,2))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (6,3))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (6,4))) |>.zeroExtend 6) + ((BitVec.ofBool (decide (A (6,5))) |>.zeroExtend 6) + (BitVec.ofBool (decide (A (6,6))) |>.zeroExtend 6))))))))))))) := by
  have lim : (Finset.univ.filter A).card ≤ 49 := by
    apply le_trans (Finset.card_le_univ _)
    simp [Pt, F]
  have t : 20 ≤ BitVec.ofNat 6 (Finset.univ.filter A).card := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (Finset.univ.filter A).card < 2^6 by omega)]
    exact h
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product] at t
  simp only [seven, BitVec.ofNat_add, bits] at t
  exact t

theorem edge (A B : Pt → Prop) [DecidablePred A] (p x y : Pt)
    (hf : Free B p) (hx : A x → B x) (hy : A y → B y)
    (he : x + y = p + p) (hn : x ≠ y) :
    (!(decide (A x) && decide (A y))) = true := by
  by_cases ax : A x
  · have ay : ¬A y := fun h => hn (hf x y (hx ax) (hy h) he)
    simp [ay]
  · simp [ax]

theorem blocked0 (A : Pt → Prop) [DecidablePred A] (hr : Reducible A) :
    (!(decide (A (2,0)) && (decide (A (3,0)) && (decide (A (2,1)) && (decide (A (4,1)) && (decide (A (6,1)) && (decide (A (0,2)) && (decide (A (2,2)) && (decide (A (0,3)) && (decide (A (2,3)) && (decide (A (4,3)) && (decide (A (6,3)) && (decide (A (1,5)) && (decide (A (3,5)) && (decide (A (4,5)) && (decide (A (6,5)) && (decide (A (4,6)) && decide (A (6,6))))))))))))))))))) = true := by
  by_contra bad
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at bad
  obtain ⟨a2, a3, a9, a11, a13, a14, a16, a21, a23, a25, a27, a36, a38, a39, a41, a46, a48⟩ := bad
  let C : Pt → Prop := fun q => q = (2,0) ∨ q = (3,0) ∨ q = (2,1) ∨ q = (4,1) ∨ q = (6,1) ∨ q = (0,2) ∨ q = (2,2) ∨ q = (0,3) ∨ q = (2,3) ∨ q = (4,3) ∨ q = (6,3) ∨ q = (1,5) ∨ q = (3,5) ∨ q = (4,5) ∨ q = (6,5) ∨ q = (4,6) ∨ q = (6,6)
  have sub : ∀ q, C q → A q := by
    intro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a2
    · exact a3
    · exact a9
    · exact a11
    · exact a13
    · exact a14
    · exact a16
    · exact a21
    · exact a23
    · exact a25
    · exact a27
    · exact a36
    · exact a38
    · exact a39
    · exact a41
    · exact a46
    · exact a48
  obtain ⟨q, hq, hf⟩ := hr C sub ⟨(2,0), Or.inl rfl⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ((0,2) : Pt) ≠ (4,5)) (hf (0,2) (4,5) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,1) : Pt) ≠ (4,6)) (hf (2,1) (4,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (2,2)) (hf (2,0) (2,2) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,1) : Pt) ≠ (6,1)) (hf (2,1) (6,1) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (2,2)) (hf (3,0) (2,2) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((1,5) : Pt) ≠ (6,6)) (hf (1,5) (6,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,1) : Pt) ≠ (2,3)) (hf (2,1) (2,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (4,6)) (hf (3,0) (4,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((0,3) : Pt) ≠ (4,3)) (hf (0,3) (4,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (6,6)) (hf (2,0) (6,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,1) : Pt) ≠ (3,5)) (hf (2,1) (3,5) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (0,3)) (hf (2,0) (0,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (4,3)) (hf (2,0) (4,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (6,3)) (hf (2,0) (6,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (2,3)) (hf (3,0) (2,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (6,5)) (hf (2,0) (6,5) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (3,5)) (hf (2,0) (3,5) (by unfold C; decide) (by unfold C; decide) (by decide))

theorem blocked1 (A : Pt → Prop) [DecidablePred A] (hr : Reducible A) :
    (!(decide (A (2,0)) && (decide (A (3,0)) && (decide (A (5,1)) && (decide (A (0,2)) && (decide (A (1,2)) && (decide (A (2,2)) && (decide (A (3,2)) && (decide (A (0,3)) && (decide (A (5,3)) && (decide (A (1,4)) && (decide (A (3,4)) && (decide (A (5,4)) && (decide (A (6,4)) && (decide (A (1,6)) && (decide (A (3,6)) && (decide (A (5,6)) && decide (A (6,6))))))))))))))))))) = true := by
  by_contra bad
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at bad
  obtain ⟨a2, a3, a12, a14, a15, a16, a17, a21, a26, a29, a31, a33, a34, a43, a45, a47, a48⟩ := bad
  let C : Pt → Prop := fun q => q = (2,0) ∨ q = (3,0) ∨ q = (5,1) ∨ q = (0,2) ∨ q = (1,2) ∨ q = (2,2) ∨ q = (3,2) ∨ q = (0,3) ∨ q = (5,3) ∨ q = (1,4) ∨ q = (3,4) ∨ q = (5,4) ∨ q = (6,4) ∨ q = (1,6) ∨ q = (3,6) ∨ q = (5,6) ∨ q = (6,6)
  have sub : ∀ q, C q → A q := by
    intro q h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a2
    · exact a3
    · exact a12
    · exact a14
    · exact a15
    · exact a16
    · exact a17
    · exact a21
    · exact a26
    · exact a29
    · exact a31
    · exact a33
    · exact a34
    · exact a43
    · exact a45
    · exact a47
    · exact a48
  obtain ⟨q, hq, hf⟩ := hr C sub ⟨(2,0), Or.inl rfl⟩
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by decide : ((5,1) : Pt) ≠ (6,6)) (hf (5,1) (6,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((5,1) : Pt) ≠ (1,6)) (hf (5,1) (1,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (1,2)) (hf (2,0) (1,2) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (5,4)) (hf (2,0) (5,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (6,4)) (hf (3,0) (6,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (1,4)) (hf (3,0) (1,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((3,0) : Pt) ≠ (3,4)) (hf (3,0) (3,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (5,6)) (hf (2,0) (5,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,0) : Pt) ≠ (1,6)) (hf (2,0) (1,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((1,2) : Pt) ≠ (1,6)) (hf (1,2) (1,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((0,2) : Pt) ≠ (6,6)) (hf (0,2) (6,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((0,2) : Pt) ≠ (3,6)) (hf (0,2) (3,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((0,2) : Pt) ≠ (5,6)) (hf (0,2) (5,6) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((2,2) : Pt) ≠ (0,3)) (hf (2,2) (0,3) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((5,1) : Pt) ≠ (1,4)) (hf (5,1) (1,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((5,1) : Pt) ≠ (5,4)) (hf (5,1) (5,4) (by unfold C; decide) (by unfold C; decide) (by decide))
  · exact (by decide : ((0,2) : Pt) ≠ (5,3)) (hf (0,2) (5,3) (by unfold C; decide) (by unfold C; decide) (by decide))


end R7
