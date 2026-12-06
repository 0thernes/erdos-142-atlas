import Challenge
import Lasserre3H4LinearBarrier
import Lasserre2CapSetBarrier
import ExtraspecialExactArfWitt
import CsajbokNagySaturation

-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Solution — Constructive Proofs of the 4-Track Erdős #142 Frontier Chain

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 proofs discharging all four
zero-import challenge specifications in `Challenge.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierV22

/-! ## Common Bridge Helpers -/

private theorem sumRange_eq_l3 (N : Nat) (f : Nat → Int) :
    sumRange N f = Lasserre3H4LinearBarrier.sumRange N f := by
  induction N with
  | zero => rfl
  | succ k ih => simp [sumRange, Lasserre3H4LinearBarrier.sumRange, ih]

private theorem sumPairs_eq_l3 (N : Nat) (f : Nat → Nat → Int) :
    sumPairs N f = Lasserre3H4LinearBarrier.sumPairs N f := by
  unfold sumPairs Lasserre3H4LinearBarrier.sumPairs
  rw [sumRange_eq_l3]
  exact Lasserre3H4LinearBarrier.sumRange_congr (fun b _ => sumRange_eq_l3 b (fun a => f a b))

private theorem sumTriples_eq_l3 (N : Nat) (f : Nat → Nat → Nat → Int) :
    sumTriples N f = Lasserre3H4LinearBarrier.sumTriples N f := by
  unfold sumTriples Lasserre3H4LinearBarrier.sumTriples
  rw [sumRange_eq_l3]
  apply Lasserre3H4LinearBarrier.sumRange_congr; intro c _
  rw [sumRange_eq_l3]
  apply Lasserre3H4LinearBarrier.sumRange_congr; intro b _
  exact sumRange_eq_l3 b (fun a => f a b c)

private theorem insertSorted_eq_l3 (x : Nat) (L : List Nat) :
    insertSorted x L = Lasserre3H4LinearBarrier.insertSorted x L := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSorted Lasserre3H4LinearBarrier.insertSorted
    by_cases hlt : x < y
    · simp [hlt]
    · by_cases heq : x = y
      · simp [heq]
      · simp [hlt, heq, ih]

private theorem unionList_eq_l3 (L₁ L₂ : List Nat) :
    unionList L₁ L₂ = Lasserre3H4LinearBarrier.unionList L₁ L₂ := by
  induction L₁ with
  | nil => rfl
  | cons x xs ih =>
    simp [unionList, Lasserre3H4LinearBarrier.unionList, ih, insertSorted_eq_l3]

/-! ## Solution 1. Order-3 Lasserre / Degree-6 SoS Barrier on `H_4(N)` -/

private def toL3Row : Row3 → Lasserre3H4LinearBarrier.Row3
  | .empty => .empty
  | .s1 a => .s1 a
  | .s2 a b => .s2 a b
  | .s3 a b c => .s3 a b c

private def fromL3Row : Lasserre3H4LinearBarrier.Row3 → Row3
  | .empty => .empty
  | .s1 a => .s1 a
  | .s2 a b => .s2 a b
  | .s3 a b c => .s3 a b c

private theorem unionRow3_eq_l3 (u w : Row3) :
    unionRow3 u w = Lasserre3H4LinearBarrier.unionRow3 (toL3Row u) (toL3Row w) := by
  unfold unionRow3 Lasserre3H4LinearBarrier.unionRow3
  have h1 : row3Elems u = Lasserre3H4LinearBarrier.rowElems (toL3Row u) := by cases u <;> rfl
  have h2 : row3Elems w = Lasserre3H4LinearBarrier.rowElems (toL3Row w) := by cases w <;> rfl
  rw [h1, h2, unionList_eq_l3]

private theorem sumRows3_eq_l3 (N : Nat) (f : Row3 → Int) :
    sumRows3 N f = Lasserre3H4LinearBarrier.sumRows3 N (fun r => f (fromL3Row r)) := by
  unfold sumRows3 Lasserre3H4LinearBarrier.sumRows3
  rw [sumRange_eq_l3, sumPairs_eq_l3, sumTriples_eq_l3]; rfl

theorem solve_lasserre3_H4_linear_barrier : Challenge_Lasserre3_H4_LinearBarrier := by
  intro N
  obtain ⟨hfeas, hnn, hobj⟩ := Lasserre3H4LinearBarrier.lasserre3_H4_linear_barrier_all_N N
  refine ⟨Lasserre3H4LinearBarrier.DVal, Lasserre3H4LinearBarrier.muH4, ?_, hnn, ?_⟩
  · refine ⟨hfeas.posD, hfeas.norm, ?_, ?_⟩
    · intro L h4
      exact hfeas.vanish4AP L h4
    · intro v
      have hq : quadL3 N Lasserre3H4LinearBarrier.muH4 v =
          Lasserre3H4LinearBarrier.quadL3 N Lasserre3H4LinearBarrier.muH4 (fun r => v (fromL3Row r)) := by
        unfold quadL3 Lasserre3H4LinearBarrier.quadL3
        rw [sumRows3_eq_l3]
        apply Lasserre3H4LinearBarrier.sumRows3_congr; intro u _
        rw [sumRows3_eq_l3]
        apply Lasserre3H4LinearBarrier.sumRows3_congr; intro w _
        have hu : toL3Row (fromL3Row u) = u := by cases u <;> rfl
        have hw : toL3Row (fromL3Row w) = w := by cases w <;> rfl
        rw [unionRow3_eq_l3, hu, hw]
      rw [hq]
      exact hfeas.psd (fun r => v (fromL3Row r))
  · rw [sumRange_eq_l3]
    exact hobj

/-! ## Solution 2. Order-2 Lasserre / Degree-4 SoS Cap-Set Exponential Barrier on `F_3^n` -/

private theorem sumRange_eq_l2 (N : Nat) (f : Nat → Int) :
    sumRange N f = Lasserre2Cert.sumRange N f := by
  induction N with
  | zero => rfl
  | succ k ih => simp [sumRange, Lasserre2Cert.sumRange, ih]

private theorem sumPairs_eq_l2 (N : Nat) (f : Nat → Nat → Int) :
    sumPairs N f = Lasserre2Cert.sumPairs N f := by
  unfold sumPairs Lasserre2Cert.sumPairs
  rw [sumRange_eq_l2]
  exact Lasserre2Cert.sumRange_congr (fun b _ => sumRange_eq_l2 b (fun a => f a b))

private theorem f3Add_eq (n a b : Nat) :
    f3Add n a b = Lasserre2CapSetBarrier.f3Add n a b := by
  induction n generalizing a b with
  | zero => rfl
  | succ k ih => simp [f3Add, Lasserre2CapSetBarrier.f3Add, ih]

private def toL2Row : Row2 → Lasserre2Cert.Row2
  | .empty => .empty
  | .one i => .one i
  | .two a b => .two a b

private def fromL2Row : Lasserre2Cert.Row2 → Row2
  | .empty => .empty
  | .one i => .one i
  | .two a b => .two a b

private def toSupp4 : List Nat → Lasserre2Cert.Supp4
  | [] => .s0
  | [a] => .s1 a
  | [a, b] => .s2 a b
  | [a, b, c] => .s3 a b c
  | [a, b, c, d] => .s4 a b c d
  | _ => .s0

private theorem insertSorted_length_le (x : Nat) (L : List Nat) :
    (insertSorted x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp
    · split
      · simp
      · simp; omega

private theorem unionList_length_le (A B : List Nat) :
    (unionList A B).length ≤ A.length + B.length := by
  induction A with
  | nil => simp [unionList]
  | cons x xs ih =>
    have h1 := insertSorted_length_le x (unionList xs B)
    simp only [unionList, List.length_cons] at *
    omega

private def StrictIncL : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictIncL (b :: t)

private theorem strictIncL_head_lt {a : Nat} {t : List Nat} (h : StrictIncL (a :: t)) :
    ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl he => subst he; exact h.1
    | inr hm => exact Nat.lt_trans h.1 (ih h.2 x hm)

private theorem strictIncL_ext {l1 l2 : List Nat}
    (h1 : StrictIncL l1) (h2 : StrictIncL l2) (hm : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t => cases (hm b).mpr (List.mem_cons_self ..)
  | cons a t1 ih =>
    cases l2 with
    | nil => cases (hm a).mp (List.mem_cons_self ..)
    | cons b t2 =>
      have hab : a = b := by
        cases List.mem_cons.mp ((hm a).mp (List.mem_cons_self ..)) with
        | inl h => exact h
        | inr ha' =>
          cases List.mem_cons.mp ((hm b).mpr (List.mem_cons_self ..)) with
          | inl h => exact h.symm
          | inr hb' =>
            have hlt1 := strictIncL_head_lt h2 a ha'
            have hlt2 := strictIncL_head_lt h1 b hb'
            omega
      subst hab
      congr 1
      have h1' : StrictIncL t1 := by cases t1 with | nil => trivial | cons _ _ => exact h1.2
      have h2' : StrictIncL t2 := by cases t2 with | nil => trivial | cons _ _ => exact h2.2
      apply ih h1' h2'
      intro x
      constructor
      · intro hx
        have hlt := strictIncL_head_lt h1 x hx
        cases List.mem_cons.mp ((hm x).mp (List.mem_cons_of_mem a hx)) with
        | inl he => omega
        | inr hm' => exact hm'
      · intro hx
        have hlt := strictIncL_head_lt h2 x hx
        cases List.mem_cons.mp ((hm x).mpr (List.mem_cons_of_mem a hx)) with
        | inl he => omega
        | inr hm' => exact hm'

private theorem insertSorted_mem (x : Nat) (L : List Nat) (z : Nat) :
    z ∈ insertSorted x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases h1 : x < y
    · rw [ite_eq_left h1]; simp
    · rw [ite_eq_right h1]
      by_cases h2 : x = y
      · rw [ite_eq_left h2]; subst h2
        simp only [List.mem_cons]
        constructor
        · intro h; exact Or.inr h
        · intro h; rcases h with rfl | h; exact Or.inl rfl; exact h
      · rw [ite_eq_right h2]
        simp only [List.mem_cons, ih]
        constructor
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)
        · intro h; rcases h with rfl | rfl | h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h)

private theorem insertSorted_strictInc (x : Nat) (L : List Nat) (hL : StrictIncL L) :
    StrictIncL (insertSorted x L) := by
  induction L with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases h1 : x < y
    · rw [ite_eq_left h1]; exact ⟨h1, hL⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = y
      · rw [ite_eq_left h2]; exact hL
      · rw [ite_eq_right h2]
        have hys : StrictIncL ys := by cases ys with | nil => trivial | cons _ _ => exact hL.2
        have hrec := ih hys
        cases hEq : insertSorted x ys with
        | nil => trivial
        | cons u us =>
          rw [hEq] at hrec
          refine ⟨?_, hrec⟩
          have hu : u ∈ insertSorted x ys := by rw [hEq]; exact List.mem_cons_self ..
          rcases (insertSorted_mem x ys u).mp hu with rfl | hm
          · omega
          · exact strictIncL_head_lt hL u hm

private theorem insertSorted_comm {L : List Nat} (hL : StrictIncL L) (a b : Nat) :
    insertSorted a (insertSorted b L) = insertSorted b (insertSorted a L) := by
  apply strictIncL_ext
  · exact insertSorted_strictInc a _ (insertSorted_strictInc b L hL)
  · exact insertSorted_strictInc b _ (insertSorted_strictInc a L hL)
  · intro z
    simp only [insertSorted_mem]
    constructor <;> (rintro (h | h | h) <;> simp [h])

private theorem toSupp4_insertSorted (x : Nat) (L : List Nat) (hlen : L.length ≤ 3) :
    toSupp4 (insertSorted x L) = Lasserre2Cert.Supp4.insert x (toSupp4 L) := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · rfl
  · dsimp only [insertSorted, toSupp4, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
  · dsimp only [insertSorted, toSupp4, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3, ite_eq_left h3]
        · rw [ite_eq_right h3, ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4, ite_eq_left h4]
          · rw [ite_eq_right h4, ite_eq_right h4]
  · dsimp only [insertSorted, toSupp4, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2, ite_eq_left h2]
      · rw [ite_eq_right h2, ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3, ite_eq_left h3]
        · rw [ite_eq_right h3, ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4, ite_eq_left h4]
          · rw [ite_eq_right h4, ite_eq_right h4]
            by_cases h5 : x < c
            · rw [ite_eq_left h5, ite_eq_left h5]
            · rw [ite_eq_right h5, ite_eq_right h5]
              by_cases h6 : x = c
              · rw [ite_eq_left h6, ite_eq_left h6]
              · rw [ite_eq_right h6, ite_eq_right h6]
  · simp at hlen

private theorem toSupp4_unionRow2 {N : Nat} {u w : Row2}
    (hu : (toL2Row u).valid N) (hw : (toL2Row w).valid N) :
    toSupp4 (unionRow2 u w) = Lasserre2Cert.unionRow2 (toL2Row u) (toL2Row w) := by
  have hlen_w : (row2Elems w).length ≤ 2 := by cases w <;> simp [row2Elems]
  have hinc_w : StrictIncL (row2Elems w) := by
    cases w with
    | empty => trivial
    | one _ => trivial
    | two c d => exact ⟨hw.1, trivial⟩
  have h1 : toSupp4 (unionRow2 u w) = Lasserre2Cert.unionRow2 (toL2Row w) (toL2Row u) := by
    cases u with
    | empty =>
      cases w <;> rfl
    | one i =>
      change toSupp4 (insertSorted i (row2Elems w)) = _
      rw [toSupp4_insertSorted i (row2Elems w) (by omega)]
      cases w <;> rfl
    | two a b =>
      change toSupp4 (insertSorted a (insertSorted b (row2Elems w))) = _
      rw [insertSorted_comm hinc_w a b]
      have hlen_a : (insertSorted a (row2Elems w)).length ≤ 3 := by
        have := insertSorted_length_le a (row2Elems w); omega
      rw [toSupp4_insertSorted b _ hlen_a, toSupp4_insertSorted a (row2Elems w) (by omega)]
      have hof : toSupp4 (row2Elems w) = Lasserre2Cert.Supp4.ofRow2 (toL2Row w) := by cases w <;> rfl
      rw [hof]
      rfl
  rw [h1, Lasserre2Cert.unionRow2_symm hw hu]

private def hasLineF3ListBool (n : Nat) (L : List Nat) : Bool :=
  L.any fun a => L.any fun b => L.any fun c =>
    decide (a < 3 ^ n ∧ b < 3 ^ n ∧ c < 3 ^ n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f3Add n (f3Add n a b) c = 0)

private def muCapList (n : Nat) (L : List Nat) : Int :=
  if hasLineF3ListBool n L then 0
  else if L.length ≤ 4 then Lasserre2CapSetBarrier.muCap n (toSupp4 L)
  else 0

private theorem f3Third_beq_of_triple {n a b c : Nat}
    (ha : a < 3 ^ n) (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hsum : f3Add n (f3Add n a b) c = 0)
    {x y z : Nat}
    (ma : a = x ∨ a = y ∨ a = z) (mb : b = x ∨ b = y ∨ b = z) (mc : c = x ∨ c = y ∨ c = z) :
    (Lasserre2CapSetBarrier.f3Third n x y == z) = true := by
  rw [f3Add_eq, f3Add_eq] at hsum
  have hx : x < 3 ^ n := by rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;> omega
  have hy : y < 3 ^ n := by rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;> omega
  have hz : z < 3 ^ n := by rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl <;> omega
  have hperm : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n x y) z = 0 := by
    have hp1 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n a b) c = 0 := hsum
    have hp2 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n a c) b = 0 := by
      rw [Lasserre2CapSetBarrier.f3Add_assoc, Lasserre2CapSetBarrier.f3Add_comm n c b, ← Lasserre2CapSetBarrier.f3Add_assoc]; exact hp1
    have hp3 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n b a) c = 0 := by
      rw [Lasserre2CapSetBarrier.f3Add_comm n b a]; exact hp1
    have hp4 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n b c) a = 0 := by
      rw [Lasserre2CapSetBarrier.f3Add_assoc, Lasserre2CapSetBarrier.f3Add_comm n c a, ← Lasserre2CapSetBarrier.f3Add_assoc]; exact hp3
    have hp5 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n c a) b = 0 := by
      rw [Lasserre2CapSetBarrier.f3Add_comm n c a]; exact hp2
    have hp6 : Lasserre2CapSetBarrier.f3Add n (Lasserre2CapSetBarrier.f3Add n c b) a = 0 := by
      rw [Lasserre2CapSetBarrier.f3Add_comm n c b]; exact hp4
    rcases ma with rfl | rfl | rfl <;> rcases mb with rfl | rfl | rfl <;> rcases mc with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact hp1 | exact hp2 | exact hp3 | exact hp4 | exact hp5 | exact hp6
  exact beq_iff_eq.mpr ((Lasserre2CapSetBarrier.f3Third_eq_iff hx hy hz).mpr hperm)

private theorem muCapList_eq_muCap_unionRow2 {n : Nat} {u w : Row2}
    (hu : (toL2Row u).valid (3 ^ n)) (hw : (toL2Row w).valid (3 ^ n)) :
    muCapList n (unionRow2 u w) = Lasserre2CapSetBarrier.muCap n (Lasserre2Cert.unionRow2 (toL2Row u) (toL2Row w)) := by
  have hS := toSupp4_unionRow2 hu hw
  have hlen : (unionRow2 u w).length ≤ 4 := by
    have hu_l : (row2Elems u).length ≤ 2 := by cases u <;> simp [row2Elems]
    have hw_l : (row2Elems w).length ≤ 2 := by cases w <;> simp [row2Elems]
    have h := unionList_length_le (row2Elems u) (row2Elems w)
    unfold unionRow2
    omega
  unfold muCapList
  rw [ite_eq_left hlen, hS]
  by_cases hl : hasLineF3ListBool n (unionRow2 u w) = true
  · rw [ite_eq_left hl]
    symm
    unfold hasLineF3ListBool at hl
    simp only [List.any_eq_true, decide_eq_true_eq] at hl
    obtain ⟨a, ha_m, b, hb_m, c, hc_m, ha, hb, hc, hab, hac, hbc, hsum⟩ := hl
    rcases hL : unionRow2 u w with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
    · rw [hL] at ha_m; cases ha_m
    · rw [hL] at ha_m hb_m; simp at ha_m hb_m; omega
    · rw [hL] at ha_m hb_m hc_m; simp at ha_m hb_m hc_m; omega
    · rw [hL] at hS ha_m hb_m hc_m
      have hEq : Lasserre2Cert.unionRow2 (toL2Row u) (toL2Row w) = .s3 x0 x1 x2 := hS.symm
      rw [hEq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_m hb_m hc_m
      have ht := f3Third_beq_of_triple ha hb hc hab hac hbc hsum ha_m hb_m hc_m
      simp [Lasserre2CapSetBarrier.muCap, ht]
    · rw [hL] at hS ha_m hb_m hc_m
      have hEq : Lasserre2Cert.unionRow2 (toL2Row u) (toL2Row w) = .s4 x0 x1 x2 x3 := hS.symm
      rw [hEq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha_m hb_m hc_m
      have hor : ((Lasserre2CapSetBarrier.f3Third n x0 x1 == x2) ||
                  (Lasserre2CapSetBarrier.f3Third n x0 x1 == x3) ||
                  (Lasserre2CapSetBarrier.f3Third n x0 x2 == x3) ||
                  (Lasserre2CapSetBarrier.f3Third n x1 x2 == x3)) = true := by
        simp only [Bool.or_eq_true]
        rcases ha_m with rfl | rfl | rfl | rfl <;>
        rcases hb_m with rfl | rfl | rfl | rfl <;>
        rcases hc_m with rfl | rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hab
          | exact absurd rfl hac
          | exact absurd rfl hbc
          | (left; left; left; exact f3Third_beq_of_triple ha hb hc hab hac hbc hsum (by simp) (by simp) (by simp))
          | (left; left; right; exact f3Third_beq_of_triple ha hb hc hab hac hbc hsum (by simp) (by simp) (by simp))
          | (left; right; exact f3Third_beq_of_triple ha hb hc hab hac hbc hsum (by simp) (by simp) (by simp))
          | (right; exact f3Third_beq_of_triple ha hb hc hab hac hbc hsum (by simp) (by simp) (by simp))
      simp [Lasserre2CapSetBarrier.muCap, hor]
    · rw [hL] at hlen; simp at hlen
  · rw [ite_eq_right hl]

theorem solve_lasserre2_capset_exponential_barrier : Challenge_Lasserre2_CapSet_ExponentialBarrier := by
  refine ⟨?_, fun n hn => Lasserre2CapSetBarrier.capset_exponential_gap_all_ge_14 n hn⟩
  intro n
  have hfeas := Lasserre2CapSetBarrier.muCap_feasible n
  have hnn := Lasserre2CapSetBarrier.muCap_nonneg n
  have hobj := Lasserre2CapSetBarrier.muCap_sumObj n
  refine ⟨162, muCapList n, ?_, ?_, ?_⟩
  · refine ⟨by decide, rfl, ?_, ?_⟩
    · intro L ⟨a, b, c, ha, hb, hc, hline⟩
      have ht : hasLineF3ListBool n L = true := by
        unfold hasLineF3ListBool
        simp only [List.any_eq_true, decide_eq_true_eq]
        exact ⟨a, ha, b, hb, c, hc, hline⟩
      unfold muCapList; rw [ite_eq_left ht]
    · intro v
      have hq : quadL2 (3 ^ n) (muCapList n) v =
          Lasserre2Cert.quadL2 (3 ^ n) (Lasserre2CapSetBarrier.muCap n) (fun r => v (fromL2Row r)) := by
        unfold quadL2 Lasserre2Cert.quadL2
        have hsr : ∀ g : Row2 → Int, sumRows2 (3 ^ n) g = Lasserre2Cert.sumRows (3 ^ n) (fun r => g (fromL2Row r)) := fun g => by
          unfold sumRows2 Lasserre2Cert.sumRows; rw [sumRange_eq_l2, sumPairs_eq_l2]; rfl
        rw [hsr]
        apply Lasserre2Cert.sumRows_congr; intro u hu
        rw [hsr]
        apply Lasserre2Cert.sumRows_congr; intro w hw
        have hu' : toL2Row (fromL2Row u) = u := by cases u <;> rfl
        have hw' : toL2Row (fromL2Row w) = w := by cases w <;> rfl
        rw [muCapList_eq_muCap_unionRow2 (by rw [hu']; exact hu) (by rw [hw']; exact hw), hu', hw']
      rw [hq]
      exact hfeas.psd (fun r => v (fromL2Row r))
  · intro L
    unfold muCapList
    split
    · omega
    · split
      · exact hnn (toSupp4 L)
      · omega
  · have hcongr : sumRange (3 ^ n) (fun x => muCapList n [x]) =
        Lasserre2Cert.sumObj (3 ^ n) (Lasserre2CapSetBarrier.muCap n) := by
      rw [sumRange_eq_l2]; unfold Lasserre2Cert.sumObj
      apply Lasserre2Cert.sumRange_congr; intro x _
      unfold muCapList hasLineF3ListBool
      have hnf : ([x].any fun a => [x].any fun b => [x].any fun c =>
          decide (a < 3 ^ n ∧ b < 3 ^ n ∧ c < 3 ^ n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f3Add n (f3Add n a b) c = 0)) = false := by
        simp
      rw [hnf]; rfl
    rw [hcongr]
    exact hobj

/-! ## Solution 3. Exact All-`d` Arf–Witt Classification of Extraspecial 2-Groups `E_d^±` -/

private theorem bitParity_eq (k x : Nat) :
    bitParity k x = Extraspecial3APEscape.bitParity k x := by
  induction k generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [bitParity, Extraspecial3APEscape.bitParity, ih]
    exact Nat.xor_comm _ _

private theorem esCocycle_eq (d : Nat) (isMinus : Bool) (u v : Nat) :
    esCocycle d isMinus u v = Extraspecial3APEscape.esCocycle d isMinus u v := by
  unfold esCocycle Extraspecial3APEscape.esCocycle
  dsimp only
  rw [bitParity_eq]

private theorem esMul_eq (d : Nat) (isMinus : Bool) (u v : Fin (2 ^ (2 * d + 1))) :
    esMul d isMinus u.val v.val = ((Extraspecial3APEscape.extraspecialGroup d isMinus).mul u v).val := by
  unfold esMul Extraspecial3APEscape.extraspecialGroup
  dsimp only
  rw [esCocycle_eq]

private theorem ap4Free_iff (d : Nat) (isMinus : Bool) (S : Fin (2 ^ (2 * d + 1)) → Bool) :
    ES_AP4Free d isMinus S ↔ (Extraspecial3APEscape.extraspecialGroup d isMinus).AP4Free S := by
  let G := Extraspecial3APEscape.extraspecialGroup d isMinus
  constructor
  · intro h ⟨a, g, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have e1 : esMul d isMinus a.val g.val = (G.mul a g).val := esMul_eq d isMinus a g
    have e2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val = (G.mul (G.mul a g) g).val := by
      rw [e1]; exact esMul_eq d isMinus (G.mul a g) g
    have e3 : esMul d isMinus (esMul d isMinus (esMul d isMinus a.val g.val) g.val) g.val =
        (G.mul (G.mul (G.mul a g) g) g).val := by
      rw [e2]; exact esMul_eq d isMinus (G.mul (G.mul a g) g) g
    have h1 : esMul d isMinus a.val g.val < 2 ^ (2 * d + 1) := by rw [e1]; exact (G.mul a g).isLt
    have h2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val < 2 ^ (2 * d + 1) := by rw [e2]; exact (G.mul (G.mul a g) g).isLt
    have h3 : esMul d isMinus (esMul d isMinus (esMul d isMinus a.val g.val) g.val) g.val < 2 ^ (2 * d + 1) := by
      rw [e3]; exact (G.mul (G.mul (G.mul a g) g) g).isLt
    have f1 : (⟨esMul d isMinus a.val g.val, h1⟩ : Fin (2 ^ (2 * d + 1))) = G.mul a g := Fin.ext e1
    have f2 : (⟨esMul d isMinus (esMul d isMinus a.val g.val) g.val, h2⟩ : Fin (2 ^ (2 * d + 1))) = G.mul (G.mul a g) g := Fin.ext e2
    have f3 : (⟨esMul d isMinus (esMul d isMinus (esMul d isMinus a.val g.val) g.val) g.val, h3⟩ : Fin (2 ^ (2 * d + 1))) =
        G.mul (G.mul (G.mul a g) g) g := Fin.ext e3
    apply h
    refine ⟨a, g, h1, h2, h3, m0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f1]; exact m1
    · rw [f2]; exact m2
    · rw [f3]; exact m3
    · rw [e1]; exact fun heq => d01 (Fin.ext heq)
    · rw [e2]; exact fun heq => d02 (Fin.ext heq)
    · rw [e3]; exact fun heq => d03 (Fin.ext heq)
    · rw [e2, e1]; exact fun heq => d12 (Fin.ext heq)
    · rw [e3, e1]; exact fun heq => d13 (Fin.ext heq)
    · rw [e3, e2]; exact fun heq => d23 (Fin.ext heq)
  · intro h ⟨a, g, h1, h2, h3, m0, m1, m2, m3, d01, d02, d03, d12, d13, d23⟩
    have e1 : esMul d isMinus a.val g.val = (G.mul a g).val := esMul_eq d isMinus a g
    have e2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val = (G.mul (G.mul a g) g).val := by
      rw [e1]; exact esMul_eq d isMinus (G.mul a g) g
    have e3 : esMul d isMinus (esMul d isMinus (esMul d isMinus a.val g.val) g.val) g.val =
        (G.mul (G.mul (G.mul a g) g) g).val := by
      rw [e2]; exact esMul_eq d isMinus (G.mul (G.mul a g) g) g
    have f1 : (⟨esMul d isMinus a.val g.val, h1⟩ : Fin (2 ^ (2 * d + 1))) = G.mul a g := Fin.ext e1
    have f2 : (⟨esMul d isMinus (esMul d isMinus a.val g.val) g.val, h2⟩ : Fin (2 ^ (2 * d + 1))) = G.mul (G.mul a g) g := Fin.ext e2
    have f3 : (⟨esMul d isMinus (esMul d isMinus (esMul d isMinus a.val g.val) g.val) g.val, h3⟩ : Fin (2 ^ (2 * d + 1))) =
        G.mul (G.mul (G.mul a g) g) g := Fin.ext e3
    rw [f1] at m1; rw [f2] at m2; rw [f3] at m3
    apply h
    refine ⟨a, g, m0, m1, m2, m3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq; apply d01; rw [e1]; exact congrArg Fin.val heq
    · intro heq; apply d02; rw [e2]; exact congrArg Fin.val heq
    · intro heq; apply d03; rw [e3]; exact congrArg Fin.val heq
    · intro heq; apply d12; rw [e2, e1]; exact congrArg Fin.val heq
    · intro heq; apply d13; rw [e3, e1]; exact congrArg Fin.val heq
    · intro heq; apply d23; rw [e3, e2]; exact congrArg Fin.val heq

private theorem ap3Free_iff (d : Nat) (isMinus : Bool) (S : Fin (2 ^ (2 * d + 1)) → Bool) :
    ES_AP3Free d isMinus S ↔ Extraspecial3APEscape.FinGroup3.AP3Free (Extraspecial3APEscape.extraspecialGroup d isMinus) S := by
  let G := Extraspecial3APEscape.extraspecialGroup d isMinus
  constructor
  · intro h ⟨a, g, m0, m1, m2, d01, d02, d12⟩
    have e1 : esMul d isMinus a.val g.val = (G.mul a g).val := esMul_eq d isMinus a g
    have e2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val = (G.mul (G.mul a g) g).val := by
      rw [e1]; exact esMul_eq d isMinus (G.mul a g) g
    have h1 : esMul d isMinus a.val g.val < 2 ^ (2 * d + 1) := by rw [e1]; exact (G.mul a g).isLt
    have h2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val < 2 ^ (2 * d + 1) := by rw [e2]; exact (G.mul (G.mul a g) g).isLt
    have f1 : (⟨esMul d isMinus a.val g.val, h1⟩ : Fin (2 ^ (2 * d + 1))) = G.mul a g := Fin.ext e1
    have f2 : (⟨esMul d isMinus (esMul d isMinus a.val g.val) g.val, h2⟩ : Fin (2 ^ (2 * d + 1))) = G.mul (G.mul a g) g := Fin.ext e2
    apply h
    refine ⟨a, g, h1, h2, m0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [f1]; exact m1
    · rw [f2]; exact m2
    · rw [e1]; exact fun heq => d01 (Fin.ext heq)
    · rw [e2]; exact fun heq => d02 (Fin.ext heq)
    · rw [e2, e1]; exact fun heq => d12 (Fin.ext heq)
  · intro h ⟨a, g, h1, h2, m0, m1, m2, d01, d02, d12⟩
    have e1 : esMul d isMinus a.val g.val = (G.mul a g).val := esMul_eq d isMinus a g
    have e2 : esMul d isMinus (esMul d isMinus a.val g.val) g.val = (G.mul (G.mul a g) g).val := by
      rw [e1]; exact esMul_eq d isMinus (G.mul a g) g
    have f1 : (⟨esMul d isMinus a.val g.val, h1⟩ : Fin (2 ^ (2 * d + 1))) = G.mul a g := Fin.ext e1
    have f2 : (⟨esMul d isMinus (esMul d isMinus a.val g.val) g.val, h2⟩ : Fin (2 ^ (2 * d + 1))) = G.mul (G.mul a g) g := Fin.ext e2
    rw [f1] at m1; rw [f2] at m2
    apply h
    refine ⟨a, g, m0, m1, m2, ?_, ?_, ?_⟩
    · intro heq; apply d01; rw [e1]; exact congrArg Fin.val heq
    · intro heq; apply d02; rw [e2]; exact congrArg Fin.val heq
    · intro heq; apply d12; rw [e2, e1]; exact congrArg Fin.val heq

theorem solve_extraspecial_arf_witt_exact : Challenge_Extraspecial_ArfWitt_Exact := by
  intro d hd
  have hp := ExtraspecialExactArfWitt.extraspecialPlus_ap4_exact d hd
  have hm := ExtraspecialExactArfWitt.extraspecialMinus_ap4_exact d hd
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨S, hfree, hcard⟩ := hp.1
    exact ⟨S, (ap4Free_iff d false S).mpr hfree, hcard⟩
  · intro S hfree
    exact hp.2 S ((ap4Free_iff d false S).mp hfree)
  · obtain ⟨S, hfree, hcard⟩ := hm.1
    exact ⟨S, (ap4Free_iff d true S).mpr hfree, hcard⟩
  · intro S hfree
    exact hm.2 S ((ap4Free_iff d true S).mp hfree)
  · intro isMinus
    have h3 := ExtraspecialExactArfWitt.extraspecial_ap3_exact d hd isMinus
    refine ⟨?_, ?_⟩
    · obtain ⟨S, hfree, hcard⟩ := h3.1
      exact ⟨S, (ap3Free_iff d isMinus S).mpr hfree, hcard⟩
    · intro S hfree
      exact h3.2 S ((ap3Free_iff d isMinus S).mp hfree)

/-! ## Solution 4. Universal All-`m` Cyclic & All-`N` Interval `Θ(√N)` 3-AP Saturation -/

private theorem maximal3AP_iff (N : Nat) (A : List Nat) :
    Maximal3APFreeInterval N A ↔ PrimeBaseSaturation.IsMaximalAPFree 3 N A := by
  constructor
  · rintro ⟨hnod, hlt, hfree, hmax⟩
    refine ⟨⟨hnod, hlt, ?_⟩, ?_⟩
    · intro a d hd hall
      exact hfree ⟨a, d, hd, by simpa using hall 0 (by decide),
        by simpa using hall 1 (by decide), by simpa using hall 2 (by decide)⟩
    · intro x hx hnx
      obtain ⟨a, d, hd, h0, h1, h2⟩ := hmax x hx hnx
      refine ⟨a, d, hd, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa using h2
  · rintro ⟨⟨hnod, hlt, hfree⟩, hmax⟩
    refine ⟨hnod, hlt, ?_, ?_⟩
    · rintro ⟨a, d, hd, h0, h1, h2⟩
      apply hfree a d hd
      intro i hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using h0
      · simpa using h1
      · simpa using h2
    · intro x hx hnx
      obtain ⟨a, d, hd, hall⟩ := hmax x hx hnx
      exact ⟨a, d, hd, by simpa using hall 0 (by decide),
        by simpa using hall 1 (by decide), by simpa using hall 2 (by decide)⟩

theorem solve_sat3_cyclic_and_interval_theta_sqrt : Challenge_Sat3_Cyclic_And_Interval_ThetaSqrt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m hm
    obtain ⟨A, ⟨h1, h2, h3, h4⟩, hlen⟩ := CsajbokNagySaturation.csajbok_nagy_cyclic_all_m m hm
    exact ⟨A, ⟨h1, h2, fun a ha b hb c hc => h3 a b c ha hb hc,
      fun x hx hnx => by obtain ⟨a, ha, b, hb, hab, heq⟩ := h4 x hx hnx; exact ⟨a, ha, b, hb, hab, heq⟩⟩, hlen⟩
  · intro N hN
    obtain ⟨A, hA, hlen⟩ := CsajbokNagySaturation.interval_sat3_universal_all_N N hN
    exact ⟨A, (maximal3AP_iff N A).mpr hA, hlen⟩
  · intro N A hA
    exact CsajbokNagySaturation.interval_sat3_universal_lower N A ((maximal3AP_iff N A).mp hA)
  · intro n hn
    obtain ⟨A, hA, hlen, hsharp⟩ := CsajbokNagySaturation.interval_sat3_sharp_infinitely_often n hn
    have hNn : 2 * CsajbokNagySaturation.maxSpan n + 1 = (2 * 4 ^ n + 1) / 3 := by
      have h3 := CsajbokNagySaturation.three_maxSpan_add_one n hn
      omega
    rw [hNn] at hA hsharp
    exact ⟨A, (maximal3AP_iff _ A).mpr hA, hlen, hsharp⟩

end PalomarFrontierV22
