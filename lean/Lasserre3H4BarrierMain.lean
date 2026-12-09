/-
  Lasserre3H4BarrierMain.lean — Exact `chiEval` Magnitude Bounds (Sizes 4, 5, 6),
  455-Case 6-Set 4-AP Classification, and Universal Row-Sum Domination Engine
  for Order-3 Lasserre on H_4(N).

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.
-/

import Lasserre3LinearBarrierH4

set_option autoImplicit false

namespace Lasserre3H4

/-! ## Section 1: Integer Absolute Value and AM-GM Inequalities -/

def absInt (x : Int) : Int := if 0 ≤ x then x else -x

theorem absInt_nonneg (x : Int) : 0 ≤ absInt x := by unfold absInt; split <;> omega
theorem absInt_zero : absInt 0 = 0 := rfl
theorem absInt_neg (x : Int) : absInt (-x) = absInt x := by unfold absInt; split <;> split <;> omega
theorem absInt_add_le (a b : Int) : absInt (a + b) ≤ absInt a + absInt b := by
  unfold absInt; split <;> split <;> split <;> omega
theorem absInt_sub_le (a b : Int) : absInt (a - b) ≤ absInt a + absInt b := by
  unfold absInt; split <;> split <;> split <;> omega
theorem absInt_of_nonneg {x : Int} (h : 0 ≤ x) : absInt x = x := by unfold absInt; rw [ite_eq_left h]
theorem absInt_le_of_bounds {x B : Int} (h1 : -B ≤ x) (h2 : x ≤ B) : absInt x ≤ B := by
  unfold absInt; split <;> omega

theorem amgm_sym (c x y : Int) :
    -(absInt c * (x * x) + absInt c * (y * y)) ≤ 2 * (x * y * c) := by
  unfold absInt
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc]
    have hsq : 0 ≤ c * ((x + y) * (x + y)) := Int.mul_nonneg hc (sq_nonneg (x + y))
    have hexp : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have : y * x = x * y := Int.mul_comm y x
      omega
    rw [hexp, Int.mul_add, Int.mul_add] at hsq
    have h1 : c * (2 * (x * y)) = 2 * (x * y * c) := by ac_rfl
    omega
  · rw [ite_eq_right hc]
    have hnc : 0 ≤ -c := by omega
    have hsq : 0 ≤ (-c) * ((x - y) * (x - y)) := Int.mul_nonneg hnc (sq_nonneg (x - y))
    have hexp : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have : y * x = x * y := Int.mul_comm y x
      omega
    rw [hexp, Int.mul_add, Int.mul_sub] at hsq
    have h1 : (-c) * (2 * (x * y)) = -(2 * (x * y * c)) := by
      have : (-c) * (2 * (x * y)) = -(c * (2 * (x * y))) := Int.neg_mul _ _
      rw [this]; congr 1; ac_rfl
    omega

theorem amgm_4 (c x y : Int) :
    -(absInt c * (x * x) + 16 * absInt c * (y * y)) ≤ 8 * (x * y * c) := by
  unfold absInt
  by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc]
    have hsq : 0 ≤ c * ((x + 4 * y) * (x + 4 * y)) := Int.mul_nonneg hc (sq_nonneg (x + 4 * y))
    have hexp : (x + 4 * y) * (x + 4 * y) = x * x + 8 * (x * y) + 16 * (y * y) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : x * (4 * y) = 4 * (x * y) := by ac_rfl
      have a2 : (4 * y) * x = 4 * (x * y) := by ac_rfl
      have a3 : (4 * y) * (4 * y) = 16 * (y * y) := by
        have : (4 * y) * (4 * y) = (4 * 4) * (y * y) := by ac_rfl
        rw [this]; rfl
      rw [a1, a2, a3]; omega
    rw [hexp, Int.mul_add, Int.mul_add] at hsq
    have h1 : c * (8 * (x * y)) = 8 * (x * y * c) := by ac_rfl
    have h2 : c * (16 * (y * y)) = 16 * c * (y * y) := by ac_rfl
    omega
  · rw [ite_eq_right hc]
    have hnc : 0 ≤ -c := by omega
    have hsq : 0 ≤ (-c) * ((x - 4 * y) * (x - 4 * y)) := Int.mul_nonneg hnc (sq_nonneg (x - 4 * y))
    have hexp : (x - 4 * y) * (x - 4 * y) = x * x - 8 * (x * y) + 16 * (y * y) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : x * (4 * y) = 4 * (x * y) := by ac_rfl
      have a2 : (4 * y) * x = 4 * (x * y) := by ac_rfl
      have a3 : (4 * y) * (4 * y) = 16 * (y * y) := by
        have : (4 * y) * (4 * y) = (4 * 4) * (y * y) := by ac_rfl
        rw [this]; rfl
      rw [a1, a2, a3]; omega
    rw [hexp, Int.mul_add, Int.mul_sub] at hsq
    have h1 : (-c) * (8 * (x * y)) = -(8 * (x * y * c)) := by
      have : (-c) * (8 * (x * y)) = -(c * (8 * (x * y))) := Int.neg_mul _ _
      rw [this]; congr 1; ac_rfl
    have h2 : (-c) * (16 * (y * y)) = 16 * (-c) * (y * y) := by ac_rfl
    omega

/-! ## Section 2: Exact `chiEval` Expansions on Sizes 5 and 6 & 455-Case 6-Set Classification -/

def wTake (inI inJ : Nat → Bool) (x : Nat) : Int :=
  if inI x && inJ x then 15 else 1

def wSkip (inI inJ : Nat → Bool) (x : Nat) : Int :=
  if inI x && inJ x then 1 else -1

private theorem chiEval_cons_cov (inI inJ : Nat → Bool) (f : List Nat → Int) (x : Nat) (xs : List Nat)
    (hx : inI x = true ∨ inJ x = true) :
    chiEval inI inJ f (x :: xs) =
      wTake inI inJ x * chiEval inI inJ (fun S => f (x :: S)) xs + wSkip inI inJ x * chiEval inI inJ f xs := by
  dsimp only [chiEval, wTake, wSkip]
  cases hi : inI x <;> cases hj : inJ x
  · rw [hi, hj] at hx; rcases hx with h | h <;> cases h
  · simp; omega
  · simp; omega
  · simp

theorem chiEval_len5 (inI inJ : Nat → Bool) (f : List Nat → Int) (u0 u1 u2 u3 u4 : Nat)
    (hf3 : ∀ S : List Nat, S.length ≤ 3 → f S = 0)
    (hcov : ∀ x ∈ [u0, u1, u2, u3, u4], inI x = true ∨ inJ x = true) :
    chiEval inI inJ f [u0, u1, u2, u3, u4] =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u2, u3, u4]
      + wSkip inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u1, u2, u3, u4]
      + wTake inI inJ u0 * wSkip inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u2, u3, u4]
      + wTake inI inJ u0 * wTake inI inJ u1 * wSkip inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u3, u4]
      + wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wSkip inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u2, u4]
      + wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wSkip inI inJ u4 * f [u0, u1, u2, u3] := by
  have c0 := hcov u0 (by simp); have c1 := hcov u1 (by simp); have c2 := hcov u2 (by simp)
  have c3 := hcov u3 (by simp); have c4 := hcov u4 (by simp)
  rw [chiEval_cons_cov _ _ _ _ _ c0]
  have hskip0 : chiEval inI inJ f [u1, u2, u3, u4] =
      wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u1, u2, u3, u4] := by
    rw [chiEval_len4 inI inJ f u1 u2 u3 u4 hf3 (fun x hx => hcov x (by simp [hx]))]; rfl
  rw [hskip0, chiEval_cons_cov _ _ _ _ _ c1]
  have hskip1 : chiEval inI inJ (fun S => f (u0 :: S)) [u2, u3, u4] =
      wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u2, u3, u4] := by
    have hz : ∀ g : List Nat → Int, (∀ S, S.length ≤ 2 → g S = 0) →
        ∀ xs : List Nat, xs.length ≤ 2 → chiEval inI inJ g xs = 0 :=
      fun g hg xs hxs => chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hg S (Nat.le_trans hS hxs))
    rw [chiEval_cons_cov _ _ _ _ _ c2,
        hz _ (fun S hS => hf3 (u0 :: S) (by simp only [List.length_cons]; omega)) [u3, u4] (by simp),
        Int.mul_zero, Int.add_zero]
    rw [chiEval_cons_cov _ _ _ _ _ c3,
        chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u2 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega)),
        Int.mul_zero, Int.add_zero]
    rw [chiEval_cons_cov _ _ _ _ _ c4]
    dsimp only [chiEval]
    rw [hf3 [u0, u2, u3] (by simp), Int.mul_zero, Int.add_zero]; ac_rfl
  rw [hskip1, chiEval_cons_cov _ _ _ _ _ c2]
  have hskip2 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u3, u4] =
      wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u3, u4] := by
    rw [chiEval_cons_cov _ _ _ _ _ c3]
    have hz3 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u4] = 0 :=
      chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u1 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega))
    rw [hz3, Int.mul_zero, Int.add_zero, chiEval_cons_cov _ _ _ _ _ c4]
    dsimp only [chiEval]
    rw [hf3 [u0, u1, u3] (by simp), Int.mul_zero, Int.add_zero]; ac_rfl
  rw [hskip2, chiEval_cons_cov _ _ _ _ _ c3]
  have hskip3 : chiEval inI inJ (fun S => f (u0 :: u1 :: u2 :: S)) [u4] =
      wTake inI inJ u4 * f [u0, u1, u2, u4] := by
    rw [chiEval_cons_cov _ _ _ _ _ c4]
    dsimp only [chiEval]
    rw [hf3 [u0, u1, u2] (by simp), Int.mul_zero, Int.add_zero]
  rw [hskip3, chiEval_cons_cov _ _ _ _ _ c4]
  dsimp only [chiEval]
  simp only [Int.mul_add]
  have e0 : wTake inI inJ u0 * (wTake inI inJ u1 * (wTake inI inJ u2 * (wTake inI inJ u3 * (wTake inI inJ u4 * f [u0, u1, u2, u3, u4])))) =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u2, u3, u4] := by ac_rfl
  have e1 : wSkip inI inJ u0 * (wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u1, u2, u3, u4]) =
      wSkip inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u1, u2, u3, u4] := by ac_rfl
  have e2 : wTake inI inJ u0 * (wSkip inI inJ u1 * (wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u2, u3, u4])) =
      wTake inI inJ u0 * wSkip inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u2, u3, u4] := by ac_rfl
  have e3 : wTake inI inJ u0 * (wTake inI inJ u1 * (wSkip inI inJ u2 * (wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u3, u4]))) =
      wTake inI inJ u0 * wTake inI inJ u1 * wSkip inI inJ u2 * wTake inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u3, u4] := by ac_rfl
  have e4 : wTake inI inJ u0 * (wTake inI inJ u1 * (wTake inI inJ u2 * (wSkip inI inJ u3 * (wTake inI inJ u4 * f [u0, u1, u2, u4])))) =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wSkip inI inJ u3 * wTake inI inJ u4 * f [u0, u1, u2, u4] := by ac_rfl
  have e5 : wTake inI inJ u0 * (wTake inI inJ u1 * (wTake inI inJ u2 * (wTake inI inJ u3 * (wSkip inI inJ u4 * f [u0, u1, u2, u3])))) =
      wTake inI inJ u0 * wTake inI inJ u1 * wTake inI inJ u2 * wTake inI inJ u3 * wSkip inI inJ u4 * f [u0, u1, u2, u3] := by ac_rfl
  rw [e0, e1, e2, e3, e4, e5]; omega

theorem chiEval_len6_disj (inI inJ : Nat → Bool) (f : List Nat → Int) (u0 u1 u2 u3 u4 u5 : Nat)
    (hf3 : ∀ S : List Nat, S.length ≤ 3 → f S = 0)
    (hsym : ∀ x ∈ [u0, u1, u2, u3, u4, u5], (inI x = true ∧ inJ x = false) ∨ (inI x = false ∧ inJ x = true)) :
    chiEval inI inJ f [u0, u1, u2, u3, u4, u5] =
      f [u0, u1, u2, u3, u4, u5]
      - (f [u1, u2, u3, u4, u5] + f [u0, u2, u3, u4, u5] + f [u0, u1, u3, u4, u5]
         + f [u0, u1, u2, u4, u5] + f [u0, u1, u2, u3, u5] + f [u0, u1, u2, u3, u4])
      + (f [u2, u3, u4, u5] + f [u1, u3, u4, u5] + f [u1, u2, u4, u5] + f [u1, u2, u3, u5] + f [u1, u2, u3, u4]
         + f [u0, u3, u4, u5] + f [u0, u2, u4, u5] + f [u0, u2, u3, u5] + f [u0, u2, u3, u4]
         + f [u0, u1, u4, u5] + f [u0, u1, u3, u5] + f [u0, u1, u3, u4]
         + f [u0, u1, u2, u5] + f [u0, u1, u2, u4] + f [u0, u1, u2, u3]) := by
  have hwt : ∀ x ∈ [u0, u1, u2, u3, u4, u5], wTake inI inJ x = 1 ∧ wSkip inI inJ x = -1 := by
    intro x hx; rcases hsym x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [wTake, wSkip, h1, h2]
  have hcov : ∀ x ∈ [u0, u1, u2, u3, u4, u5], inI x = true ∨ inJ x = true := by
    intro x hx; rcases hsym x hx with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  have w0 := hwt u0 (by simp); have w1 := hwt u1 (by simp); have w2 := hwt u2 (by simp)
  have w3 := hwt u3 (by simp); have w4 := hwt u4 (by simp); have w5 := hwt u5 (by simp)
  rw [chiEval_cons_cov _ _ _ _ _ (hcov u0 (by simp)), w0.1, w0.2]
  rw [chiEval_len5 inI inJ f u1 u2 u3 u4 u5 hf3 (fun x hx => hcov x (by simp [hx]))]
  rw [chiEval_cons_cov _ _ _ _ _ (hcov u1 (by simp)), w1.1, w1.2]
  have h_no1 : chiEval inI inJ (fun S => f (u0 :: S)) [u2, u3, u4, u5] =
      f [u0, u2, u3, u4, u5] - (f [u0, u3, u4, u5] + f [u0, u2, u4, u5] + f [u0, u2, u3, u5] + f [u0, u2, u3, u4]) := by
    rw [chiEval_cons_cov _ _ _ _ _ (hcov u2 (by simp)), w2.1, w2.2]
    have s_no2 : chiEval inI inJ (fun S => f (u0 :: S)) [u3, u4, u5] = f [u0, u3, u4, u5] := by
      have hz : ∀ g : List Nat → Int, (∀ S, S.length ≤ 2 → g S = 0) →
          ∀ xs : List Nat, xs.length ≤ 2 → chiEval inI inJ g xs = 0 :=
        fun g hg xs hxs => chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hg S (Nat.le_trans hS hxs))
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u3 (by simp)), w3.1, w3.2,
          hz _ (fun S hS => hf3 (u0 :: S) (by simp only [List.length_cons]; omega)) [u4, u5] (by simp)]
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2,
          chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u3 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega))]
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u3, u4] (by simp)]; omega
    rw [s_no2, chiEval_cons_cov _ _ _ _ _ (hcov u3 (by simp)), w3.1, w3.2]
    have s_no3 : chiEval inI inJ (fun S => f (u0 :: u2 :: S)) [u4, u5] = f [u0, u2, u4, u5] := by
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
      have hz4 : chiEval inI inJ (fun S => f (u0 :: u2 :: S)) [u5] = 0 :=
        chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u2 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega))
      rw [hz4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u2, u4] (by simp)]; omega
    rw [s_no3, chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
    have s_no4 : chiEval inI inJ (fun S => f (u0 :: u2 :: u3 :: S)) [u5] = f [u0, u2, u3, u5] := by
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u2, u3] (by simp)]; omega
    rw [s_no4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
    dsimp only [chiEval]; omega
  rw [h_no1, chiEval_cons_cov _ _ _ _ _ (hcov u2 (by simp)), w2.1, w2.2]
  have h_no2 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u3, u4, u5] =
      f [u0, u1, u3, u4, u5] - (f [u0, u1, u4, u5] + f [u0, u1, u3, u5] + f [u0, u1, u3, u4]) := by
    rw [chiEval_cons_cov _ _ _ _ _ (hcov u3 (by simp)), w3.1, w3.2]
    have s3 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u4, u5] = f [u0, u1, u4, u5] := by
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
      have hz4 : chiEval inI inJ (fun S => f (u0 :: u1 :: S)) [u5] = 0 :=
        chiEval_eq_zero_of_all_zero _ _ _ _ (fun S hS => hf3 (u0 :: u1 :: S) (by simp only [List.length_cons, List.length_nil] at hS ⊢; omega))
      rw [hz4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u1, u4] (by simp)]; omega
    rw [s3, chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
    have s4 : chiEval inI inJ (fun S => f (u0 :: u1 :: u3 :: S)) [u5] = f [u0, u1, u3, u5] := by
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u1, u3] (by simp)]; omega
    rw [s4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
    dsimp only [chiEval]; omega
  rw [h_no2, chiEval_cons_cov _ _ _ _ _ (hcov u3 (by simp)), w3.1, w3.2]
  have h_no3 : chiEval inI inJ (fun S => f (u0 :: u1 :: u2 :: S)) [u4, u5] =
      f [u0, u1, u2, u4, u5] - f [u0, u1, u2, u5] - f [u0, u1, u2, u4] := by
    rw [chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
    have s4 : chiEval inI inJ (fun S => f (u0 :: u1 :: u2 :: S)) [u5] = f [u0, u1, u2, u5] := by
      rw [chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
      dsimp only [chiEval]; rw [hf3 [u0, u1, u2] (by simp)]; omega
    rw [s4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
    dsimp only [chiEval]; omega
  rw [h_no3, chiEval_cons_cov _ _ _ _ _ (hcov u4 (by simp)), w4.1, w4.2]
  have h_no4 : chiEval inI inJ (fun S => f (u0 :: u1 :: u2 :: u3 :: S)) [u5] =
      f [u0, u1, u2, u3, u5] - f [u0, u1, u2, u3] := by
    rw [chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
    dsimp only [chiEval]; omega
  rw [h_no4, chiEval_cons_cov _ _ _ _ _ (hcov u5 (by simp)), w5.1, w5.2]
  dsimp only [chiEval]
  omega

theorem has4APList_len6 {u0 u1 u2 u3 u4 u5 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) (h45 : u4 < u5) :
    has4APList [u0, u1, u2, u3, u4, u5] =
      (has4APList [u1, u2, u3, u4, u5] || has4APList [u0, u2, u3, u4, u5] ||
       has4APList [u0, u1, u3, u4, u5] || has4APList [u0, u1, u2, u4, u5] ||
       has4APList [u0, u1, u2, u3, u5] || has4APList [u0, u1, u2, u3, u4]) := by
  have hiff : has4APList [u0, u1, u2, u3, u4, u5] = true ↔
      (has4APList [u1, u2, u3, u4, u5] = true ∨ has4APList [u0, u2, u3, u4, u5] = true ∨
       has4APList [u0, u1, u3, u4, u5] = true ∨ has4APList [u0, u1, u2, u4, u5] = true ∨
       has4APList [u0, u1, u2, u3, u5] = true ∨ has4APList [u0, u1, u2, u3, u4] = true) := by
    constructor
    · intro h
      obtain ⟨a, d, hd, m0, m1, m2, m3⟩ := has4APList_sound h
      have hmiss : ∀ x : Nat, x ∈ [u0, u1, u2, u3, u4, u5] →
          x ≠ a → x ≠ a + d → x ≠ a + 2 * d → x ≠ a + 3 * d →
          ∃ L ∈ [[u1,u2,u3,u4,u5], [u0,u2,u3,u4,u5], [u0,u1,u3,u4,u5],
                 [u0,u1,u2,u4,u5], [u0,u1,u2,u3,u5], [u0,u1,u2,u3,u4]],
            has4APList L = true := by
        intro x hx n0 n1 n2 n3
        have hkeep : ∀ L : List Nat,
            (∀ z, memNat z [u0, u1, u2, u3, u4, u5] = true → z ≠ x → memNat z L = true) →
            has4APList L = true := fun L hL =>
          (has4APList_iff L).mpr ⟨a, d, hd, hL a m0 n0.symm, hL (a + d) m1 n1.symm,
            hL (a + 2 * d) m2 n2.symm, hL (a + 3 * d) m3 n3.symm⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨[u1,u2,u3,u4,u5], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
        · exact ⟨[u0,u2,u3,u4,u5], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
        · exact ⟨[u0,u1,u3,u4,u5], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
        · exact ⟨[u0,u1,u2,u4,u5], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
        · exact ⟨[u0,u1,u2,u3,u5], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
        · exact ⟨[u0,u1,u2,u3,u4], by simp, hkeep _ (fun z hz hne => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega)⟩
      have hex : ∃ x ∈ [u0, u1, u2, u3, u4, u5], x ≠ a ∧ x ≠ a + d ∧ x ≠ a + 2 * d ∧ x ≠ a + 3 * d := by
        by_cases c0 : u0 ≠ a ∧ u0 ≠ a + d ∧ u0 ≠ a + 2 * d ∧ u0 ≠ a + 3 * d
        · exact ⟨u0, by simp, c0⟩
        by_cases c1 : u1 ≠ a ∧ u1 ≠ a + d ∧ u1 ≠ a + 2 * d ∧ u1 ≠ a + 3 * d
        · exact ⟨u1, by simp, c1⟩
        by_cases c2 : u2 ≠ a ∧ u2 ≠ a + d ∧ u2 ≠ a + 2 * d ∧ u2 ≠ a + 3 * d
        · exact ⟨u2, by simp, c2⟩
        by_cases c3 : u3 ≠ a ∧ u3 ≠ a + d ∧ u3 ≠ a + 2 * d ∧ u3 ≠ a + 3 * d
        · exact ⟨u3, by simp, c3⟩
        by_cases c4 : u4 ≠ a ∧ u4 ≠ a + d ∧ u4 ≠ a + 2 * d ∧ u4 ≠ a + 3 * d
        · exact ⟨u4, by simp, c4⟩
        by_cases c5 : u5 ≠ a ∧ u5 ≠ a + d ∧ u5 ≠ a + 2 * d ∧ u5 ≠ a + 3 * d
        · exact ⟨u5, by simp, c5⟩
        exfalso
        have hlt : ∀ u : Nat, ¬ (u ≠ a ∧ u ≠ a + d ∧ u ≠ a + 2 * d ∧ u ≠ a + 3 * d) →
            u = a ∨ u = a + d ∨ u = a + 2 * d ∨ u = a + 3 * d := by intro u hu; omega
        have p0 := hlt u0 c0; have p1 := hlt u1 c1; have p2 := hlt u2 c2
        have p3 := hlt u3 c3; have p4 := hlt u4 c4; have p5 := hlt u5 c5
        have b5 : u5 ≤ a + 3 * d := by rcases p5 with h | h | h | h <;> omega
        have g0 : a ≤ u0 := by rcases p0 with h | h | h | h <;> omega
        have g1 : a + d ≤ u1 := by rcases p1 with h | h | h | h <;> omega
        have g2 : a + 2 * d ≤ u2 := by rcases p2 with h | h | h | h <;> omega
        have g3 : a + 3 * d ≤ u3 := by rcases p3 with h | h | h | h <;> omega
        omega
      obtain ⟨x, hx, n0, n1, n2, n3⟩ := hex
      obtain ⟨L, hLmem, hL4⟩ := hmiss x hx n0 n1 n2 n3
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hLmem
      rcases hLmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hL4
      · exact Or.inr (Or.inl hL4)
      · exact Or.inr (Or.inr (Or.inl hL4))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hL4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hL4))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hL4))))
    · intro h
      have hmono : ∀ L : List Nat, (∀ z, memNat z L = true → memNat z [u0,u1,u2,u3,u4,u5] = true) →
          has4APList L = true → has4APList [u0,u1,u2,u3,u4,u5] = true := by
        intro L hsub hL
        obtain ⟨a, d, hd, m0, m1, m2, m3⟩ := has4APList_sound hL
        exact (has4APList_iff _).mpr ⟨a, d, hd, hsub _ m0, hsub _ m1, hsub _ m2, hsub _ m3⟩
      rcases h with h | h | h | h | h | h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
      · exact hmono _ (fun z hz => by simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz ⊢; omega) h
  cases hL : has4APList [u0,u1,u2,u3,u4,u5]
  · cases hR : (has4APList [u1, u2, u3, u4, u5] || has4APList [u0, u2, u3, u4, u5] ||
         has4APList [u0, u1, u3, u4, u5] || has4APList [u0, u1, u2, u4, u5] ||
         has4APList [u0, u1, u2, u3, u5] || has4APList [u0, u1, u2, u3, u4])
    · rfl
    · simp only [Bool.or_eq_true] at hR
      have hdisj : has4APList [u1, u2, u3, u4, u5] = true ∨ has4APList [u0, u2, u3, u4, u5] = true ∨
          has4APList [u0, u1, u3, u4, u5] = true ∨ has4APList [u0, u1, u2, u4, u5] = true ∨
          has4APList [u0, u1, u2, u3, u5] = true ∨ has4APList [u0, u1, u2, u3, u4] = true := by
        rcases hR with ((((h | h) | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      have ht := hiff.mpr hdisj; rw [hL] at ht; cases ht
  · have hdisj := hiff.mp hL
    rcases hdisj with h | h | h | h | h | h <;> simp [h]

private def pair6 : Fin 15 → Nat × Nat
  | ⟨0, _⟩  => (0, 1) | ⟨1, _⟩  => (0, 2) | ⟨2, _⟩  => (0, 3) | ⟨3, _⟩  => (0, 4) | ⟨4, _⟩  => (0, 5)
  | ⟨5, _⟩  => (1, 2) | ⟨6, _⟩  => (1, 3) | ⟨7, _⟩  => (1, 4) | ⟨8, _⟩  => (1, 5)
  | ⟨9, _⟩  => (2, 3) | ⟨10, _⟩ => (2, 4) | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4) | ⟨13, _⟩ => (3, 5) | ⟨14, _⟩ => (4, 5)

private def pairDisj (e1 e2 : Fin 15) : Bool :=
  let (a, b) := pair6 e1
  let (c, d) := pair6 e2
  a != c && a != d && b != c && b != d

private def hitVert (e : Fin 15) (k : Nat) : Bool :=
  let (a, b) := pair6 e
  a == k || b == k

private def s5OfList (es : List (Fin 15)) : Int :=
  (if es.any (fun e => hitVert e 0) then 1 else 0) +
  (if es.any (fun e => hitVert e 1) then 1 else 0) +
  (if es.any (fun e => hitVert e 2) then 1 else 0) +
  (if es.any (fun e => hitVert e 3) then 1 else 0) +
  (if es.any (fun e => hitVert e 4) then 1 else 0) +
  (if es.any (fun e => hitVert e 5) then 1 else 0)

private def isTriangle3 (e1 e2 e3 : Fin 15) : Bool :=
  s5OfList [e1, e2, e3] == 3

private theorem six_set_pair1_zero : ∀ e1 : Fin 15, s5OfList [e1] = 2 := by decide

private theorem six_set_pair2_dichotomy :
    ∀ e1 e2 : Fin 15, e1.val < e2.val →
      s5OfList [e1, e2] = 3 ∨ (s5OfList [e1, e2] = 4 ∧ pairDisj e1 e2 = true) := by decide

private theorem six_set_pair3_trichotomy :
    ∀ e1 e2 e3 : Fin 15, e1.val < e2.val → e2.val < e3.val →
      isTriangle3 e1 e2 e3 = true ∨
      s5OfList [e1, e2, e3] = 4 ∨
      ((s5OfList [e1, e2, e3] = 5 ∨ s5OfList [e1, e2, e3] = 6) ∧
       (pairDisj e1 e2 = true ∨ pairDisj e1 e3 = true ∨ pairDisj e2 e3 = true)) := by decide

private def get4Of6 (u0 u1 u2 u3 u4 u5 : Nat) (e : Fin 15) : Bool :=
  match e.val with
  | 0  => is4AP4 u2 u3 u4 u5 | 1  => is4AP4 u1 u3 u4 u5 | 2  => is4AP4 u1 u2 u4 u5
  | 3  => is4AP4 u1 u2 u3 u5 | 4  => is4AP4 u1 u2 u3 u4
  | 5  => is4AP4 u0 u3 u4 u5 | 6  => is4AP4 u0 u2 u4 u5 | 7  => is4AP4 u0 u2 u3 u5
  | 8  => is4AP4 u0 u2 u3 u4 | 9  => is4AP4 u0 u1 u4 u5 | 10 => is4AP4 u0 u1 u3 u5
  | 11 => is4AP4 u0 u1 u3 u4 | 12 => is4AP4 u0 u1 u2 u5 | 13 => is4AP4 u0 u1 u2 u4
  | _  => is4AP4 u0 u1 u2 u3

private def quadOf6 (u0 u1 u2 u3 u4 u5 : Nat) (e : Fin 15) : List Nat :=
  match e.val with
  | 0  => [u2, u3, u4, u5] | 1  => [u1, u3, u4, u5] | 2  => [u1, u2, u4, u5]
  | 3  => [u1, u2, u3, u5] | 4  => [u1, u2, u3, u4]
  | 5  => [u0, u3, u4, u5] | 6  => [u0, u2, u4, u5] | 7  => [u0, u2, u3, u5]
  | 8  => [u0, u2, u3, u4] | 9  => [u0, u1, u4, u5] | 10 => [u0, u1, u3, u5]
  | 11 => [u0, u1, u3, u4] | 12 => [u0, u1, u2, u5] | 13 => [u0, u1, u2, u4]
  | _  => [u0, u1, u2, u3]

private theorem no_triangle_4aps {u0 u1 u2 u3 u4 u5 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) (h45 : u4 < u5)
    (e1 e2 e3 : Fin 15) (h12e : e1.val < e2.val) (h23e : e2.val < e3.val)
    (htri : isTriangle3 e1 e2 e3 = true) :
    ¬ (get4Of6 u0 u1 u2 u3 u4 u5 e1 = true ∧
       get4Of6 u0 u1 u2 u3 u4 u5 e2 = true ∧
       get4Of6 u0 u1 u2 u3 u4 u5 e3 = true) := by
  have hno3 : ∀ x y z p q r : Nat, x < y → y < z → p < q → q < r →
      is4APTripleWith x y z p = true → is4APTripleWith x y z q = true → is4APTripleWith x y z r = true → False := by
    intro x y z p q r hxy hyz hpq hqr hp hq hr
    let M := r + 1
    have hle := sumRange_is4APTripleWith_le_2 (N := M) hxy hyz
    have hge : 3 ≤ sumRange M (fun i => bInt (is4APTripleWith x y z i = true)) := by
      have hlb : ∀ i, i < M →
          (if i = p then (1 : Int) else 0) + (if i = q then 1 else 0) + (if i = r then 1 else 0) ≤
          bInt (is4APTripleWith x y z i = true) := by
        intro i _
        by_cases e_p : i = p
        · subst e_p; rw [bInt_pos hp, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; omega
        · by_cases e_q : i = q
          · subst e_q; rw [bInt_pos hq, ite_eq_right e_p, ite_eq_left rfl, ite_eq_right (by omega)]; omega
          · by_cases e_r : i = r
            · subst e_r; rw [bInt_pos hr, ite_eq_right e_p, ite_eq_right e_q, ite_eq_left rfl]; omega
            · rw [ite_eq_right e_p, ite_eq_right e_q, ite_eq_right e_r]; have := bInt_nonneg (is4APTripleWith x y z i = true); omega
      have hs := sumRange_le hlb
      rw [sumRange_add_fn, sumRange_add_fn,
          sumRange_single (by omega : p < M), sumRange_single (by omega : q < M),
          sumRange_single (by omega : r < M)] at hs
      omega
    omega
  have h20 :
      (e1.val, e2.val, e3.val) ∈
        [(0,1,5), (0,2,6), (0,3,7), (0,4,8), (1,2,9), (1,3,10), (1,4,11), (2,3,12), (2,4,13), (3,4,14),
         (5,6,9), (5,7,10), (5,8,11), (6,7,12), (6,8,13), (7,8,14),
         (9,10,12), (9,11,13), (10,11,14), (12,13,14)] := by
    -- Lean 4.36.0 needs a larger instance-size budget to synthesize `Decidable` for this goal
    -- (three `Fin 15` quantifiers over membership in a 20-element `Nat × Nat × Nat` list).
    revert e1 e2 e3 h12e h23e htri; set_option synthInstance.maxSize 1024 in decide
  intro ⟨g1, g2, g3⟩
  have hmk : ∀ a b c d : Nat, a < b → b < c → c < d → is4AP4 a b c d = true →
      is4APTripleWith b c d a = true ∧ is4APTripleWith a c d b = true ∧
      is4APTripleWith a b d c = true ∧ is4APTripleWith a b c d = true := by
    intro a b c d hab hbc hcd h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [is4APTripleWith, hab, h4]
    · simp [is4APTripleWith, Nat.not_lt_of_gt hab, beq_false_of_ne (by omega : b ≠ a), hbc, h4]
    · simp [is4APTripleWith, Nat.not_lt_of_gt (Nat.lt_trans hab hbc), beq_false_of_ne (by omega : c ≠ a),
            Nat.not_lt_of_gt hbc, beq_false_of_ne (by omega : c ≠ b), hcd, h4]
    · simp [is4APTripleWith, Nat.not_lt_of_gt (Nat.lt_trans (Nat.lt_trans hab hbc) hcd),
            beq_false_of_ne (by omega : d ≠ a), Nat.not_lt_of_gt (Nat.lt_trans hbc hcd),
            beq_false_of_ne (by omega : d ≠ b), Nat.not_lt_of_gt hcd, beq_false_of_ne (by omega : d ≠ c), h4]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h20
  rcases h20 with
    ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ |
    ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ |
    ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ |
    ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩ | ⟨r1,r2,r3⟩
  all_goals simp only [get4Of6, r1] at g1; simp only [get4Of6, r2] at g2; simp only [get4Of6, r3] at g3
  · exact hno3 u3 u4 u5 u0 u1 u2 h34 h45 h01 h12 (hmk _ _ _ _ (by omega) h34 h45 g3).1 (hmk _ _ _ _ (by omega) h34 h45 g2).1 (hmk _ _ _ _ h23 h34 h45 g1).1
  · exact hno3 u2 u4 u5 u0 u1 u3 (by omega) h45 h01 (by omega) (hmk _ _ _ _ (by omega) (by omega) h45 g3).1 (hmk _ _ _ _ h12 (by omega) h45 g2).1 (hmk _ _ _ _ h23 h34 h45 g1).2.1
  · exact hno3 u2 u3 u5 u0 u1 u4 h23 (by omega) h01 (by omega) (hmk _ _ _ _ (by omega) h23 (by omega) g3).1 (hmk _ _ _ _ h12 h23 (by omega) g2).1 (hmk _ _ _ _ h23 h34 h45 g1).2.2.1
  · exact hno3 u2 u3 u4 u0 u1 u5 h23 h34 h01 (by omega) (hmk _ _ _ _ (by omega) h23 h34 g3).1 (hmk _ _ _ _ h12 h23 h34 g2).1 (hmk _ _ _ _ h23 h34 h45 g1).2.2.2
  · exact hno3 u1 u4 u5 u0 u2 u3 (by omega) h45 (by omega) h23 (hmk _ _ _ _ h01 (by omega) h45 g3).1 (hmk _ _ _ _ h12 (by omega) h45 g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.1
  · exact hno3 u1 u3 u5 u0 u2 u4 (by omega) (by omega) (by omega) (by omega) (hmk _ _ _ _ h01 (by omega) (by omega) g3).1 (hmk _ _ _ _ h12 h23 (by omega) g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.2.1
  · exact hno3 u1 u3 u4 u0 u2 u5 (by omega) h34 (by omega) (by omega) (hmk _ _ _ _ h01 (by omega) h34 g3).1 (hmk _ _ _ _ h12 h23 h34 g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.2.2
  · exact hno3 u1 u2 u5 u0 u3 u4 h12 (by omega) (by omega) h34 (hmk _ _ _ _ h01 h12 (by omega) g3).1 (hmk _ _ _ _ h12 h23 (by omega) g2).2.2.1 (hmk _ _ _ _ h12 (by omega) h45 g1).2.2.1
  · exact hno3 u1 u2 u4 u0 u3 u5 h12 (by omega) (by omega) (by omega) (hmk _ _ _ _ h01 h12 (by omega) g3).1 (hmk _ _ _ _ h12 h23 h34 g2).2.2.1 (hmk _ _ _ _ h12 (by omega) h45 g1).2.2.2
  · exact hno3 u1 u2 u3 u0 u4 u5 h12 h23 (by omega) h45 (hmk _ _ _ _ h01 h12 h23 g3).1 (hmk _ _ _ _ h12 h23 h34 g2).2.2.2 (hmk _ _ _ _ h12 h23 (by omega) g1).2.2.2
  · exact hno3 u0 u4 u5 u1 u2 u3 (by omega) h45 h12 h23 (hmk _ _ _ _ h01 (by omega) h45 g3).2.1 (hmk _ _ _ _ (by omega) (by omega) h45 g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.1
  · exact hno3 u0 u3 u5 u1 u2 u4 (by omega) (by omega) h12 (by omega) (hmk _ _ _ _ h01 (by omega) (by omega) g3).2.1 (hmk _ _ _ _ (by omega) h23 (by omega) g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.2.1
  · exact hno3 u0 u3 u4 u1 u2 u5 (by omega) h34 h12 (by omega) (hmk _ _ _ _ h01 (by omega) h34 g3).2.1 (hmk _ _ _ _ (by omega) h23 h34 g2).2.1 (hmk _ _ _ _ (by omega) h34 h45 g1).2.2.2
  · exact hno3 u0 u2 u5 u1 u3 u4 (by omega) (by omega) (by omega) h34 (hmk _ _ _ _ h01 h12 (by omega) g3).2.1 (hmk _ _ _ _ (by omega) h23 (by omega) g2).2.2.1 (hmk _ _ _ _ (by omega) (by omega) h45 g1).2.2.1
  · exact hno3 u0 u2 u4 u1 u3 u5 (by omega) (by omega) (by omega) (by omega) (hmk _ _ _ _ h01 h12 (by omega) g3).2.1 (hmk _ _ _ _ (by omega) h23 h34 g2).2.2.1 (hmk _ _ _ _ (by omega) (by omega) h45 g1).2.2.2
  · exact hno3 u0 u2 u3 u1 u4 u5 (by omega) h23 (by omega) h45 (hmk _ _ _ _ h01 h12 h23 g3).2.1 (hmk _ _ _ _ (by omega) h23 h34 g2).2.2.2 (hmk _ _ _ _ (by omega) h23 (by omega) g1).2.2.2
  · exact hno3 u0 u1 u5 u2 u3 u4 h01 (by omega) h23 h34 (hmk _ _ _ _ h01 h12 (by omega) g3).2.2.1 (hmk _ _ _ _ h01 (by omega) (by omega) g2).2.2.1 (hmk _ _ _ _ h01 (by omega) h45 g1).2.2.1
  · exact hno3 u0 u1 u4 u2 u3 u5 h01 (by omega) h23 (by omega) (hmk _ _ _ _ h01 h12 (by omega) g3).2.2.1 (hmk _ _ _ _ h01 (by omega) h34 g2).2.2.1 (hmk _ _ _ _ h01 (by omega) h45 g1).2.2.2
  · exact hno3 u0 u1 u3 u2 u4 u5 h01 (by omega) (by omega) h45 (hmk _ _ _ _ h01 h12 h23 g3).2.2.1 (hmk _ _ _ _ h01 (by omega) h34 g2).2.2.2 (hmk _ _ _ _ h01 (by omega) (by omega) g1).2.2.2
  · exact hno3 u0 u1 u2 u3 u4 u5 h01 h12 h34 h45 (hmk _ _ _ _ h01 h12 h23 g3).2.2.2 (hmk _ _ _ _ h01 h12 (by omega) g2).2.2.2 (hmk _ _ _ _ h01 h12 (by omega) g1).2.2.2

/-- Exact 6-set two-4-AP cover predicate. -/
def hasTwo4APCover (U : List Nat) : Prop :=
  ∃ t1 d1 t2 d2 : Nat, 0 < d1 ∧ 0 < d2 ∧
    (∀ z, memNat z [t1, t1 + d1, t1 + 2 * d1, t1 + 3 * d1] = true → memNat z U = true) ∧
    (∀ z, memNat z [t2, t2 + d2, t2 + 2 * d2, t2 + 3 * d2] = true → memNat z U = true) ∧
    (∀ z, memNat z U = true →
      memNat z [t1, t1 + d1, t1 + 2 * d1, t1 + 3 * d1] = true ∨
      memNat z [t2, t2 + d2, t2 + 2 * d2, t2 + 3 * d2] = true)

private theorem pairDisj_covIdx : ∀ (e1 e2 : Fin 15), pairDisj e1 e2 = true →
    ∀ k : Fin 6, hitVert e1 k.val = false ∨ hitVert e2 k.val = false := by decide

private theorem pairDisj_gives_cover {u0 u1 u2 u3 u4 u5 : Nat}
    (h01 : u0 < u1) (h12 : u1 < u2) (h23 : u2 < u3) (h34 : u3 < u4) (h45 : u4 < u5)
    (e1 e2 : Fin 15) (hd : pairDisj e1 e2 = true)
    (g1 : get4Of6 u0 u1 u2 u3 u4 u5 e1 = true)
    (g2 : get4Of6 u0 u1 u2 u3 u4 u5 e2 = true) :
    hasTwo4APCover [u0, u1, u2, u3, u4, u5] := by
  have hquad : ∀ e : Fin 15, get4Of6 u0 u1 u2 u3 u4 u5 e = true →
      ∃ t d : Nat, 0 < d ∧ quadOf6 u0 u1 u2 u3 u4 u5 e = [t, t + d, t + 2 * d, t + 3 * d] := by
    intro ⟨v, hv⟩ hg
    have h4 : ∀ a b c d : Nat, a < b → b < c → c < d → is4AP4 a b c d = true →
        ∃ t s : Nat, 0 < s ∧ [a, b, c, d] = [t, t + s, t + 2 * s, t + 3 * s] := by
      intro a b c d hab hbc hcd h
      unfold is4AP4 at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      refine ⟨a, b - a, by omega, ?_⟩
      have hb : b = a + (b - a) := by omega
      have hc : c = a + 2 * (b - a) := by omega
      have hd' : d = a + 3 * (b - a) := by omega
      rw [← hb, ← hc, ← hd']
    unfold get4Of6 at hg; unfold quadOf6; dsimp only at hg ⊢
    match v, hv with
    | 0, _  => exact h4 u2 u3 u4 u5 h23 h34 h45 hg
    | 1, _  => exact h4 u1 u3 u4 u5 (by omega) h34 h45 hg
    | 2, _  => exact h4 u1 u2 u4 u5 h12 (by omega) h45 hg
    | 3, _  => exact h4 u1 u2 u3 u5 h12 h23 (by omega) hg
    | 4, _  => exact h4 u1 u2 u3 u4 h12 h23 h34 hg
    | 5, _  => exact h4 u0 u3 u4 u5 (by omega) h34 h45 hg
    | 6, _  => exact h4 u0 u2 u4 u5 (by omega) (by omega) h45 hg
    | 7, _  => exact h4 u0 u2 u3 u5 (by omega) h23 (by omega) hg
    | 8, _  => exact h4 u0 u2 u3 u4 (by omega) h23 h34 hg
    | 9, _  => exact h4 u0 u1 u4 u5 h01 (by omega) h45 hg
    | 10, _ => exact h4 u0 u1 u3 u5 h01 (by omega) (by omega) hg
    | 11, _ => exact h4 u0 u1 u3 u4 h01 (by omega) h34 hg
    | 12, _ => exact h4 u0 u1 u2 u5 h01 h12 (by omega) hg
    | 13, _ => exact h4 u0 u1 u2 u4 h01 h12 (by omega) hg
    | 14, _ => exact h4 u0 u1 u2 u3 h01 h12 h23 hg
  obtain ⟨t1, d1, hd1, hq1⟩ := hquad e1 g1
  obtain ⟨t2, d2, hd2, hq2⟩ := hquad e2 g2
  refine ⟨t1, d1, t2, d2, hd1, hd2, ?_, ?_, ?_⟩
  · intro z hz; rw [← hq1] at hz
    have hsub : ∀ e : Fin 15, memNat z (quadOf6 u0 u1 u2 u3 u4 u5 e) = true → memNat z [u0,u1,u2,u3,u4,u5] = true := by
      intro ⟨v, hv⟩ hm
      unfold quadOf6 at hm; dsimp only at hm
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ =>
        simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm ⊢; omega
    exact hsub e1 hz
  · intro z hz; rw [← hq2] at hz
    have hsub : ∀ e : Fin 15, memNat z (quadOf6 u0 u1 u2 u3 u4 u5 e) = true → memNat z [u0,u1,u2,u3,u4,u5] = true := by
      intro ⟨v, hv⟩ hm
      unfold quadOf6 at hm; dsimp only at hm
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ =>
        simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm ⊢; omega
    exact hsub e2 hz
  · intro z hz; rw [← hq1, ← hq2]
    have hcovIdx := pairDisj_covIdx e1 e2 hd
    have hmem_idx : ∀ (e : Fin 15) (k : Fin 6), hitVert e k.val = false →
        let uk := match k.val with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4 | _ => u5
        memNat uk (quadOf6 u0 u1 u2 u3 u4 u5 e) = true := by
      intro ⟨v, hv⟩ ⟨k, hk⟩ hnh
      dsimp only; unfold quadOf6; dsimp only
      match v, hv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ =>
        match k, hk with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
          first | (simp [memNat]; done) | (simp [hitVert, pair6] at hnh)
    simp only [memNat, Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hcovIdx ⟨0, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨0, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨0, by omega⟩ h)
    · rcases hcovIdx ⟨1, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨1, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨1, by omega⟩ h)
    · rcases hcovIdx ⟨2, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨2, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨2, by omega⟩ h)
    · rcases hcovIdx ⟨3, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨3, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨3, by omega⟩ h)
    · rcases hcovIdx ⟨4, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨4, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨4, by omega⟩ h)
    · rcases hcovIdx ⟨5, by omega⟩ with h | h
      · exact Or.inl (by simpa using hmem_idx e1 ⟨5, by omega⟩ h)
      · exact Or.inr (by simpa using hmem_idx e2 ⟨5, by omega⟩ h)

private theorem length_filter_eq_foldr {α : Type} (p : α → Bool) (L : List α) :
    ((L.filter p).length : Int) = L.foldr (fun x acc => (if p x then (1 : Int) else 0) + acc) 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.foldr_cons]
    cases hp : p x <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons, ih] <;> omega

private theorem any_filter_eq {α : Type} (p q : α → Bool) (L : List α) :
    (L.filter p).any q = L.any (fun x => p x && q x) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.any_cons]
    cases hp : p x <;> simp [ih]

private def finSorted : List (Fin 15) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.val < b.val ∧ finSorted (b :: rest)

private theorem finSorted_filter (p : Fin 15 → Bool) {L : List (Fin 15)} (hs : finSorted L) :
    finSorted (L.filter p) := by
  have hlt : ∀ {a b : Fin 15} {xs : List (Fin 15)}, finSorted (a :: xs) → b ∈ xs → a.val < b.val := by
    intro a b xs
    induction xs generalizing a with
    | nil => intro _ hb; cases hb
    | cons c cs ih =>
      intro ⟨hac, hcs⟩ hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact hac
      · exact Nat.lt_trans hac (ih hcs hb')
  induction L with
  | nil => trivial
  | cons x xs ih =>
    have hst : finSorted xs := by cases xs with | nil => trivial | cons _ _ => exact hs.2
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih hst
    | true =>
      cases hf : xs.filter p with
      | nil => trivial
      | cons y ys =>
        refine ⟨?_, by rw [← hf]; exact ih hst⟩
        have hy : y ∈ xs.filter p := by rw [hf]; exact List.mem_cons_self ..
        exact hlt hs (List.mem_filter.mp hy).1

private def all15Fin : List (Fin 15) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
   ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩, ⟨9, by decide⟩,
   ⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨14, by decide⟩]

private theorem finSorted_all15Fin : finSorted all15Fin := by simp [all15Fin, finSorted]; decide

theorem deltaW_len6_4ap_bound {N : Nat} {a b c x y z : Nat}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hlen6 : (unionRow3 (.three a b c) (.three x y z)).length = 6)
    (h4 : has4APList (unionRow3 (.three a b c) (.three x y z)) = true) :
    absInt (deltaW N (.three a b c) (.three x y z)) ≤ 16 ∧
    (deltaW N (.three a b c) (.three x y z) ≠ 0 → hasTwo4APCover (unionRow3 (.three a b c) (.three x y z))) := by
  have hUss : StrictlySorted (unionRow3 (.three a b c) (.three x y z)) :=
    strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
  have hdisj := disjoint_of_length_unionSorted
    (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
    (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)
    hlen6
  match hU : unionRow3 (.three a b c) (.three x y z) with
  | [u0, u1, u2, u3, u4, u5] =>
    rw [hU] at hUss h4
    obtain ⟨h01, h12, h23, h34, h45, _⟩ := hUss
    have hsym : ∀ w ∈ [u0, u1, u2, u3, u4, u5],
        ((Row3.three a b c).mem w = true ∧ (Row3.three x y z).mem w = false) ∨
        ((Row3.three a b c).mem w = false ∧ (Row3.three x y z).mem w = true) := by
      intro w hw
      have hmemU : memNat w (unionRow3 (.three a b c) (.three x y z)) = true := by
        rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [memNat]
      unfold unionRow3 at hmemU
      rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hmemU
      cases h1 : (Row3.three a b c).mem w with
      | true =>
        left; refine ⟨rfl, ?_⟩
        rw [← memNat_row3_toList] at h1 ⊢; exact hdisj w h1
      | false =>
        right; refine ⟨rfl, ?_⟩
        rcases hmemU with h | h
        · rw [h1] at h; cases h
        · exact h
    have hdw : deltaW N (.three a b c) (.three x y z) =
        chiEval (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) (fPert N) [u0, u1, u2, u3, u4, u5] := by
      unfold deltaW; rw [hU]
    rw [hdw, chiEval_len6_disj _ _ _ u0 u1 u2 u3 u4 u5 (fun _ hS => fPert_len_le_3 N hS) hsym]
    have hf6 : fPert N [u0, u1, u2, u3, u4, u5] = -8 := by simp [fPert, h4]
    have hf5 : ∀ S : List Nat, S.length = 5 → fPert N S = if has4APList S then -8 else 0 := by
      intro S hS; unfold fPert; rw [hS]; simp
    have hf4 : ∀ S : List Nat, S.length = 4 → fPert N S = if has4APList S then -8 else 0 := by
      intro S hS; unfold fPert; rw [hS]; simp
    rw [hf6,
        hf5 [u1,u2,u3,u4,u5] rfl, hf5 [u0,u2,u3,u4,u5] rfl, hf5 [u0,u1,u3,u4,u5] rfl,
        hf5 [u0,u1,u2,u4,u5] rfl, hf5 [u0,u1,u2,u3,u5] rfl, hf5 [u0,u1,u2,u3,u4] rfl,
        hf4 [u2,u3,u4,u5] rfl, hf4 [u1,u3,u4,u5] rfl, hf4 [u1,u2,u4,u5] rfl, hf4 [u1,u2,u3,u5] rfl, hf4 [u1,u2,u3,u4] rfl,
        hf4 [u0,u3,u4,u5] rfl, hf4 [u0,u2,u4,u5] rfl, hf4 [u0,u2,u3,u5] rfl, hf4 [u0,u2,u3,u4] rfl,
        hf4 [u0,u1,u4,u5] rfl, hf4 [u0,u1,u3,u5] rfl, hf4 [u0,u1,u3,u4] rfl,
        hf4 [u0,u1,u2,u5] rfl, hf4 [u0,u1,u2,u4] rfl, hf4 [u0,u1,u2,u3] rfl]
    rw [has4APList_len5 h12 h23 h34 h45, has4APList_len5 (by omega) h23 h34 h45,
        has4APList_len5 h01 (by omega) h34 h45, has4APList_len5 h01 h12 (by omega) h45,
        has4APList_len5 h01 h12 h23 (by omega), has4APList_len5 h01 h12 h23 h34,
        has4APList_len4 h23 h34 h45, has4APList_len4 (by omega) h34 h45, has4APList_len4 h12 (by omega) h45,
        has4APList_len4 h12 h23 (by omega), has4APList_len4 h12 h23 h34,
        has4APList_len4 (by omega) h34 h45, has4APList_len4 (by omega) (by omega) h45,
        has4APList_len4 (by omega) h23 (by omega), has4APList_len4 (by omega) h23 h34,
        has4APList_len4 h01 (by omega) h45, has4APList_len4 h01 (by omega) (by omega),
        has4APList_len4 h01 (by omega) h34, has4APList_len4 h01 h12 (by omega),
        has4APList_len4 h01 h12 (by omega), has4APList_len4 h01 h12 h23]
    let g := get4Of6 u0 u1 u2 u3 u4 u5
    let active := all15Fin.filter g
    have hsort : finSorted active := finSorted_filter g finSorted_all15Fin
    have hlen_eq : (active.length : Int) =
        (if is4AP4 u2 u3 u4 u5 then 1 else 0) + (if is4AP4 u1 u3 u4 u5 then 1 else 0) +
        (if is4AP4 u1 u2 u4 u5 then 1 else 0) + (if is4AP4 u1 u2 u3 u5 then 1 else 0) +
        (if is4AP4 u1 u2 u3 u4 then 1 else 0) + (if is4AP4 u0 u3 u4 u5 then 1 else 0) +
        (if is4AP4 u0 u2 u4 u5 then 1 else 0) + (if is4AP4 u0 u2 u3 u5 then 1 else 0) +
        (if is4AP4 u0 u2 u3 u4 then 1 else 0) + (if is4AP4 u0 u1 u4 u5 then 1 else 0) +
        (if is4AP4 u0 u1 u3 u5 then 1 else 0) + (if is4AP4 u0 u1 u3 u4 then 1 else 0) +
        (if is4AP4 u0 u1 u2 u5 then 1 else 0) + (if is4AP4 u0 u1 u2 u4 then 1 else 0) +
        (if is4AP4 u0 u1 u2 u3 then 1 else 0) := by
      have hf := length_filter_eq_foldr g all15Fin
      change (active.length : Int) = all15Fin.foldr (fun x acc => (if g x = true then (1 : Int) else 0) + acc) 0 at hf
      simp only [all15Fin, List.foldr, g, get4Of6, Int.add_zero] at hf
      rw [hf]; omega
    have hcnt_le : active.length ≤ 3 := by
      have h6b := six_set_4ap_count_le_3 h01 h12 h23 h34 h45
      dsimp only at h6b
      omega
    have h5_0 : active.any (fun e => hitVert e 0) =
        (is4AP4 u2 u3 u4 u5 || is4AP4 u1 u3 u4 u5 || is4AP4 u1 u2 u4 u5 || is4AP4 u1 u2 u3 u5 || is4AP4 u1 u2 u3 u4) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    have h5_1 : active.any (fun e => hitVert e 1) =
        (is4AP4 u2 u3 u4 u5 || is4AP4 u0 u3 u4 u5 || is4AP4 u0 u2 u4 u5 || is4AP4 u0 u2 u3 u5 || is4AP4 u0 u2 u3 u4) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    have h5_2 : active.any (fun e => hitVert e 2) =
        (is4AP4 u1 u3 u4 u5 || is4AP4 u0 u3 u4 u5 || is4AP4 u0 u1 u4 u5 || is4AP4 u0 u1 u3 u5 || is4AP4 u0 u1 u3 u4) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    have h5_3 : active.any (fun e => hitVert e 3) =
        (is4AP4 u1 u2 u4 u5 || is4AP4 u0 u2 u4 u5 || is4AP4 u0 u1 u4 u5 || is4AP4 u0 u1 u2 u5 || is4AP4 u0 u1 u2 u4) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    have h5_4 : active.any (fun e => hitVert e 4) =
        (is4AP4 u1 u2 u3 u5 || is4AP4 u0 u2 u3 u5 || is4AP4 u0 u1 u3 u5 || is4AP4 u0 u1 u2 u5 || is4AP4 u0 u1 u2 u3) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    have h5_5 : active.any (fun e => hitVert e 5) =
        (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) := by
      dsimp only [active]; rw [any_filter_eq]; dsimp only [all15Fin, List.any, hitVert, pair6, g, get4Of6]
      simp [Bool.or_assoc]
    -- Rewrite the 22-term expression cleanly as `-8 * (1 - s5OfList active + active.length)`!
    have hite8 : ∀ b : Bool, (if b = true then (-8 : Int) else 0) = -8 * (if b = true then 1 else 0) := by
      intro b; cases b <;> rfl
    have hformula :
        -8 - ((if (is4AP4 u2 u3 u4 u5 || is4AP4 u1 u3 u4 u5 || is4AP4 u1 u2 u4 u5 || is4AP4 u1 u2 u3 u5 || is4AP4 u1 u2 u3 u4) = true then (-8 : Int) else 0)
            + (if (is4AP4 u2 u3 u4 u5 || is4AP4 u0 u3 u4 u5 || is4AP4 u0 u2 u4 u5 || is4AP4 u0 u2 u3 u5 || is4AP4 u0 u2 u3 u4) = true then -8 else 0)
            + (if (is4AP4 u1 u3 u4 u5 || is4AP4 u0 u3 u4 u5 || is4AP4 u0 u1 u4 u5 || is4AP4 u0 u1 u3 u5 || is4AP4 u0 u1 u3 u4) = true then -8 else 0)
            + (if (is4AP4 u1 u2 u4 u5 || is4AP4 u0 u2 u4 u5 || is4AP4 u0 u1 u4 u5 || is4AP4 u0 u1 u2 u5 || is4AP4 u0 u1 u2 u4) = true then -8 else 0)
            + (if (is4AP4 u1 u2 u3 u5 || is4AP4 u0 u2 u3 u5 || is4AP4 u0 u1 u3 u5 || is4AP4 u0 u1 u2 u5 || is4AP4 u0 u1 u2 u3) = true then -8 else 0)
            + (if (is4AP4 u1 u2 u3 u4 || is4AP4 u0 u2 u3 u4 || is4AP4 u0 u1 u3 u4 || is4AP4 u0 u1 u2 u4 || is4AP4 u0 u1 u2 u3) = true then -8 else 0))
        + ((if is4AP4 u2 u3 u4 u5 = true then -8 else 0) + (if is4AP4 u1 u3 u4 u5 = true then -8 else 0)
           + (if is4AP4 u1 u2 u4 u5 = true then -8 else 0) + (if is4AP4 u1 u2 u3 u5 = true then -8 else 0)
           + (if is4AP4 u1 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u3 u4 u5 = true then -8 else 0)
           + (if is4AP4 u0 u2 u4 u5 = true then -8 else 0) + (if is4AP4 u0 u2 u3 u5 = true then -8 else 0)
           + (if is4AP4 u0 u2 u3 u4 = true then -8 else 0) + (if is4AP4 u0 u1 u4 u5 = true then -8 else 0)
           + (if is4AP4 u0 u1 u3 u5 = true then -8 else 0) + (if is4AP4 u0 u1 u3 u4 = true then -8 else 0)
           + (if is4AP4 u0 u1 u2 u5 = true then -8 else 0) + (if is4AP4 u0 u1 u2 u4 = true then -8 else 0)
           + (if is4AP4 u0 u1 u2 u3 = true then -8 else 0)) =
        -8 * (1 - s5OfList active + (active.length : Int)) := by
      rw [← h5_0, ← h5_1, ← h5_2, ← h5_3, ← h5_4, ← h5_5]
      simp only [hite8]
      unfold s5OfList; rw [hlen_eq]; omega
    rw [hformula]
    have hmem_g : ∀ e ∈ active, g e = true := fun e he => (List.mem_filter.mp he).2
    -- Match on `active` (length 0, 1, 2, or 3)!
    match hact : active with
    | [] =>
      -- Impossible because `has4APList [u0..u5] = true` forces `active` nonempty!
      exfalso
      rw [has4APList_len6 h01 h12 h23 h34 h45,
          has4APList_len5 h12 h23 h34 h45, has4APList_len5 (by omega) h23 h34 h45,
          has4APList_len5 h01 (by omega) h34 h45, has4APList_len5 h01 h12 (by omega) h45,
          has4APList_len5 h01 h12 h23 (by omega), has4APList_len5 h01 h12 h23 h34,
          ← h5_0, ← h5_1, ← h5_2, ← h5_3, ← h5_4, ← h5_5] at h4
      simp at h4
    | [e1] =>
      rw [six_set_pair1_zero e1]
      simp [absInt]
    | [e1, e2] =>
      have h12e : e1.val < e2.val := hsort.1
      have hg1 : g e1 = true := hmem_g e1 (by simp)
      have hg2 : g e2 = true := hmem_g e2 (by simp)
      rcases six_set_pair2_dichotomy e1 e2 h12e with h3 | ⟨h4s, hpd⟩
      · rw [h3]; simp [absInt]
      · rw [h4s]
        refine ⟨by simp [absInt], fun _ => pairDisj_gives_cover h01 h12 h23 h34 h45 e1 e2 hpd hg1 hg2⟩
    | [e1, e2, e3] =>
      have h12e : e1.val < e2.val := hsort.1
      have h23e : e2.val < e3.val := hsort.2.1
      have hg1 : g e1 = true := hmem_g e1 (by simp)
      have hg2 : g e2 = true := hmem_g e2 (by simp)
      have hg3 : g e3 = true := hmem_g e3 (by simp)
      rcases six_set_pair3_trichotomy e1 e2 e3 h12e h23e with htri | h4s | ⟨h56, hpd⟩
      · exact absurd ⟨hg1, hg2, hg3⟩ (no_triangle_4aps h01 h12 h23 h34 h45 e1 e2 e3 h12e h23e htri)
      · rw [h4s]; simp [absInt]
      · refine ⟨?_, fun _ => ?_⟩
        · rcases h56 with h5 | h6
          · rw [h5]; simp [absInt]
          · rw [h6]; simp [absInt]
        · rcases hpd with h | h | h
          · exact pairDisj_gives_cover h01 h12 h23 h34 h45 e1 e2 h hg1 hg2
          · exact pairDisj_gives_cover h01 h12 h23 h34 h45 e1 e3 h hg1 hg3
          · exact pairDisj_gives_cover h01 h12 h23 h34 h45 e2 e3 h hg2 hg3
    | _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_cons] at hcnt_le; omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hU] at hlen6; simp at hlen6

/-- Exact evaluation on a 4-AP-free 6-set: `deltaW N T1 T2 = c6Count N (unionRow3 T1 T2)` identically! -/
theorem deltaW_len6_no4ap_eq_c6 {N : Nat} {a b c x y z : Nat}
    (hab : a < b) (hbc : b < c) (hxy : x < y) (hyz : y < z)
    (hlen6 : (unionRow3 (.three a b c) (.three x y z)).length = 6)
    (hno4 : has4APList (unionRow3 (.three a b c) (.three x y z)) = false) :
    deltaW N (.three a b c) (.three x y z) = c6Count N (unionRow3 (.three a b c) (.three x y z)) := by
  have hUss : StrictlySorted (unionRow3 (.three a b c) (.three x y z)) :=
    strictlySorted_unionSorted ⟨hxy, hyz, trivial⟩
  have hdisj := disjoint_of_length_unionSorted
    (show StrictlySorted [a, b, c] from ⟨hab, hbc, trivial⟩)
    (show StrictlySorted [x, y, z] from ⟨hxy, hyz, trivial⟩)
    hlen6
  match hU : unionRow3 (.three a b c) (.three x y z) with
  | [u0, u1, u2, u3, u4, u5] =>
    rw [hU] at hUss hno4
    obtain ⟨h01, h12, h23, h34, h45, _⟩ := hUss
    have hsym : ∀ w ∈ [u0, u1, u2, u3, u4, u5],
        ((Row3.three a b c).mem w = true ∧ (Row3.three x y z).mem w = false) ∨
        ((Row3.three a b c).mem w = false ∧ (Row3.three x y z).mem w = true) := by
      intro w hw
      have hmemU : memNat w (unionRow3 (.three a b c) (.three x y z)) = true := by
        rw [hU]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [memNat]
      unfold unionRow3 at hmemU
      rw [memNat_unionSorted, memNat_row3_toList, memNat_row3_toList, Bool.or_eq_true] at hmemU
      cases h1 : (Row3.three a b c).mem w with
      | true => left; exact ⟨rfl, by rw [← memNat_row3_toList] at h1 ⊢; exact hdisj w h1⟩
      | false =>
        right; refine ⟨rfl, ?_⟩
        rcases hmemU with h | h
        · rw [h1] at h; cases h
        · exact h
    have hdw : deltaW N (.three a b c) (.three x y z) =
        chiEval (fun w => (Row3.three a b c).mem w) (fun w => (Row3.three x y z).mem w) (fPert N) [u0, u1, u2, u3, u4, u5] := by
      unfold deltaW; rw [hU]
    rw [hdw, chiEval_len6_disj _ _ _ u0 u1 u2 u3 u4 u5 (fun _ hS => fPert_len_le_3 N hS) hsym]
    -- Every proper sublist of [u0..u5] has has4APList = false and length < 6, so fPert N = 0!
    have hsub0 : ∀ S : List Nat, S.length ≤ 5 →
        (∀ w, memNat w S = true → memNat w [u0, u1, u2, u3, u4, u5] = true) → fPert N S = 0 := by
      intro S hlen hsub
      have hS4 : has4APList S = false := by
        cases h : has4APList S with
        | false => rfl
        | true =>
          obtain ⟨s0, d, hd, m0, m1, m2, m3⟩ := has4APList_sound h
          have ht : has4APList [u0, u1, u2, u3, u4, u5] = true :=
            (has4APList_iff _).mpr ⟨s0, d, hd, hsub _ m0, hsub _ m1, hsub _ m2, hsub _ m3⟩
          rw [ht] at hno4; cases hno4
      unfold fPert; rw [hS4]
      have h6 : (S.length == 6) = false := by
        cases h : (S.length == 6) with | false => rfl | true => have := eq_of_beq h; omega
      simp [h6]
    have hsubm : ∀ (L : List Nat), L.length ≤ 5 →
        (∀ w ∈ L, w ∈ [u0, u1, u2, u3, u4, u5]) → fPert N L = 0 := by
      intro L hlen hmem
      apply hsub0 L hlen
      intro w hw
      have h1 : ∀ M : List Nat, memNat w M = true ↔ w ∈ M := by
        intro M; induction M with
        | nil => simp [memNat]
        | cons h t ih => simp [memNat, ih]
      exact (h1 _).mpr (hmem w ((h1 L).mp hw))
    have hf6 : fPert N [u0, u1, u2, u3, u4, u5] = c6Count N [u0, u1, u2, u3, u4, u5] := by
      simp [fPert, hno4]
    rw [hf6,
        hsubm [u1,u2,u3,u4,u5] (by simp) (by simp), hsubm [u0,u2,u3,u4,u5] (by simp) (by simp),
        hsubm [u0,u1,u3,u4,u5] (by simp) (by simp), hsubm [u0,u1,u2,u4,u5] (by simp) (by simp),
        hsubm [u0,u1,u2,u3,u5] (by simp) (by simp), hsubm [u0,u1,u2,u3,u4] (by simp) (by simp),
        hsubm [u2,u3,u4,u5] (by simp) (by simp), hsubm [u1,u3,u4,u5] (by simp) (by simp),
        hsubm [u1,u2,u4,u5] (by simp) (by simp), hsubm [u1,u2,u3,u5] (by simp) (by simp),
        hsubm [u1,u2,u3,u4] (by simp) (by simp), hsubm [u0,u3,u4,u5] (by simp) (by simp),
        hsubm [u0,u2,u4,u5] (by simp) (by simp), hsubm [u0,u2,u3,u5] (by simp) (by simp),
        hsubm [u0,u2,u3,u4] (by simp) (by simp), hsubm [u0,u1,u4,u5] (by simp) (by simp),
        hsubm [u0,u1,u3,u5] (by simp) (by simp), hsubm [u0,u1,u3,u4] (by simp) (by simp),
        hsubm [u0,u1,u2,u5] (by simp) (by simp), hsubm [u0,u1,u2,u4] (by simp) (by simp),
        hsubm [u0,u1,u2,u3] (by simp) (by simp)]
    omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hU] at hlen6; simp at hlen6

end Lasserre3H4
