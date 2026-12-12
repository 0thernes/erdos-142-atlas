-- SPDX-License-Identifier: Apache-2.0
import Exact

/-! An exact periodic witness from a finite run of saturated windows. -/
set_option autoImplicit false
namespace PeriodTransfer

variable {A : Word} {t q k D r s : Nat}

/-- In a run of q*t+1 saturated windows the first block is unchanged
by intersecting with its next q translates of stride t. -/
theorem saturated_block (h : ∀ j ≤ q*t, win A t (s+j) = r) :
    ∀ i < t, core A t q (s+i) = A (s+i) := by
  induction q generalizing s with
  | zero => intros; rfl
  | succ q ih =>
    rw [Nat.succ_mul] at h
    have h' (j : Nat) (hj : j ≤ q*t) : win A t (s+t+j) = r := by
      rw [Nat.add_assoc]
      exact h _ (by omega)
    intro i hi
    have step := slide A t (s+i)
    rw [h i (by omega), Nat.add_assoc s i 1, h (i+1) (by omega)] at step
    have eq : A (s+i) = A (s+i+t) := Nat.add_left_cancel step
    change min (A (s+i)) (core A t q (s+i+t)) = A (s+i)
    rw [show s+i+t=s+t+i by omega, ih h' i hi,
      show s+t+i=s+i+t by omega, ← eq, Nat.min_self]

/-- A single saturated run attains the exact cutoff with period 2D+1.
The original word need not be periodic. -/
theorem run_witness (ha : Avoid k D A) (hb : Binary A)
    (h : ∀ j ≤ k/2*(2*D+1), win A (2*D+1) (s+j) = r) :
    ∃ P, Binary P ∧ Period (2*D+1) P ∧ Avoid k (2*D) P ∧ total P (2*D+1) = r := by
  let t := 2*D+1
  have ht : 0 < t := by unfold t; omega
  let B := shift (core A t (k/2)) s
  have bin : Binary B := fun i => Nat.le_trans (core_le A t (k/2) (s+i)) (hb _)
  have eq (n : Nat) (hn : n ≤ t) : total B n = total (shift A s) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : B n = shift A s n := saturated_block h n (by omega)
      rw [total, total, he, ih (by omega)]
  obtain ⟨hb',hp',ha',hm⟩ := promote ht (core_cyclic ht (Nat.le_refl _) ha hb s) bin
  refine ⟨repeatWord B t,hb',hp',fun a d hd hu => ha' a d hd
    (by unfold t; omega),?_⟩
  have start : total (shift A s) t = r := h 0 (Nat.zero_le _)
  change total (repeatWord B t) t = total B t at hm
  rw [hm, eq t (Nat.le_refl _), start]

theorem saturated_run (ha : Avoid k D A) (hb : Binary A)
    (hr : ∀ P, Binary P → Free k (2*D+1) P → total P (2*D+1) ≤ r)
    (h : ∀ j ≤ k/2*(2*D+1), win A (2*D+1) (s+j) = r) : ExactCutoff k D := by
  obtain ⟨P,hb',hp',ha',hm⟩ := run_witness ha hb h
  exact ⟨P,2*D+1,r,by omega,hb',hp',fun a d hd hu => ha' a d hd (by omega),hr,by rw [hm]⟩

#print axioms saturated_block
#print axioms run_witness
#print axioms saturated_run
end PeriodTransfer
