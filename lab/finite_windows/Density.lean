-- SPDX-License-Identifier: Apache-2.0
import PeriodTransfer

/-! Finite bounds forcing a run of saturated windows, with no periodicity assumption. -/
set_option autoImplicit false
namespace PeriodTransfer

variable {B : Word} {L t r n : Nat}

/-- Shifting a prefix to the right by i loses at most i entries bounded by r. -/
theorem shift_loss (hb : ∀ i, B i ≤ r) (n i : Nat) :
    total B n ≤ total (shift B i) n + i*r := by
  change total B n ≤ win B n i + i*r
  induction i with
  | zero =>
    have e : shift B 0 = B := by funext j; simp [shift]
    simp [win, e]
  | succ i ih =>
    have h := slide B n i
    have hr := hb i
    rw [Nat.succ_mul]
    omega

/-- A finite, one-sided substitute for periodic window averaging. -/
theorem finite_average (hb : ∀ i, B i ≤ r) (n t : Nat) :
    t*total B n ≤ total (win B t) n + t*(t*r) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e : win B (t+1) = fun i => win B t i + shift B t i := by
      funext i
      change win B t i + B (i+t) = win B t i + B (t+i)
      rw [Nat.add_comm i]
    have h := shift_loss hb n t
    rw [e, sum_plus, Nat.succ_mul, Nat.succ_mul t, Nat.succ_mul t, Nat.mul_add]
    omega

/-- A single shortfall lowers the integral sum by at least one. -/
theorem deficient_sum (hw : ∀ i, B i ≤ r) (h : ∃ j < L, B j < r) :
    total B L + 1 ≤ L*r := by
  induction L with
  | zero => obtain ⟨_,hj,_⟩ := h; omega
  | succ L ih =>
    obtain ⟨j,hj,hx⟩ := h
    rw [total, Nat.succ_mul]
    by_cases hlast : j = L
    · subst j
      have hp := sum_le (B := fun _ => r) hw L
      rw [sum_const] at hp
      omega
    · have hp := ih ⟨j,by omega,hx⟩
      have hl := hw L
      omega

/-- If every run contains a strict shortfall then the normalized deficit
has asymptotic lower bound 1/L. The error term is independent of the prefix length. -/
theorem no_run_bound (hb : Binary B) (hw : ∀ i, win B t i ≤ r)
    (hbad : ∀ i, ∃ j < L, win B t (i+j) < r) (n : Nat) :
    L*(t*total B n) + n ≤ L*(n*r) + (L*(t*t) + L*(L*r)) := by
  have hloc (i : Nat) : win (win B t) L i + 1 ≤ L*r :=
    deficient_sum (B := shift (win B t) i) (fun j => hw (i+j)) (hbad i)
  have hhi := sum_le (A := fun i => win (win B t) L i + 1)
    (B := fun _ => L*r) hloc n
  rw [sum_plus, sum_const, sum_const, Nat.mul_one, Nat.mul_left_comm n] at hhi
  have hmid := finite_average hw n L
  have hlo := Nat.mul_le_mul_left L (finite_average hb n t)
  rw [Nat.mul_one, Nat.mul_add] at hlo
  omega

/-- Either one entry attains a target, or their sum loses at least one per site. -/
theorem hit_or_loss (A : Word) (n m : Nat) :
    (∃ i < n, m ≤ A i) ∨ (total A n + n ≤ n*m) := by
  induction n with
  | zero => right; simp [total]
  | succ n ih =>
    rcases ih with ⟨i,hi,he⟩ | low
    · exact .inl ⟨i,by omega,he⟩
    by_cases hn : m ≤ A n
    · exact .inl ⟨n,by omega,hn⟩
    right
    rw [total, Nat.succ_mul]
    omega

/-- A good finite prefix forces saturation at a start before n. -/
theorem density_run_before (hb : Binary B) (hw : ∀ i, win B t i ≤ r)
    (h : L*(n*r) + (L*(t*t) + L*(L*r)) < L*(t*total B n) + n) :
    ∃ i < n, ∀ j < L, win B t (i+j) = r := by
  rcases hit_or_loss (win (win B t) L) n (L*r) with ⟨i,hi,hx⟩ | low
  · refine ⟨i,hi,?_⟩
    intro j hj
    have hle := hw (i+j)
    by_cases hlt : win B t (i+j) < r
    · have hfail := deficient_sum (B := shift (win B t) i) (L := L)
        (fun u => hw (i+u)) ⟨j,hj,hlt⟩
      change win (win B t) L i + 1 ≤ L*r at hfail
      omega
    · omega
  · rw [Nat.mul_left_comm n] at low
    have hmid := finite_average hw n L
    have hlo := Nat.mul_le_mul_left L (finite_average hb n t)
    rw [Nat.mul_one, Nat.mul_add] at hlo
    omega

/-- Any sufficiently good finite prefix forces a fully saturated run. -/
theorem density_run (hb : Binary B) (hw : ∀ i, win B t i ≤ r)
    (h : L*(n*r) + (L*(t*t) + L*(L*r)) < L*(t*total B n) + n) :
    ∃ i, ∀ j < L, win B t (i+j) = r := by
  obtain ⟨i,_,hi⟩ := density_run_before hb hw h
  exact ⟨i,hi⟩

#print axioms no_run_bound
#print axioms density_run_before
#print axioms density_run
end PeriodTransfer
