-- SPDX-License-Identifier: Apache-2.0
-- Alexander Stephen Donahue. AI-assisted research, Erdős 142.
import Std
set_option autoImplicit false

namespace ProfileMass

/-- Sum f on the interval [a,a+len). -/
def total (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => total a f len + f (a + len)

open scoped Classical

noncomputable def indicator (p : Prop) : Nat := if p then 1 else 0

/-- Number of occurrences of label j in the closed integer interval [B,Y]. -/
noncomputable def count (P : Nat → Nat → Prop) (j B Y : Nat) : Nat :=
  total B (fun n => indicator (P j n)) (Y+1-B)

private theorem sum_add (a len : Nat) (f g : Nat → Nat) :
    total a (fun i => f i + g i) len = total a f len + total a g len := by
  induction len with
  | zero => rfl
  | succ len ih =>
    simp only [total, ih]
    omega

private theorem one (a len : Nat) (Q : Nat → Prop) (j : Nat)
    (lo : a ≤ j) (hi : j < a+len) (hit : Q j) :
    1 ≤ total a (fun i => indicator (Q i)) len := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [total]
    by_cases h : j = a+len
    · subst j
      simp [indicator, hit]
    · have := ih (by omega)
      omega

private theorem two (a len : Nat) (Q : Nat → Prop) (i j : Nat)
    (lo : a ≤ i) (lt : i < j) (hi : j < a+len) (fi : Q i) (fj : Q j) :
    2 ≤ total a (fun t => indicator (Q t)) len := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [total]
    by_cases h : j = a+len
    · subst j
      have h1 := one a len Q i lo lt fi
      have h2 : indicator (Q (a+len)) = 1 := by simp [indicator, fj]
      omega
    · have := ih (by omega)
      omega

private theorem above_average (a len : Nat) (f : Nat → Nat) (pos : 0 < len) :
    ∃ i, a ≤ i ∧ i < a+len ∧ total a f len ≤ f i * len := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [total]
    by_cases hz : len = 0
    · subst len
      exact ⟨a, Nat.le_refl _, by omega, by simp [total]⟩
    obtain ⟨i,lo,hi,bound⟩ := ih (by omega)
    by_cases cmp : f (a+len) ≤ f i
    · refine ⟨i,lo,by omega,?_⟩
      rw [Nat.mul_succ]
      omega
    · refine ⟨a+len,by omega,by omega,?_⟩
      have := Nat.mul_le_mul_right len (by omega : f i ≤ f (a+len))
      rw [Nat.mul_succ]
      omega

/-- Double coverage on a terminal interval improves the finite average. -/
theorem finite_mass (P : Nat → Nat → Prop) (K B x Y : Nat)
    (hk : 3 < K) (bx : B ≤ x) (xy : x ≤ Y)
    (single : ∀ n, B ≤ n → n ≤ Y → ∃ j, 3 ≤ j ∧ j < K ∧ P j n)
    (double : ∀ n, x ≤ n → n ≤ Y → ∃ i j, 3 ≤ i ∧ i < j ∧ j < K ∧ P i n ∧ P j n) :
    ∃ j, 3 ≤ j ∧ j < K ∧ (Y+1-B)+(Y+1-x) ≤ count P j B Y * (K-3) := by
  have lower (len : Nat) (le : B+len ≤ Y+1) :
      len + (B+len-x) ≤ total 3
        (fun j => total B (fun n => indicator (P j n)) len) (K-3) := by
    induction len with
    | zero =>
      have h : B- x = 0 := by omega
      simp [h]
    | succ len ih =>
      have prev := ih (by omega)
      simp only [total]
      rw [sum_add]
      let Q := fun j => P j (B+len)
      by_cases past : x ≤ B+len
      · obtain ⟨i,j,lo,lt,hi,fi,fj⟩ := double (B+len) past (by omega)
        have h := two 3 (K-3) Q i j lo lt (by omega) fi fj
        unfold Q at h
        omega
      · obtain ⟨j,lo,hi,fj⟩ := single (B+len) (by omega) (by omega)
        have h := one 3 (K-3) Q j lo (by omega) fj
        unfold Q at h
        omega
  obtain ⟨j,lo,hi,avg⟩ := above_average 3 (K-3) (fun j => count P j B Y) (by omega)
  refine ⟨j,lo,by omega,Nat.le_trans ?_ avg⟩
  have h := lower (Y+1-B) (by omega)
  rw [show B+(Y+1-B) = Y+1 by omega] at h
  exact h

#print axioms finite_mass
end ProfileMass
