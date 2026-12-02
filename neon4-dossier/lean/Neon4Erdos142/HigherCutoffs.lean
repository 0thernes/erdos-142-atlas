/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Zero-Mathlib, zero-Classical.choice Lean 4.35.0 kernel certification of:
  - k = 5 periodic bounded-difference witnesses (period-25 Cantor 16/25 on D=7..24; period-27 5/9 on D=25..26)
  - k = 6 hidden period-30 Roth escape (22/30 = 11/15, free through D=5, first 6-AP at step 6)
    and period-7 witness (5/7, exact at D=6, first 6-AP at step 7)
  - k = 3 period-65 lower witness (14/65, free through D=64, first 3-AP at step 65)
  - Szekeres exact 32-element witness on [0, 122) (SB14: r_3(122) >= 32)
-/
import Neon4Erdos142.Core

namespace Neon4Erdos142

/-- Evaluate a periodic bit-word `w` at position `i` modulo `w.length`. -/
def periodicBit (w : List Bool) (i : Nat) : Bool :=
  w.getD (i % w.length) false

/-- Check whether the periodic word `w` contains a `k`-term AP of step `d` starting at `r`. -/
def periodicHasAPAt (w : List Bool) (k d r : Nat) : Bool :=
  (List.range k).all fun i => periodicBit w (r + i * d)

/-- Check whether the periodic word `w` avoids ALL `k`-term APs of step `1 ≤ d ≤ D`. -/
def periodicFreeUpTo (w : List Bool) (k D : Nat) : Bool :=
  (List.range D).all fun d0 =>
    let d := d0 + 1
    (List.range w.length).all fun r => !(periodicHasAPAt w k d r)

/-- Check whether the periodic word `w` contains a `k`-term AP of exact step `d`. -/
def periodicHasAPStep (w : List Bool) (k d : Nat) : Bool :=
  (List.range w.length).any fun r => periodicHasAPAt w k d r

def periodicWeight (w : List Bool) : Nat :=
  (w.filter id).length

/-- Period-25 base-5 Cantor witness (`16/25 = (4/5)^2`): attains `β_5(D) = 16/25` on `7 ≤ D ≤ 24`. -/
def k5Period25Word : List Bool :=
  [true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true, false,
   false, false, false, false, false]

/-- Period-27 lower witness (`15/27 = 5/9`): survives through `D = 26` for `k = 5`. -/
def k5Period27Word : List Bool :=
  [true, true, true, true, false, true, true, true, true, false,
   true, true, true, true, false, true, false, true, false, false,
   false, false, false, false, false, true, false]

/-- Hidden period-30 `k = 6` Roth-escape witness (`22/30 = 11/15`):
avoids all 6-APs of steps `1..5` while containing a 6-AP at step 6 (NOT globally 6-AP-free!). -/
def k6Period30EscapeWord : List Bool :=
  [true, true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true, false,
   true, true, true, true, true,
   false, false, false, false]

/-- Period-7 `k = 6` witness (`5/7`): attains `β_6(6) = 5/7`, first 6-AP at step 7. -/
def k6Period7Word : List Bool :=
  [true, true, true, true, true, false, false]

/-- Period-65 `k = 3` lower witness (`14/65`): survives `D = 52..64`, first 3-AP at step 65. -/
def k3Period65Word : List Bool :=
  (List.range 65).map fun i =>
    i == 0 || i == 1 || i == 7 || i == 8 || i == 17 || i == 18 || i == 21 || i == 22 ||
    i == 31 || i == 32 || i == 38 || i == 39 || i == 51 || i == 53

theorem k5_period25_free_24 :
    k5Period25Word.length = 25 ∧ periodicWeight k5Period25Word = 16 ∧
    periodicFreeUpTo k5Period25Word 5 24 = true ∧
    periodicHasAPStep k5Period25Word 5 25 = true := by decide

theorem k5_period27_free_26 :
    k5Period27Word.length = 27 ∧ periodicWeight k5Period27Word = 15 ∧
    periodicFreeUpTo k5Period27Word 5 26 = true ∧
    periodicHasAPStep k5Period27Word 5 27 = true := by decide

/-- Kernel-certified hidden period-30 `k = 6` Roth escape (`22/30 = 11/15`, first 6-AP at step 6). -/
theorem k6_period30_roth_escape :
    k6Period30EscapeWord.length = 30 ∧ periodicWeight k6Period30EscapeWord = 22 ∧
    periodicFreeUpTo k6Period30EscapeWord 6 5 = true ∧
    periodicHasAPStep k6Period30EscapeWord 6 6 = true := by decide

theorem k6_period7_exact_witness :
    k6Period7Word.length = 7 ∧ periodicWeight k6Period7Word = 5 ∧
    periodicFreeUpTo k6Period7Word 6 6 = true ∧
    periodicHasAPStep k6Period7Word 6 7 = true := by decide

theorem k3_period65_witness :
    k3Period65Word.length = 65 ∧ periodicWeight k3Period65Word = 14 ∧
    periodicFreeUpTo k3Period65Word 3 64 = true ∧
    periodicHasAPStep k3Period65Word 3 65 = true := by decide

/-- Explicit 32-element base-3 Szekeres set on `[0, 122)` (digits in `{0, 1}` base 3). -/
def szekeres122 : List Nat :=
  [0, 1, 3, 4, 9, 10, 12, 13, 27, 28, 30, 31, 36, 37, 39, 40,
   81, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121]

private def listAP3FreeCheck (S : List Nat) : Bool :=
  S.all fun a => S.all fun b => !(decide (a < b) && S.contains (2 * b - a))

private theorem apFree3_of_check {S : List Nat} (h : listAP3FreeCheck S = true) :
    APFree (listMem S) 3 := by
  intro ⟨a, d, hd, hall⟩
  have ha : a ∈ S := by simpa [listMem] using hall 0 (by omega)
  have hb : a + d ∈ S := by simpa [listMem] using hall 1 (by omega)
  have hc : a + 2 * d ∈ S := by simpa [listMem] using hall 2 (by omega)
  have h1 := List.all_eq_true.mp h a ha
  have h2 := List.all_eq_true.mp h1 (a + d) hb
  have heq : 2 * (a + d) - a = a + 2 * d := by omega
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at h2
  rcases h2 with hlt | hnot
  · omega
  · rw [heq] at hnot
    have hct : S.contains (a + 2 * d) = true := List.contains_iff_mem.mpr hc
    rw [hct] at hnot
    exact Bool.noConfusion hnot

/-- Kernel-certified Szekeres `r_3(122) ≥ 32` witness (`ValidSubset 3 122 szekeres122`, length 32). -/
theorem szekeres122_valid :
    ValidSubset 3 122 szekeres122 ∧ szekeres122.length = 32 := by
  refine ⟨⟨by decide, ?_, apFree3_of_check (by decide)⟩, by decide⟩
  have hb : szekeres122.all (fun x => decide (x < 122)) = true := by decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp hb x hx)

end Neon4Erdos142
