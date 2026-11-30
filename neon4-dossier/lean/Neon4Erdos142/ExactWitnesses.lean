/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.
Kernel-Verified Exact Finite Witnesses (via fast certificate-checked `decide`,
ZERO `native_decide`, ZERO `Classical.choice`):
  1. Exact Saturation Equality `s_3(16) = 4` (matching `saturation_16_ge_4`!)
  2. Exact 3-AP-Free Cantor Crystal Witness `C_3 = [0,1,3,4,9,10,12,13]` of size 8 in `[0, 14)`
  3. Kernel-Checked Ternary Blocking Theorem: EVERY `x ∈ [0, 27) \ C_3` completes a 3-AP with `C_3`!
  4. Carry-free product squared witness: valid 3-AP-free set of size 64 in `[0, 392)`!
-/

import Neon4Erdos142.Saturation

namespace Neon4Erdos142

/-- Decidable check that a list `A` contains no 3-term AP (`a < b < c` with `a + c = 2 * b`). -/
def is3APFreeBool (A : List Nat) : Bool :=
  A.all fun a =>
    A.all fun b =>
      if a < b then
        !(A.contains (2 * b - a))
      else
        true

/-- Soundness bridge: `is3APFreeBool A = true` implies `APFree (listMem A) 3`. -/
theorem apFree3_of_bool {A : List Nat} (h : is3APFreeBool A = true) :
    APFree (listMem A) 3 := by
  intro ⟨a, d, hd, hprog⟩
  have h0 : a ∈ A := by simpa [listMem] using hprog 0 (by omega)
  have h1 : a + d ∈ A := by simpa [listMem] using hprog 1 (by omega)
  have h2 : a + 2 * d ∈ A := by simpa [listMem] using hprog 2 (by omega)
  unfold is3APFreeBool at h
  have ha := List.all_eq_true.mp h a h0
  have hb := List.all_eq_true.mp ha (a + d) h1
  have hlt : a < a + d := by omega
  simp only [hlt, ↓reduceIte, Bool.not_eq_true'] at hb
  have heq : 2 * (a + d) - a = a + 2 * d := by omega
  rw [heq] at hb
  have hcont : A.contains (a + 2 * d) = true := List.contains_iff_mem.mpr h2
  rw [hcont] at hb
  cases hb

/-- Fast certificate verifier: given `cert : Nat → Nat × Nat` proposing a blocking pair `(a, b)`
    for every `x ∈ [0, N) \ A`, verify in `O(N)` kernel steps that `A` saturates `[0, N)`. -/
def checkSatCertBool (N : Nat) (A : List Nat) (cert : Nat → Nat × Nat) : Bool :=
  (List.range N).all fun x =>
    if A.contains x then true
    else
      let p := cert x
      let a := p.1
      let b := p.2
      A.contains a && A.contains b && decide (a < b) &&
        (x + b == 2 * a || a + b == 2 * x || a + x == 2 * b)

/-- Soundness bridge from `checkSatCertBool` to `IsMaximal3APFree`. -/
theorem maximal_of_satCert {N : Nat} {A : List Nat} {cert : Nat → Nat × Nat}
    (hnd : A.Nodup)
    (hlt : A.all (fun x => decide (x < N)) = true)
    (hfree : is3APFreeBool A = true)
    (hsat : checkSatCertBool N A cert = true) :
    IsMaximal3APFree N A := by
  refine ⟨⟨hnd, fun x hx => of_decide_eq_true (List.all_eq_true.mp hlt x hx), apFree3_of_bool hfree⟩, ?_⟩
  intro x hxN hxnot
  have hmem := List.all_eq_true.mp hsat x (List.mem_range.mpr hxN)
  have hnc : A.contains x = false := by
    cases hc : A.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) hxnot
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hmem
  obtain ⟨⟨⟨haC, hbC⟩, hab⟩, hcase⟩ := hmem
  have ha : (cert x).1 ∈ A := List.contains_iff_mem.mp haC
  have hb : (cert x).2 ∈ A := List.contains_iff_mem.mp hbC
  let a := (cert x).1
  let b := (cert x).2
  change a ∈ A at ha
  change b ∈ A at hb
  change a < b at hab
  rcases hcase with (hleft | hmid) | hright
  · refine ⟨x, b - a, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simp [listMem]
    | 1 =>
      have heq : x + 1 * (b - a) = a := by omega
      rw [heq]; exact List.mem_cons_of_mem x ha
    | 2 =>
      have heq : x + 2 * (b - a) = b := by omega
      rw [heq]; exact List.mem_cons_of_mem x hb
    | _ + 3 => exfalso; omega
  · refine ⟨a, x - a, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simpa [listMem] using List.mem_cons_of_mem x ha
    | 1 =>
      have heq : a + 1 * (x - a) = x := by omega
      rw [heq]; exact List.mem_cons_self
    | 2 =>
      have heq : a + 2 * (x - a) = b := by omega
      rw [heq]; exact List.mem_cons_of_mem x hb
    | _ + 3 => exfalso; omega
  · refine ⟨a, b - a, by omega, fun i hi => ?_⟩
    match i with
    | 0 => simpa [listMem] using List.mem_cons_of_mem x ha
    | 1 =>
      have heq : a + 1 * (b - a) = b := by omega
      rw [heq]; exact List.mem_cons_of_mem x hb
    | 2 =>
      have heq : a + 2 * (b - a) = x := by omega
      rw [heq]; exact List.mem_cons_self
    | _ + 3 => exfalso; omega

/-- **Exact Saturation Witness at `N = 16`**: `A = [5, 6, 9, 10]` (1-based: `{6, 7, 10, 11}`)
    is inclusion-maximal 3-AP-free in `[0, 16)` of size 4. -/
def satWitness16 : List Nat := [5, 6, 9, 10]

/-- Explicit blocking pair certificate for every `x ∈ [0, 16) \ {5, 6, 9, 10}`. -/
def cert16 (x : Nat) : Nat × Nat :=
  match x with
  | 0 => (5, 10)   -- 0, 5, 10
  | 1 => (5, 9)    -- 1, 5, 9
  | 2 => (6, 10)   -- 2, 6, 10
  | 3 => (6, 9)    -- 3, 6, 9
  | 4 => (5, 6)    -- 4, 5, 6
  | 7 => (5, 6)    -- 5, 6, 7
  | 8 => (6, 10)   -- 6, 8, 10
  | 11 => (9, 10)  -- 9, 10, 11
  | 12 => (6, 9)   -- 6, 9, 12
  | 13 => (5, 9)   -- 5, 9, 13
  | 14 => (6, 10)  -- 6, 10, 14
  | 15 => (5, 10)  -- 5, 10, 15
  | _ => (5, 6)

theorem satWitness16_maximal : IsMaximal3APFree 16 satWitness16 :=
  maximal_of_satCert (cert := cert16) (by decide) (by decide) (by decide) (by decide)

/-- **Machine-Checked Exact Saturation Equality `s_3(16) = 4`**:
    There exists an inclusion-maximal 3-AP-free subset of `[0, 16)` of size 4,
    AND every inclusion-maximal 3-AP-free subset of `[0, 16)` has size `≥ 4`! -/
theorem exact_s3_16_eq_4 :
    (∃ A : List Nat, IsMaximal3APFree 16 A ∧ A.length = 4) ∧
    (∀ A : List Nat, IsMaximal3APFree 16 A → 4 ≤ A.length) :=
  ⟨⟨satWitness16, satWitness16_maximal, rfl⟩, fun _ h => saturation_16_ge_4 h⟩

/-- **Exact Ternary Cantor Crystal `C_3 = [0, 1, 3, 4, 9, 10, 12, 13]` in `[0, 14)`**:
    Valid 3-AP-free of size 8, AND saturates the ENTIRE interval `[0, 27)`. -/
def cantorCrystal14 : List Nat := [0, 1, 3, 4, 9, 10, 12, 13]

/-- Constructive ternary-digit blocking certificate: maps base-3 digits `0→(0,0), 1→(1,1), 2→(0,1)`,
    giving `a, b ∈ C_3` with `a < b < x` and `a + x = 2 * b` for every `x ∈ [0, 27) \ C_3`! -/
def ternaryCert (x : Nat) : Nat × Nat :=
  let d0 := x % 3
  let d1 := (x / 3) % 3
  let d2 := (x / 9) % 3
  let a0 := if d0 == 1 then 1 else 0
  let b0 := if d0 == 0 then 0 else 1
  let a1 := if d1 == 1 then 1 else 0
  let b1 := if d1 == 0 then 0 else 1
  let a2 := if d2 == 1 then 1 else 0
  let b2 := if d2 == 0 then 0 else 1
  (a0 + 3 * a1 + 9 * a2, b0 + 3 * b1 + 9 * b2)

theorem cantorCrystal14_valid : ValidSubset 3 14 cantorCrystal14 ∧ cantorCrystal14.length = 8 :=
  ⟨⟨by decide,
    fun x hx => of_decide_eq_true
      (List.all_eq_true.mp (by decide : cantorCrystal14.all (fun y => decide (y < 14)) = true) x hx),
    apFree3_of_bool (by decide)⟩, rfl⟩

theorem cantorCrystal14_blocks_all_27 : IsMaximal3APFree 27 cantorCrystal14 :=
  maximal_of_satCert (cert := ternaryCert) (by decide) (by decide) (by decide) (by decide)

/-- **Carry-Free Product Concrete Witness**: Applying `carryFree_product_valid` to `C_3` with itself
    constructively generates a valid 3-AP-free subset of `[0, 392)` of size `64` (`2*14*14 = 392`, `8*8 = 64`)! -/
theorem carryFree_cantor_squared :
    ValidSubset 3 392 (carryFreeList 14 cantorCrystal14 cantorCrystal14) ∧
    (carryFreeList 14 cantorCrystal14 cantorCrystal14).length = 64 :=
  carryFree_product_valid (by omega) (by omega) cantorCrystal14_valid.1 cantorCrystal14_valid.1

end Neon4Erdos142
