-- SPDX-License-Identifier: Apache-2.0
import HigherOrderLasserreBarrier
import Lasserre3CapSetPoly

/-!
# Affine-Dimension-5 Universality and 7-Square SoS Decomposition for Degree-6 SoS on `H_3(F_3^n)`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 module.

Connects the literal Degree-6 SoS / Order-3 Lasserre relaxation `FeasibleLasserre (HasLineF3 n) (3^n) 3`
(imported from `HigherOrderLasserreBarrier`) to the finite `F_3^5` symbolic polynomial kernel
(`Lasserre3CapSetPoly`):
1. Defines the exact order-free, `F_3^n`-affine-invariant moment vector `muCap3 n m` at
   denominator `D0 m = 8 * m^6 * (m - 1)^3 * (m - 8)`, proving `muCap3_nonneg`, `muCap3_norm`,
   `muCap3_line_zero`, and `muCap3_sumObj`.
2. Transforms `m^6 * quadLasserre (3^n) 3 (muCap3 n m) v` into the centered Möbius basis
   `U A = mobiusU (3^n) 3 1 m v' A` (with collinear triples zeroed out).
3. Subtracts the 7 explicit non-negative integer squares `Q0, Q1_z, Q1_d, Q2_line, Q2_xz, Q2_2intL, Qzd`
   plus the positive `(2,2)` diagonal remainder `REM2_U(m) * ∑_{|e|=2} U_e^2`.
4. Proves **Affine-Dimension-5 Universality (`affMap5_RU_eq`)** and applies `extend_indep` +
   `S_3`-frame selection + sign flip to lift ALL finite `F_3^5` polynomial identities and bounds
   from `Lasserre3CapSetPoly` to **every** dimension `n : Nat` and **every** `m ≥ 20`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace Lasserre3CapSet

open Lasserre2CapSetBarrier
open HigherOrderLasserreBarrier

/-! ## Section 1. General `sumList` Helpers & `F_3^n` Set Combinatorics -/

theorem sumList_nodup_eq_of_mem_iff {α : Type} [DecidableEq α]
    {L₁ L₂ : List α} (h1 : L₁.Nodup) (h2 : L₂.Nodup)
    (hiff : ∀ x, x ∈ L₁ ↔ x ∈ L₂) (f : α → Int) :
    sumList L₁ f = sumList L₂ f := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons z _ => exact nomatch ((hiff z).mpr (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.nodup_cons] at h1
    have ha2 : a ∈ L₂ := (hiff a).mp (List.mem_cons_self ..)
    have herase : ∀ (Z : List α), a ∈ Z → sumList Z f = f a + sumList (Z.erase a) f := by
      intro Z haZ
      induction Z with
      | nil => nomatch haZ
      | cons b bs ihZ =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, sumList]
        · have habs : a ∈ bs := by
            rcases List.mem_cons.mp haZ with rfl | h
            · exact absurd rfl hba
            · exact h
          have hne : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
          rw [ihZ habs]; omega
    rw [sumList_cons, herase L₂ ha2]
    congr 1
    apply ih h1.2 (h2.erase a)
    intro z
    have hmemE : z ∈ L₂.erase a ↔ z ∈ L₂ ∧ z ≠ a := by
      constructor
      · intro hz
        have hne : z ≠ a := fun h => by subst h; exact List.Nodup.not_mem_erase h2 hz
        exact ⟨List.mem_of_mem_erase hz, hne⟩
      · rintro ⟨hz2, hne⟩; exact (List.mem_erase_of_ne hne).mpr hz2
    rw [hmemE, ← hiff z, List.mem_cons]
    exact ⟨fun hz => ⟨Or.inr hz, fun h => h1.1 (h ▸ hz)⟩,
           fun ⟨h, hne⟩ => by rcases h with rfl | hz; exact absurd rfl hne; exact hz⟩

theorem sumList_nodup_map_inj {α β : Type} {L : List α} (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) :=
  sumList_map L g f

/-- Literal affine-line hyperedge predicate in `F_3^n` (3 distinct points with `a + b + c = 0`). -/
def HasLineF3 (n : Nat) (S : List Nat) : Prop :=
  ∃ a b c : Nat, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c ∧ f3Third n a b = c

/-- Decidable order-free affine-line detector on `List Nat`. -/
def hasLineF3Bool (n : Nat) (S : List Nat) : Bool :=
  S.any fun a => S.any fun b =>
    (a != b) && S.any fun c => (c != a) && (c != b) && (f3Third n a b == c)

theorem hasLineF3Bool_eq_true_iff_exists {n : Nat} {S : List Nat} :
    hasLineF3Bool n S = true ↔
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ f3Third n a b = c := by
  unfold hasLineF3Bool
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hab, c, hc, ⟨hca, hcb⟩, ht⟩
    exact ⟨a, ha, b, hb, c, hc, hab, hca, hcb, ht⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hca, hcb, ht⟩
    exact ⟨a, ha, b, hb, hab, c, hc, ⟨hca, hcb⟩, ht⟩

theorem hasLineF3Bool_iff_HasLineF3 {n : Nat} {S : List Nat} (hbound : ∀ x ∈ S, x < 3 ^ n) :
    hasLineF3Bool n S = true ↔ HasLineF3 n S := by
  rw [hasLineF3Bool_eq_true_iff_exists]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hab, hca, hcb, ht⟩
    have ha' := hbound a ha; have hb' := hbound b hb; have hc' := hbound c hc
    have hrot : ∀ x y z, x ∈ S → y ∈ S → z ∈ S → x < 3 ^ n → y < 3 ^ n → z < 3 ^ n →
        x ≠ y → z ≠ x → z ≠ y → f3Third n x y = z → HasLineF3 n S := by
      intro x y z hx hy hz hx' hy' hz' hxy hzx hzy htz
      have hsym : f3Third n y x = z := by rw [f3Third_comm]; exact htz
      have h1 : f3Third n x z = y := (f3Third_rot1 hx' hy' hz').mp htz
      have h2 : f3Third n y z = x := (f3Third_rot1 hy' hx' hz').mp hsym
      have h3 : f3Third n z x = y := by rw [f3Third_comm]; exact h1
      have h4 : f3Third n z y = x := by rw [f3Third_comm]; exact h2
      by_cases h1lt : x < y
      · by_cases h2lt : y < z
        · exact ⟨x, y, z, hx, hy, hz, h1lt, h2lt, htz⟩
        · by_cases h3lt : x < z
          · exact ⟨x, z, y, hx, hz, hy, h3lt, by omega, h1⟩
          · exact ⟨z, x, y, hz, hx, hy, by omega, h1lt, h3⟩
      · by_cases h2lt : x < z
        · exact ⟨y, x, z, hy, hx, hz, by omega, h2lt, hsym⟩
        · by_cases h3lt : y < z
          · exact ⟨y, z, x, hy, hz, hx, h3lt, by omega, h2⟩
          · exact ⟨z, y, x, hz, hy, hx, by omega, by omega, h4⟩
    exact hrot a b c ha hb hc ha' hb' hc' hab hca hcb ht
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩
    exact ⟨a, ha, b, hb, c, hc, by omega, by omega, by omega, ht⟩

theorem hasLineF3Bool_mem_iff {n : Nat} {S T : List Nat} (h : ∀ x, x ∈ S ↔ x ∈ T) :
    hasLineF3Bool n S = hasLineF3Bool n T := by
  cases hs : hasLineF3Bool n S
  · cases ht : hasLineF3Bool n T
    · rfl
    · exfalso
      obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩ := hasLineF3Bool_eq_true_iff_exists.mp ht
      have := hasLineF3Bool_eq_true_iff_exists.mpr ⟨a, (h a).mpr ha, b, (h b).mpr hb, c, (h c).mpr hc, h1, h2, h3, h4⟩
      rw [hs] at this; cases this
  · symm; apply hasLineF3Bool_eq_true_iff_exists.mpr
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩ := hasLineF3Bool_eq_true_iff_exists.mp hs
    exact ⟨a, (h a).mp ha, b, (h b).mp hb, c, (h c).mp hc, h1, h2, h3, h4⟩

theorem hasLineF3Bool_mono {n : Nat} {S T : List Nat} (hsub : ∀ x ∈ S, x ∈ T)
    (hS : hasLineF3Bool n S = true) : hasLineF3Bool n T = true := by
  obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4⟩ := hasLineF3Bool_eq_true_iff_exists.mp hS
  exact hasLineF3Bool_eq_true_iff_exists.mpr ⟨a, hsub a ha, b, hsub b hb, c, hsub c hc, h1, h2, h3, h4⟩

theorem hasLineF3Bool_len_le2 {n : Nat} {S : List Nat} (h : S.length ≤ 2) :
    hasLineF3Bool n S = false := by
  cases hs : hasLineF3Bool n S
  · rfl
  · exfalso
    obtain ⟨a, ha, b, hb, c, hc, hab, hca, hcb, _⟩ := hasLineF3Bool_eq_true_iff_exists.mp hs
    match S with
    | [] => cases ha
    | [x] => simp at ha hb; omega
    | [x, y] => simp at ha hb hc; omega
    | _ :: _ :: _ :: _ => simp at h

/-- Order-free 8-fold parallelogram counter on `F_3^n`. -/
def para8 (n : Nat) (S : List Nat) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ f3Add n a b = f3Add n c d then 1 else 0

/-- Order-free 24-fold `S_5` relation counter on `F_3^n` (`a + b + c + d + 2e = 0`). -/
def s5_24 (n : Nat) (S : List Nat) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => sumList S fun e =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
       f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then 1 else 0

/-- Order-free 72-fold `3|3` equal-sum split counter on `F_3^n`. -/
def split72 (n : Nat) (S : List Nat) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c =>
  sumList S fun d => sumList S fun e => sumList S fun f =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
       f3Add n (f3Add n a b) c = f3Add n (f3Add n d e) f then 1 else 0

def sumF3 (n : Nat) (S : List Nat) : Nat :=
  match S with
  | [] => 0
  | x :: xs => f3Add n x (sumF3 n xs)

def countParasF3 (n : Nat) (S : List Nat) : Int := para8 n S / 8
def countS5F3 (n : Nat) (S : List Nat) : Int := s5_24 n S / 24
def count6SplitsF3 (n : Nat) (S : List Nat) : Int :=
  (if S.length == 6 && sumF3 n S == 0 then 1 else 0) + split72 n S / 72

theorem para8_nonneg (n : Nat) (S : List Nat) : 0 ≤ para8 n S :=
  sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => by
    split <;> omega

theorem s5_24_nonneg (n : Nat) (S : List Nat) : 0 ≤ s5_24 n S :=
  sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ =>
    sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => by split <;> omega

theorem split72_nonneg (n : Nat) (S : List Nat) : 0 ≤ split72 n S :=
  sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ =>
    sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => by split <;> omega

theorem countParasF3_nonneg (n : Nat) (S : List Nat) : 0 ≤ countParasF3 n S :=
  Int.ediv_nonneg (para8_nonneg n S) (by decide)

theorem count6SplitsF3_nonneg (n : Nat) (S : List Nat) : 0 ≤ count6SplitsF3 n S := by
  unfold count6SplitsF3
  have h1 : 0 ≤ (if (S.length == 6 && sumF3 n S == 0) = true then (1 : Int) else 0) := by split <;> omega
  have h2 : 0 ≤ split72 n S / 72 := Int.ediv_nonneg (split72_nonneg n S) (by decide)
  omega

theorem s5_24_le_of_len_le6 (n : Nat) {S : List Nat} (hlen : S.length ≤ 6) :
    s5_24 n S ≤ 7776 := by
  have h1 : ∀ a b c d e : Nat,
      (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
          f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then (1 : Int) else 0) ≤ 1 := by
    intro _ _ _ _ _; split <;> omega
  have b1 : ∀ a b c d, sumList S (fun e =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
         f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then (1 : Int) else 0) ≤ 6 := by
    intro a b c d
    have := sumList_le_length_mul_of_le (L := S) (B := 1) (fun e _ => h1 a b c d e)
    omega
  have b2 : ∀ a b c, sumList S (fun d => sumList S (fun e =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
         f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then (1 : Int) else 0)) ≤ 36 := by
    intro a b c
    have := sumList_le_length_mul_of_le (L := S) (B := 6) (fun d _ => b1 a b c d)
    omega
  have b3 : ∀ a b, sumList S (fun c => sumList S (fun d => sumList S (fun e =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
         f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then (1 : Int) else 0))) ≤ 216 := by
    intro a b
    have := sumList_le_length_mul_of_le (L := S) (B := 36) (fun c _ => b2 a b c)
    omega
  have b4 : ∀ a, sumList S (fun b => sumList S (fun c => sumList S (fun d => sumList S (fun e =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
         f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n a b) c) d) e) = e then (1 : Int) else 0)))) ≤ 1296 := by
    intro a
    have := sumList_le_length_mul_of_le (L := S) (B := 216) (fun b _ => b3 a b)
    omega
  have b5 := sumList_le_length_mul_of_le (L := S) (B := 1296) (fun a _ => b4 a)
  unfold s5_24; omega

theorem countS5F3_le_324 (n : Nat) {S : List Nat} (hlen : S.length ≤ 6) :
    countS5F3 n S ≤ 324 := by
  unfold countS5F3
  have h := s5_24_le_of_len_le6 n hlen
  omega

/-- The Degree-6 SoS / Order-3 Lasserre cap-set moment vector `muCap3 n m` on `F_3^n`
    at denominator `D0 m = 8 * m^6 * (m - 1)^3 * (m - 8)`. -/
def muCap3 (n : Nat) (m : Int) (S : List Nat) : Int :=
  if hasLineF3Bool n S then 0
  else
    let q := m - 1
    let k := S.length
    if k ≤ 3 then
      8 * m ^ (6 - k) * q ^ 3 * (m - 8)
    else if k == 4 then
      8 * m ^ 2 * q ^ 3 * (m - 8) + countParasF3 n S * (8 * m ^ 2 * q ^ 2 * (m - 8))
    else if k == 5 then
      8 * m * q ^ 3 * (m - 8) + countParasF3 n S * (8 * m * q ^ 2 * (m - 8))
      - countS5F3 n S * (8 * m * q * (m - 8))
    else if k == 6 then
      8 * q ^ 3 * (m - 8) + countParasF3 n S * (8 * q ^ 2 * (m - 8))
      - countS5F3 n S * (8 * q * (m - 8)) + count6SplitsF3 n S * (8 * (m - 8))
    else 0

theorem D0_pos {m : Int} (hm : 20 ≤ m) : 0 < D0 m := by
  unfold D0
  have h1 : 0 < m ^ 6 := pow_pos_int (by omega) 6
  have h2 : 0 < (m - 1) ^ 3 := pow_pos_int (by omega) 3
  have h3 := Int.mul_pos (by omega : (0 : Int) < 8) h1
  have h4 := Int.mul_pos h3 h2
  exact Int.mul_pos h4 (by omega)

theorem muCap3_norm (n : Nat) (m : Int) : muCap3 n m [] = D0 m := by
  simp [muCap3, hasLineF3Bool, D0]

theorem muCap3_single (n : Nat) (m : Int) (x : Nat) :
    muCap3 n m [x] = 8 * m ^ 5 * (m - 1) ^ 3 * (m - 8) := by
  simp [muCap3, hasLineF3Bool]

theorem muCap3_sumObj (n : Nat) (m : Int) :
    m * sumObjLasserre (3 ^ n) (muCap3 n m) = ((3 ^ n : Nat) : Int) * D0 m := by
  unfold sumObjLasserre
  rw [sumList_congr (fun x _ => muCap3_single n m x), sumList_const]
  have hlen : (rangeList (3 ^ n)).length = 3 ^ n := List.length_range
  rw [hlen]; unfold D0
  have hp : m ^ 6 = m ^ 5 * m := Int.pow_succ m 5
  rw [hp]; ac_rfl

theorem muCap3_line_zero (n : Nat) (m : Int) {S : List Nat}
    (hS : IsCanonSet (3 ^ n) S) (hL : HasLineF3 n S) :
    muCap3 n m S = 0 := by
  have hb := (hasLineF3Bool_iff_HasLineF3 hS.2).mpr hL
  unfold muCap3; rw [hb]; rfl

theorem muCap3_nonneg (n : Nat) {m : Int} (hm : 20 ≤ m) (S : List Nat) :
    0 ≤ muCap3 n m S := by
  unfold muCap3
  cases hasLineF3Bool n S
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hq : 19 ≤ m - 1 := by omega
    have hm8 : 0 < m - 8 := by omega
    have hq2 : 0 ≤ (m - 1) ^ 2 := pow_nonneg_int (by omega) 2
    have hq3 : 0 ≤ (m - 1) ^ 3 := pow_nonneg_int (by omega) 3
    have hq3_ge : 361 * (m - 1) ≤ (m - 1) ^ 3 := by
      have hp : (m - 1) ^ 3 = (m - 1) * (m - 1) * (m - 1) := by
        rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [hp]
      have hsq : 361 ≤ (m - 1) * (m - 1) := by
        have h1 := Int.mul_le_mul_of_nonneg_left hq (by omega : (0 : Int) ≤ 19)
        have h2 := Int.mul_le_mul_of_nonneg_right hq (by omega : (0 : Int) ≤ m - 1)
        omega
      exact Int.mul_le_mul_of_nonneg_right hsq (by omega)
    by_cases hk3 : S.length ≤ 3
    · simp only [hk3, ↓reduceIte]
      have hmp : 0 ≤ m ^ (6 - S.length) := pow_nonneg_int (by omega) _
      exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hmp) hq3) (by omega)
    · simp only [hk3, ↓reduceIte]
      by_cases hk4 : S.length = 4
      · simp only [hk4, beq_self_eq_true, ↓reduceIte]
        have hm2 : 0 ≤ m ^ 2 := pow_nonneg_int (by omega) 2
        have t1 : 0 ≤ 8 * m ^ 2 * (m - 1) ^ 3 * (m - 8) :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hm2) hq3) (by omega)
        have t2 : 0 ≤ countParasF3 n S * (8 * m ^ 2 * (m - 1) ^ 2 * (m - 8)) :=
          Int.mul_nonneg (countParasF3_nonneg n S)
            (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hm2) hq2) (by omega))
        omega
      · have hk4b : (S.length == 4) = false := beq_false_of_ne hk4
        simp only [hk4b, Bool.false_eq_true, ↓reduceIte]
        by_cases hk5 : S.length = 5
        · simp only [hk5, beq_self_eq_true, ↓reduceIte]
          have hs5 : countS5F3 n S ≤ 324 := countS5F3_le_324 n (by omega)
          have t2 : 0 ≤ countParasF3 n S * (8 * m * (m - 1) ^ 2 * (m - 8)) :=
            Int.mul_nonneg (countParasF3_nonneg n S)
              (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hq2) (by omega))
          have hfac : 0 ≤ 8 * m * (m - 8) := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
          have hdiff : countS5F3 n S * (8 * m * (m - 1) * (m - 8)) ≤ 8 * m * (m - 1) ^ 3 * (m - 8) := by
            have h1 : countS5F3 n S * (m - 1) ≤ (m - 1) ^ 3 := by
              have hc : countS5F3 n S * (m - 1) ≤ 361 * (m - 1) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            have h2 := Int.mul_le_mul_of_nonneg_right h1 hfac
            have eL : countS5F3 n S * (m - 1) * (8 * m * (m - 8)) = countS5F3 n S * (8 * m * (m - 1) * (m - 8)) := by ac_rfl
            have eR : (m - 1) ^ 3 * (8 * m * (m - 8)) = 8 * m * (m - 1) ^ 3 * (m - 8) := by ac_rfl
            omega
          omega
        · have hk5b : (S.length == 5) = false := beq_false_of_ne hk5
          simp only [hk5b, Bool.false_eq_true, ↓reduceIte]
          by_cases hk6 : S.length = 6
          · simp only [hk6, beq_self_eq_true, ↓reduceIte]
            have hs5 : countS5F3 n S ≤ 324 := countS5F3_le_324 n (by omega)
            have t2 : 0 ≤ countParasF3 n S * (8 * (m - 1) ^ 2 * (m - 8)) :=
              Int.mul_nonneg (countParasF3_nonneg n S)
                (Int.mul_nonneg (Int.mul_nonneg (by omega) hq2) (by omega))
            have t4 : 0 ≤ count6SplitsF3 n S * (8 * (m - 8)) :=
              Int.mul_nonneg (count6SplitsF3_nonneg n S) (Int.mul_nonneg (by omega) (by omega))
            have hfac : 0 ≤ 8 * (m - 8) := Int.mul_nonneg (by omega) (by omega)
            have hdiff : countS5F3 n S * (8 * (m - 1) * (m - 8)) ≤ 8 * (m - 1) ^ 3 * (m - 8) := by
              have h1 : countS5F3 n S * (m - 1) ≤ (m - 1) ^ 3 := by
                have hc : countS5F3 n S * (m - 1) ≤ 361 * (m - 1) :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
                omega
              have h2 := Int.mul_le_mul_of_nonneg_right h1 hfac
              have eL : countS5F3 n S * (m - 1) * (8 * (m - 8)) = countS5F3 n S * (8 * (m - 1) * (m - 8)) := by ac_rfl
              have eR : (m - 1) ^ 3 * (8 * (m - 8)) = 8 * (m - 1) ^ 3 * (m - 8) := by ac_rfl
              omega
            omega
          · have hk6b : (S.length == 6) = false := beq_false_of_ne hk6
            simp only [hk6b, Bool.false_eq_true, ↓reduceIte]
            exact Int.le_refl 0
  · exact Int.le_refl 0

theorem sumF3_nodup_eq_of_mem_iff {n : Nat} {S T : List Nat}
    (hS : S.Nodup) (hT : T.Nodup) (hiff : ∀ x, x ∈ S ↔ x ∈ T) :
    sumF3 n S = sumF3 n T := by
  induction S generalizing T with
  | nil =>
    cases T with
    | nil => rfl
    | cons z _ => exact nomatch ((hiff z).mpr (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.nodup_cons] at hS
    have haT : a ∈ T := (hiff a).mp (List.mem_cons_self ..)
    have herase : ∀ (Z : List Nat), a ∈ Z → sumF3 n Z = f3Add n a (sumF3 n (Z.erase a)) := by
      intro Z haZ
      induction Z with
      | nil => nomatch haZ
      | cons b bs ihZ =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, sumF3]
        · have habs : a ∈ bs := by
            rcases List.mem_cons.mp haZ with rfl | h
            · exact absurd rfl hba
            · exact h
          have hne : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumF3]
          rw [ihZ habs]; ac_rfl
    rw [sumF3, herase T haT]
    congr 1
    apply ih hS.2 (hT.erase a)
    intro z
    have hmemE : z ∈ T.erase a ↔ z ∈ T ∧ z ≠ a := by
      constructor
      · intro hz
        have hne : z ≠ a := fun h => by subst h; exact List.Nodup.not_mem_erase hT hz
        exact ⟨List.mem_of_mem_erase hz, hne⟩
      · rintro ⟨hzT, hne⟩; exact (List.mem_erase_of_ne hne).mpr hzT
    rw [hmemE, ← hiff z, List.mem_cons]
    exact ⟨fun hz => ⟨Or.inr hz, fun h => hS.1 (h ▸ hz)⟩,
           fun ⟨h, hne⟩ => by rcases h with rfl | hz; exact absurd rfl hne; exact hz⟩

theorem muCap3_nodup_eq {n : Nat} {m : Int} {S T : List Nat}
    (hS : S.Nodup) (hT : T.Nodup) (hiff : ∀ x, x ∈ S ↔ x ∈ T) :
    muCap3 n m S = muCap3 n m T := by
  have hlen : S.length = T.length := by
    have h1 := nodup_length_le_of_subset S T hS (fun x hx => (hiff x).mp hx)
    have h2 := nodup_length_le_of_subset T S hT (fun x hx => (hiff x).mpr hx)
    omega
  have hl := hasLineF3Bool_mem_iff (n := n) hiff
  have hp : para8 n S = para8 n T := by
    unfold para8
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro a _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro b _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro c _
    exact sumList_nodup_eq_of_mem_iff hS hT hiff _
  have hs5 : s5_24 n S = s5_24 n T := by
    unfold s5_24
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro a _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro b _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro c _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro d _
    exact sumList_nodup_eq_of_mem_iff hS hT hiff _
  have hsp : split72 n S = split72 n T := by
    unfold split72
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro a _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro b _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro c _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro d _
    rw [sumList_nodup_eq_of_mem_iff hS hT hiff]; apply sumList_congr; intro e _
    exact sumList_nodup_eq_of_mem_iff hS hT hiff _
  have hsf := sumF3_nodup_eq_of_mem_iff (n := n) hS hT hiff
  unfold muCap3 countParasF3 countS5F3 count6SplitsF3
  rw [hl, hlen, hp, hs5, hsp, hsf]

/-! ## Section 2. Exact Möbius Transform & Collinear-Row Zeroing -/

/-- Matrix entry `M_U(n, m, A, B)` in the centered Möbius basis `U_A = mobiusU (3^n) 3 1 m v A`. -/
def MU_eval (n : Nat) (m : Int) (A B : List Nat) : Int :=
  sumList (powerList A) fun I =>
    sumList (powerList B) fun J =>
      (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
      m ^ (I.length + J.length) *
      muCap3 n m (unionSorted I J)

theorem MU_eval_symm (n : Nat) (m : Int) {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    MU_eval n m A B = MU_eval n m B A := by
  unfold MU_eval
  rw [sumList_swap]
  apply sumList_congr; intro J hJ
  apply sumList_congr; intro I hI
  obtain ⟨hIp, _⟩ := (mem_powerList_iff hA).mp hI
  obtain ⟨hJp, _⟩ := (mem_powerList_iff hB).mp hJ
  rw [unionSorted_comm hIp hJp, Nat.add_comm (A.length - I.length), Nat.add_comm I.length J.length]

/-- Exact Möbius quadratic identity:
    `m^6 * quadLasserre N 3 μ v = ∑_{A, B ∈ allSubsetsUpTo N 3} U_A(v) * U_B(v) * M_U(A, B)`. -/
theorem quad_eq_sum_MU_eval (n : Nat) (m : Int) (v : List Nat → Int) :
    m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v =
    sumList (allSubsetsUpTo (3 ^ n) 3) (fun A =>
      sumList (allSubsetsUpTo (3 ^ n) 3) (fun B =>
        mobiusU (3 ^ n) 3 1 m v A * mobiusU (3 ^ n) 3 1 m v B * MU_eval n m A B)) := by
  let R := allSubsetsUpTo (3 ^ n) 3
  -- Absorb `m^6` into `(m^{3-|I|} v_I) * (m^{3-|J|} v_J) * m^{|I|+|J|}`!
  have h1 : m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v =
      sumList R (fun I => sumList R (fun J =>
        (m ^ (3 - I.length) * v I) * (m ^ (3 - J.length) * v J) *
        (m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)))) := by
    unfold quadLasserre
    rw [← sumList_mul_left]
    apply sumList_congr; intro I hI
    rw [← sumList_mul_left]
    apply sumList_congr; intro J hJ
    obtain ⟨_, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    obtain ⟨_, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
    have hexp : 6 = (3 - I.length) + (3 - J.length) + (I.length + J.length) := by omega
    have hmp : m ^ 6 = m ^ (3 - I.length) * m ^ (3 - J.length) * m ^ (I.length + J.length) := by
      rw [← Int.pow_add, ← Int.pow_add, ← hexp]
    calc m ^ 6 * (v I * v J * muCap3 n m (unionSorted I J))
        = (m ^ (3 - I.length) * m ^ (3 - J.length) * m ^ (I.length + J.length)) *
          (v I * v J * muCap3 n m (unionSorted I J)) := by rw [hmp]
      _ = (m ^ (3 - I.length) * v I) * (m ^ (3 - J.length) * v J) *
          (m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)) := by ac_rfl
  rw [h1]
  -- Substitute `mobius_inversion 1 m v` for BOTH `I` and `J`, then swap `(A, B)` outside!
  have hstep : ∀ I ∈ R, ∀ J ∈ R,
      (m ^ (3 - I.length) * v I) * (m ^ (3 - J.length) * v J) *
        (m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)) =
      sumList R (fun A => sumList R (fun B =>
        mobiusU (3 ^ n) 3 1 m v A * mobiusU (3 ^ n) 3 1 m v B *
        (if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)
        else 0))) := by
    intro I hI J hJ
    rw [← mobius_inversion (1 : Int) m v hI, ← mobius_inversion (1 : Int) m v hJ]
    rw [← sumList_mul_right, ← sumList_mul_right]
    apply sumList_congr; intro A _
    rw [← sumList_mul_left, ← sumList_mul_right]
    apply sumList_congr; intro B _
    cases hIA : I.all (fun x => decide (x ∈ A)) <;>
      cases hJB : J.all (fun x => decide (x ∈ B)) <;>
      simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        Int.zero_mul, Int.mul_zero]
    rw [Int.pow_add (-1 : Int) (A.length - I.length) (B.length - J.length)]; ac_rfl
  have h2 : sumList R (fun I => sumList R (fun J =>
        (m ^ (3 - I.length) * v I) * (m ^ (3 - J.length) * v J) *
        (m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)))) =
      sumList R (fun A => sumList R (fun B =>
        mobiusU (3 ^ n) 3 1 m v A * mobiusU (3 ^ n) 3 1 m v B *
        sumList R (fun I => sumList R (fun J =>
          if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) then
            (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
            m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)
          else 0)))) := by
    rw [sumList_congr (fun I hI => sumList_congr (fun J hJ => hstep I hI J hJ))]
    rw [sumList_congr (fun I _ => sumList_swap R R _), sumList_swap R R _]
    apply sumList_congr; intro A _
    rw [sumList_congr (fun I _ => sumList_swap R R _), sumList_swap R R _]
    apply sumList_congr; intro B _
    rw [← sumList_mul_left]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left]
  rw [h2]
  apply sumList_congr; intro A hA
  apply sumList_congr; intro B hB
  congr 1
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  -- Restrict outer `I ∈ R` to `I ∈ powerList A` and inner `J ∈ R` to `J ∈ powerList B`!
  have hsubR : ∀ {X : List Nat}, IsCanonSet (3 ^ n) X → X.length ≤ 3 →
      ∀ Y ∈ powerList X, Y ∈ R := by
    intro X hXc hXlen Y hY
    obtain ⟨hYp, hYs⟩ := (mem_powerList_iff hXc.1).mp hY
    apply mem_allSubsetsUpTo.mpr
    refine ⟨⟨hYp, fun z hz => hXc.2 z (hYs z hz)⟩, ?_⟩
    have := nodup_length_le_of_subset Y X (pairwise_lt_nodup hYp) hYs
    omega
  have hfilt : ∀ {X : List Nat} (hXc : IsCanonSet (3 ^ n) X) (hXlen : X.length ≤ 3) (g : List Nat → Int),
      sumList R (fun Y => if Y.all (fun x => decide (x ∈ X)) then g Y else 0) =
      sumList (powerList X) g := by
    intro X hXc hXlen g
    rw [sumList_filter_add R (fun Y => Y.all (fun x => decide (x ∈ X))) _]
    have h0 : sumList (R.filter (fun Y => !(Y.all (fun x => decide (x ∈ X)))))
        (fun Y => if Y.all (fun x => decide (x ∈ X)) then g Y else 0) = 0 := by
      apply sumList_eq_zero; intro Y hY
      simp only [List.mem_filter, Bool.not_eq_true'] at hY
      rw [hY.2]; rfl
    rw [h0, Int.add_zero]
    rw [sumList_congr (g := g) (fun Y hY => by
      simp only [List.mem_filter] at hY; simp [hY.2])]
    apply sumList_nodup_eq_of_mem_iff ((allSubsetsUpTo_nodup (3 ^ n) 3).filter _) (powerList_nodup hXc.1)
    intro Y
    simp only [List.mem_filter, mem_powerList_iff hXc.1, List.all_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hYR, hsub⟩; exact ⟨(mem_allSubsetsUpTo.mp hYR).1.1, hsub⟩
    · rintro ⟨hYp, hsub⟩
      exact ⟨hsubR hXc hXlen Y ((mem_powerList_iff hXc.1).mpr ⟨hYp, hsub⟩), hsub⟩
  have hI_rw : ∀ I ∈ R,
      sumList R (fun J =>
        if I.all (fun x => decide (x ∈ A)) && J.all (fun x => decide (x ∈ B)) then
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          m ^ (I.length + J.length) * muCap3 n m (unionSorted I J)
        else 0) =
      if I.all (fun x => decide (x ∈ A)) then
        sumList (powerList B) (fun J =>
          (-1 : Int) ^ (A.length - I.length + (B.length - J.length)) *
          m ^ (I.length + J.length) * muCap3 n m (unionSorted I J))
      else 0 := by
    intro I _
    cases hIA : I.all (fun x => decide (x ∈ A))
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, sumList_zero]
    · simp only [Bool.true_and, ↓reduceIte]
      exact hfilt hBc hBlen _
  rw [sumList_congr hI_rw, hfilt hAc hAlen _]
  rfl

/-- Zeroing out collinear triples leaves `quadLasserre (3^n) 3 (muCap3 n m) v` identically unchanged,
    and ensures `mobiusU` vanishes on every collinear row `A`. -/
def zeroLines (n : Nat) (v : List Nat → Int) (I : List Nat) : Int :=
  if hasLineF3Bool n I then 0 else v I

theorem quad_zeroLines_eq (n : Nat) (m : Int) (v : List Nat → Int) :
    quadLasserre (3 ^ n) 3 (muCap3 n m) v =
    quadLasserre (3 ^ n) 3 (muCap3 n m) (zeroLines n v) := by
  unfold quadLasserre
  apply sumList_congr; intro I _
  apply sumList_congr; intro J _
  unfold zeroLines
  cases hI : hasLineF3Bool n I
  · cases hJ : hasLineF3Bool n J
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_mul]
      have hU : hasLineF3Bool n (unionSorted I J) = true :=
        hasLineF3Bool_mono (fun x hx => (mem_unionSorted I J x).mpr (Or.inr hx)) hJ
      unfold muCap3; rw [hU]; simp
  · simp only [↓reduceIte, Int.zero_mul]
    have hU : hasLineF3Bool n (unionSorted I J) = true :=
      hasLineF3Bool_mono (fun x hx => (mem_unionSorted I J x).mpr (Or.inl hx)) hI
    unfold muCap3; rw [hU]; simp

theorem mobiusU_zeroLines_eq_zero_of_line (n : Nat) (m : Int) (v : List Nat → Int)
    {A : List Nat} (_hA : A ∈ allSubsetsUpTo (3 ^ n) 3) (hL : hasLineF3Bool n A = true) :
    mobiusU (3 ^ n) 3 1 m (zeroLines n v) A = 0 := by
  unfold mobiusU
  apply sumList_eq_zero; intro I hI
  by_cases hsub : A.all (fun x => decide (x ∈ I)) = true
  · rw [ite_eq_left hsub]
    have hAI : ∀ x ∈ A, x ∈ I := fun x hx => of_decide_eq_true (List.all_eq_true.mp hsub x hx)
    have hIL : hasLineF3Bool n I = true := hasLineF3Bool_mono hAI hL
    unfold zeroLines; rw [hIL]; simp
  · have hbf : A.all (fun x => decide (x ∈ I)) = false := by
      cases h : A.all (fun x => decide (x ∈ I)); rfl; exact absurd h hsub
    rw [hbf]; rfl

/-! ## Section 3. The 7 Explicit Non-Negative Integer Squares & Bilinear Matrix `QU_eval` -/

/-- Generic sparse-support bilinear square identity:
    `w * ∑_{ι ∈ Idx} (∑_{A ∈ Rows} coeff(f A, ι) * U A)^2 = ∑_{A, B ∈ Rows} U A * U B * (w * dot(f A, f B))`. -/
def coeffOfPairs {α : Type} [DecidableEq α] (ps : List (α × Int)) (ι : α) : Int :=
  sumList ps (fun p => if p.1 = ι then p.2 else 0)

def dotOfPairs {α : Type} [DecidableEq α] (psA psB : List (α × Int)) : Int :=
  sumList psA (fun p => sumList psB (fun q => if p.1 = q.1 then p.2 * q.2 else 0))

theorem sumList_coeffOfPairs_mul {α : Type} [DecidableEq α]
    {Idx : List α} (hIdx : Idx.Nodup)
    (psA psB : List (α × Int))
    (hA : ∀ p ∈ psA, p.1 ∈ Idx) :
    sumList Idx (fun ι => coeffOfPairs psA ι * coeffOfPairs psB ι) = dotOfPairs psA psB := by
  unfold coeffOfPairs dotOfPairs
  have h1 : ∀ ι ∈ Idx,
      sumList psA (fun p => if p.1 = ι then p.2 else 0) *
      sumList psB (fun q => if q.1 = ι then q.2 else 0) =
      sumList psA (fun p => sumList psB (fun q =>
        if p.1 = ι then (if q.1 = ι then p.2 * q.2 else 0) else 0)) := by
    intro ι _
    rw [← sumList_mul_right]
    apply sumList_congr; intro p _
    by_cases hp : p.1 = ι
    · rw [ite_eq_left hp, ← sumList_mul_left]
      apply sumList_congr; intro q _
      rw [ite_eq_left hp]
      by_cases hq : q.1 = ι <;> simp [hq]
    · rw [ite_eq_right hp, Int.zero_mul]
      symm; apply sumList_eq_zero; intro q _; rw [ite_eq_right hp]
  rw [sumList_congr h1, sumList_swap]
  apply sumList_congr; intro p hp
  rw [sumList_swap]
  apply sumList_congr; intro q _
  have hinner : sumList Idx (fun ι => if p.1 = ι then (if q.1 = ι then p.2 * q.2 else 0) else 0) =
      sumList Idx (fun ι => if ι = p.1 then (if p.1 = q.1 then p.2 * q.2 else 0) else 0) := by
    apply sumList_congr; intro ι _
    by_cases hpi : p.1 = ι
    · subst hpi
      rw [ite_eq_left rfl, ite_eq_left rfl]
      by_cases hpq : p.1 = q.1
      · rw [ite_eq_left hpq, ite_eq_left hpq.symm]
      · rw [ite_eq_right hpq, ite_eq_right (Ne.symm hpq)]
    · rw [ite_eq_right hpi, ite_eq_right (Ne.symm hpi)]
  rw [hinner, sumList_single hIdx (hA p hp) (fun _ => if p.1 = q.1 then p.2 * q.2 else 0)]

theorem weighted_sumSq_eq_bilinear {α : Type} [DecidableEq α]
    (Rows : List (List Nat)) {Idx : List α} (hIdx : Idx.Nodup)
    (w : Int) (f : List Nat → List (α × Int))
    (hf : ∀ A ∈ Rows, ∀ p ∈ f A, p.1 ∈ Idx) (U : List Nat → Int) :
    w * sumList Idx (fun ι =>
      let L := sumList Rows (fun A => U A * coeffOfPairs (f A) ι)
      L * L) =
    sumList Rows (fun A => sumList Rows (fun B =>
      U A * U B * (w * dotOfPairs (f A) (f B)))) := by
  have hexp : ∀ ι ∈ Idx,
      (sumList Rows (fun A => U A * coeffOfPairs (f A) ι)) *
      (sumList Rows (fun B => U B * coeffOfPairs (f B) ι)) =
      sumList Rows (fun A => sumList Rows (fun B =>
        U A * U B * (coeffOfPairs (f A) ι * coeffOfPairs (f B) ι))) := by
    intro ι _
    rw [← sumList_mul_right]
    apply sumList_congr; intro A _
    rw [← sumList_mul_left]
    apply sumList_congr; intro B _
    ac_rfl
  dsimp only
  rw [sumList_congr hexp, sumList_swap]
  rw [← sumList_mul_left]
  apply sumList_congr; intro A hA
  rw [sumList_swap, ← sumList_mul_left]
  apply sumList_congr; intro B _
  have hfact : sumList Idx (fun ι => w * (U A * U B * (coeffOfPairs (f A) ι * coeffOfPairs (f B) ι))) =
      U A * U B * (w * sumList Idx (fun ι => coeffOfPairs (f A) ι * coeffOfPairs (f B) ι)) := by
    rw [sumList_mul_left, sumList_mul_left]; ac_rfl
  rw [← sumList_mul_left, hfact, sumList_coeffOfPairs_mul hIdx (f A) (f B) (hf A hA)]

-- Explicit index domains for the 7 squares:
def idxSpace1 (n : Nat) : List Nat := List.range (3 ^ n)
def idxSpace2 (n : Nat) : List (Nat × Nat) :=
  (List.range (3 ^ n)).flatMap fun x => (List.range (3 ^ n)).map fun y => (x, y)

theorem idxSpace1_nodup (n : Nat) : (idxSpace1 n).Nodup := List.nodup_range
theorem mem_idxSpace1 {n x : Nat} (hx : x < 3 ^ n) : x ∈ idxSpace1 n := List.mem_range.mpr hx

theorem idxSpace2_nodup (n : Nat) : (idxSpace2 n).Nodup := by
  unfold idxSpace2
  have hgen : ∀ (xs ys : List Nat), xs.Nodup → ys.Nodup →
      (xs.flatMap fun x => ys.map fun y => (x, y)).Nodup := by
    intro xs ys hxs hys
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hxs.2, ?_⟩
      · exact hys.map (f := fun y => (a, y)) (fun _ _ hne heq => hne (Prod.mk.inj heq).2)
      · intro p hp1 q hp2 heq
        subst heq
        rcases List.mem_map.mp hp1 with ⟨y1, _, rfl⟩
        rcases List.mem_flatMap.mp hp2 with ⟨b, hb, hp2'⟩
        rcases List.mem_map.mp hp2' with ⟨y2, _, heq2⟩
        have hab := (Prod.mk.inj heq2).1
        subst hab; exact hxs.1 hb
  exact hgen _ _ List.nodup_range List.nodup_range

theorem mem_idxSpace2 {n x y : Nat} (hx : x < 3 ^ n) (hy : y < 3 ^ n) :
    (x, y) ∈ idxSpace2 n := by
  unfold idxSpace2
  exact List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hx, List.mem_map.mpr ⟨y, List.mem_range.mpr hy, rfl⟩⟩

-- Sparse-pair definitions for the 7 squares on `F_3^n`:
def pairsQ0 (A : List Nat) : List (Nat × Int) :=
  match A with | [] => [(0, 1)] | _ => []

def pairsQ1z (n : Nat) (m : Int) (A : List Nat) : List (Nat × Int) :=
  match A with
  | [x] => [(x, (m - 1) ^ 2)]
  | [a, b] => [(f3Third n a b, -(m - 1))]
  | [a, b, c] =>
    [(f3Sub n (f3Add n a b) c, 1),
     (f3Sub n (f3Add n a c) b, 1),
     (f3Sub n (f3Add n b c) a, 1)]
  | _ => []

def pairsQ1d (n : Nat) (m : Int) (A : List Nat) : List (Nat × Int) :=
  match A with
  | [a, b] => [(f3Sub n b a, m - 1), (f3Sub n a b, m - 1)]
  | [a, b, c] =>
    let s := f3Add n (f3Add n a b) c
    if s == 0 then [] else [(s, -1), (f3Neg n s, -1)]
  | _ => []

def pairsQ2line (n : Nat) (A : List Nat) : List ((Nat × Nat) × Int) :=
  match A with
  | [a, b] =>
    let c := f3Third n a b
    [((a, b), 1), ((a, c), -1), ((b, a), 1), ((b, c), -1)]
  | _ => []

def pairsQ2xz (n : Nat) (m : Int) (A : List Nat) : List ((Nat × Nat) × Int) :=
  let c2 := m * (m - 1) * (m - 8)
  let cu := -((m - 1) ^ 2)
  match A with
  | [a, b] => [((a, b), c2), ((b, a), c2)]
  | [a, b, c] =>
    let w1 := f3Third n b c; let w2 := f3Third n a c; let w3 := f3Third n a b
    let z1 := f3Sub n (f3Add n a b) c
    let z2 := f3Sub n (f3Add n a c) b
    let z3 := f3Sub n (f3Add n b c) a
    [((a, w1), cu), ((w1, a), cu), ((b, w2), cu), ((w2, b), cu), ((c, w3), cu), ((w3, c), cu),
     ((a, z1), m), ((z1, a), m), ((a, z2), m), ((z2, a), m), ((a, z3), m), ((z3, a), m),
     ((b, z1), m), ((z1, b), m), ((b, z2), m), ((z2, b), m), ((b, z3), m), ((z3, b), m),
     ((c, z1), m), ((z1, c), m), ((c, z2), m), ((z2, c), m), ((c, z3), m), ((z3, c), m)]
  | _ => []

def pairsQ2il (n : Nat) (m : Int) (A : List Nat) : List ((Nat × Nat) × Int) :=
  match A with
  | [a, b] => [((a, b), 2 * m ^ 2), ((b, a), 2 * m ^ 2)]
  | [a, b, c] =>
    let a1 := f3Third n b c; let b1 := f3Third n a1 a
    let a2 := f3Third n a c; let b2 := f3Third n a2 b
    let a3 := f3Third n a b; let b3 := f3Third n a3 c
    let t12 := f3Third n a b; let t13 := f3Third n a c; let t23 := f3Third n b c
    let q := m - 1
    [((a1, b1), 2 * q), ((a2, b2), 2 * q), ((a3, b3), 2 * q),
     ((t12, t13), q), ((t13, t12), q),
     ((t12, t23), q), ((t23, t12), q),
     ((t13, t23), q), ((t23, t13), q)]
  | _ => []

def pairsQzd (n : Nat) (A : List Nat) : List ((Nat × Nat) × Int) :=
  match A with
  | [a, b, c] =>
    [((a, f3Sub n c b), 1), ((a, f3Sub n b c), 1),
     ((b, f3Sub n c a), 1), ((b, f3Sub n a c), 1),
     ((c, f3Sub n b a), 1), ((c, f3Sub n a b), 1)]
  | _ => []

def wQ0 (m : Int) : Int := D0 m
def wQ1z (m : Int) : Int := 8 * m ^ 6 * (m - 8)
def wQ1d (m : Int) : Int := 4 * m ^ 6 * (m - 8)
def wQ2line (m : Int) : Int := 4 * m ^ 6 * (m - 1) ^ 2 * (m - 8) * ((m - 2) * (m - 1) + 1)
def wQ2xz (m : Int) : Int := 4 * m ^ 5 * (m - 1)
def wQ2il (m : Int) : Int := 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8)
def wQzd (m : Int) : Int := 4 * m ^ 6 * (m - 1) ^ 3 * (m - 8)
def wRem2 (m : Int) : Int := m ^ 3 * polyEval sREM2_U (m - 20)

def samePairNat (A B : List Nat) : Bool :=
  match A, B with
  | [a, b], [c, d] => (a == c && b == d) || (a == d && b == c)
  | _, _ => false

/-- Complete 7-square + diagonal-remainder bilinear matrix `QU_eval n m A B`. -/
def QU_eval (n : Nat) (m : Int) (A B : List Nat) : Int :=
  wQ0 m * dotOfPairs (pairsQ0 A) (pairsQ0 B) +
  wQ1z m * dotOfPairs (pairsQ1z n m A) (pairsQ1z n m B) +
  wQ1d m * dotOfPairs (pairsQ1d n m A) (pairsQ1d n m B) +
  wQ2line m * dotOfPairs (pairsQ2line n A) (pairsQ2line n B) +
  (if samePairNat A B then wRem2 m else 0) +
  wQ2xz m * dotOfPairs (pairsQ2xz n m A) (pairsQ2xz n m B) +
  wQ2il m * dotOfPairs (pairsQ2il n m A) (pairsQ2il n m B) +
  wQzd m * dotOfPairs (pairsQzd n A) (pairsQzd n B)

def RU_eval (n : Nat) (m : Int) (A B : List Nat) : Int :=
  MU_eval n m A B - QU_eval n m A B

/-- Explicit 7-square non-negative SoS form on `Rows = allSubsetsUpTo (3^n) 3`. -/
def Q7_form (n : Nat) (m : Int) (U : List Nat → Int) : Int :=
  let Rows := allSubsetsUpTo (3 ^ n) 3
  wQ0 m * sumList (idxSpace1 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ0 A) ι); L * L) +
  wQ1z m * sumList (idxSpace1 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ1z n m A) ι); L * L) +
  wQ1d m * sumList (idxSpace1 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ1d n m A) ι); L * L) +
  wQ2line m * sumList (idxSpace2 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ2line n A) ι); L * L) +
  wQ2xz m * sumList (idxSpace2 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ2xz n m A) ι); L * L) +
  wQ2il m * sumList (idxSpace2 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQ2il n m A) ι); L * L) +
  wQzd m * sumList (idxSpace2 n) (fun ι => let L := sumList Rows (fun A => U A * coeffOfPairs (pairsQzd n A) ι); L * L)

theorem Q7_form_nonneg (n : Nat) {m : Int} (hm : 20 ≤ m) (U : List Nat → Int) :
    0 ≤ Q7_form n m U := by
  unfold Q7_form
  have hw0 : 0 ≤ wQ0 m := Int.le_of_lt (D0_pos hm)
  have hm3 : 0 ≤ m ^ 3 := pow_nonneg_int (by omega) 3
  have hm5 : 0 ≤ m ^ 5 := pow_nonneg_int (by omega) 5
  have hm6 : 0 ≤ m ^ 6 := pow_nonneg_int (by omega) 6
  have hq2 : 0 ≤ (m - 1) ^ 2 := pow_nonneg_int (by omega) 2
  have hq3 : 0 ≤ (m - 1) ^ 3 := pow_nonneg_int (by omega) 3
  have hw1z : 0 ≤ wQ1z m := Int.mul_nonneg (Int.mul_nonneg (by omega) hm6) (by omega)
  have hw1d : 0 ≤ wQ1d m := Int.mul_nonneg (Int.mul_nonneg (by omega) hm6) (by omega)
  have hw2l : 0 ≤ wQ2line m := by
    unfold wQ2line
    have h1 : 0 ≤ (m - 2) * (m - 1) + 1 := by
      have := Int.mul_nonneg (by omega : (0 : Int) ≤ m - 2) (by omega : (0 : Int) ≤ m - 1); omega
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hm6) hq2) (by omega)) h1
  have hw2x : 0 ≤ wQ2xz m := Int.mul_nonneg (Int.mul_nonneg (by omega) hm5) (by omega)
  have hw2i : 0 ≤ wQ2il m := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hm3) hq3) (by omega)
  have hwzd : 0 ≤ wQzd m := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) hm6) hq3) (by omega)
  dsimp only
  apply Int.add_nonneg
  · apply Int.add_nonneg
    · apply Int.add_nonneg
      · apply Int.add_nonneg
        · apply Int.add_nonneg
          · apply Int.add_nonneg
            · exact Int.mul_nonneg hw0 (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
            · exact Int.mul_nonneg hw1z (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
          · exact Int.mul_nonneg hw1d (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
        · exact Int.mul_nonneg hw2l (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
      · exact Int.mul_nonneg hw2x (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
    · exact Int.mul_nonneg hw2i (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)
  · exact Int.mul_nonneg hwzd (sumList_nonneg fun _ _ => HigherOrderLasserreBarrier.sq_nonneg _)

theorem Q7_plus_rem2_eq_bilinear (n : Nat) (m : Int) (U : List Nat → Int) :
    Q7_form n m U + wRem2 m * sumList (allSubsetsUpTo (3 ^ n) 3) (fun A => if A.length == 2 then U A * U A else 0) =
    sumList (allSubsetsUpTo (3 ^ n) 3) (fun A =>
      sumList (allSubsetsUpTo (3 ^ n) 3) (fun B => U A * U B * QU_eval n m A B)) := by
  let Rows := allSubsetsUpTo (3 ^ n) 3
  have hQ0 : ∀ A ∈ Rows, ∀ p ∈ pairsQ0 A, p.1 ∈ idxSpace1 n := by
    intro A _ p hp; unfold pairsQ0 at hp; split at hp
    · simp at hp; subst hp; exact mem_idxSpace1 (pow3_pos n)
    · cases hp
  have hQ1z : ∀ A ∈ Rows, ∀ p ∈ pairsQ1z n m A, p.1 ∈ idxSpace1 n := by
    intro A hA p hp; obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    unfold pairsQ1z at hp; split at hp
    · simp at hp; subst hp; exact mem_idxSpace1 (hAc.2 _ (List.mem_cons_self ..))
    · simp at hp; subst hp; exact mem_idxSpace1 (f3Third_lt n _ _)
    · simp at hp; rcases hp with rfl | rfl | rfl <;> exact mem_idxSpace1 (f3Sub_lt n _ _)
    · cases hp
  have hQ1d : ∀ A ∈ Rows, ∀ p ∈ pairsQ1d n m A, p.1 ∈ idxSpace1 n := by
    intro A _ p hp; unfold pairsQ1d at hp; split at hp
    · simp at hp; rcases hp with rfl | rfl <;> exact mem_idxSpace1 (f3Sub_lt n _ _)
    · dsimp only at hp; split at hp
      · cases hp
      · simp at hp; rcases hp with rfl | rfl
        · exact mem_idxSpace1 (f3Add_lt n _ _)
        · exact mem_idxSpace1 (f3Neg_lt n _)
    · cases hp
  have hQ2l : ∀ A ∈ Rows, ∀ p ∈ pairsQ2line n A, p.1 ∈ idxSpace2 n := by
    intro A hA p hp; obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    match A with
    | [a, b] =>
      have ha : a < 3 ^ n := hAc.2 a (by simp)
      have hb : b < 3 ^ n := hAc.2 b (by simp)
      simp only [pairsQ2line, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact mem_idxSpace2 ha hb
      · exact mem_idxSpace2 ha (f3Third_lt n a b)
      · exact mem_idxSpace2 hb ha
      · exact mem_idxSpace2 hb (f3Third_lt n a b)
    | [] | [_] | _ :: _ :: _ :: _ => simp [pairsQ2line] at hp
  have hQ2x : ∀ A ∈ Rows, ∀ p ∈ pairsQ2xz n m A, p.1 ∈ idxSpace2 n := by
    intro A hA p hp; obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    match A with
    | [a, b] =>
      have ha : a < 3 ^ n := hAc.2 a (by simp); have hb : b < 3 ^ n := hAc.2 b (by simp)
      simp only [pairsQ2xz, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; exact mem_idxSpace2 ha hb; exact mem_idxSpace2 hb ha
    | [a, b, c] =>
      have ha : a < 3 ^ n := hAc.2 a (by simp)
      have hb : b < 3 ^ n := hAc.2 b (by simp)
      have hc : c < 3 ^ n := hAc.2 c (by simp)
      simp only [pairsQ2xz, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact mem_idxSpace2 (by first | assumption | exact f3Third_lt n _ _ | exact f3Sub_lt n _ _)
                            (by first | assumption | exact f3Third_lt n _ _ | exact f3Sub_lt n _ _)
    | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [pairsQ2xz] at hp
  have hQ2i : ∀ A ∈ Rows, ∀ p ∈ pairsQ2il n m A, p.1 ∈ idxSpace2 n := by
    intro A hA p hp; obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    match A with
    | [a, b] =>
      have ha : a < 3 ^ n := hAc.2 a (by simp); have hb : b < 3 ^ n := hAc.2 b (by simp)
      simp only [pairsQ2il, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl; exact mem_idxSpace2 ha hb; exact mem_idxSpace2 hb ha
    | [a, b, c] =>
      simp only [pairsQ2il, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact mem_idxSpace2 (f3Third_lt n _ _) (f3Third_lt n _ _)
    | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [pairsQ2il] at hp
  have hQzd : ∀ A ∈ Rows, ∀ p ∈ pairsQzd n A, p.1 ∈ idxSpace2 n := by
    intro A hA p hp; obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    match A with
    | [a, b, c] =>
      have ha : a < 3 ^ n := hAc.2 a (by simp)
      have hb : b < 3 ^ n := hAc.2 b (by simp)
      have hc : c < 3 ^ n := hAc.2 c (by simp)
      simp only [pairsQzd, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact mem_idxSpace2 (by assumption) (f3Sub_lt n _ _)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [pairsQzd] at hp
  have hrem : wRem2 m * sumList Rows (fun A => if A.length == 2 then U A * U A else 0) =
      sumList Rows (fun A => sumList Rows (fun B =>
        U A * U B * (if samePairNat A B then wRem2 m else 0))) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro A hA
    obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    have hsp : ∀ B ∈ Rows, samePairNat A B = true ↔ A.length = 2 ∧ B = A := by
      intro B hB; obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
      cases A with
      | nil => simp [samePairNat]
      | cons a as => cases as with
        | nil => simp [samePairNat]
        | cons b bs => cases bs with
          | nil =>
            have hab : a < b := by
              have := hAc.1; rw [List.pairwise_cons] at this; exact this.1 b (List.mem_cons_self ..)
            cases B with
            | nil => simp [samePairNat]
            | cons c cs => cases cs with
              | nil => simp [samePairNat]
              | cons d ds => cases ds with
                | nil =>
                  have hcd : c < d := by
                    have := hBc.1; rw [List.pairwise_cons] at this; exact this.1 d (List.mem_cons_self ..)
                  simp only [samePairNat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.length_cons,
                    List.length_nil, true_and, List.cons.injEq, and_true]
                  constructor
                  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exact ⟨rfl, rfl⟩; omega
                  · rintro ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
                | cons _ _ => simp [samePairNat]
          | cons _ _ => simp [samePairNat]
    by_cases hA2 : A.length = 2
    · have hA2b : (A.length == 2) = true := beq_iff_eq.mpr hA2
      rw [hA2b, ite_eq_left rfl]
      have hinner : ∀ B ∈ Rows,
          U A * U B * (if samePairNat A B then wRem2 m else 0) =
          if B = A then U A * U A * wRem2 m else 0 := by
        intro B hB
        by_cases hBA : B = A
        · subst hBA; rw [ite_eq_left ((hsp B hB).mpr ⟨hA2, rfl⟩), ite_eq_left rfl]
        · have hbf : samePairNat A B = false := by
            cases h : samePairNat A B; rfl; exact absurd ((hsp B hB).mp h).2 hBA
          rw [hbf, ite_eq_right hBA]; simp
      rw [sumList_congr hinner, sumList_single (allSubsetsUpTo_nodup (3 ^ n) 3) hA (fun _ => U A * U A * wRem2 m)]
      ac_rfl
    · have hA2b : (A.length == 2) = false := beq_false_of_ne hA2
      rw [hA2b]; simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
      symm; apply sumList_eq_zero; intro B hB
      have hbf : samePairNat A B = false := by
        cases h : samePairNat A B; rfl; exact absurd ((hsp B hB).mp h).1 hA2
      rw [hbf]; simp
  unfold Q7_form; dsimp only
  change _ = _
  rw [weighted_sumSq_eq_bilinear Rows (idxSpace1_nodup n) (wQ0 m) pairsQ0 hQ0 U,
      weighted_sumSq_eq_bilinear Rows (idxSpace1_nodup n) (wQ1z m) (pairsQ1z n m) hQ1z U,
      weighted_sumSq_eq_bilinear Rows (idxSpace1_nodup n) (wQ1d m) (pairsQ1d n m) hQ1d U,
      weighted_sumSq_eq_bilinear Rows (idxSpace2_nodup n) (wQ2line m) (pairsQ2line n) hQ2l U,
      weighted_sumSq_eq_bilinear Rows (idxSpace2_nodup n) (wQ2xz m) (pairsQ2xz n m) hQ2x U,
      weighted_sumSq_eq_bilinear Rows (idxSpace2_nodup n) (wQ2il m) (pairsQ2il n m) hQ2i U,
      weighted_sumSq_eq_bilinear Rows (idxSpace2_nodup n) (wQzd m) (pairsQzd n) hQzd U,
      hrem]
  simp only [← sumList_add]
  apply sumList_congr; intro A _
  apply sumList_congr; intro B _
  unfold QU_eval
  simp only [Int.mul_add]; omega

/-- Master exact identity in the centered basis `U = mobiusU (3^n) 3 1 m (zeroLines n v)`:
    `m^6 * quadLasserre = Q7_form + wRem2 * ∑_{|e|=2} U_e^2 + ∑_{A, B} U_A U_B R_U(A, B)`. -/
theorem quad_eq_Q7_plus_rem2_plus_RU (n : Nat) (m : Int) (v : List Nat → Int) :
    let U := mobiusU (3 ^ n) 3 1 m (zeroLines n v)
    m ^ 6 * quadLasserre (3 ^ n) 3 (muCap3 n m) v =
    Q7_form n m U +
    wRem2 m * sumList (allSubsetsUpTo (3 ^ n) 3) (fun A => if A.length == 2 then U A * U A else 0) +
    sumList (allSubsetsUpTo (3 ^ n) 3) (fun A =>
      sumList (allSubsetsUpTo (3 ^ n) 3) (fun B => U A * U B * RU_eval n m A B)) := by
  dsimp only
  rw [quad_zeroLines_eq n m v, quad_eq_sum_MU_eval n m (zeroLines n v), Q7_plus_rem2_eq_bilinear]
  rw [← sumList_add]
  apply sumList_congr; intro A _
  rw [← sumList_add]
  apply sumList_congr; intro B _
  unfold RU_eval
  rw [Int.mul_sub]; omega

/-! ## Section 4. `V5` Injective Affine Embeddings & Affine-Dimension-5 Universality -/

def f3Scale (n : Nat) (c : Trit) (v : Nat) : Nat :=
  match c with
  | .z => 0
  | .o => v
  | .t => f3Neg n v

theorem f3Scale_lt {n v : Nat} (c : Trit) (hv : v < 3 ^ n) : f3Scale n c v < 3 ^ n := by
  cases c
  · exact pow3_pos n
  · exact hv
  · exact f3Neg_lt n v

theorem f3Scale_add (n : Nat) (a b : Trit) {v : Nat} (hv : v < 3 ^ n) :
    f3Scale n (a.add b) v = f3Add n (f3Scale n a v) (f3Scale n b v) := by
  cases a <;> cases b <;>
    simp only [Trit.add, f3Scale, f3Zero_add n v hv, f3Add_zero n v hv,
      f3Zero_add n (f3Neg n v) (f3Neg_lt n v), f3Add_zero n (f3Neg n v) (f3Neg_lt n v),
      f3Add_zero n 0 (pow3_pos n), f3Add_self_eq_neg, f3Add_neg_self,
      f3Neg_neg n v hv]
  · rw [f3Add_comm, f3Add_neg_self]

theorem f3Scale_neg (n : Nat) (a : Trit) {v : Nat} (hv : v < 3 ^ n) :
    f3Scale n a.neg v = f3Neg n (f3Scale n a v) := by
  cases a
  · simp [Trit.neg, f3Scale, f3Neg_zero]
  · rfl
  · simp [Trit.neg, f3Scale, f3Neg_neg n v hv]

def linMap5 (n v0 v1 v2 v3 v4 : Nat) (x : V5) : Nat :=
  f3Add n (f3Scale n x.c0 v0)
    (f3Add n (f3Scale n x.c1 v1)
      (f3Add n (f3Scale n x.c2 v2)
        (f3Add n (f3Scale n x.c3 v3) (f3Scale n x.c4 v4))))

def affMap5 (n p0 v0 v1 v2 v3 v4 : Nat) (x : V5) : Nat :=
  f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 x)

theorem linMap5_lt (n v0 v1 v2 v3 v4 : Nat) (x : V5) :
    linMap5 n v0 v1 v2 v3 v4 x < 3 ^ n := f3Add_lt n _ _

theorem affMap5_lt (n p0 v0 v1 v2 v3 v4 : Nat) (x : V5) :
    affMap5 n p0 v0 v1 v2 v3 v4 x < 3 ^ n := f3Add_lt n _ _

theorem linMap5_zero (n v0 v1 v2 v3 v4 : Nat) :
    linMap5 n v0 v1 v2 v3 v4 V5.zero = 0 := by
  simp [linMap5, V5.zero, f3Scale, f3Add_zero n 0 (pow3_pos n)]

theorem linMap5_add {n v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x y : V5) :
    linMap5 n v0 v1 v2 v3 v4 (x.add y) =
    f3Add n (linMap5 n v0 v1 v2 v3 v4 x) (linMap5 n v0 v1 v2 v3 v4 y) := by
  unfold linMap5 V5.add
  dsimp only
  rw [f3Scale_add n _ _ h0, f3Scale_add n _ _ h1, f3Scale_add n _ _ h2,
      f3Scale_add n _ _ h3, f3Scale_add n _ _ h4]
  ac_rfl

theorem linMap5_neg {n v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x : V5) :
    linMap5 n v0 v1 v2 v3 v4 x.neg = f3Neg n (linMap5 n v0 v1 v2 v3 v4 x) := by
  unfold linMap5 V5.neg
  dsimp only
  rw [f3Scale_neg n _ h0, f3Scale_neg n _ h1, f3Scale_neg n _ h2, f3Scale_neg n _ h3, f3Scale_neg n _ h4]
  simp only [f3Neg_add]

theorem linMap5_sub {n v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x y : V5) :
    linMap5 n v0 v1 v2 v3 v4 (x.sub y) =
    f3Sub n (linMap5 n v0 v1 v2 v3 v4 x) (linMap5 n v0 v1 v2 v3 v4 y) := by
  unfold V5.sub f3Sub
  rw [linMap5_add h0 h1 h2 h3 h4, linMap5_neg h0 h1 h2 h3 h4]

-- Affine preservation of `sub`, `third`, `a + b - c`, `a + b + c`, `a + b = c + d`, `S5`, `6-splits`!
theorem f3Add_three_self (n a : Nat) : f3Add n a (f3Add n a a) = 0 := by
  rw [f3Add_self_eq_neg, f3Add_neg_self]

theorem affMap5_sub {n p0 v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x y : V5) :
    f3Sub n (affMap5 n p0 v0 v1 v2 v3 v4 x) (affMap5 n p0 v0 v1 v2 v3 v4 y) =
    linMap5 n v0 v1 v2 v3 v4 (x.sub y) := by
  rw [linMap5_sub h0 h1 h2 h3 h4]
  unfold affMap5 f3Sub
  rw [f3Neg_add]
  have hre : f3Add n (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 x))
      (f3Add n (f3Neg n p0) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 y))) =
      f3Add n (f3Add n p0 (f3Neg n p0))
        (f3Add n (linMap5 n v0 v1 v2 v3 v4 x) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 y))) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Zero_add n _ (f3Add_lt n _ _)]

theorem affMap5_third {n p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n)
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x y : V5) :
    f3Third n (affMap5 n p0 v0 v1 v2 v3 v4 x) (affMap5 n p0 v0 v1 v2 v3 v4 y) =
    affMap5 n p0 v0 v1 v2 v3 v4 (x.third y) := by
  unfold f3Third affMap5 V5.third
  rw [linMap5_neg h0 h1 h2 h3 h4, linMap5_add h0 h1 h2 h3 h4, f3Neg_add, f3Neg_add, f3Neg_add, f3Neg_add]
  have hre : f3Add n (f3Add n (f3Neg n p0) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 x)))
      (f3Add n (f3Neg n p0) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 y))) =
      f3Add n (f3Add n (f3Neg n p0) (f3Neg n p0))
        (f3Add n (f3Neg n (linMap5 n v0 v1 v2 v3 v4 x)) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 y))) := by ac_rfl
  rw [hre, f3Add_self_eq_neg, f3Neg_neg n p0 hp0]

theorem affMap5_para_pt {n p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n)
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x y z : V5) :
    f3Sub n (f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 x) (affMap5 n p0 v0 v1 v2 v3 v4 y))
            (affMap5 n p0 v0 v1 v2 v3 v4 z) =
    affMap5 n p0 v0 v1 v2 v3 v4 ((x.add y).sub z) := by
  unfold affMap5 f3Sub V5.sub
  rw [linMap5_add h0 h1 h2 h3 h4, linMap5_add h0 h1 h2 h3 h4, linMap5_neg h0 h1 h2 h3 h4, f3Neg_add]
  have hre : f3Add n (f3Add n (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 x))
        (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 y)))
      (f3Add n (f3Neg n p0) (f3Neg n (linMap5 n v0 v1 v2 v3 v4 z))) =
      f3Add n (f3Add n p0 (f3Add n p0 (f3Neg n p0)))
        (f3Add n (f3Add n (linMap5 n v0 v1 v2 v3 v4 x) (linMap5 n v0 v1 v2 v3 v4 y))
          (f3Neg n (linMap5 n v0 v1 v2 v3 v4 z))) := by ac_rfl
  rw [hre, f3Add_neg_self, f3Add_zero n p0 hp0]

/-! ## Section 4B. Subspace Injectivity (`InSub5` / `Indep5`) & Exact `RU_eval = m^3 * RU_V5` Bridge -/

theorem sumList_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (f : α → Int) :
    sumList l1 f = sumList l2 f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [sumList, ih]
  | swap x y l => simp only [sumList]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumList_append {α : Type} (l1 l2 : List α) (f : α → Int) :
    sumList (l1 ++ l2) f = sumList l1 f + sumList l2 f := by
  induction l1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    sumList (l.map g) f = sumList l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_le_sumList {α : Type} {l : List α} {f g : α → Int}
    (h : ∀ x ∈ l, f x ≤ g x) : sumList l f ≤ sumList l g := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [sumList]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem ite_01_nonneg {P Q : Prop} [Decidable P] [Decidable Q] :
    (0 : Int) ≤ if P then (if Q then 1 else 0) else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP]; by_cases hQ : Q <;> simp [hQ]
  · rw [ite_eq_right hP]; exact Int.le_refl 0

theorem ite_01_le {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P then (if Q then (1 : Int) else 0) else 0) ≤ (if P then 1 else 0) := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left hP]; by_cases hQ : Q <;> simp [hQ]
  · rw [ite_eq_right hP, ite_eq_right hP]; exact Int.le_refl 0

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter, h] <;> omega

theorem f3Add_left_cancel {n a b c : Nat} (hb : b < 3 ^ n) (hc : c < 3 ^ n)
    (heq : f3Add n a b = f3Add n a c) : b = c := by
  have h1 : f3Add n (f3Neg n a) (f3Add n a b) = f3Add n (f3Neg n a) (f3Add n a c) := by rw [heq]
  have hL : f3Add n (f3Neg n a) (f3Add n a b) = b := by
    have : f3Add n (f3Neg n a) (f3Add n a b) = f3Add n (f3Add n a (f3Neg n a)) b := by ac_rfl
    rw [this, f3Add_neg_self, f3Zero_add n b hb]
  have hR : f3Add n (f3Neg n a) (f3Add n a c) = c := by
    have : f3Add n (f3Neg n a) (f3Add n a c) = f3Add n (f3Add n a (f3Neg n a)) c := by ac_rfl
    rw [this, f3Add_neg_self, f3Zero_add n c hc]
  exact hL.symm.trans (h1.trans hR)

theorem perm_of_nodup_mem_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (hiff : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1.Perm l2 :=
  (List.perm_ext_iff_of_nodup h1 h2).mpr hiff

def InSub5 (d : Nat) (x : V5) : Prop :=
  (d ≤ 0 → x.c0 = .z) ∧ (d ≤ 1 → x.c1 = .z) ∧ (d ≤ 2 → x.c2 = .z) ∧
  (d ≤ 3 → x.c3 = .z) ∧ (d ≤ 4 → x.c4 = .z)

theorem InSub5_mono {d1 d2 : Nat} (hd : d1 ≤ d2) {x : V5} (hx : InSub5 d1 x) : InSub5 d2 x :=
  ⟨fun h => hx.1 (by omega), fun h => hx.2.1 (by omega), fun h => hx.2.2.1 (by omega),
   fun h => hx.2.2.2.1 (by omega), fun h => hx.2.2.2.2 (by omega)⟩

theorem InSub5_zero (d : Nat) : InSub5 d V5.zero :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem InSub5_add {d : Nat} {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y) :
    InSub5 d (x.add y) :=
  ⟨fun h => by simp [V5.add, hx.1 h, hy.1 h, Trit.add],
   fun h => by simp [V5.add, hx.2.1 h, hy.2.1 h, Trit.add],
   fun h => by simp [V5.add, hx.2.2.1 h, hy.2.2.1 h, Trit.add],
   fun h => by simp [V5.add, hx.2.2.2.1 h, hy.2.2.2.1 h, Trit.add],
   fun h => by simp [V5.add, hx.2.2.2.2 h, hy.2.2.2.2 h, Trit.add]⟩

theorem InSub5_neg {d : Nat} {x : V5} (hx : InSub5 d x) : InSub5 d x.neg :=
  ⟨fun h => by simp [V5.neg, hx.1 h, Trit.neg],
   fun h => by simp [V5.neg, hx.2.1 h, Trit.neg],
   fun h => by simp [V5.neg, hx.2.2.1 h, Trit.neg],
   fun h => by simp [V5.neg, hx.2.2.2.1 h, Trit.neg],
   fun h => by simp [V5.neg, hx.2.2.2.2 h, Trit.neg]⟩

theorem InSub5_sub {d : Nat} {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y) :
    InSub5 d (x.sub y) := InSub5_add hx (InSub5_neg hy)

theorem InSub5_third {d : Nat} {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y) :
    InSub5 d (x.third y) := InSub5_neg (InSub5_add hx hy)

structure Indep5 (n d v0 v1 v2 v3 v4 : Nat) : Prop where
  hv0 : v0 < 3 ^ n
  hv1 : v1 < 3 ^ n
  hv2 : v2 < 3 ^ n
  hv3 : v3 < 3 ^ n
  hv4 : v4 < 3 ^ n
  ker : ∀ x : V5, InSub5 d x → linMap5 n v0 v1 v2 v3 v4 x = 0 → x = V5.zero

theorem Indep5.lin_inj {n d v0 v1 v2 v3 v4 : Nat} (h : Indep5 n d v0 v1 v2 v3 v4)
    {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y)
    (heq : linMap5 n v0 v1 v2 v3 v4 x = linMap5 n v0 v1 v2 v3 v4 y) : x = y := by
  have hsub : linMap5 n v0 v1 v2 v3 v4 (x.sub y) = 0 := by
    rw [linMap5_sub h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, heq]
    unfold f3Sub; exact f3Add_neg_self n _
  have hz := h.ker (x.sub y) (InSub5_sub hx hy) hsub
  cases x with | mk x0 x1 x2 x3 x4 =>
  cases y with | mk y0 y1 y2 y3 y4 =>
  simp only [V5.sub, V5.add, V5.neg, V5.zero, V5.mk.injEq] at hz
  have htr : ∀ a b : Trit, a.add b.neg = .z → a = b := by
    intro a b; cases a <;> cases b <;> decide
  exact congrArg₅ V5.mk (htr x0 y0 hz.1) (htr x1 y1 hz.2.1) (htr x2 y2 hz.2.2.1)
    (htr x3 y3 hz.2.2.2.1) (htr x4 y4 hz.2.2.2.2)
where
  congrArg₅ {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
      {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2}
      (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
      f a1 b1 c1 d1 e1 = f a2 b2 c2 d2 e2 := by
    subst ha; subst hb; subst hc; subst hd; subst he; rfl

theorem Indep5.aff_inj {n d p0 v0 v1 v2 v3 v4 : Nat} (h : Indep5 n d v0 v1 v2 v3 v4)
    {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y)
    (heq : affMap5 n p0 v0 v1 v2 v3 v4 x = affMap5 n p0 v0 v1 v2 v3 v4 y) : x = y := by
  apply h.lin_inj hx hy
  have h1 := f3Add_left_cancel (linMap5_lt n v0 v1 v2 v3 v4 x) (linMap5_lt n v0 v1 v2 v3 v4 y) heq
  exact h1

theorem Indep5.lin_eq_iff {n d v0 v1 v2 v3 v4 : Nat} (h : Indep5 n d v0 v1 v2 v3 v4)
    {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y) :
    linMap5 n v0 v1 v2 v3 v4 x = linMap5 n v0 v1 v2 v3 v4 y ↔ x = y :=
  ⟨h.lin_inj hx hy, fun e => e ▸ rfl⟩

theorem Indep5.aff_eq_iff {n d p0 v0 v1 v2 v3 v4 : Nat} (h : Indep5 n d v0 v1 v2 v3 v4)
    {x y : V5} (hx : InSub5 d x) (hy : InSub5 d y) :
    affMap5 n p0 v0 v1 v2 v3 v4 x = affMap5 n p0 v0 v1 v2 v3 v4 y ↔ x = y :=
  ⟨h.aff_inj hx hy, fun e => e ▸ rfl⟩

theorem V5.beq_iff_eq (x y : V5) : x.beq y = true ↔ x = y := by
  cases x with | mk x0 x1 x2 x3 x4 =>
  cases y with | mk y0 y1 y2 y3 y4 =>
  have htr : ∀ a b : Trit, a.beq b = true ↔ a = b := by intro a b; cases a <;> cases b <;> decide
  simp [V5.beq, htr, and_assoc]

theorem V5.beq_false_iff_ne (x y : V5) : x.beq y = false ↔ x ≠ y := by
  constructor
  · intro hf heq; have := (V5.beq_iff_eq x y).mpr heq; rw [hf] at this; cases this
  · intro hne; cases hb : x.beq y; rfl; exact absurd ((V5.beq_iff_eq x y).mp hb) hne

theorem affMap5_sum3 {n p0 v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (a b c : V5) :
    f3Add n (f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 a) (affMap5 n p0 v0 v1 v2 v3 v4 b))
            (affMap5 n p0 v0 v1 v2 v3 v4 c) =
    linMap5 n v0 v1 v2 v3 v4 ((a.add b).add c) := by
  unfold affMap5
  rw [linMap5_add h0 h1 h2 h3 h4, linMap5_add h0 h1 h2 h3 h4]
  have hre :
      f3Add n (f3Add n (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 a))
        (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 b)))
        (f3Add n p0 (linMap5 n v0 v1 v2 v3 v4 c)) =
      f3Add n (f3Add n p0 (f3Add n p0 p0))
        (f3Add n (f3Add n (linMap5 n v0 v1 v2 v3 v4 a) (linMap5 n v0 v1 v2 v3 v4 b))
          (linMap5 n v0 v1 v2 v3 v4 c)) := by ac_rfl
  rw [hre, f3Add_three_self, f3Zero_add n _ (f3Add_lt n _ _)]

theorem affMap5_add2_eq_add2_iff {n d p0 v0 v1 v2 v3 v4 : Nat}
    (h : Indep5 n d v0 v1 v2 v3 v4)
    {a b c x : V5} (ha : InSub5 d a) (hb : InSub5 d b) (hc : InSub5 d c) (hx : InSub5 d x) :
    f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 a) (affMap5 n p0 v0 v1 v2 v3 v4 b) =
    f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 c) (affMap5 n p0 v0 v1 v2 v3 v4 x) ↔
    a.add b = c.add x := by
  let L := linMap5 n v0 v1 v2 v3 v4
  have hl : ∀ u v : V5,
      f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 u) (affMap5 n p0 v0 v1 v2 v3 v4 v) =
      f3Add n (f3Add n p0 p0) (L (u.add v)) := by
    intro u v; unfold affMap5; dsimp only [L]
    rw [linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]; ac_rfl
  rw [hl a b, hl c x]
  constructor
  · intro heq
    have := f3Add_left_cancel (linMap5_lt n v0 v1 v2 v3 v4 _) (linMap5_lt n v0 v1 v2 v3 v4 _) heq
    exact h.lin_inj (InSub5_add ha hb) (InSub5_add hc hx) this
  · intro heq; rw [heq]

theorem affMap5_s5_eq_iff {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4)
    {a b c x e : V5}
    (ha : InSub5 d a) (hb : InSub5 d b) (hc : InSub5 d c) (hx : InSub5 d x) (he : InSub5 d e) :
    f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 a)
      (affMap5 n p0 v0 v1 v2 v3 v4 b)) (affMap5 n p0 v0 v1 v2 v3 v4 c))
      (affMap5 n p0 v0 v1 v2 v3 v4 x)) (affMap5 n p0 v0 v1 v2 v3 v4 e)) =
    affMap5 n p0 v0 v1 v2 v3 v4 e ↔
    ((((a.add b).add c).add x).add e).neg = e := by
  let L := linMap5 n v0 v1 v2 v3 v4
  have h5 : f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (affMap5 n p0 v0 v1 v2 v3 v4 a)
      (affMap5 n p0 v0 v1 v2 v3 v4 b)) (affMap5 n p0 v0 v1 v2 v3 v4 c))
      (affMap5 n p0 v0 v1 v2 v3 v4 x)) (affMap5 n p0 v0 v1 v2 v3 v4 e)) =
      affMap5 n p0 v0 v1 v2 v3 v4 ((((a.add b).add c).add x).add e).neg := by
    unfold affMap5
    rw [linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4,
        linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4,
        linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4,
        linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4,
        linMap5_add h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    have hre :
        f3Add n (f3Add n (f3Add n (f3Add n (f3Add n p0 (L a)) (f3Add n p0 (L b)))
          (f3Add n p0 (L c))) (f3Add n p0 (L x))) (f3Add n p0 (L e)) =
        f3Add n (f3Add n (f3Add n p0 (f3Add n p0 p0)) (f3Add n p0 p0))
          (f3Add n (f3Add n (f3Add n (f3Add n (L a) (L b)) (L c)) (L x)) (L e)) := by ac_rfl
    rw [hre, f3Add_three_self, f3Zero_add n _ (f3Add_lt n _ _), f3Add_self_eq_neg,
        f3Neg_add, f3Neg_neg n p0 hp0]
  rw [h5]
  exact h.aff_eq_iff (InSub5_neg (InSub5_add (InSub5_add (InSub5_add (InSub5_add ha hb) hc) hx) he)) he

theorem affMap5_sum6 {n p0 v0 v1 v2 v3 v4 : Nat}
    (h0 : v0 < 3 ^ n) (h1 : v1 < 3 ^ n) (h2 : v2 < 3 ^ n) (h3 : v3 < 3 ^ n) (h4 : v4 < 3 ^ n)
    (x0 x1 x2 x3 x4 x5 : V5) :
    sumF3 n ([x0, x1, x2, x3, x4, x5].map (affMap5 n p0 v0 v1 v2 v3 v4)) =
    linMap5 n v0 v1 v2 v3 v4 (((((x0.add x1).add x2).add x3).add x4).add x5) := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have h123 := affMap5_sum3 (p0 := p0) h0 h1 h2 h3 h4 x0 x1 x2
  have h456 := affMap5_sum3 (p0 := p0) h0 h1 h2 h3 h4 x3 x4 x5
  simp only [List.map_cons, List.map_nil, sumF3, f3Add_zero n _ (affMap5_lt ..)]
  have hre : f3Add n (φ x0) (f3Add n (φ x1) (f3Add n (φ x2) (f3Add n (φ x3) (f3Add n (φ x4) (φ x5))))) =
      f3Add n (f3Add n (f3Add n (φ x0) (φ x1)) (φ x2)) (f3Add n (f3Add n (φ x3) (φ x4)) (φ x5)) := by ac_rfl
  rw [hre, h123, h456, ← linMap5_add h0 h1 h2 h3 h4]
  congr 1
  cases x0; cases x1; cases x2; cases x3; cases x4; cases x5
  have hta : ∀ a b c d e f : Trit,
      ((a.add b).add c).add ((d.add e).add f) = ((((a.add b).add c).add d).add e).add f := by
    intro a b c d e f; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide
  simp [V5.add, hta]

-- Basic V5 group laws (for symbolic combinatorics):
theorem Trit.add_comm (a b : Trit) : a.add b = b.add a := by cases a <;> cases b <;> decide
theorem Trit.add_assoc (a b c : Trit) : (a.add b).add c = a.add (b.add c) := by
  cases a <;> cases b <;> cases c <;> decide
theorem Trit.add_zero (a : Trit) : a.add .z = a := by cases a <;> decide
theorem Trit.add_neg_self (a : Trit) : a.add a.neg = .z := by cases a <;> decide
theorem Trit.add_self_eq_neg (a : Trit) : a.add a = a.neg := by cases a <;> decide
theorem Trit.neg_neg (a : Trit) : a.neg.neg = a := by cases a <;> decide
theorem Trit.neg_add (a b : Trit) : (a.add b).neg = a.neg.add b.neg := by
  cases a <;> cases b <;> decide
theorem Trit.third_comm (a b : Trit) : (a.add b).neg = (b.add a).neg := by rw [Trit.add_comm]
theorem Trit.third_rot (a b c : Trit) : (a.add b).neg = c ↔ (a.add c).neg = b := by
  cases a <;> cases b <;> cases c <;> decide
theorem Trit.cancel_add (a b c : Trit) : a.add b = a.add c → b = c := by
  cases a <;> cases b <;> cases c <;> decide
theorem Trit.para_disj (a b c d : Trit) :
    a.add b = c.add d → a.add c = b.add d → b = c := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem V5.add_comm (x y : V5) : x.add y = y.add x := by
  cases x; cases y; simp [V5.add, Trit.add_comm]
theorem V5.add_assoc (x y z : V5) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z; simp [V5.add, Trit.add_assoc]
theorem V5.add_zero (x : V5) : x.add V5.zero = x := by
  cases x; simp [V5.add, V5.zero, Trit.add_zero]
theorem V5.zero_add (x : V5) : V5.zero.add x = x := by rw [V5.add_comm, V5.add_zero]
theorem V5.add_neg_self (x : V5) : x.add x.neg = V5.zero := by
  cases x; simp [V5.add, V5.neg, V5.zero, Trit.add_neg_self]
theorem V5.add_self_eq_neg (x : V5) : x.add x = x.neg := by
  cases x; simp [V5.add, V5.neg, Trit.add_self_eq_neg]
theorem V5.neg_neg (x : V5) : x.neg.neg = x := by
  cases x; simp [V5.neg, Trit.neg_neg]
theorem V5.neg_add (x y : V5) : (x.add y).neg = x.neg.add y.neg := by
  cases x; cases y; simp [V5.add, V5.neg, Trit.neg_add]
theorem V5.third_comm (x y : V5) : x.third y = y.third x := by
  unfold V5.third; rw [V5.add_comm]
theorem V5.third_rot (x y z : V5) : x.third y = z ↔ x.third z = y := by
  cases x; cases y; cases z; simp [V5.third, V5.add, V5.neg, Trit.third_rot]
theorem V5.add_left_cancel {a b c : V5} (h : a.add b = a.add c) : b = c := by
  cases a; cases b; cases c; simp only [V5.add, V5.mk.injEq] at h
  exact congrArg₅ V5.mk (Trit.cancel_add _ _ _ h.1) (Trit.cancel_add _ _ _ h.2.1)
    (Trit.cancel_add _ _ _ h.2.2.1) (Trit.cancel_add _ _ _ h.2.2.2.1) (Trit.cancel_add _ _ _ h.2.2.2.2)
where
  congrArg₅ {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
      {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2}
      (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
      f a1 b1 c1 d1 e1 = f a2 b2 c2 d2 e2 := by
    subst ha; subst hb; subst hc; subst hd; subst he; rfl
theorem V5.para_disj {a b c d : V5} (h1 : a.add b = c.add d) (h2 : a.add c = b.add d) : b = c := by
  cases a; cases b; cases c; cases d; simp only [V5.add, V5.mk.injEq] at h1 h2
  exact congrArg₅ V5.mk (Trit.para_disj _ _ _ _ h1.1 h2.1) (Trit.para_disj _ _ _ _ h1.2.1 h2.2.1)
    (Trit.para_disj _ _ _ _ h1.2.2.1 h2.2.2.1) (Trit.para_disj _ _ _ _ h1.2.2.2.1 h2.2.2.2.1)
    (Trit.para_disj _ _ _ _ h1.2.2.2.2 h2.2.2.2.2)
where
  congrArg₅ {α β γ δ ε ζ : Type} (f : α → β → γ → δ → ε → ζ)
      {a1 a2 b1 b2 c1 c2 d1 d2 e1 e2}
      (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (he : e1 = e2) :
      f a1 b1 c1 d1 e1 = f a2 b2 c2 d2 e2 := by
    subst ha; subst hb; subst hc; subst hd; subst he; rfl

instance : Std.Commutative V5.add := ⟨V5.add_comm⟩
instance : Std.Associative V5.add := ⟨V5.add_assoc⟩

-- Exact equivalence of `hasLineF3Bool`, `countParasF3`, `countS5F3`, `count6SplitsF3` with `V5` versions:
theorem affMap5_hasLine {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4)
    {S' : List V5} (hnd : S'.Nodup) (hlen : S'.length ≤ 6) (hsub : ∀ x ∈ S', InSub5 d x) :
    hasLineF3Bool n (S'.map (affMap5 n p0 v0 v1 v2 v3 v4)) = hasLineV5 S' := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have hiff : hasLineF3Bool n (S'.map φ) = true ↔
      ∃ a ∈ S', ∃ b ∈ S', ∃ c ∈ S', a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ a.third b = c := by
    rw [hasLineF3Bool_eq_true_iff_exists]
    constructor
    · rintro ⟨xa, hxa, xb, hxb, xc, hxc, hab, hca, hcb, ht⟩
      rcases List.mem_map.mp hxa with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hxb with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp hxc with ⟨c, hc, rfl⟩
      rw [affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4] at ht
      have ht' := h.aff_inj (InSub5_third (hsub a ha) (hsub b hb)) (hsub c hc) ht
      exact ⟨a, ha, b, hb, c, hc, fun e => hab (e ▸ rfl), fun e => hca (e ▸ rfl), fun e => hcb (e ▸ rfl), ht'⟩
    · rintro ⟨a, ha, b, hb, c, hc, hab, hca, hcb, ht⟩
      refine ⟨φ a, List.mem_map.mpr ⟨a, ha, rfl⟩, φ b, List.mem_map.mpr ⟨b, hb, rfl⟩,
              φ c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro e; exact hab (h.aff_inj (hsub a ha) (hsub b hb) e)
      · intro e; exact hca (h.aff_inj (hsub c hc) (hsub a ha) e)
      · intro e; exact hcb (h.aff_inj (hsub c hc) (hsub b hb) e)
      · rw [affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, ht]
  have hrot3 : ∀ {a b c : V5}, a.third b = c →
      a.third b = c ∧ b.third a = c ∧ a.third c = b ∧ c.third a = b ∧ b.third c = a ∧ c.third b = a := by
    intro a b c h1
    have h2 : b.third a = c := by rw [V5.third_comm]; exact h1
    have h3 : a.third c = b := (V5.third_rot a b c).mp h1
    have h4 : c.third a = b := by rw [V5.third_comm]; exact h3
    have h5 : b.third c = a := (V5.third_rot b a c).mp h2
    have h6 : c.third b = a := by rw [V5.third_comm]; exact h5
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have h3_iff : ∀ (x y z : V5), x ≠ y → x ≠ z → y ≠ z →
      (hasLine3V5 x y z = true ↔
        ∃ a ∈ [x, y, z], ∃ b ∈ [x, y, z], ∃ c ∈ [x, y, z], a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ a.third b = c) := by
    intro x y z hxy hxz hyz
    unfold hasLine3V5; rw [V5.beq_iff_eq]
    constructor
    · intro h1; exact ⟨x, by simp, y, by simp, z, by simp, hxy, Ne.symm hxz, Ne.symm hyz, h1⟩
    · rintro ⟨a, ha, b, hb, c, hc, hab, hca, hcb, ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hab
        | exact absurd rfl hca
        | exact absurd rfl hcb
        | exact (hrot3 ht).1
        | exact (hrot3 ht).2.1
        | exact (hrot3 ht).2.2.1
        | exact (hrot3 ht).2.2.2.1
        | exact (hrot3 ht).2.2.2.2.1
        | exact (hrot3 ht).2.2.2.2.2
  have hV5_iff : hasLineV5 S' = true ↔
      ∃ a ∈ S', ∃ b ∈ S', ∃ c ∈ S', a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ a.third b = c := by
    match S' with
    | [] => simp [hasLineV5]
    | [x] =>
      simp only [hasLineV5, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro a ha b hb _ _ hab _ _ _; simp at ha hb; subst ha; subst hb; exact hab rfl
    | [x, y] =>
      simp only [hasLineV5, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro a ha b hb c hc hab hca hcb _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first | exact hab rfl | exact hca rfl | exact hcb rfl
    | [a, b, c] =>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      exact h3_iff a b c hnd.1.1 hnd.1.2 hnd.2
    | [a, b, c, d] =>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      simp only [hasLineV5, Bool.or_eq_true, hasLine3V5, V5.beq_iff_eq]
      constructor
      · rintro (((h1 | h1) | h1) | h1)
        · exact ⟨a, by simp, b, by simp, c, by simp, hnd.1.1, Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1, h1⟩
        · exact ⟨a, by simp, b, by simp, d, by simp, hnd.1.1, Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2, h1⟩
        · exact ⟨a, by simp, c, by simp, d, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2, Ne.symm hnd.2.2, h1⟩
        · exact ⟨b, by simp, c, by simp, d, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2, Ne.symm hnd.2.2, h1⟩
      · rintro ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy hz
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hxy | exact absurd rfl hzx | exact absurd rfl hzy
          | (left; left; left; exact (hrot3 ht).1) | (left; left; left; exact (hrot3 ht).2.1)
          | (left; left; left; exact (hrot3 ht).2.2.1) | (left; left; left; exact (hrot3 ht).2.2.2.1)
          | (left; left; left; exact (hrot3 ht).2.2.2.2.1) | (left; left; left; exact (hrot3 ht).2.2.2.2.2)
          | (left; left; right; exact (hrot3 ht).1) | (left; left; right; exact (hrot3 ht).2.1)
          | (left; left; right; exact (hrot3 ht).2.2.1) | (left; left; right; exact (hrot3 ht).2.2.2.1)
          | (left; left; right; exact (hrot3 ht).2.2.2.2.1) | (left; left; right; exact (hrot3 ht).2.2.2.2.2)
          | (left; right; exact (hrot3 ht).1) | (left; right; exact (hrot3 ht).2.1)
          | (left; right; exact (hrot3 ht).2.2.1) | (left; right; exact (hrot3 ht).2.2.2.1)
          | (left; right; exact (hrot3 ht).2.2.2.2.1) | (left; right; exact (hrot3 ht).2.2.2.2.2)
          | (right; exact (hrot3 ht).1) | (right; exact (hrot3 ht).2.1)
          | (right; exact (hrot3 ht).2.2.1) | (right; exact (hrot3 ht).2.2.2.1)
          | (right; exact (hrot3 ht).2.2.2.2.1) | (right; exact (hrot3 ht).2.2.2.2.2)
    | [a, b, c, d, e] =>
      -- Use generic 3-subset characterization for length 5 and 6 to keep proof instant:
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      have hsub3 : ∀ u v w : V5, u ∈ [a, b, c, d, e] → v ∈ [a, b, c, d, e] → w ∈ [a, b, c, d, e] →
          u ≠ v → w ≠ u → w ≠ v → u.third v = w → hasLineV5 [a, b, c, d, e] = true := by
        intro u v w hu hv hw huv hwu hwv ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
        simp only [hasLineV5, Bool.or_eq_true, hasLine3V5, V5.beq_iff_eq]
        have hr := hrot3 ht
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl huv | exact absurd rfl hwu | exact absurd rfl hwv
          | simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
      constructor
      · intro hv5
        simp only [hasLineV5, Bool.or_eq_true, hasLine3V5, V5.beq_iff_eq] at hv5
        rcases hv5 with (((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1)
        · exact ⟨a, by simp, b, by simp, c, by simp, hnd.1.1, Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1, h1⟩
        · exact ⟨a, by simp, b, by simp, d, by simp, hnd.1.1, Ne.symm hnd.1.2.2.1, Ne.symm hnd.2.1.2.1, h1⟩
        · exact ⟨a, by simp, b, by simp, e, by simp, hnd.1.1, Ne.symm hnd.1.2.2.2, Ne.symm hnd.2.1.2.2, h1⟩
        · exact ⟨a, by simp, c, by simp, d, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2.1, Ne.symm hnd.2.2.1.1, h1⟩
        · exact ⟨a, by simp, c, by simp, e, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2.2, Ne.symm hnd.2.2.1.2, h1⟩
        · exact ⟨a, by simp, d, by simp, e, by simp, hnd.1.2.2.1, Ne.symm hnd.1.2.2.2, Ne.symm hnd.2.2.2, h1⟩
        · exact ⟨b, by simp, c, by simp, d, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2.1, Ne.symm hnd.2.2.1.1, h1⟩
        · exact ⟨b, by simp, c, by simp, e, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2.2, Ne.symm hnd.2.2.1.2, h1⟩
        · exact ⟨b, by simp, d, by simp, e, by simp, hnd.2.1.2.1, Ne.symm hnd.2.1.2.2, Ne.symm hnd.2.2.2, h1⟩
        · exact ⟨c, by simp, d, by simp, e, by simp, hnd.2.2.1.1, Ne.symm hnd.2.2.1.2, Ne.symm hnd.2.2.2, h1⟩
      · rintro ⟨u, hu, v, hv, w, hw, huv, hwu, hwv, ht⟩
        exact hsub3 u v w hu hv hw huv hwu hwv ht
    | [a, b, c, d, e, f] =>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
      have hsub3 : ∀ u v w : V5, u ∈ [a, b, c, d, e, f] → v ∈ [a, b, c, d, e, f] → w ∈ [a, b, c, d, e, f] →
          u ≠ v → w ≠ u → w ≠ v → u.third v = w → hasLineV5 [a, b, c, d, e, f] = true := by
        intro u v w hu hv hw huv hwu hwv ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv hw
        simp only [hasLineV5, Bool.or_eq_true, hasLine3V5, V5.beq_iff_eq]
        have hr := hrot3 ht
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl huv | exact absurd rfl hwu | exact absurd rfl hwv
          | simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
      constructor
      · intro hv5
        simp only [hasLineV5, Bool.or_eq_true, hasLine3V5, V5.beq_iff_eq] at hv5
        rcases hv5 with (((((((((((((((((((h1 | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) |
            h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1) | h1)
        · exact ⟨a, by simp, b, by simp, c, by simp, hnd.1.1, Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1, h1⟩
        · exact ⟨a, by simp, b, by simp, d, by simp, hnd.1.1, Ne.symm hnd.1.2.2.1, Ne.symm hnd.2.1.2.1, h1⟩
        · exact ⟨a, by simp, b, by simp, e, by simp, hnd.1.1, Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.1.2.2.1, h1⟩
        · exact ⟨a, by simp, b, by simp, f, by simp, hnd.1.1, Ne.symm hnd.1.2.2.2.2, Ne.symm hnd.2.1.2.2.2, h1⟩
        · exact ⟨a, by simp, c, by simp, d, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2.1, Ne.symm hnd.2.2.1.1, h1⟩
        · exact ⟨a, by simp, c, by simp, e, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.2.1.2.1, h1⟩
        · exact ⟨a, by simp, c, by simp, f, by simp, hnd.1.2.1, Ne.symm hnd.1.2.2.2.2, Ne.symm hnd.2.2.1.2.2, h1⟩
        · exact ⟨a, by simp, d, by simp, e, by simp, hnd.1.2.2.1, Ne.symm hnd.1.2.2.2.1, Ne.symm hnd.2.2.2.1.1, h1⟩
        · exact ⟨a, by simp, d, by simp, f, by simp, hnd.1.2.2.1, Ne.symm hnd.1.2.2.2.2, Ne.symm hnd.2.2.2.1.2, h1⟩
        · exact ⟨a, by simp, e, by simp, f, by simp, hnd.1.2.2.2.1, Ne.symm hnd.1.2.2.2.2, Ne.symm hnd.2.2.2.2, h1⟩
        · exact ⟨b, by simp, c, by simp, d, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2.1, Ne.symm hnd.2.2.1.1, h1⟩
        · exact ⟨b, by simp, c, by simp, e, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.1.2.1, h1⟩
        · exact ⟨b, by simp, c, by simp, f, by simp, hnd.2.1.1, Ne.symm hnd.2.1.2.2.2, Ne.symm hnd.2.2.1.2.2, h1⟩
        · exact ⟨b, by simp, d, by simp, e, by simp, hnd.2.1.2.1, Ne.symm hnd.2.1.2.2.1, Ne.symm hnd.2.2.2.1.1, h1⟩
        · exact ⟨b, by simp, d, by simp, f, by simp, hnd.2.1.2.1, Ne.symm hnd.2.1.2.2.2, Ne.symm hnd.2.2.2.1.2, h1⟩
        · exact ⟨b, by simp, e, by simp, f, by simp, hnd.2.1.2.2.1, Ne.symm hnd.2.1.2.2.2, Ne.symm hnd.2.2.2.2, h1⟩
        · exact ⟨c, by simp, d, by simp, e, by simp, hnd.2.2.1.1, Ne.symm hnd.2.2.1.2.1, Ne.symm hnd.2.2.2.1.1, h1⟩
        · exact ⟨c, by simp, d, by simp, f, by simp, hnd.2.2.1.1, Ne.symm hnd.2.2.1.2.2, Ne.symm hnd.2.2.2.1.2, h1⟩
        · exact ⟨c, by simp, e, by simp, f, by simp, hnd.2.2.1.2.1, Ne.symm hnd.2.2.1.2.2, Ne.symm hnd.2.2.2.2, h1⟩
        · exact ⟨d, by simp, e, by simp, f, by simp, hnd.2.2.2.1.1, Ne.symm hnd.2.2.2.1.2, Ne.symm hnd.2.2.2.2, h1⟩
      · rintro ⟨u, hu, v, hv, w, hw, huv, hwu, hwv, ht⟩
        exact hsub3 u v w hu hv hw huv hwu hwv ht
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  cases hb1 : hasLineF3Bool n (S'.map φ) <;> cases hb2 : hasLineV5 S'
  · rfl
  · exfalso; have := hiff.mpr (hV5_iff.mp hb2); rw [hb1] at this; cases this
  · exfalso; have := hV5_iff.mpr (hiff.mp hb1); rw [hb2] at this; cases this
  · rfl

-- Symbolic distinct-tuple counting helpers (for `para8`, `s5_24`, `split72` without exponential blowup!):
def sumD1 {α : Type} (S : List α) (f : α → Int) : Int := sumList S f

def sumD2 {α : Type} [DecidableEq α] (S : List α) (f : α → α → Int) : Int :=
  sumList S fun a => sumList S fun b => if a ≠ b then f a b else 0

def sumD3 {α : Type} [DecidableEq α] (S : List α) (f : α → α → α → Int) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c =>
    if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0

def sumD4 {α : Type} [DecidableEq α] (S : List α) (f : α → α → α → α → Int) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0

def sumD5 {α : Type} [DecidableEq α] (S : List α) (f : α → α → α → α → α → Int) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => sumList S fun e =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e then f a b c d e else 0

def sumD6 {α : Type} [DecidableEq α] (S : List α) (f : α → α → α → α → α → α → Int) : Int :=
  sumList S fun a => sumList S fun b => sumList S fun c =>
  sumList S fun d => sumList S fun e => sumList S fun g =>
    if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧
       b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
       c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g then f a b c d e g else 0

theorem sumList_erase_eq {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup)
    {x : α} (hx : x ∈ S) (f : α → Int) :
    sumList S (fun y => if x ≠ y then f y else 0) = sumList (S.erase x) f := by
  induction S with
  | nil => cases hx
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxa : a = x
    · subst hxa
      simp only [List.erase_cons_head, sumList, ne_eq, not_true_eq_false, ↓reduceIte, Int.zero_add]
      apply sumList_congr; intro y hy
      have hne : a ≠ y := fun e => hnd.1 (e ▸ hy)
      rw [ite_eq_left hne]
    · have hxs : x ∈ as := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact absurd rfl hxa
        · exact h
      have hbe : (a == x) = false := beq_false_of_ne hxa
      simp only [List.erase_cons, hbe, Bool.false_eq_true, ↓reduceIte, sumList, ite_eq_left (Ne.symm hxa)]
      rw [ih hnd.2 hxs]

theorem sumD2_eq_erase {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (f : α → α → Int) :
    sumD2 S f = sumList S (fun a => sumList (S.erase a) (fun b => f a b)) := by
  unfold sumD2; apply sumList_congr; intro a ha; exact sumList_erase_eq hnd ha (f a)

theorem sumD3_eq_erase {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (f : α → α → α → Int) :
    sumD3 S f = sumList S (fun a => sumD2 (S.erase a) (fun b c => f a b c)) := by
  unfold sumD3 sumD2
  apply sumList_congr; intro a ha
  have h1 : sumList S (fun b => sumList S (fun c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then f a b c else 0)) =
      sumList S (fun b => if a ≠ b then sumList S (fun c => if a ≠ c then (if b ≠ c then f a b c else 0) else 0) else 0) := by
    apply sumList_congr; intro b _
    by_cases hab : a ≠ b
    · rw [ite_eq_left hab]; apply sumList_congr; intro c _
      by_cases hac : a ≠ c <;> simp [hab, hac]
    · rw [ite_eq_right hab]; exact sumList_eq_zero fun c _ => by simp [hab]
  rw [h1, sumList_erase_eq hnd ha]
  apply sumList_congr; intro b _
  exact sumList_erase_eq hnd ha (fun c => if b ≠ c then f a b c else 0)

theorem sumD4_eq_erase {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (f : α → α → α → α → Int) :
    sumD4 S f = sumList S (fun a => sumD3 (S.erase a) (fun b c d => f a b c d)) := by
  unfold sumD4 sumD3
  apply sumList_congr; intro a ha
  have h1 : sumList S (fun b => sumList S (fun c => sumList S (fun d =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0))) =
      sumList S (fun b => if a ≠ b then sumList S (fun c => if a ≠ c then sumList S (fun d =>
        if a ≠ d then (if b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0) else 0) else 0) else 0) := by
    apply sumList_congr; intro b _
    by_cases hab : a ≠ b
    · rw [ite_eq_left hab]; apply sumList_congr; intro c _
      by_cases hac : a ≠ c
      · rw [ite_eq_left hac]; apply sumList_congr; intro d _
        by_cases had : a ≠ d <;> simp [hab, hac, had]
      · rw [ite_eq_right hac]; exact sumList_eq_zero fun d _ => by simp [hac]
    · rw [ite_eq_right hab]
      exact sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hab]
  rw [h1, sumList_erase_eq hnd ha]
  apply sumList_congr; intro b _
  rw [sumList_erase_eq hnd ha]
  apply sumList_congr; intro c _
  exact sumList_erase_eq hnd ha (fun d => if b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0)

theorem sumD5_eq_erase {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup)
    (f : α → α → α → α → α → Int) :
    sumD5 S f = sumList S (fun e => sumD4 (S.erase e) (fun a b c d => f a b c d e)) := by
  unfold sumD5 sumD4
  -- Swap `e` to the outermost sum!
  have hsw : ∀ (g : α → α → α → α → α → Int),
      (sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => sumList S fun e => g a b c d e) =
      (sumList S fun e => sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => g a b c d e) := by
    intro g
    have s1 : (sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => sumList S fun e => g a b c d e) =
        (sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun e => sumList S fun d => g a b c d e) :=
      sumList_congr fun a _ => sumList_congr fun b _ => sumList_congr fun c _ => sumList_swap _ _ _
    have s2 : (sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun e => sumList S fun d => g a b c d e) =
        (sumList S fun a => sumList S fun b => sumList S fun e => sumList S fun c => sumList S fun d => g a b c d e) :=
      sumList_congr fun a _ => sumList_congr fun b _ => sumList_swap _ _ _
    have s3 : (sumList S fun a => sumList S fun b => sumList S fun e => sumList S fun c => sumList S fun d => g a b c d e) =
        (sumList S fun a => sumList S fun e => sumList S fun b => sumList S fun c => sumList S fun d => g a b c d e) :=
      sumList_congr fun a _ => sumList_swap _ _ _
    exact s1.trans (s2.trans (s3.trans (sumList_swap _ _ _)))
  rw [hsw]
  apply sumList_congr; intro e he
  have h1 : sumList S (fun a => sumList S (fun b => sumList S (fun c => sumList S (fun d =>
      if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e then f a b c d e else 0)))) =
      sumList S (fun a => if e ≠ a then sumList S (fun b => if e ≠ b then sumList S (fun c => if e ≠ c then
        sumList S (fun d => if e ≠ d then (if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d e else 0) else 0) else 0) else 0) else 0) := by
    apply sumList_congr; intro a _
    by_cases hea : e ≠ a
    · have hae : a ≠ e := Ne.symm hea
      rw [ite_eq_left hea]; apply sumList_congr; intro b _
      by_cases heb : e ≠ b
      · have hbe : b ≠ e := Ne.symm heb
        rw [ite_eq_left heb]; apply sumList_congr; intro c _
        by_cases hec : e ≠ c
        · have hce : c ≠ e := Ne.symm hec
          rw [ite_eq_left hec]; apply sumList_congr; intro d _
          by_cases hed : e ≠ d
          · have hde : d ≠ e := Ne.symm hed
            rw [ite_eq_left hed]
            by_cases hrest : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
            · simp [hrest, hae, hbe, hce, hde]
            · have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) := by
                rintro ⟨h1, h2, h3, _, h5, h6, _, h8, _, _⟩; exact hrest ⟨h1, h2, h3, h5, h6, h8⟩
              simp [hrest, hf]
          · have hde : ¬(d ≠ e) := fun h => hed (Ne.symm h)
            simp [hed, hde]
        · have hce : ¬(c ≠ e) := fun h => hec (Ne.symm h)
          rw [ite_eq_right hec]; exact sumList_eq_zero fun d _ => by simp [hce]
      · have hbe : ¬(b ≠ e) := fun h => heb (Ne.symm h)
        rw [ite_eq_right heb]; exact sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hbe]
    · have hae : ¬(a ≠ e) := fun h => hea (Ne.symm h)
      rw [ite_eq_right hea]
      exact sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hae]
  rw [h1, sumList_erase_eq hnd he]
  apply sumList_congr; intro a _
  rw [sumList_erase_eq hnd he]
  apply sumList_congr; intro b _
  rw [sumList_erase_eq hnd he]
  apply sumList_congr; intro c _
  exact sumList_erase_eq hnd he _

theorem sumD6_eq_erase3 {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup)
    (f : α → α → α → α → α → α → Int) :
    sumD6 S f = sumD3 S (fun a b c => sumD3 (((S.erase a).erase b).erase c) (fun d e g => f a b c d e g)) := by
  unfold sumD6 sumD3
  apply sumList_congr; intro a ha
  apply sumList_congr; intro b hb
  apply sumList_congr; intro c hc
  by_cases habc : a ≠ b ∧ a ≠ c ∧ b ≠ c
  · rw [ite_eq_left habc]
    have hnd1 := hnd.erase a
    have hnd2 := hnd1.erase b
    have hb1 : b ∈ S.erase a := (List.mem_erase_of_ne (Ne.symm habc.1)).mpr hb
    have hc1 : c ∈ S.erase a := (List.mem_erase_of_ne (Ne.symm habc.2.1)).mpr hc
    have hc2 : c ∈ (S.erase a).erase b := (List.mem_erase_of_ne (Ne.symm habc.2.2)).mpr hc1
    have hpeel : ∀ (T : List α) (hT : T.Nodup) (x : α) (hx : x ∈ T) (g : α → α → α → Int),
        (sumList T fun d => sumList T fun e => sumList T fun u =>
          if x ≠ d ∧ x ≠ e ∧ x ≠ u then g d e u else 0) =
        (sumList (T.erase x) fun d => sumList (T.erase x) fun e => sumList (T.erase x) fun u => g d e u) := by
      intro T hT x hx g
      have h0 : (sumList T fun d => sumList T fun e => sumList T fun u =>
          if x ≠ d ∧ x ≠ e ∧ x ≠ u then g d e u else 0) =
          (sumList T fun d => if x ≠ d then sumList T fun e => if x ≠ e then sumList T fun u =>
            if x ≠ u then g d e u else 0 else 0 else 0) := by
        apply sumList_congr; intro d _
        by_cases hxd : x ≠ d
        · rw [ite_eq_left hxd]; apply sumList_congr; intro e _
          by_cases hxe : x ≠ e
          · rw [ite_eq_left hxe]; apply sumList_congr; intro u _
            by_cases hxu : x ≠ u <;> simp [hxd, hxe, hxu]
          · rw [ite_eq_right hxe]; exact sumList_eq_zero fun u _ => by simp [hxe]
        · rw [ite_eq_right hxd]
          exact sumList_eq_zero fun e _ => sumList_eq_zero fun u _ => by simp [hxd]
      rw [h0, sumList_erase_eq hT hx]
      apply sumList_congr; intro d _
      rw [sumList_erase_eq hT hx]
      apply sumList_congr; intro e _
      exact sumList_erase_eq hT hx _
    have hsplit : (sumList S fun d => sumList S fun e => sumList S fun g =>
        if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧
           b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
           c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g then f a b c d e g else 0) =
        (sumList S fun d => sumList S fun e => sumList S fun g =>
          if a ≠ d ∧ a ≠ e ∧ a ≠ g then
            if b ≠ d ∧ b ≠ e ∧ b ≠ g then
              if c ≠ d ∧ c ≠ e ∧ c ≠ g then
                if d ≠ e ∧ d ≠ g ∧ e ≠ g then f a b c d e g else 0
              else 0 else 0 else 0) := by
      apply sumList_congr; intro d _; apply sumList_congr; intro e _; apply sumList_congr; intro g _
      by_cases h1 : a ≠ d ∧ a ≠ e ∧ a ≠ g
      · by_cases h2 : b ≠ d ∧ b ≠ e ∧ b ≠ g
        · by_cases h3 : c ≠ d ∧ c ≠ e ∧ c ≠ g
          · by_cases h4 : d ≠ e ∧ d ≠ g ∧ e ≠ g
            · rw [ite_eq_left ⟨habc.1, habc.2.1, h1.1, h1.2.1, h1.2.2, habc.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2, h4.1, h4.2.1, h4.2.2⟩,
                  ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left h4]
            · have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
                  c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g) := by
                rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, hde, hdg, heg⟩; exact h4 ⟨hde, hdg, heg⟩
              rw [ite_eq_right hf, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4]
          · have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
                c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g) := by
              rintro ⟨_, _, _, _, _, _, _, _, _, hcd, hce, hcg, _, _, _⟩; exact h3 ⟨hcd, hce, hcg⟩
            rw [ite_eq_right hf, ite_eq_left h1, ite_eq_left h2, ite_eq_right h3]
        · have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
              c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g) := by
            rintro ⟨_, _, _, _, _, _, hbd, hbe, hbg, _, _, _, _, _, _⟩; exact h2 ⟨hbd, hbe, hbg⟩
          rw [ite_eq_right hf, ite_eq_left h1, ite_eq_right h2]
      · have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
            c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g) := by
          rintro ⟨_, _, had, hae, hag, _, _, _, _, _, _, _, _, _, _⟩; exact h1 ⟨had, hae, hag⟩
        rw [ite_eq_right hf, ite_eq_right h1]
    rw [hsplit, hpeel S hnd a ha, hpeel (S.erase a) hnd1 b hb1, hpeel ((S.erase a).erase b) hnd2 c hc2]
  · rw [ite_eq_right habc]
    exact sumList_eq_zero fun d _ => sumList_eq_zero fun e _ => sumList_eq_zero fun g _ => by
      have hf : ¬(a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ g ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ g ∧
          c ≠ d ∧ c ≠ e ∧ c ≠ g ∧ d ≠ e ∧ d ≠ g ∧ e ≠ g) := by
        rintro ⟨hab, hac, _, _, _, hbc, _, _, _, _, _, _, _, _, _⟩; exact habc ⟨hab, hac, hbc⟩
      rw [ite_eq_right hf]

theorem sumD2_const {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (c : Int) :
    sumD2 S (fun _ _ => c) = (S.length : Int) * ((S.length : Int) - 1) * c := by
  rw [sumD2_eq_erase hnd]
  have h1 : ∀ a ∈ S, sumList (S.erase a) (fun _ => c) = ((S.length : Int) - 1) * c := by
    intro a ha; rw [sumList_const, List.length_erase_of_mem ha]
    have hpos : 0 < S.length := List.length_pos_of_mem ha
    have : ((S.length - 1 : Nat) : Int) = (S.length : Int) - 1 := by omega
    rw [this]
  rw [sumList_congr h1, sumList_const]; ac_rfl

theorem sumD3_const {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (c : Int) :
    sumD3 S (fun _ _ _ => c) =
    (S.length : Int) * ((S.length : Int) - 1) * ((S.length : Int) - 2) * c := by
  rw [sumD3_eq_erase hnd]
  have h1 : ∀ a ∈ S, sumD2 (S.erase a) (fun _ _ => c) =
      ((S.length : Int) - 1) * ((S.length : Int) - 2) * c := by
    intro a ha; rw [sumD2_const (hnd.erase a) c, List.length_erase_of_mem ha]
    have hpos : 0 < S.length := List.length_pos_of_mem ha
    have : ((S.length - 1 : Nat) : Int) = (S.length : Int) - 1 := by omega
    rw [this]; exact ring_cast
  rw [sumList_congr h1, sumList_const]; ac_rfl
where
  ring_cast {k c : Int} : (k - 1) * (k - 1 - 1) * c = (k - 1) * (k - 2) * c := by
    have : k - 1 - 1 = k - 2 := by omega
    rw [this]

theorem sumD4_const {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (c : Int) :
    sumD4 S (fun _ _ _ _ => c) =
    (S.length : Int) * ((S.length : Int) - 1) * ((S.length : Int) - 2) * ((S.length : Int) - 3) * c := by
  rw [sumD4_eq_erase hnd]
  have h1 : ∀ a ∈ S, sumD3 (S.erase a) (fun _ _ _ => c) =
      ((S.length : Int) - 1) * ((S.length : Int) - 2) * ((S.length : Int) - 3) * c := by
    intro a ha; rw [sumD3_const (hnd.erase a) c, List.length_erase_of_mem ha]
    have hpos : 0 < S.length := List.length_pos_of_mem ha
    have h1 : ((S.length - 1 : Nat) : Int) = (S.length : Int) - 1 := by omega
    rw [h1]
    have h2 : (S.length : Int) - 1 - 1 = (S.length : Int) - 2 := by omega
    have h3 : (S.length : Int) - 1 - 2 = (S.length : Int) - 3 := by omega
    rw [h2, h3]
  rw [sumList_congr h1, sumList_const]; ac_rfl

-- Helper: `sumD3` over 3-element distinct list `[u, v, w]`!
theorem sumD3_len3 {α : Type} [DecidableEq α] {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (f : α → α → α → Int) :
    sumD3 [u, v, w] f = f u v w + f u w v + f v u w + f v w u + f w u v + f w v u := by
  have hnd : ([u, v, w] : List α).Nodup := by simp [huv, huw, hvw]
  rw [sumD3_eq_erase hnd]
  have hvu : v ≠ u := Ne.symm huv; have hwu : w ≠ u := Ne.symm huw; have hwv : w ≠ v := Ne.symm hvw
  have hu : ([u, v, w].erase u) = [v, w] := by simp
  have hv : ([u, v, w].erase v) = [u, w] := by simp [beq_false_of_ne huv]
  have hw : ([u, v, w].erase w) = [u, v] := by simp [beq_false_of_ne huw, beq_false_of_ne hvw]
  simp only [sumList, hu, hv, hw, Int.add_zero]
  have hd2 : ∀ (x y : α) (hxy : x ≠ y) (g : α → α → Int), sumD2 [x, y] g = g x y + g y x := by
    intro x y hxy g; unfold sumD2; simp [sumList, hxy, Ne.symm hxy]
  rw [hd2 v w hvw, hd2 u w huw, hd2 u v huv]; omega

-- Helper: `sumD4` over 4-element distinct list `[a, b, c, d]` for `para8`!
theorem para8_V5_len4 {a b c d : V5} (hnd : ([a, b, c, d] : List V5).Nodup) :
    sumD4 [a, b, c, d] (fun x y z w => if x.add y = z.add w then 1 else 0) = 8 * isPara4V5 a b c d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, hcd⟩ := hnd
  have hnd4 : ([a, b, c, d] : List V5).Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
  rw [sumD4_eq_erase hnd4]
  have ha : ([a, b, c, d].erase a) = [b, c, d] := by simp
  have hb : ([a, b, c, d].erase b) = [a, c, d] := by simp [beq_false_of_ne hab]
  have hc : ([a, b, c, d].erase c) = [a, b, d] := by simp [beq_false_of_ne hac, beq_false_of_ne hbc]
  have hd : ([a, b, c, d].erase d) = [a, b, c] := by simp [beq_false_of_ne had, beq_false_of_ne hbd, beq_false_of_ne hcd]
  simp only [sumList, ha, hb, hc, hd, Int.add_zero]
  rw [sumD3_len3 hbc hbd hcd, sumD3_len3 hac had hcd, sumD3_len3 hab had hbd, sumD3_len3 hab hac hbc]
  have e1 : (b.add a = c.add d) ↔ (a.add b = c.add d) := by rw [V5.add_comm b a]
  have e2 : (a.add b = d.add c) ↔ (a.add b = c.add d) := by rw [V5.add_comm d c]
  have e3 : (b.add a = d.add c) ↔ (a.add b = c.add d) := by rw [V5.add_comm b a, V5.add_comm d c]
  have e4 : (c.add d = a.add b) ↔ (a.add b = c.add d) := eq_comm
  have e5 : (d.add c = a.add b) ↔ (a.add b = c.add d) := by rw [V5.add_comm d c]; exact eq_comm
  have e6 : (c.add d = b.add a) ↔ (a.add b = c.add d) := by rw [V5.add_comm b a]; exact eq_comm
  have e7 : (d.add c = b.add a) ↔ (a.add b = c.add d) := by rw [V5.add_comm d c, V5.add_comm b a]; exact eq_comm
  have f1 : (c.add a = b.add d) ↔ (a.add c = b.add d) := by rw [V5.add_comm c a]
  have f2 : (a.add c = d.add b) ↔ (a.add c = b.add d) := by rw [V5.add_comm d b]
  have f3 : (c.add a = d.add b) ↔ (a.add c = b.add d) := by rw [V5.add_comm c a, V5.add_comm d b]
  have f4 : (b.add d = a.add c) ↔ (a.add c = b.add d) := eq_comm
  have f5 : (d.add b = a.add c) ↔ (a.add c = b.add d) := by rw [V5.add_comm d b]; exact eq_comm
  have f6 : (b.add d = c.add a) ↔ (a.add c = b.add d) := by rw [V5.add_comm c a]; exact eq_comm
  have f7 : (d.add b = c.add a) ↔ (a.add c = b.add d) := by rw [V5.add_comm d b, V5.add_comm c a]; exact eq_comm
  have g1 : (d.add a = b.add c) ↔ (a.add d = b.add c) := by rw [V5.add_comm d a]
  have g2 : (a.add d = c.add b) ↔ (a.add d = b.add c) := by rw [V5.add_comm c b]
  have g3 : (d.add a = c.add b) ↔ (a.add d = b.add c) := by rw [V5.add_comm d a, V5.add_comm c b]
  have g4 : (b.add c = a.add d) ↔ (a.add d = b.add c) := eq_comm
  have g5 : (c.add b = a.add d) ↔ (a.add d = b.add c) := by rw [V5.add_comm c b]; exact eq_comm
  have g6 : (b.add c = d.add a) ↔ (a.add d = b.add c) := by rw [V5.add_comm d a]; exact eq_comm
  have g7 : (c.add b = d.add a) ↔ (a.add d = b.add c) := by rw [V5.add_comm c b, V5.add_comm d a]; exact eq_comm
  simp only [e1, e2, e3, e4, e5, e6, e7, f1, f2, f3, f4, f5, f6, f7, g1, g2, g3, g4, g5, g6, g7]
  unfold isPara4V5
  by_cases p1 : a.add b = c.add d
  · have np2 : a.add c ≠ b.add d := fun h => hbc (V5.para_disj p1 h)
    have np3 : a.add d ≠ b.add c := fun h =>
      hbd (V5.para_disj (a := a) (b := b) (c := d) (d := c)
        (by rw [V5.add_comm d c]; exact p1) h)
    simp [p1, np2, np3, V5.beq_iff_eq]
  · by_cases p2 : a.add c = b.add d
    · have np3 : a.add d ≠ b.add c := fun h =>
        hcd (V5.para_disj (a := a) (b := c) (c := d) (d := b)
          (by rw [V5.add_comm d b]; exact p2) (by rw [V5.add_comm c b]; exact h))
      simp [p1, p2, np3, V5.beq_iff_eq]
    · by_cases p3 : a.add d = b.add c
      · simp [p1, p2, p3, V5.beq_iff_eq]
      · simp [p1, p2, p3, (V5.beq_false_iff_ne _ _).mpr p1,
              (V5.beq_false_iff_ne _ _).mpr p2, (V5.beq_false_iff_ne _ _).mpr p3]

-- Sub-list decomposition for `sumD4` on 5- and 6-element nodup lists:
theorem sumD4_len5 {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (hlen : S.length = 5)
    (f : α → α → α → α → Int) :
    sumD4 S f = sumList S (fun w => sumD4 (S.erase w) f) := by
  have h1 : ∀ a b c d, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) = 1 := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    have hfl := sumList_filter_add S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d)) (fun _ => (1 : Int))
    have hfilt : (S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length = 1 := by
      have hcomp : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length = 4 := by
        have hperm : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).Perm [a, b, c, d] := by
          apply perm_of_nodup_mem_iff (hnd.filter _) (by simp [hab, hac, had, hbc, hbd, hcd])
          intro w; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, hnot⟩; by_cases hwa : w = a; exact Or.inl hwa
            by_cases hwb : w = b; exact Or.inr (Or.inl hwb)
            by_cases hwc : w = c; exact Or.inr (Or.inr (Or.inl hwc))
            by_cases hwd : w = d; exact Or.inr (Or.inr (Or.inr hwd))
            exact absurd ⟨hwa, hwb, hwc, hwd⟩ hnot
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨ha, fun h => h.1 rfl⟩
            · exact ⟨hb, fun h => h.2.1 rfl⟩
            · exact ⟨hc, fun h => h.2.2.1 rfl⟩
            · exact ⟨hd, fun h => h.2.2.2 rfl⟩
        rw [hperm.length_eq]; rfl
      have htot := length_filter_add_not S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))
      omega
    have hsum : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) =
        ((S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length : Int) := by
      rw [sumList_filter_add S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))]
      have hz : sumList (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d)))
          (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) = 0 := by
        apply sumList_eq_zero; intro w hw
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hw
        rw [ite_eq_right hw.2]
      rw [hz, Int.add_zero]
      rw [sumList_congr (g := fun _ => (1 : Int)) (fun w hw => by
        simp only [List.mem_filter, decide_eq_true_eq] at hw; rw [ite_eq_left hw.2])]
      rw [sumList_const]; omega
    rw [hsum, hfilt]; rfl
  -- Expand RHS via `sumList_erase_eq` and swap `w` innermost!
  have hrhs : sumList S (fun w => sumD4 (S.erase w) f) =
      sumList S (fun w => sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d =>
        if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0) := by
    apply sumList_congr; intro w hw
    unfold sumD4
    rw [← sumList_erase_eq hnd hw]
    apply sumList_congr; intro a _
    by_cases hwa : w ≠ a
    · rw [ite_eq_left hwa]; rw [← sumList_erase_eq hnd hw]
      apply sumList_congr; intro b _
      by_cases hwb : w ≠ b
      · rw [ite_eq_left hwb]; rw [← sumList_erase_eq hnd hw]
        apply sumList_congr; intro c _
        by_cases hwc : w ≠ c
        · rw [ite_eq_left hwc]; rw [← sumList_erase_eq hnd hw]
          apply sumList_congr; intro d _
          by_cases hwd : w ≠ d <;> simp [hwa, hwb, hwc, hwd]
        · rw [ite_eq_right hwc]; exact (sumList_eq_zero fun d _ => by simp [hwc]).symm
      · rw [ite_eq_right hwb]
        exact (sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hwb]).symm
    · rw [ite_eq_right hwa]
      exact (sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hwa]).symm
  rw [hrhs]
  -- Swap `w` to the innermost position on the RHS:
  symm
  rw [sumList_swap]
  unfold sumD4
  apply sumList_congr; intro a ha
  rw [sumList_swap]; apply sumList_congr; intro b hb
  rw [sumList_swap]; apply sumList_congr; intro c hc
  rw [sumList_swap]; apply sumList_congr; intro d hd
  symm
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · rw [ite_eq_left hdist]
    have hmul : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0) =
        f a b c d * sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) := by
      rw [← sumList_mul_left]; apply sumList_congr; intro w _
      by_cases hw : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d
      · rw [ite_eq_left ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2⟩, ite_eq_left hw, Int.mul_one]
      · have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
          rintro ⟨h1, h2, h3, h4, _⟩; exact hw ⟨h1, h2, h3, h4⟩
        rw [ite_eq_right hf, ite_eq_right hw, Int.mul_zero]
    rw [hmul, h1 a b c d ha hb hc hd hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2]; omega
  · rw [ite_eq_right hdist]
    exact (sumList_eq_zero fun w _ => by
      have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
        rintro ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩; exact hdist ⟨h1, h2, h3, h4, h5, h6⟩
      rw [ite_eq_right hf]).symm

theorem sumD4_len6 {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (hlen : S.length = 6)
    (f : α → α → α → α → Int) :
    2 * sumD4 S f = sumList S (fun w => sumD4 (S.erase w) f) := by
  have h1 : ∀ a b c d, a ∈ S → b ∈ S → c ∈ S → d ∈ S →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) = 2 := by
    intro a b c d ha hb hc hd hab hac had hbc hbd hcd
    have hfilt : (S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length = 2 := by
      have hcomp : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length = 4 := by
        have hperm : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).Perm [a, b, c, d] := by
          apply perm_of_nodup_mem_iff (hnd.filter _) (by simp [hab, hac, had, hbc, hbd, hcd])
          intro w; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, hnot⟩; by_cases hwa : w = a; exact Or.inl hwa
            by_cases hwb : w = b; exact Or.inr (Or.inl hwb)
            by_cases hwc : w = c; exact Or.inr (Or.inr (Or.inl hwc))
            by_cases hwd : w = d; exact Or.inr (Or.inr (Or.inr hwd))
            exact absurd ⟨hwa, hwb, hwc, hwd⟩ hnot
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨ha, fun h => h.1 rfl⟩
            · exact ⟨hb, fun h => h.2.1 rfl⟩
            · exact ⟨hc, fun h => h.2.2.1 rfl⟩
            · exact ⟨hd, fun h => h.2.2.2 rfl⟩
        rw [hperm.length_eq]; rfl
      have htot := length_filter_add_not S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))
      omega
    have hsum : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) =
        ((S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))).length : Int) := by
      rw [sumList_filter_add S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d))]
      have hz : sumList (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d)))
          (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) = 0 := by
        apply sumList_eq_zero; intro w hw
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hw
        rw [ite_eq_right hw.2]
      rw [hz, Int.add_zero]
      rw [sumList_congr (g := fun _ => (1 : Int)) (fun w hw => by
        simp only [List.mem_filter, decide_eq_true_eq] at hw; rw [ite_eq_left hw.2])]
      rw [sumList_const]; omega
    rw [hsum, hfilt]; rfl
  have hrhs : sumList S (fun w => sumD4 (S.erase w) f) =
      sumList S (fun w => sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d =>
        if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0) := by
    apply sumList_congr; intro w hw
    unfold sumD4
    rw [← sumList_erase_eq hnd hw]
    apply sumList_congr; intro a _
    by_cases hwa : w ≠ a
    · rw [ite_eq_left hwa]; rw [← sumList_erase_eq hnd hw]
      apply sumList_congr; intro b _
      by_cases hwb : w ≠ b
      · rw [ite_eq_left hwb]; rw [← sumList_erase_eq hnd hw]
        apply sumList_congr; intro c _
        by_cases hwc : w ≠ c
        · rw [ite_eq_left hwc]; rw [← sumList_erase_eq hnd hw]
          apply sumList_congr; intro d _
          by_cases hwd : w ≠ d <;> simp [hwa, hwb, hwc, hwd]
        · rw [ite_eq_right hwc]; exact (sumList_eq_zero fun d _ => by simp [hwc]).symm
      · rw [ite_eq_right hwb]
        exact (sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hwb]).symm
    · rw [ite_eq_right hwa]
      exact (sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => by simp [hwa]).symm
  rw [hrhs]; symm; rw [sumList_swap]
  unfold sumD4
  symm; rw [← sumList_mul_left]; symm
  apply sumList_congr; intro a ha
  rw [sumList_swap]; symm; rw [← sumList_mul_left]; symm; apply sumList_congr; intro b hb
  rw [sumList_swap]; symm; rw [← sumList_mul_left]; symm; apply sumList_congr; intro c hc
  rw [sumList_swap]; symm; rw [← sumList_mul_left]; symm; apply sumList_congr; intro d hd
  symm
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · rw [ite_eq_left hdist]
    have hmul : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then f a b c d else 0) =
        f a b c d * sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d then (1 : Int) else 0) := by
      rw [← sumList_mul_left]; apply sumList_congr; intro w _
      by_cases hw : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d
      · rw [ite_eq_left ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1, hdist.2.2.2.2.2⟩, ite_eq_left hw, Int.mul_one]
      · have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
          rintro ⟨h1, h2, h3, h4, _⟩; exact hw ⟨h1, h2, h3, h4⟩
        rw [ite_eq_right hf, ite_eq_right hw, Int.mul_zero]
    rw [hmul, h1 a b c d ha hb hc hd hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2]; omega
  · rw [ite_eq_right hdist, Int.mul_zero]
    exact (sumList_eq_zero fun w _ => by
      have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
        rintro ⟨_, _, _, _, h1, h2, h3, h4, h5, h6⟩; exact hdist ⟨h1, h2, h3, h4, h5, h6⟩
      rw [ite_eq_right hf]).symm

theorem sumD5_len6 {α : Type} [DecidableEq α] {S : List α} (hnd : S.Nodup) (hlen : S.length = 6)
    (f : α → α → α → α → α → Int) :
    sumD5 S f = sumList S (fun w => sumD5 (S.erase w) f) := by
  have h1 : ∀ a b c d e, a ∈ S → b ∈ S → c ∈ S → d ∈ S → e ∈ S →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e →
      sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e then (1 : Int) else 0) = 1 := by
    intro a b c d e ha hb hc hd he hab hac had hae hbc hbd hbe hcd hce hde
    have hfilt : (S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))).length = 1 := by
      have hcomp : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))).length = 5 := by
        have hperm : (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))).Perm [a, b, c, d, e] := by
          apply perm_of_nodup_mem_iff (hnd.filter _) (by simp [hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde])
          intro w; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
            List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, hnot⟩; by_cases hwa : w = a; exact Or.inl hwa
            by_cases hwb : w = b; exact Or.inr (Or.inl hwb)
            by_cases hwc : w = c; exact Or.inr (Or.inr (Or.inl hwc))
            by_cases hwd : w = d; exact Or.inr (Or.inr (Or.inr (Or.inl hwd)))
            by_cases hwe : w = e; exact Or.inr (Or.inr (Or.inr (Or.inr hwe)))
            exact absurd ⟨hwa, hwb, hwc, hwd, hwe⟩ hnot
          · rintro (rfl | rfl | rfl | rfl | rfl)
            · exact ⟨ha, fun h => h.1 rfl⟩
            · exact ⟨hb, fun h => h.2.1 rfl⟩
            · exact ⟨hc, fun h => h.2.2.1 rfl⟩
            · exact ⟨hd, fun h => h.2.2.2.1 rfl⟩
            · exact ⟨he, fun h => h.2.2.2.2 rfl⟩
        rw [hperm.length_eq]; rfl
      have htot := length_filter_add_not S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))
      omega
    have hsum : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e then (1 : Int) else 0) =
        ((S.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))).length : Int) := by
      rw [sumList_filter_add S (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e))]
      have hz : sumList (S.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e)))
          (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e then (1 : Int) else 0) = 0 := by
        apply sumList_eq_zero; intro w hw
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hw
        rw [ite_eq_right hw.2]
      rw [hz, Int.add_zero]
      rw [sumList_congr (g := fun _ => (1 : Int)) (fun w hw => by
        simp only [List.mem_filter, decide_eq_true_eq] at hw; rw [ite_eq_left hw.2])]
      rw [sumList_const]; omega
    rw [hsum, hfilt]; rfl
  have hrhs : sumList S (fun w => sumD5 (S.erase w) f) =
      sumList S (fun w => sumList S fun a => sumList S fun b => sumList S fun c => sumList S fun d => sumList S fun e =>
        if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧
           a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e then f a b c d e else 0) := by
    apply sumList_congr; intro w hw
    unfold sumD5
    rw [← sumList_erase_eq hnd hw]; apply sumList_congr; intro a _
    by_cases hwa : w ≠ a
    · rw [ite_eq_left hwa]; rw [← sumList_erase_eq hnd hw]; apply sumList_congr; intro b _
      by_cases hwb : w ≠ b
      · rw [ite_eq_left hwb]; rw [← sumList_erase_eq hnd hw]; apply sumList_congr; intro c _
        by_cases hwc : w ≠ c
        · rw [ite_eq_left hwc]; rw [← sumList_erase_eq hnd hw]; apply sumList_congr; intro d _
          by_cases hwd : w ≠ d
          · rw [ite_eq_left hwd]; rw [← sumList_erase_eq hnd hw]; apply sumList_congr; intro e _
            by_cases hwe : w ≠ e <;> simp [hwa, hwb, hwc, hwd, hwe]
          · rw [ite_eq_right hwd]; exact (sumList_eq_zero fun e _ => by simp [hwd]).symm
        · rw [ite_eq_right hwc]; exact (sumList_eq_zero fun d _ => sumList_eq_zero fun e _ => by simp [hwc]).symm
      · rw [ite_eq_right hwb]
        exact (sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => sumList_eq_zero fun e _ => by simp [hwb]).symm
    · rw [ite_eq_right hwa]
      exact (sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => sumList_eq_zero fun d _ => sumList_eq_zero fun e _ => by simp [hwa]).symm
  rw [hrhs]; symm; rw [sumList_swap]
  unfold sumD5
  apply sumList_congr; intro a ha; rw [sumList_swap]
  apply sumList_congr; intro b hb; rw [sumList_swap]
  apply sumList_congr; intro c hc; rw [sumList_swap]
  apply sumList_congr; intro d hd; rw [sumList_swap]
  apply sumList_congr; intro e he; symm
  by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e
  · rw [ite_eq_left hdist]
    have hmul : sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e then f a b c d e else 0) =
        f a b c d e * sumList S (fun w => if w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e then (1 : Int) else 0) := by
      rw [← sumList_mul_left]; apply sumList_congr; intro w _
      by_cases hw : w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e
      · rw [ite_eq_left ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2,
            hdist.1, hdist.2.1, hdist.2.2.1, hdist.2.2.2.1, hdist.2.2.2.2.1,
            hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.1,
            hdist.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2⟩, ite_eq_left hw, Int.mul_one]
      · have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧
            a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) := by
          rintro ⟨h1, h2, h3, h4, h5, _⟩; exact hw ⟨h1, h2, h3, h4, h5⟩
        rw [ite_eq_right hf, ite_eq_right hw, Int.mul_zero]
    rw [hmul, h1 a b c d e ha hb hc hd he hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1
        hdist.2.2.2.2.1 hdist.2.2.2.2.2.1 hdist.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.1
        hdist.2.2.2.2.2.2.2.2.1 hdist.2.2.2.2.2.2.2.2.2]; omega
  · rw [ite_eq_right hdist]
    exact (sumList_eq_zero fun w _ => by
      have hf : ¬(w ≠ a ∧ w ≠ b ∧ w ≠ c ∧ w ≠ d ∧ w ≠ e ∧
          a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) := by
        rintro ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
        exact hdist ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      rw [ite_eq_right hf]).symm

theorem affMap5_countParas {n d p0 v0 v1 v2 v3 v4 : Nat}
    (h : Indep5 n d v0 v1 v2 v3 v4)
    {S' : List V5} (hnd : S'.Nodup) (hlen : S'.length ≤ 6) (hsub : ∀ x ∈ S', InSub5 d x) :
    countParasF3 n (S'.map (affMap5 n p0 v0 v1 v2 v3 v4)) = countParasV5 S' := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have h8 : para8 n (S'.map φ) =
      sumD4 S' (fun a b c x => if a.add b = c.add x then 1 else 0) := by
    unfold para8 sumD4
    rw [sumList_map]; apply sumList_congr; intro a ha
    rw [sumList_map]; apply sumList_congr; intro b hb
    rw [sumList_map]; apply sumList_congr; intro c hc
    rw [sumList_map]; apply sumList_congr; intro x hx
    have eab : φ a ≠ φ b ↔ a ≠ b := not_congr (h.aff_eq_iff (hsub a ha) (hsub b hb))
    have eac : φ a ≠ φ c ↔ a ≠ c := not_congr (h.aff_eq_iff (hsub a ha) (hsub c hc))
    have eax : φ a ≠ φ x ↔ a ≠ x := not_congr (h.aff_eq_iff (hsub a ha) (hsub x hx))
    have ebc : φ b ≠ φ c ↔ b ≠ c := not_congr (h.aff_eq_iff (hsub b hb) (hsub c hc))
    have ebx : φ b ≠ φ x ↔ b ≠ x := not_congr (h.aff_eq_iff (hsub b hb) (hsub x hx))
    have ecx : φ c ≠ φ x ↔ c ≠ x := not_congr (h.aff_eq_iff (hsub c hc) (hsub x hx))
    have eadd := affMap5_add2_eq_add2_iff (p0 := p0) h (hsub a ha) (hsub b hb) (hsub c hc) (hsub x hx)
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x
    · by_cases hadd : a.add b = c.add x
      · have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ c ≠ φ x ∧
            f3Add n (φ a) (φ b) = f3Add n (φ c) (φ x) then (1 : Int) else 0) = 1 :=
          ite_eq_left ⟨eab.mpr hdist.1, eac.mpr hdist.2.1, eax.mpr hdist.2.2.1,
            ebc.mpr hdist.2.2.2.1, ebx.mpr hdist.2.2.2.2.1, ecx.mpr hdist.2.2.2.2.2, eadd.mpr hadd⟩
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x then (if a.add b = c.add x then (1 : Int) else 0) else 0) = 1 := by
          rw [ite_eq_left hdist, ite_eq_left hadd]
        exact hL.trans hR.symm
      · have hf : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ c ≠ φ x ∧ f3Add n (φ a) (φ b) = f3Add n (φ c) (φ x)) :=
          fun hh => hadd (eadd.mp hh.2.2.2.2.2.2)
        have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ c ≠ φ x ∧
            f3Add n (φ a) (φ b) = f3Add n (φ c) (φ x) then (1 : Int) else 0) = 0 := ite_eq_right hf
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ b ≠ c ∧ b ≠ x ∧ c ≠ x then (if a.add b = c.add x then (1 : Int) else 0) else 0) = 0 := by
          rw [ite_eq_left hdist, ite_eq_right hadd]
        exact hL.trans hR.symm
    · have hf : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ c ≠ φ x ∧ f3Add n (φ a) (φ b) = f3Add n (φ c) (φ x)) := by
        intro hh; exact hdist ⟨eab.mp hh.1, eac.mp hh.2.1, eax.mp hh.2.2.1, ebc.mp hh.2.2.2.1, ebx.mp hh.2.2.2.2.1, ecx.mp hh.2.2.2.2.2.1⟩
      rw [ite_eq_right hf, ite_eq_right hdist]
  have hmul8 : sumD4 S' (fun a b c x => if a.add b = c.add x then 1 else 0) = 8 * countParasV5 S' := by
    by_cases hle3 : S'.length ≤ 3
    · have h0 : sumD4 S' (fun _ _ _ _ => (1 : Int)) = 0 := by
        rw [sumD4_const hnd]
        have hlc : S'.length = 0 ∨ S'.length = 1 ∨ S'.length = 2 ∨ S'.length = 3 := by omega
        rcases hlc with hl | hl | hl | hl <;> (rw [hl]; decide)
      have hnn : 0 ≤ sumD4 S' (fun a b c x => if a.add b = c.add x then 1 else 0) := by
        unfold sumD4
        exact sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ =>
          sumList_nonneg fun _ _ => ite_01_nonneg
      have hle : sumD4 S' (fun a b c x => if a.add b = c.add x then 1 else 0) ≤ sumD4 S' (fun _ _ _ _ => (1 : Int)) := by
        unfold sumD4
        exact sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ =>
          sumList_le_sumList fun _ _ => ite_01_le
      have hc0 : countParasV5 S' = 0 := by
        cases S' with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t2 =>
          cases t2 with | nil => rfl | cons _ t3 => cases t3 with | nil => rfl | cons _ _ => simp at hle3
      omega
    · match S' with
      | [a, b, c, x] => exact para8_V5_len4 hnd
      | [a, b, c, x, e] =>
        rw [sumD4_len5 hnd rfl]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
        obtain ⟨⟨hab, hac, hax, hae⟩, ⟨hbc, hbx, hbe⟩, ⟨hcx, hce⟩, hxe⟩ := hnd
        have ea : ([a, b, c, x, e].erase a) = [b, c, x, e] := by simp
        have eb : ([a, b, c, x, e].erase b) = [a, c, x, e] := by simp [beq_false_of_ne hab]
        have ec : ([a, b, c, x, e].erase c) = [a, b, x, e] := by simp [beq_false_of_ne hac, beq_false_of_ne hbc]
        have ex : ([a, b, c, x, e].erase x) = [a, b, c, e] := by simp [beq_false_of_ne hax, beq_false_of_ne hbx, beq_false_of_ne hcx]
        have ee : ([a, b, c, x, e].erase e) = [a, b, c, x] := by simp [beq_false_of_ne hae, beq_false_of_ne hbe, beq_false_of_ne hce, beq_false_of_ne hxe]
        simp only [sumList, ea, eb, ec, ex, ee, Int.add_zero]
        rw [para8_V5_len4 (by simp [hbc, hbx, hbe, hcx, hce, hxe]),
            para8_V5_len4 (by simp [hac, hax, hae, hcx, hce, hxe]),
            para8_V5_len4 (by simp [hab, hax, hae, hbx, hbe, hxe]),
            para8_V5_len4 (by simp [hab, hac, hae, hbc, hbe, hce]),
            para8_V5_len4 (by simp [hab, hac, hax, hbc, hbx, hcx])]
        unfold countParasV5; dsimp only; omega
      | [a, b, c, x, e, f] =>
        have h2 := sumD4_len6 hnd rfl (fun p q r s => if p.add q = r.add s then 1 else 0)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
        obtain ⟨⟨hab, hac, hax, hae, haf⟩, ⟨hbc, hbx, hbe, hbf⟩, ⟨hcx, hce, hcf⟩, ⟨hxe, hxf⟩, hef⟩ := hnd
        have ea : ([a, b, c, x, e, f].erase a) = [b, c, x, e, f] := by simp
        have eb : ([a, b, c, x, e, f].erase b) = [a, c, x, e, f] := by simp [beq_false_of_ne hab]
        have ec : ([a, b, c, x, e, f].erase c) = [a, b, x, e, f] := by simp [beq_false_of_ne hac, beq_false_of_ne hbc]
        have ex : ([a, b, c, x, e, f].erase x) = [a, b, c, e, f] := by simp [beq_false_of_ne hax, beq_false_of_ne hbx, beq_false_of_ne hcx]
        have ee : ([a, b, c, x, e, f].erase e) = [a, b, c, x, f] := by simp [beq_false_of_ne hae, beq_false_of_ne hbe, beq_false_of_ne hce, beq_false_of_ne hxe]
        have ef : ([a, b, c, x, e, f].erase f) = [a, b, c, x, e] := by simp [beq_false_of_ne haf, beq_false_of_ne hbf, beq_false_of_ne hcf, beq_false_of_ne hxf, beq_false_of_ne hef]
        have h5_eval : ∀ (p q r s t : V5), ([p, q, r, s, t] : List V5).Nodup →
            sumD4 [p, q, r, s, t] (fun u v y z => if u.add v = y.add z then 1 else 0) =
            8 * (isPara4V5 p q r s + isPara4V5 p q r t + isPara4V5 p q s t + isPara4V5 p r s t + isPara4V5 q r s t) := by
          intro p q r s t hnd5
          rw [sumD4_len5 hnd5 rfl]
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd5
          obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩ := hnd5
          have e1 : ([p, q, r, s, t].erase p) = [q, r, s, t] := by simp
          have e2 : ([p, q, r, s, t].erase q) = [p, r, s, t] := by simp [beq_false_of_ne h1]
          have e3 : ([p, q, r, s, t].erase r) = [p, q, s, t] := by simp [beq_false_of_ne h2, beq_false_of_ne h5]
          have e4 : ([p, q, r, s, t].erase s) = [p, q, r, t] := by simp [beq_false_of_ne h3, beq_false_of_ne h6, beq_false_of_ne h8]
          have e5 : ([p, q, r, s, t].erase t) = [p, q, r, s] := by simp [beq_false_of_ne h4, beq_false_of_ne h7, beq_false_of_ne h9, beq_false_of_ne h10]
          simp only [sumList, e1, e2, e3, e4, e5, Int.add_zero]
          rw [para8_V5_len4 (by simp [h5, h6, h7, h8, h9, h10]),
              para8_V5_len4 (by simp [h2, h3, h4, h8, h9, h10]),
              para8_V5_len4 (by simp [h1, h3, h4, h6, h7, h10]),
              para8_V5_len4 (by simp [h1, h2, h4, h5, h7, h9]),
              para8_V5_len4 (by simp [h1, h2, h3, h5, h6, h8])]
          omega
        simp only [sumList, ea, eb, ec, ex, ee, ef, Int.add_zero] at h2
        rw [h5_eval b c x e f (by simp [hbc, hbx, hbe, hbf, hcx, hce, hcf, hxe, hxf, hef]),
            h5_eval a c x e f (by simp [hac, hax, hae, haf, hcx, hce, hcf, hxe, hxf, hef]),
            h5_eval a b x e f (by simp [hab, hax, hae, haf, hbx, hbe, hbf, hxe, hxf, hef]),
            h5_eval a b c e f (by simp [hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef]),
            h5_eval a b c x f (by simp [hab, hac, hax, haf, hbc, hbx, hbf, hcx, hcf, hxf]),
            h5_eval a b c x e (by simp [hab, hac, hax, hae, hbc, hbx, hbe, hcx, hce, hxe])] at h2
        unfold countParasV5; dsimp only; omega
      | [] | [_] | [_, _] | [_, _, _] => simp at hle3
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  unfold countParasF3; rw [h8, hmul8]; omega

theorem s5_24_V5_len5 {a b c d e : V5} (hnd : ([a, b, c, d, e] : List V5).Nodup) :
    sumD5 [a, b, c, d, e] (fun x y z u w => if ((((x.add y).add z).add u).add w).neg = w then 1 else 0) =
    24 * isS5V5 a b c d e := by
  have hsum_perm : ∀ {w : V5}, w ∈ [a, b, c, d, e] →
      ∀ x y z u, x ∈ [a, b, c, d, e].erase w → y ∈ [a, b, c, d, e].erase w →
        z ∈ [a, b, c, d, e].erase w → u ∈ [a, b, c, d, e].erase w →
        x ≠ y → x ≠ z → x ≠ u → y ≠ z → y ≠ u → z ≠ u →
        ((((x.add y).add z).add u).add w) = ((((a.add b).add c).add d).add e) := by
    intro w hw x y z u hx hy hz hu hxy hxz hxu hyz hyu hzu
    have hperm : [x, y, z, u, w].Perm [a, b, c, d, e] := by
      have hnw : ∀ q, q ∈ [a, b, c, d, e].erase w → q ≠ w := fun q hq heq => by
        subst heq; exact List.Nodup.not_mem_erase hnd hq
      have hndL : ([x, y, z, u, w] : List V5).Nodup := by
        simp [hxy, hxz, hxu, hyz, hyu, hzu, hnw x hx, hnw y hy, hnw z hz, hnw u hu]
      apply perm_of_nodup_mem_iff hndL hnd
      intro q
      constructor
      · intro hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl
        · exact List.mem_of_mem_erase hx
        · exact List.mem_of_mem_erase hy
        · exact List.mem_of_mem_erase hz
        · exact List.mem_of_mem_erase hu
        · exact hw
      · intro hq
        by_cases hmem : q ∈ [x, y, z, u, w]
        · exact hmem
        · exfalso
          have hlen5 : ([x, y, z, u, w] : List V5).length ≤ ([a, b, c, d, e].erase q).length :=
            nodup_length_le_of_subset _ _ hndL (fun r hr => by
              have hr' : r ∈ [a, b, c, d, e] := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact List.mem_of_mem_erase hx
                · exact List.mem_of_mem_erase hy
                · exact List.mem_of_mem_erase hz
                · exact List.mem_of_mem_erase hu
                · exact hw
              exact (List.mem_erase_of_ne (fun h => hmem (by subst h; exact hr))).mpr hr')
          rw [List.length_erase_of_mem hq] at hlen5; simp at hlen5
    have hfold : ∀ {l1 l2 : List V5}, l1.Perm l2 → l1.foldl V5.add V5.zero = l2.foldl V5.add V5.zero := by
      intro l1 l2 hp
      have hgen : ∀ (l1 l2 : List V5), l1.Perm l2 → ∀ acc : V5, l1.foldl V5.add acc = l2.foldl V5.add acc := by
        intro l1 l2 hp
        induction hp with
        | nil => intro _; rfl
        | cons r _ ih => intro acc; exact ih (acc.add r)
        | swap r s l =>
          intro acc; simp only [List.foldl_cons]
          have : (acc.add s).add r = (acc.add r).add s := by ac_rfl
          rw [this]
        | trans _ _ ih1 ih2 => intro acc; exact (ih1 acc).trans (ih2 acc)
      exact hgen l1 l2 hp V5.zero
    have hf := hfold hperm
    simp only [List.foldl_cons, List.foldl_nil, V5.zero_add] at hf
    exact hf
  rw [sumD5_eq_erase hnd]
  let ns := ((((a.add b).add c).add d).add e).neg
  have heval : ∀ w ∈ [a, b, c, d, e],
      sumD4 ([a, b, c, d, e].erase w) (fun x y z u => if ((((x.add y).add z).add u).add w).neg = w then 1 else 0) =
      if ns = w then 24 else 0 := by
    intro w hw
    have hcongr : sumD4 ([a, b, c, d, e].erase w)
        (fun x y z u => if ((((x.add y).add z).add u).add w).neg = w then 1 else 0) =
        sumD4 ([a, b, c, d, e].erase w) (fun _ _ _ _ => if ns = w then 1 else 0) := by
      unfold sumD4
      apply sumList_congr; intro x hx; apply sumList_congr; intro y hy
      apply sumList_congr; intro z hz; apply sumList_congr; intro u hu
      by_cases hdist : x ≠ y ∧ x ≠ z ∧ x ≠ u ∧ y ≠ z ∧ y ≠ u ∧ z ≠ u
      · rw [ite_eq_left hdist, ite_eq_left hdist]
        dsimp only
        rw [hsum_perm hw x y z u hx hy hz hu hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2]
      · simp [hdist]
    rw [hcongr, sumD4_const (hnd.erase w), List.length_erase_of_mem hw]
    change (4 : Int) * (4 - 1) * (4 - 2) * (4 - 3) * (if ns = w then 1 else 0) = if ns = w then 24 else 0
    split <;> omega
  rw [sumList_congr heval]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩ := hnd
  simp only [sumList, Int.add_zero]
  unfold isS5V5; dsimp only [ns]
  by_cases ha : ((((a.add b).add c).add d).add e).neg = a
  · simp [ha, hab, hac, had, hae, V5.beq_iff_eq]
  · by_cases hb : ((((a.add b).add c).add d).add e).neg = b
    · simp [hb, Ne.symm hab, hbc, hbd, hbe, V5.beq_iff_eq]
    · by_cases hc : ((((a.add b).add c).add d).add e).neg = c
      · simp [hc, Ne.symm hac, Ne.symm hbc, hcd, hce, V5.beq_iff_eq]
      · by_cases hd : ((((a.add b).add c).add d).add e).neg = d
        · simp [hd, Ne.symm had, Ne.symm hbd, Ne.symm hcd, hde, V5.beq_iff_eq]
        · by_cases he : ((((a.add b).add c).add d).add e).neg = e
          · simp [he, Ne.symm hae, Ne.symm hbe, Ne.symm hce, Ne.symm hde, V5.beq_iff_eq]
          · simp [ha, hb, hc, hd, he, V5.beq_iff_eq]

theorem affMap5_countS5 {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4)
    {S' : List V5} (hnd : S'.Nodup) (hlen : S'.length ≤ 6) (hsub : ∀ x ∈ S', InSub5 d x) :
    countS5F3 n (S'.map (affMap5 n p0 v0 v1 v2 v3 v4)) = countS5V5 S' := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have h24 : s5_24 n (S'.map φ) =
      sumD5 S' (fun a b c x e => if ((((a.add b).add c).add x).add e).neg = e then 1 else 0) := by
    unfold s5_24 sumD5
    rw [sumList_map]; apply sumList_congr; intro a ha
    rw [sumList_map]; apply sumList_congr; intro b hb
    rw [sumList_map]; apply sumList_congr; intro c hc
    rw [sumList_map]; apply sumList_congr; intro x hx
    rw [sumList_map]; apply sumList_congr; intro e he
    have eab : φ a ≠ φ b ↔ a ≠ b := not_congr (h.aff_eq_iff (hsub a ha) (hsub b hb))
    have eac : φ a ≠ φ c ↔ a ≠ c := not_congr (h.aff_eq_iff (hsub a ha) (hsub c hc))
    have eax : φ a ≠ φ x ↔ a ≠ x := not_congr (h.aff_eq_iff (hsub a ha) (hsub x hx))
    have eae : φ a ≠ φ e ↔ a ≠ e := not_congr (h.aff_eq_iff (hsub a ha) (hsub e he))
    have ebc : φ b ≠ φ c ↔ b ≠ c := not_congr (h.aff_eq_iff (hsub b hb) (hsub c hc))
    have ebx : φ b ≠ φ x ↔ b ≠ x := not_congr (h.aff_eq_iff (hsub b hb) (hsub x hx))
    have ebe : φ b ≠ φ e ↔ b ≠ e := not_congr (h.aff_eq_iff (hsub b hb) (hsub e he))
    have ecx : φ c ≠ φ x ↔ c ≠ x := not_congr (h.aff_eq_iff (hsub c hc) (hsub x hx))
    have ece : φ c ≠ φ e ↔ c ≠ e := not_congr (h.aff_eq_iff (hsub c hc) (hsub e he))
    have exe : φ x ≠ φ e ↔ x ≠ e := not_congr (h.aff_eq_iff (hsub x hx) (hsub e he))
    have es5 := affMap5_s5_eq_iff hp0 h (hsub a ha) (hsub b hb) (hsub c hc) (hsub x hx) (hsub e he)
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ c ≠ x ∧ c ≠ e ∧ x ≠ e
    · by_cases hs5 : ((((a.add b).add c).add x).add e).neg = e
      · have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ x ≠ φ e ∧
            f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (φ a) (φ b)) (φ c)) (φ x)) (φ e)) = φ e then (1 : Int) else 0) = 1 :=
          ite_eq_left ⟨eab.mpr hdist.1, eac.mpr hdist.2.1, eax.mpr hdist.2.2.1, eae.mpr hdist.2.2.2.1,
            ebc.mpr hdist.2.2.2.2.1, ebx.mpr hdist.2.2.2.2.2.1, ebe.mpr hdist.2.2.2.2.2.2.1,
            ecx.mpr hdist.2.2.2.2.2.2.2.1, ece.mpr hdist.2.2.2.2.2.2.2.2.1, exe.mpr hdist.2.2.2.2.2.2.2.2.2,
            es5.mpr hs5⟩
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ c ≠ x ∧ c ≠ e ∧ x ≠ e then
            (if ((((a.add b).add c).add x).add e).neg = e then (1 : Int) else 0) else 0) = 1 := by
          rw [ite_eq_left hdist, ite_eq_left hs5]
        exact hL.trans hR.symm
      · have hf : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ x ≠ φ e ∧
            f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (φ a) (φ b)) (φ c)) (φ x)) (φ e)) = φ e) :=
          fun hh => hs5 (es5.mp hh.2.2.2.2.2.2.2.2.2.2)
        have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ x ≠ φ e ∧
            f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (φ a) (φ b)) (φ c)) (φ x)) (φ e)) = φ e then (1 : Int) else 0) = 0 :=
          ite_eq_right hf
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ c ≠ x ∧ c ≠ e ∧ x ≠ e then
            (if ((((a.add b).add c).add x).add e).neg = e then (1 : Int) else 0) else 0) = 0 := by
          rw [ite_eq_left hdist, ite_eq_right hs5]
        exact hL.trans hR.symm
    · have hf : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧
          φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ x ≠ φ e ∧
          f3Neg n (f3Add n (f3Add n (f3Add n (f3Add n (φ a) (φ b)) (φ c)) (φ x)) (φ e)) = φ e) := by
        intro hh
        exact hdist ⟨eab.mp hh.1, eac.mp hh.2.1, eax.mp hh.2.2.1, eae.mp hh.2.2.2.1,
          ebc.mp hh.2.2.2.2.1, ebx.mp hh.2.2.2.2.2.1, ebe.mp hh.2.2.2.2.2.2.1,
          ecx.mp hh.2.2.2.2.2.2.2.1, ece.mp hh.2.2.2.2.2.2.2.2.1, exe.mp hh.2.2.2.2.2.2.2.2.2.1⟩
      rw [ite_eq_right hf, ite_eq_right hdist]
  have hmul24 : sumD5 S' (fun a b c x e => if ((((a.add b).add c).add x).add e).neg = e then 1 else 0) =
      24 * countS5V5 S' := by
    by_cases hle4 : S'.length ≤ 4
    · have h0 : sumD5 S' (fun _ _ _ _ _ => (1 : Int)) = 0 := by
        rw [sumD5_eq_erase hnd]; apply sumList_eq_zero; intro e he
        rw [sumD4_const (hnd.erase e), List.length_erase_of_mem he]
        have hlc : S'.length = 1 ∨ S'.length = 2 ∨ S'.length = 3 ∨ S'.length = 4 := by
          have := List.length_pos_of_mem he; omega
        rcases hlc with hl | hl | hl | hl <;> (rw [hl]; decide)
      have hnn : 0 ≤ sumD5 S' (fun a b c x e => if ((((a.add b).add c).add x).add e).neg = e then 1 else 0) := by
        unfold sumD5
        exact sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ =>
          sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => ite_01_nonneg
      have hle : sumD5 S' (fun a b c x e => if ((((a.add b).add c).add x).add e).neg = e then 1 else 0) ≤
          sumD5 S' (fun _ _ _ _ _ => (1 : Int)) := by
        unfold sumD5
        exact sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ =>
          sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => ite_01_le
      have hc0 : countS5V5 S' = 0 := by
        cases S' with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ t2 =>
          cases t2 with | nil => rfl | cons _ t3 => cases t3 with | nil => rfl | cons _ t4 =>
            cases t4 with | nil => rfl | cons _ _ => simp at hle4
      omega
    · match S' with
      | [a, b, c, x, e] => exact s5_24_V5_len5 hnd
      | [a, b, c, x, e, f] =>
        rw [sumD5_len6 hnd rfl]
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
        obtain ⟨⟨hab, hac, hax, hae, haf⟩, ⟨hbc, hbx, hbe, hbf⟩, ⟨hcx, hce, hcf⟩, ⟨hxe, hxf⟩, hef⟩ := hnd
        have ea : ([a, b, c, x, e, f].erase a) = [b, c, x, e, f] := by simp
        have eb : ([a, b, c, x, e, f].erase b) = [a, c, x, e, f] := by simp [beq_false_of_ne hab]
        have ec : ([a, b, c, x, e, f].erase c) = [a, b, x, e, f] := by simp [beq_false_of_ne hac, beq_false_of_ne hbc]
        have ex : ([a, b, c, x, e, f].erase x) = [a, b, c, e, f] := by simp [beq_false_of_ne hax, beq_false_of_ne hbx, beq_false_of_ne hcx]
        have ee : ([a, b, c, x, e, f].erase e) = [a, b, c, x, f] := by simp [beq_false_of_ne hae, beq_false_of_ne hbe, beq_false_of_ne hce, beq_false_of_ne hxe]
        have ef : ([a, b, c, x, e, f].erase f) = [a, b, c, x, e] := by simp [beq_false_of_ne haf, beq_false_of_ne hbf, beq_false_of_ne hcf, beq_false_of_ne hxf, beq_false_of_ne hef]
        simp only [sumList, ea, eb, ec, ex, ee, ef, Int.add_zero]
        rw [s5_24_V5_len5 (by simp [hbc, hbx, hbe, hbf, hcx, hce, hcf, hxe, hxf, hef]),
            s5_24_V5_len5 (by simp [hac, hax, hae, haf, hcx, hce, hcf, hxe, hxf, hef]),
            s5_24_V5_len5 (by simp [hab, hax, hae, haf, hbx, hbe, hbf, hxe, hxf, hef]),
            s5_24_V5_len5 (by simp [hab, hac, hae, haf, hbc, hbe, hbf, hce, hcf, hef]),
            s5_24_V5_len5 (by simp [hab, hac, hax, haf, hbc, hbx, hbf, hcx, hcf, hxf]),
            s5_24_V5_len5 (by simp [hab, hac, hax, hae, hbc, hbx, hbe, hcx, hce, hxe])]
        unfold countS5V5; dsimp only; omega
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => simp at hle4
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  unfold countS5F3; rw [h24, hmul24]; omega

theorem affMap5_count6Splits {n d p0 v0 v1 v2 v3 v4 : Nat}
    (h : Indep5 n d v0 v1 v2 v3 v4)
    {S' : List V5} (hnd : S'.Nodup) (hlen : S'.length ≤ 6) (hsub : ∀ x ∈ S', InSub5 d x) :
    count6SplitsF3 n (S'.map (affMap5 n p0 v0 v1 v2 v3 v4)) = count6SplitsV5 S' := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have h72 : split72 n (S'.map φ) =
      sumD6 S' (fun a b c x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) := by
    unfold split72 sumD6
    rw [sumList_map]; apply sumList_congr; intro a ha
    rw [sumList_map]; apply sumList_congr; intro b hb
    rw [sumList_map]; apply sumList_congr; intro c hc
    rw [sumList_map]; apply sumList_congr; intro x hx
    rw [sumList_map]; apply sumList_congr; intro e he
    rw [sumList_map]; apply sumList_congr; intro f hf
    have e3 : f3Add n (f3Add n (φ a) (φ b)) (φ c) = f3Add n (f3Add n (φ x) (φ e)) (φ f) ↔
        (a.add b).add c = (x.add e).add f := by
      dsimp only [φ]
      rw [affMap5_sum3 (p0 := p0) h.hv0 h.hv1 h.hv2 h.hv3 h.hv4 a b c,
          affMap5_sum3 (p0 := p0) h.hv0 h.hv1 h.hv2 h.hv3 h.hv4 x e f]
      exact h.lin_eq_iff (InSub5_add (InSub5_add (hsub a ha) (hsub b hb)) (hsub c hc))
        (InSub5_add (InSub5_add (hsub x hx) (hsub e he)) (hsub f hf))
    have eab := not_congr (h.aff_eq_iff (p0 := p0) (hsub a ha) (hsub b hb))
    have eac := not_congr (h.aff_eq_iff (p0 := p0) (hsub a ha) (hsub c hc))
    have eax := not_congr (h.aff_eq_iff (p0 := p0) (hsub a ha) (hsub x hx))
    have eae := not_congr (h.aff_eq_iff (p0 := p0) (hsub a ha) (hsub e he))
    have eaf := not_congr (h.aff_eq_iff (p0 := p0) (hsub a ha) (hsub f hf))
    have ebc := not_congr (h.aff_eq_iff (p0 := p0) (hsub b hb) (hsub c hc))
    have ebx := not_congr (h.aff_eq_iff (p0 := p0) (hsub b hb) (hsub x hx))
    have ebe := not_congr (h.aff_eq_iff (p0 := p0) (hsub b hb) (hsub e he))
    have ebf := not_congr (h.aff_eq_iff (p0 := p0) (hsub b hb) (hsub f hf))
    have ecx := not_congr (h.aff_eq_iff (p0 := p0) (hsub c hc) (hsub x hx))
    have ece := not_congr (h.aff_eq_iff (p0 := p0) (hsub c hc) (hsub e he))
    have ecf := not_congr (h.aff_eq_iff (p0 := p0) (hsub c hc) (hsub f hf))
    have exe := not_congr (h.aff_eq_iff (p0 := p0) (hsub x hx) (hsub e he))
    have exf := not_congr (h.aff_eq_iff (p0 := p0) (hsub x hx) (hsub f hf))
    have eef := not_congr (h.aff_eq_iff (p0 := p0) (hsub e he) (hsub f hf))
    by_cases hdist : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ a ≠ f ∧
        b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ b ≠ f ∧ c ≠ x ∧ c ≠ e ∧ c ≠ f ∧ x ≠ e ∧ x ≠ f ∧ e ≠ f
    · by_cases hsum : (a.add b).add c = (x.add e).add f
      · have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ a ≠ φ f ∧
            φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧ φ b ≠ φ f ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ c ≠ φ f ∧ φ x ≠ φ e ∧ φ x ≠ φ f ∧ φ e ≠ φ f ∧
            f3Add n (f3Add n (φ a) (φ b)) (φ c) = f3Add n (f3Add n (φ x) (φ e)) (φ f) then (1 : Int) else 0) = 1 :=
          ite_eq_left ⟨eab.mpr hdist.1, eac.mpr hdist.2.1, eax.mpr hdist.2.2.1, eae.mpr hdist.2.2.2.1, eaf.mpr hdist.2.2.2.2.1,
            ebc.mpr hdist.2.2.2.2.2.1, ebx.mpr hdist.2.2.2.2.2.2.1, ebe.mpr hdist.2.2.2.2.2.2.2.1, ebf.mpr hdist.2.2.2.2.2.2.2.2.1,
            ecx.mpr hdist.2.2.2.2.2.2.2.2.2.1, ece.mpr hdist.2.2.2.2.2.2.2.2.2.2.1, ecf.mpr hdist.2.2.2.2.2.2.2.2.2.2.2.1,
            exe.mpr hdist.2.2.2.2.2.2.2.2.2.2.2.2.1, exf.mpr hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eef.mpr hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            e3.mpr hsum⟩
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ a ≠ f ∧
            b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ b ≠ f ∧ c ≠ x ∧ c ≠ e ∧ c ≠ f ∧ x ≠ e ∧ x ≠ f ∧ e ≠ f then
            (if (a.add b).add c = (x.add e).add f then (1 : Int) else 0) else 0) = 1 := by
          rw [ite_eq_left hdist, ite_eq_left hsum]
        exact hL.trans hR.symm
      · have hf' : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ a ≠ φ f ∧
            φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧ φ b ≠ φ f ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ c ≠ φ f ∧ φ x ≠ φ e ∧ φ x ≠ φ f ∧ φ e ≠ φ f ∧
            f3Add n (f3Add n (φ a) (φ b)) (φ c) = f3Add n (f3Add n (φ x) (φ e)) (φ f)) :=
          fun hh => hsum (e3.mp hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        have hL : (if φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ a ≠ φ f ∧
            φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧ φ b ≠ φ f ∧
            φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ c ≠ φ f ∧ φ x ≠ φ e ∧ φ x ≠ φ f ∧ φ e ≠ φ f ∧
            f3Add n (f3Add n (φ a) (φ b)) (φ c) = f3Add n (f3Add n (φ x) (φ e)) (φ f) then (1 : Int) else 0) = 0 :=
          ite_eq_right hf'
        have hR : (if a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ e ∧ a ≠ f ∧
            b ≠ c ∧ b ≠ x ∧ b ≠ e ∧ b ≠ f ∧ c ≠ x ∧ c ≠ e ∧ c ≠ f ∧ x ≠ e ∧ x ≠ f ∧ e ≠ f then
            (if (a.add b).add c = (x.add e).add f then (1 : Int) else 0) else 0) = 0 := by
          rw [ite_eq_left hdist, ite_eq_right hsum]
        exact hL.trans hR.symm
    · have hf' : ¬(φ a ≠ φ b ∧ φ a ≠ φ c ∧ φ a ≠ φ x ∧ φ a ≠ φ e ∧ φ a ≠ φ f ∧
          φ b ≠ φ c ∧ φ b ≠ φ x ∧ φ b ≠ φ e ∧ φ b ≠ φ f ∧
          φ c ≠ φ x ∧ φ c ≠ φ e ∧ φ c ≠ φ f ∧ φ x ≠ φ e ∧ φ x ≠ φ f ∧ φ e ≠ φ f ∧
          f3Add n (f3Add n (φ a) (φ b)) (φ c) = f3Add n (f3Add n (φ x) (φ e)) (φ f)) := by
        intro hh
        exact hdist ⟨eab.mp hh.1, eac.mp hh.2.1, eax.mp hh.2.2.1, eae.mp hh.2.2.2.1, eaf.mp hh.2.2.2.2.1,
          ebc.mp hh.2.2.2.2.2.1, ebx.mp hh.2.2.2.2.2.2.1, ebe.mp hh.2.2.2.2.2.2.2.1, ebf.mp hh.2.2.2.2.2.2.2.2.1,
          ecx.mp hh.2.2.2.2.2.2.2.2.2.1, ece.mp hh.2.2.2.2.2.2.2.2.2.2.1, ecf.mp hh.2.2.2.2.2.2.2.2.2.2.2.1,
          exe.mp hh.2.2.2.2.2.2.2.2.2.2.2.2.1, exf.mp hh.2.2.2.2.2.2.2.2.2.2.2.2.2.1, eef.mp hh.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
      rw [ite_eq_right hf', ite_eq_right hdist]
  by_cases hlt6 : S'.length < 6
  · have h0 : sumD6 S' (fun _ _ _ _ _ _ => (1 : Int)) = 0 := by
      rw [sumD6_eq_erase3 hnd]
      change sumList S' (fun a => sumList S' (fun b => sumList S' (fun c =>
        if a ≠ b ∧ a ≠ c ∧ b ≠ c then sumD3 (((S'.erase a).erase b).erase c) (fun _ _ _ => (1 : Int)) else 0))) = 0
      apply sumList_eq_zero; intro a ha; apply sumList_eq_zero; intro b hb; apply sumList_eq_zero; intro c hc
      by_cases habc : a ≠ b ∧ a ≠ c ∧ b ≠ c
      · rw [ite_eq_left habc]
        have hb1 : b ∈ S'.erase a := (List.mem_erase_of_ne (Ne.symm habc.1)).mpr hb
        have hc2 : c ∈ (S'.erase a).erase b :=
          (List.mem_erase_of_ne (Ne.symm habc.2.2)).mpr ((List.mem_erase_of_ne (Ne.symm habc.2.1)).mpr hc)
        have hndR := ((hnd.erase a).erase b).erase c
        have hlenR : (((S'.erase a).erase b).erase c).length < 3 := by
          rw [List.length_erase_of_mem hc2, List.length_erase_of_mem hb1, List.length_erase_of_mem ha]; omega
        rw [sumD3_const hndR]
        have hle2 : (((S'.erase a).erase b).erase c).length = 0 ∨
                    (((S'.erase a).erase b).erase c).length = 1 ∨
                    (((S'.erase a).erase b).erase c).length = 2 := by omega
        rcases hle2 with h | h | h <;> (rw [h]; decide)
      · rw [ite_eq_right habc]
    have hnn : 0 ≤ sumD6 S' (fun a b c x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) := by
      unfold sumD6
      exact sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ =>
        sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => sumList_nonneg fun _ _ => ite_01_nonneg
    have hle : sumD6 S' (fun a b c x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) ≤
        sumD6 S' (fun _ _ _ _ _ _ => (1 : Int)) := by
      unfold sumD6
      exact sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ =>
        sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => sumList_le_sumList fun _ _ => ite_01_le
    have hne6 : ((S'.map φ).length == 6) = false := by rw [List.length_map]; exact beq_false_of_ne (by omega)
    have hc0 : count6SplitsV5 S' = 0 := by
      cases S' with | nil => rfl | cons _ t1 => cases t1 with | nil => rfl | cons _ t2 =>
        cases t2 with | nil => rfl | cons _ t3 => cases t3 with | nil => rfl | cons _ t4 =>
          cases t4 with | nil => rfl | cons _ t5 => cases t5 with | nil => rfl | cons _ _ => simp only [List.length_cons] at hlt6; omega
    unfold count6SplitsF3; rw [hne6, h72, hc0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega
  · match S' with
    | [x0, x1, x2, x3, x4, x5] =>
    let S6 : List V5 := [x0, x1, x2, x3, x4, x5]
    let tot := ((((x0.add x1).add x2).add x3).add x4).add x5
    have hfull : (if ((S6.map φ).length == 6 && sumF3 n (S6.map φ) == 0) = true then (1 : Int) else 0) =
        (if tot.beq V5.zero then 1 else 0) := by
      have hlen6 : (S6.map φ).length = 6 := rfl
      rw [hlen6, affMap5_sum6 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
      have htot_sub : InSub5 d tot :=
        InSub5_add (InSub5_add (InSub5_add (InSub5_add (InSub5_add
          (hsub x0 (by simp)) (hsub x1 (by simp))) (hsub x2 (by simp)))
          (hsub x3 (by simp))) (hsub x4 (by simp))) (hsub x5 (by simp))
      have hziff : linMap5 n v0 v1 v2 v3 v4 tot = 0 ↔ tot = V5.zero := by
        rw [← linMap5_zero n v0 v1 v2 v3 v4]
        exact h.lin_eq_iff htot_sub (InSub5_zero d)
      by_cases ht : tot = V5.zero
      · have h0 : linMap5 n v0 v1 v2 v3 v4 tot = 0 := hziff.mpr ht
        rw [h0, (V5.beq_iff_eq _ _).mpr ht]; rfl
      · have hne : linMap5 n v0 v1 v2 v3 v4 tot ≠ 0 := fun e => ht (hziff.mp e)
        rw [beq_false_of_ne hne, (V5.beq_false_iff_ne _ _).mpr ht]; rfl
    have hsplit_eq : sumD6 S6 (fun a b c x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) =
        72 * ((if ((x0.add x1).add x2).beq tot.neg then 1 else 0) +
              (if ((x0.add x1).add x3).beq tot.neg then 1 else 0) +
              (if ((x0.add x1).add x4).beq tot.neg then 1 else 0) +
              (if ((x0.add x1).add x5).beq tot.neg then 1 else 0) +
              (if ((x0.add x2).add x3).beq tot.neg then 1 else 0) +
              (if ((x0.add x2).add x4).beq tot.neg then 1 else 0) +
              (if ((x0.add x2).add x5).beq tot.neg then 1 else 0) +
              (if ((x0.add x3).add x4).beq tot.neg then 1 else 0) +
              (if ((x0.add x3).add x5).beq tot.neg then 1 else 0) +
              (if ((x0.add x4).add x5).beq tot.neg then 1 else 0)) := by
      have hhalf : ∀ a b c x e f : V5,
          [a, b, c, x, e, f].Perm S6 →
          ((a.add b).add c = (x.add e).add f ↔ (a.add b).add c = tot.neg) := by
        intro a b c x e f hp
        have hfold : ∀ {l1 l2 : List V5}, l1.Perm l2 → ∀ acc : V5, l1.foldl V5.add acc = l2.foldl V5.add acc := by
          intro l1 l2 hp
          induction hp with
          | nil => intro _; rfl
          | cons r _ ih => intro acc; exact ih (acc.add r)
          | swap r s l =>
            intro acc; simp only [List.foldl_cons]
            have : (acc.add s).add r = (acc.add r).add s := by ac_rfl
            rw [this]
          | trans _ _ ih1 ih2 => intro acc; exact (ih1 acc).trans (ih2 acc)
        have hsum := hfold hp V5.zero
        dsimp only [S6] at hsum
        simp only [List.foldl_cons, List.foldl_nil, V5.zero_add] at hsum
        have hsum2 : ((a.add b).add c).add ((x.add e).add f) = tot := by
          dsimp only [tot]; rw [← hsum]; ac_rfl
        have hchar3 : ∀ u v t : V5, u.add v = t → (u = v ↔ u = t.neg) := by
          intro u v t huv; subst huv
          constructor
          · intro h; subst h; rw [V5.add_self_eq_neg, V5.neg_neg]
          · intro h
            have h1 : u.add (u.add v) = V5.zero := by
              calc u.add (u.add v) = (u.add v).add u := V5.add_comm _ _
                _ = (u.add v).add (u.add v).neg := congrArg ((u.add v).add ·) h
                _ = V5.zero := V5.add_neg_self (u.add v)
            have h2 : u.neg.add v = V5.zero := by
              rw [← V5.add_self_eq_neg]; have : (u.add u).add v = u.add (u.add v) := by ac_rfl
              rw [this]; exact h1
            have h3 : u.add (u.neg.add v) = u := by rw [h2, V5.add_zero]
            have h4 : u.add (u.neg.add v) = v := by
              have : u.add (u.neg.add v) = (u.add u.neg).add v := by ac_rfl
              rw [this, V5.add_neg_self, V5.zero_add]
            exact h3.symm.trans h4
        exact hchar3 ((a.add b).add c) ((x.add e).add f) tot hsum2
      rw [sumD6_eq_erase3 hnd]
      have hinner : ∀ a ∈ S6, ∀ b ∈ S6, ∀ c ∈ S6,
          a ≠ b → a ≠ c → b ≠ c →
          sumD3 (((S6.erase a).erase b).erase c) (fun x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) =
          if (a.add b).add c = tot.neg then 6 else 0 := by
        intro a ha b hb c hc hab hac hbc
        let R := ((S6.erase a).erase b).erase c
        have hndR : R.Nodup := ((hnd.erase a).erase b).erase c
        have hb1 : b ∈ S6.erase a := (List.mem_erase_of_ne (Ne.symm hab)).mpr hb
        have hc2 : c ∈ (S6.erase a).erase b :=
          (List.mem_erase_of_ne (Ne.symm hbc)).mpr ((List.mem_erase_of_ne (Ne.symm hac)).mpr hc)
        have hlenR : R.length = 3 := by
          dsimp only [R]
          rw [List.length_erase_of_mem hc2, List.length_erase_of_mem hb1, List.length_erase_of_mem ha]
          rfl
        have hcongr : sumD3 R (fun x e f => if (a.add b).add c = (x.add e).add f then 1 else 0) =
            sumD3 R (fun _ _ _ => if (a.add b).add c = tot.neg then 1 else 0) := by
          unfold sumD3
          apply sumList_congr; intro x hx; apply sumList_congr; intro e he; apply sumList_congr; intro f hf
          by_cases hdist : x ≠ e ∧ x ≠ f ∧ e ≠ f
          · rw [ite_eq_left hdist, ite_eq_left hdist]
            have hnot_abc : ∀ q ∈ R, q ∈ S6 ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := by
              intro q hq
              have hq1 : q ≠ c := fun h => by subst h; exact List.Nodup.not_mem_erase ((hnd.erase a).erase b) hq
              have hq2 := List.mem_of_mem_erase hq
              have hq3 : q ≠ b := fun h => by subst h; exact List.Nodup.not_mem_erase (hnd.erase a) hq2
              have hq4 := List.mem_of_mem_erase hq2
              have hq5 : q ≠ a := fun h => by subst h; exact List.Nodup.not_mem_erase hnd hq4
              exact ⟨List.mem_of_mem_erase hq4, hq5, hq3, hq1⟩
            have hperm : [a, b, c, x, e, f].Perm S6 := by
              have hx' := hnot_abc x hx; have he' := hnot_abc e he; have hf' := hnot_abc f hf
              have hndL : ([a, b, c, x, e, f] : List V5).Nodup := by
                simp [hab, hac, hbc, Ne.symm hx'.2.1, Ne.symm hx'.2.2.1, Ne.symm hx'.2.2.2,
                      Ne.symm he'.2.1, Ne.symm he'.2.2.1, Ne.symm he'.2.2.2,
                      Ne.symm hf'.2.1, Ne.symm hf'.2.2.1, Ne.symm hf'.2.2.2, hdist.1, hdist.2.1, hdist.2.2]
              apply perm_of_nodup_mem_iff hndL hnd
              intro q; constructor
              · intro hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
                · exact ha
                · exact hb
                · exact hc
                · exact hx'.1
                · exact he'.1
                · exact hf'.1
              · intro hq
                by_cases hmem : q ∈ [a, b, c, x, e, f]
                · exact hmem
                · exfalso
                  have hle := nodup_length_le_of_subset _ _ hndL (fun r hr => by
                    have hr' : r ∈ S6 := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                      · exact ha
                      · exact hb
                      · exact hc
                      · exact hx'.1
                      · exact he'.1
                      · exact hf'.1
                    exact (List.mem_erase_of_ne (fun h => hmem (by subst h; exact hr))).mpr hr')
                  rw [List.length_erase_of_mem hq] at hle; simp at hle
            dsimp only; simp only [hhalf a b c x e f hperm]
          · rw [ite_eq_right hdist, ite_eq_right hdist]
        rw [hcongr, sumD3_const hndR, hlenR]
        change (3 : Int) * (3 - 1) * (3 - 2) * (if (a.add b).add c = tot.neg then 1 else 0) = _
        split <;> omega
      have hcongr3 : sumD3 S6 (fun a b c => sumD3 (((S6.erase a).erase b).erase c)
            (fun x e f => if (a.add b).add c = (x.add e).add f then 1 else 0)) =
          sumD3 S6 (fun a b c => if (a.add b).add c = tot.neg then 6 else 0) := by
        unfold sumD3
        apply sumList_congr; intro a ha; apply sumList_congr; intro b hb; apply sumList_congr; intro c hc
        by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
        · rw [ite_eq_left hdist, ite_eq_left hdist]; exact hinner a ha b hb c hc hdist.1 hdist.2.1 hdist.2.2
        · rw [ite_eq_right hdist, ite_eq_right hdist]
      rw [hcongr3]
      -- Now evaluate `sumD3 S6 (fun a b c => if (a + b) + c = -tot then 6 else 0)`:
      -- Every unordered 3-subset `{a, b, c}` has 6 orderings, and its complement has the SAME sum predicate!
      have hcomp_eq : ∀ u v w p q r : V5, [u, v, w, p, q, r].Perm S6 →
          ((p.add q).add r = tot.neg ↔ (u.add v).add w = tot.neg) := by
        intro u v w p q r hp
        have h1 := hhalf u v w p q r hp
        have h2 := hhalf p q r u v w (by
          have hsw : [p, q, r, u, v, w].Perm [u, v, w, p, q, r] := by
            have := List.perm_append_comm (l₁ := [p, q, r]) (l₂ := [u, v, w]); exact this
          exact hsw.trans hp)
        constructor
        · intro hr; exact h1.mp (h2.mpr hr).symm
        · intro hu; exact h2.mp (h1.mpr hu).symm
      -- Peel `sumD3` on `S6 = [x0, x1, x2, x3, x4, x5]` cleanly via `x0` membership!
      have hsplit3 : sumD3 S6 (fun a b c => if (a.add b).add c = tot.neg then 6 else 0) =
          3 * sumD2 [x1, x2, x3, x4, x5] (fun b c => if (x0.add b).add c = tot.neg then 6 else 0) +
          sumD3 [x1, x2, x3, x4, x5] (fun a b c => if (a.add b).add c = tot.neg then 6 else 0) := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        let R5 : List V5 := [x1, x2, x3, x4, x5]
        have hx0n : ∀ y ∈ R5, x0 ≠ y := by
          intro y hy; simp only [R5, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hnd.1.1
          · exact hnd.1.2.1
          · exact hnd.1.2.2.1
          · exact hnd.1.2.2.2.1
          · exact hnd.1.2.2.2.2
        unfold sumD3 sumD2
        have hS6 : S6 = x0 :: R5 := rfl
        rw [hS6]
        change (sumList (x0 :: R5) fun b => sumList (x0 :: R5) fun c =>
            if x0 ≠ b ∧ x0 ≠ c ∧ b ≠ c then (if (x0.add b).add c = tot.neg then 6 else 0) else 0) +
          (sumList R5 fun a => sumList (x0 :: R5) fun b => sumList (x0 :: R5) fun c =>
            if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0) = _
        -- 1st term: `a = x0`
        have t1 : (sumList (x0 :: R5) fun b => sumList (x0 :: R5) fun c =>
            if x0 ≠ b ∧ x0 ≠ c ∧ b ≠ c then (if (x0.add b).add c = tot.neg then 6 else 0) else 0) =
            (sumList R5 fun b => sumList R5 fun c =>
              if b ≠ c then (if (x0.add b).add c = tot.neg then 6 else 0) else 0) := by
          simp only [sumList, ne_eq, not_true_eq_false, false_and, ↓reduceIte, sumList_zero, Int.zero_add]
          apply sumList_congr; intro b hb
          simp only [and_false, ↓reduceIte, Int.zero_add]
          apply sumList_congr; intro c hc; simp [hx0n b hb, hx0n c hc]
        -- 2nd term: `a ∈ R5`, split on `b = x0` vs `b ∈ R5` and `c = x0` vs `c ∈ R5`:
        have t2 : (sumList R5 fun a => sumList (x0 :: R5) fun b => sumList (x0 :: R5) fun c =>
            if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0) =
            (sumList R5 fun a => sumList R5 fun c => if a ≠ c then (if (x0.add a).add c = tot.neg then 6 else 0) else 0) +
            (sumList R5 fun a => sumList R5 fun b => if a ≠ b then (if (x0.add a).add b = tot.neg then 6 else 0) else 0) +
            (sumList R5 fun a => sumList R5 fun b => sumList R5 fun c =>
              if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0) := by
          have ha_sp : ∀ a ∈ R5,
              (sumList (x0 :: R5) fun b => sumList (x0 :: R5) fun c =>
                if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0) =
              (sumList R5 fun c => if a ≠ c then (if (x0.add a).add c = tot.neg then 6 else 0) else 0) +
              ((sumList R5 fun b => if a ≠ b then (if (x0.add a).add b = tot.neg then 6 else 0) else 0) +
               (sumList R5 fun b => sumList R5 fun c =>
                 if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0)) := by
            intro a ha
            simp only [sumList, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Int.zero_add]
            have h1 : (sumList R5 fun c => if a ≠ x0 ∧ a ≠ c ∧ x0 ≠ c then (if (a.add x0).add c = tot.neg then 6 else 0) else 0) =
                (sumList R5 fun c => if a ≠ c then (if (x0.add a).add c = tot.neg then 6 else 0) else 0) := by
              apply sumList_congr; intro c hc
              have hax : a ≠ x0 := Ne.symm (hx0n a ha)
              have hxc : x0 ≠ c := hx0n c hc
              rw [V5.add_comm a x0]; simp [hax, hxc]
            have h2 : (sumList R5 fun b => (if a ≠ b ∧ a ≠ x0 ∧ b ≠ x0 then (if (a.add b).add x0 = tot.neg then 6 else 0) else 0) +
                (sumList R5 fun c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0)) =
                (sumList R5 fun b => if a ≠ b then (if (x0.add a).add b = tot.neg then 6 else 0) else 0) +
                (sumList R5 fun b => sumList R5 fun c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 6 else 0) else 0) := by
              rw [sumList_add]; congr 1
              apply sumList_congr; intro b hb
              have hax : a ≠ x0 := Ne.symm (hx0n a ha)
              have hbx : b ≠ x0 := Ne.symm (hx0n b hb)
              have hcomm : (a.add b).add x0 = (x0.add a).add b := by ac_rfl
              rw [hcomm]; simp [hax, hbx]
            rw [h1, h2]
          rw [sumList_congr ha_sp, sumList_add, sumList_add]; omega
        rw [t1, t2]
        let sd2 := sumList R5 (fun b => sumList R5 (fun c => if b ≠ c then if (x0.add b).add c = tot.neg then (6 : Int) else 0 else 0))
        let sd3 := sumList R5 (fun a => sumList R5 (fun b => sumList R5 (fun c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then if (a.add b).add c = tot.neg then (6 : Int) else 0 else 0)))
        change sd2 + (sd2 + sd2 + sd3) = 3 * sd2 + sd3
        omega
      -- Now evaluate `sumD2 R5` and `sumD3 R5` directly on the 5 elements!
      have hnd' := hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd'
      obtain ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hnd'
      have hd2_5 : sumD2 [x1, x2, x3, x4, x5] (fun b c => if (x0.add b).add c = tot.neg then 6 else 0) =
          12 * ((if ((x0.add x1).add x2).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x3).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x3).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x3).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x3).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x4).add x5).beq tot.neg then 1 else 0)) := by
        have hnd5 : ([x1, x2, x3, x4, x5] : List V5).Nodup := by
          simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
        rw [sumD2_eq_erase hnd5]
        have e1 : ([x1, x2, x3, x4, x5].erase x1) = [x2, x3, x4, x5] := by simp
        have e2 : ([x1, x2, x3, x4, x5].erase x2) = [x1, x3, x4, x5] := by simp [beq_false_of_ne h12]
        have e3 : ([x1, x2, x3, x4, x5].erase x3) = [x1, x2, x4, x5] := by simp [beq_false_of_ne h13, beq_false_of_ne h23]
        have e4 : ([x1, x2, x3, x4, x5].erase x4) = [x1, x2, x3, x5] := by simp [beq_false_of_ne h14, beq_false_of_ne h24, beq_false_of_ne h34]
        have e5 : ([x1, x2, x3, x4, x5].erase x5) = [x1, x2, x3, x4] := by simp [beq_false_of_ne h15, beq_false_of_ne h25, beq_false_of_ne h35, beq_false_of_ne h45]
        simp only [sumList, e1, e2, e3, e4, e5, Int.add_zero]
        have hsw : ∀ u v : V5, (x0.add v).add u = (x0.add u).add v := fun u v => by ac_rfl
        have hbq : ∀ u v : V5, (if (x0.add u).add v = tot.neg then (6 : Int) else 0) =
            6 * (if ((x0.add u).add v).beq tot.neg then 1 else 0) := by
          intro u v; by_cases h : (x0.add u).add v = tot.neg
          · simp [h, V5.beq_iff_eq]
          · simp [h, (V5.beq_false_iff_ne _ _).mpr h]
        rw [hsw x1 x2, hsw x1 x3, hsw x1 x4, hsw x1 x5, hsw x2 x3, hsw x2 x4, hsw x2 x5,
            hsw x3 x4, hsw x3 x5, hsw x4 x5]
        simp only [hbq]; omega
      have hd3_5 : sumD3 [x1, x2, x3, x4, x5] (fun a b c => if (a.add b).add c = tot.neg then 6 else 0) =
          36 * ((if ((x0.add x1).add x2).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x3).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x1).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x3).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x2).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x3).add x4).beq tot.neg then 1 else 0) +
                (if ((x0.add x3).add x5).beq tot.neg then 1 else 0) +
                (if ((x0.add x4).add x5).beq tot.neg then 1 else 0)) := by
        -- Each ordered 3-tuple of `R5` misses a unique pair `{u, v}` of `R5`, and by `hcomp_eq` has the SAME indicator as `x0 + u + v = -tot`!
        have hnd5 : ([x1, x2, x3, x4, x5] : List V5).Nodup := by
          simp [h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
        have hpair : sumD3 [x1, x2, x3, x4, x5] (fun a b c => if (a.add b).add c = tot.neg then 6 else 0) =
            sumD2 [x1, x2, x3, x4, x5] (fun u v =>
              sumD3 (([x1, x2, x3, x4, x5].erase u).erase v) (fun a b c => if (a.add b).add c = tot.neg then 3 else 0)) := by
          -- Every 3-tuple `(a,b,c)` of `R5` avoids 2 elements `{u, v}`, so `2` ordered pairs `(u,v)`!
          let R5 : List V5 := [x1, x2, x3, x4, x5]
          have h2cnt : ∀ a ∈ R5, ∀ b ∈ R5, ∀ c ∈ R5, a ≠ b → a ≠ c → b ≠ c →
              sumD2 R5 (fun u v => if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) = 2 := by
            intro a ha b hb c hc hab hac hbc
            have hrem : (R5.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))).length = 2 := by
              have hcomp : (R5.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))).length = 3 := by
                have hperm : (R5.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))).Perm [a, b, c] := by
                  apply perm_of_nodup_mem_iff (hnd5.filter _) (by simp [hab, hac, hbc])
                  intro w; simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
                    List.mem_cons, List.not_mem_nil, or_false]
                  constructor
                  · rintro ⟨_, hnot⟩
                    by_cases hwa : w = a; exact Or.inl hwa
                    by_cases hwb : w = b; exact Or.inr (Or.inl hwb)
                    by_cases hwc : w = c; exact Or.inr (Or.inr hwc)
                    exact absurd ⟨hwa, hwb, hwc⟩ hnot
                  · rintro (h | h | h)
                    · subst h; exact ⟨by simpa [R5] using ha, fun h => h.1 rfl⟩
                    · subst h; exact ⟨by simpa [R5] using hb, fun h => h.2.1 rfl⟩
                    · subst h; exact ⟨by simpa [R5] using hc, fun h => h.2.2 rfl⟩
                rw [hperm.length_eq]; rfl
              have htot := length_filter_add_not R5 (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))
              have hlen5 : R5.length = 5 := rfl
              omega
            let F := R5.filter (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))
            have hF : sumD2 R5 (fun u v => if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) =
                sumD2 F (fun _ _ => (1 : Int)) := by
              unfold sumD2
              rw [sumList_filter_add R5 (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))]
              have hz1 : sumList (R5.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c)))
                  (fun u => sumList R5 fun v => if u ≠ v then (if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) else 0) = 0 := by
                apply sumList_eq_zero; intro u hu
                simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hu
                apply sumList_eq_zero; intro v _; by_cases huv : u ≠ v
                · rw [ite_eq_left huv]
                  have hf : ¬(u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c) :=
                    fun h1 => hu.2 ⟨h1.1, h1.2.1, h1.2.2.1⟩
                  rw [ite_eq_right hf]
                · rw [ite_eq_right huv]
              rw [hz1, Int.add_zero]
              apply sumList_congr; intro u hu; simp only [List.mem_filter, decide_eq_true_eq] at hu
              rw [sumList_filter_add R5 (fun w => decide (w ≠ a ∧ w ≠ b ∧ w ≠ c))]
              have hz2 : sumList (R5.filter (fun w => !decide (w ≠ a ∧ w ≠ b ∧ w ≠ c)))
                  (fun v => if u ≠ v then (if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) else 0) = 0 := by
                apply sumList_eq_zero; intro v hv
                simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hv
                by_cases huv : u ≠ v
                · rw [ite_eq_left huv]
                  have hf : ¬(u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c) :=
                    fun h1 => hv.2 ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩
                  rw [ite_eq_right hf]
                · rw [ite_eq_right huv]
              rw [hz2, Int.add_zero]
              apply sumList_congr; intro v hv; simp only [List.mem_filter, decide_eq_true_eq] at hv
              by_cases huv : u ≠ v
              · have hL : (if u ≠ v then (if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) else 0) = 1 := by
                  rw [ite_eq_left huv, ite_eq_left ⟨hu.2.1, hu.2.2.1, hu.2.2.2, hv.2.1, hv.2.2.1, hv.2.2.2⟩]
                have hR : (if u ≠ v then (1 : Int) else 0) = 1 := ite_eq_left huv
                exact hL.trans hR.symm
              · rw [ite_eq_right huv, ite_eq_right huv]
            rw [hF, sumD2_const (hnd5.filter _), hrem]; decide
          have hrhs : sumD2 R5 (fun u v => sumD3 ((R5.erase u).erase v) (fun a b c => if (a.add b).add c = tot.neg then 3 else 0)) =
              sumList R5 (fun u => sumList R5 (fun v => sumList R5 (fun a => sumList R5 (fun b => sumList R5 (fun c =>
                if u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
                  (if (a.add b).add c = tot.neg then 3 else 0)
                else 0))))) := by
            unfold sumD2; apply sumList_congr; intro u hu; apply sumList_congr; intro v hv
            by_cases huv : u ≠ v
            · rw [ite_eq_left huv]
              have hv1 : v ∈ R5.erase u := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
              have hnd1 := hnd5.erase u
              unfold sumD3
              have hpeel : ∀ (T : List V5) (hT : T.Nodup) (x : V5) (hx : x ∈ T) (g : V5 → V5 → V5 → Int),
                  (sumList (T.erase x) fun a => sumList (T.erase x) fun b => sumList (T.erase x) fun c => g a b c) =
                  (sumList T fun a => sumList T fun b => sumList T fun c => if x ≠ a ∧ x ≠ b ∧ x ≠ c then g a b c else 0) := by
                intro T hT x hx g
                rw [← sumList_erase_eq hT hx]; apply sumList_congr; intro a _
                by_cases hxa : x ≠ a
                · rw [ite_eq_left hxa, ← sumList_erase_eq hT hx]; apply sumList_congr; intro b _
                  by_cases hxb : x ≠ b
                  · rw [ite_eq_left hxb, ← sumList_erase_eq hT hx]; apply sumList_congr; intro c _
                    by_cases hxc : x ≠ c <;> simp [hxa, hxb, hxc]
                  · rw [ite_eq_right hxb]; exact (sumList_eq_zero fun c _ => by simp [hxb]).symm
                · rw [ite_eq_right hxa]
                  exact (sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => by simp [hxa]).symm
              have hpeel1 := hpeel (R5.erase u) hnd1 v hv1 (fun a b c => if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 3 else 0) else 0)
              have hpeel2 := hpeel R5 hnd5 u hu (fun a b c => if v ≠ a ∧ v ≠ b ∧ v ≠ c then (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (if (a.add b).add c = tot.neg then 3 else 0) else 0) else 0)
              dsimp only
              rw [hpeel1, hpeel2]
              apply sumList_congr; intro a _; apply sumList_congr; intro b _; apply sumList_congr; intro c _
              by_cases h1 : u ≠ a ∧ u ≠ b ∧ u ≠ c
              · by_cases h2 : v ≠ a ∧ v ≠ b ∧ v ≠ c
                · by_cases h3 : a ≠ b ∧ a ≠ c ∧ b ≠ c
                  · have hall : u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
                      ⟨huv, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2⟩
                    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h3, ite_eq_left hall]
                  · have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
                      rintro ⟨_, _, _, _, _, _, _, hab, hac, hbc⟩; exact h3 ⟨hab, hac, hbc⟩
                    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right hf]
                · have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
                    rintro ⟨_, _, _, _, hva, hvb, hvc, _, _, _⟩; exact h2 ⟨hva, hvb, hvc⟩
                  rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right hf]
              · have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
                  rintro ⟨_, hua, hub, huc, _, _, _, _, _, _⟩; exact h1 ⟨hua, hub, huc⟩
                rw [ite_eq_right h1, ite_eq_right hf]
            · rw [ite_eq_right huv]
              exact (sumList_eq_zero fun a _ => sumList_eq_zero fun b _ => sumList_eq_zero fun c _ => by simp [huv]).symm
          rw [hrhs]
          -- Swap `(u, v)` inside `(a, b, c)` on RHS:
          have hsw2 : ∀ (g : V5 → V5 → V5 → V5 → V5 → Int),
              (sumList R5 fun u => sumList R5 fun v => sumList R5 fun a => sumList R5 fun b => sumList R5 fun c => g u v a b c) =
              (sumList R5 fun a => sumList R5 fun b => sumList R5 fun c => sumList R5 fun u => sumList R5 fun v => g u v a b c) := by
            intro g
            have h1 : (sumList R5 fun u => sumList R5 fun v => sumList R5 fun a => sumList R5 fun b => sumList R5 fun c => g u v a b c) =
                (sumList R5 fun u => sumList R5 fun a => sumList R5 fun b => sumList R5 fun c => sumList R5 fun v => g u v a b c) := by
              apply sumList_congr; intro u _
              rw [sumList_swap]; apply sumList_congr; intro a _
              rw [sumList_swap]; apply sumList_congr; intro b _
              exact sumList_swap _ _ _
            rw [h1, sumList_swap]; apply sumList_congr; intro a _
            rw [sumList_swap]; apply sumList_congr; intro b _
            rw [sumList_swap]
          symm; rw [hsw2]; symm
          unfold sumD3
          apply sumList_congr; intro a ha; apply sumList_congr; intro b hb; apply sumList_congr; intro c hc
          by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
          · rw [ite_eq_left hdist]
            have hmul : (sumList R5 fun u => sumList R5 fun v =>
                if u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
                  (if (a.add b).add c = tot.neg then (3 : Int) else 0) else 0) =
                (if (a.add b).add c = tot.neg then (3 : Int) else 0) *
                sumD2 R5 (fun u v => if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) := by
              unfold sumD2; rw [← sumList_mul_left]; apply sumList_congr; intro u _
              rw [← sumList_mul_left]; apply sumList_congr; intro v _
              by_cases huv : u ≠ v
              · by_cases hrest : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c
                · have hL : (if u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
                      (if (a.add b).add c = tot.neg then (3 : Int) else 0) else 0) =
                      (if (a.add b).add c = tot.neg then (3 : Int) else 0) :=
                    ite_eq_left ⟨huv, hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2, hdist.1, hdist.2.1, hdist.2.2⟩
                  have hR : (if (a.add b).add c = tot.neg then (3 : Int) else 0) *
                      (if u ≠ v then (if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) else 0) =
                      (if (a.add b).add c = tot.neg then (3 : Int) else 0) := by
                    rw [ite_eq_left huv, ite_eq_left hrest, Int.mul_one]
                  exact hL.trans hR.symm
                · have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
                    rintro ⟨_, h1, h2, h3, h4, h5, h6, _⟩; exact hrest ⟨h1, h2, h3, h4, h5, h6⟩
                  have hL : (if u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c then
                      (if (a.add b).add c = tot.neg then (3 : Int) else 0) else 0) = 0 := ite_eq_right hf
                  have hR : (if (a.add b).add c = tot.neg then (3 : Int) else 0) *
                      (if u ≠ v then (if u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c then (1 : Int) else 0) else 0) = 0 := by
                    rw [ite_eq_left huv, ite_eq_right hrest, Int.mul_zero]
                  exact hL.trans hR.symm
              · have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :=
                  fun h => huv h.1
                rw [ite_eq_right hf, ite_eq_right huv, Int.mul_zero]
            rw [hmul, h2cnt a ha b hb c hc hdist.1 hdist.2.1 hdist.2.2]
            by_cases htot : (a.add b).add c = tot.neg <;> simp [htot]
          · rw [ite_eq_right hdist]
            exact (sumList_eq_zero fun u _ => sumList_eq_zero fun v _ => by
              have hf : ¬(u ≠ v ∧ u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
                rintro ⟨_, _, _, _, _, _, _, h1, h2, h3⟩; exact hdist ⟨h1, h2, h3⟩
              rw [ite_eq_right hf]).symm
        rw [hpair]
        have hcomp_inner : ∀ u ∈ [x1, x2, x3, x4, x5], ∀ v ∈ [x1, x2, x3, x4, x5], u ≠ v →
            sumD3 (([x1, x2, x3, x4, x5].erase u).erase v) (fun a b c => if (a.add b).add c = tot.neg then 3 else 0) =
            if (x0.add u).add v = tot.neg then 18 else 0 := by
          intro u hu v hv huv
          let T := ([x1, x2, x3, x4, x5].erase u).erase v
          have hv1 : v ∈ [x1, x2, x3, x4, x5].erase u := (List.mem_erase_of_ne (Ne.symm huv)).mpr hv
          have hndT : T.Nodup := (hnd5.erase u).erase v
          have hlenT : T.length = 3 := by
            dsimp only [T]; rw [List.length_erase_of_mem hv1, List.length_erase_of_mem hu]; rfl
          have hcongr : sumD3 T (fun a b c => if (a.add b).add c = tot.neg then 3 else 0) =
              sumD3 T (fun _ _ _ => if (x0.add u).add v = tot.neg then 3 else 0) := by
            unfold sumD3
            apply sumList_congr; intro a ha; apply sumList_congr; intro b hb; apply sumList_congr; intro c hc
            by_cases hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c
            · rw [ite_eq_left hdist, ite_eq_left hdist]
              have hnotT : ∀ q ∈ T, q ∈ [x1, x2, x3, x4, x5] ∧ q ≠ u ∧ q ≠ v := by
                intro q hq
                have hqv : q ≠ v := fun h => by subst h; exact List.Nodup.not_mem_erase (hnd5.erase u) hq
                have hq1 := List.mem_of_mem_erase hq
                have hqu : q ≠ u := fun h => by subst h; exact List.Nodup.not_mem_erase hnd5 hq1
                exact ⟨List.mem_of_mem_erase hq1, hqu, hqv⟩
              have ha' := hnotT a ha; have hb' := hnotT b hb; have hc' := hnotT c hc
              have hx0n : ∀ q ∈ [x1, x2, x3, x4, x5], x0 ≠ q := by
                intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption
              have hperm : [x0, u, v, a, b, c].Perm S6 := by
                have hndL : ([x0, u, v, a, b, c] : List V5).Nodup := by
                  simp [hx0n u hu, hx0n v hv, hx0n a ha'.1, hx0n b hb'.1, hx0n c hc'.1,
                        huv, Ne.symm ha'.2.1, Ne.symm hb'.2.1, Ne.symm hc'.2.1,
                        Ne.symm ha'.2.2, Ne.symm hb'.2.2, Ne.symm hc'.2.2, hdist.1, hdist.2.1, hdist.2.2]
                apply perm_of_nodup_mem_iff hndL hnd
                intro q; constructor
                · intro hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem x0 hu
                  · exact List.mem_cons_of_mem x0 hv
                  · exact List.mem_cons_of_mem x0 ha'.1
                  · exact List.mem_cons_of_mem x0 hb'.1
                  · exact List.mem_cons_of_mem x0 hc'.1
                · intro hq
                  by_cases hmem : q ∈ [x0, u, v, a, b, c]
                  · exact hmem
                  · exfalso
                    have hle := nodup_length_le_of_subset _ _ hndL (fun r hr => by
                      have hr' : r ∈ S6 := by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact List.mem_cons_self ..
                        · exact List.mem_cons_of_mem x0 hu
                        · exact List.mem_cons_of_mem x0 hv
                        · exact List.mem_cons_of_mem x0 ha'.1
                        · exact List.mem_cons_of_mem x0 hb'.1
                        · exact List.mem_cons_of_mem x0 hc'.1
                      exact (List.mem_erase_of_ne (fun h => hmem (by subst h; exact hr))).mpr hr')
                    rw [List.length_erase_of_mem hq] at hle; simp at hle
              dsimp only; simp only [hcomp_eq x0 u v a b c hperm]
            · rw [ite_eq_right hdist, ite_eq_right hdist]
          rw [hcongr, sumD3_const hndT, hlenT]
          change (3 : Int) * (3 - 1) * (3 - 2) * (if (x0.add u).add v = tot.neg then 3 else 0) = _
          split <;> omega
        have hcongr2 : sumD2 [x1, x2, x3, x4, x5] (fun u v =>
              sumD3 (([x1, x2, x3, x4, x5].erase u).erase v) (fun a b c => if (a.add b).add c = tot.neg then 3 else 0)) =
            3 * sumD2 [x1, x2, x3, x4, x5] (fun u v => if (x0.add u).add v = tot.neg then 6 else 0) := by
          unfold sumD2; rw [← sumList_mul_left]; apply sumList_congr; intro u hu
          rw [← sumList_mul_left]; apply sumList_congr; intro v hv
          by_cases huv : u ≠ v
          · dsimp only; rw [ite_eq_left huv, ite_eq_left huv, hcomp_inner u hu v hv huv]; by_cases ht : (x0.add u).add v = tot.neg <;> simp [ht]
          · rw [ite_eq_right huv, ite_eq_right huv, Int.mul_zero]
        rw [hcongr2, hd2_5]; omega
      rw [hsplit3, hd2_5, hd3_5]; omega
    unfold count6SplitsF3 count6SplitsV5; dsimp only
    change (if ((S6.map φ).length == 6 && sumF3 n (S6.map φ) == 0) = true then (1 : Int) else 0) + split72 n (S6.map φ) / 72 = _
    rw [hfull, h72, hsplit_eq]; dsimp only [tot]; omega
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] => simp at hlt6
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

-- Exact `muAccStepV5` algebraic evaluation theorem:
def evalMuAcc (m : Int) (acc : MuAcc) : Int :=
  m ^ 3 * polyEval (muAccToPoly acc) (m - 20)

theorem evalMuAcc_zero (m : Int) : evalMuAcc m muAccZero = 0 := by
  unfold evalMuAcc muAccZero muAccToPoly
  simp [polyEval_add, polyEval_scale]

theorem evalMuAcc_step {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4)
    (m sgn : Int) {ov : Nat} {U : List V5}
    (hnd : U.Nodup) (hlen : U.length ≤ 6) (hov : U.length + ov ≤ 6) (hov3 : ov ≤ 3)
    (hsub : ∀ x ∈ U, InSub5 d x) (acc : MuAcc) :
    evalMuAcc m (muAccStepV5 sgn ov U acc) =
    evalMuAcc m acc + sgn * m ^ (U.length + ov) * muCap3 n m (U.map (affMap5 n p0 v0 v1 v2 v3 v4)) := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have hline := affMap5_hasLine hp0 h hnd hlen hsub
  have hpara := affMap5_countParas (p0 := p0) h hnd hlen hsub
  have hs5 := affMap5_countS5 hp0 h hnd hlen hsub
  have hsp := affMap5_count6Splits (p0 := p0) h hnd hlen hsub
  have hmlen : (U.map φ).length = U.length := by simp
  cases acc with | mk b0 b1 b2 b3 p0a p1a p2a s0a s1a r0a =>
  unfold evalMuAcc muAccStepV5 muCap3
  rw [hline, hmlen, hpara, hs5, hsp]
  cases hasLineV5 U
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpoly : ∀ b0' b1' b2' b3' p0' p1' p2' s0' s1' r0',
        m ^ 3 * polyEval (muAccToPoly ⟨b0', b1', b2', b3', p0', p1', p2', s0', s1', r0'⟩) (m - 20) =
        b0' * D0 m + b1' * (m * D0 m) + b2' * (m ^ 2 * D0 m) + b3' * (m ^ 3 * D0 m) +
        p0' * (8 * m ^ 6 * (m - 1) ^ 2 * (m - 8)) +
        p1' * (8 * m ^ 7 * (m - 1) ^ 2 * (m - 8)) +
        p2' * (8 * m ^ 8 * (m - 1) ^ 2 * (m - 8)) +
        s0' * (8 * m ^ 6 * (m - 1) * (m - 8)) +
        s1' * (8 * m ^ 7 * (m - 1) * (m - 8)) +
        r0' * (8 * m ^ 6 * (m - 8)) := by
      intro b0' b1' b2' b3' p0' p1' p2' s0' s1' r0'
      unfold muAccToPoly
      simp only [polyEval_add, polyEval_scale, Int.mul_add]
      have f0 : m ^ 3 * (b0' * polyEval sB0 (m - 20)) = b0' * D0 m := by
        rw [← eval_sB0 m]; ac_rfl
      have f1 : m ^ 3 * (b1' * polyEval sB1 (m - 20)) = b1' * (m * D0 m) := by
        rw [← eval_sB1 m]; ac_rfl
      have f2 : m ^ 3 * (b2' * polyEval sB2 (m - 20)) = b2' * (m ^ 2 * D0 m) := by
        rw [← eval_sB2 m]; ac_rfl
      have f3 : m ^ 3 * (b3' * polyEval sB3 (m - 20)) = b3' * (m ^ 3 * D0 m) := by
        rw [← eval_sB3 m]; ac_rfl
      have f4 : m ^ 3 * (p0' * polyEval sP0 (m - 20)) = p0' * (8 * m ^ 6 * (m - 1) ^ 2 * (m - 8)) := by
        rw [← eval_sP0 m]; ac_rfl
      have f5 : m ^ 3 * (p1' * polyEval sP1 (m - 20)) = p1' * (8 * m ^ 7 * (m - 1) ^ 2 * (m - 8)) := by
        rw [← eval_sP1 m]; ac_rfl
      have f6 : m ^ 3 * (p2' * polyEval sP2 (m - 20)) = p2' * (8 * m ^ 8 * (m - 1) ^ 2 * (m - 8)) := by
        rw [← eval_sP2 m]; ac_rfl
      have f7 : m ^ 3 * (s0' * polyEval sS0 (m - 20)) = s0' * (8 * m ^ 6 * (m - 1) * (m - 8)) := by
        rw [← eval_sS0 m]; ac_rfl
      have f8 : m ^ 3 * (s1' * polyEval sS1 (m - 20)) = s1' * (8 * m ^ 7 * (m - 1) * (m - 8)) := by
        rw [← eval_sS1 m]; ac_rfl
      have f9 : m ^ 3 * (r0' * polyEval sR0 (m - 20)) = r0' * (8 * m ^ 6 * (m - 8)) := by
        rw [← eval_sR0 m]; ac_rfl
      rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]; omega
    have hmp : ∀ a b : Nat, m ^ a * m ^ b = m ^ (a + b) := fun a b => (Int.pow_add m a b).symm
    have hpow_b : ∀ k r : Nat, k ≤ 6 →
        m ^ (k + r) * (8 * m ^ (6 - k) * (m - 1) ^ 3 * (m - 8)) = m ^ r * D0 m := by
      intro k r hk; unfold D0
      have hk6 : k + r + (6 - k) = r + 6 := by omega
      calc m ^ (k + r) * (8 * m ^ (6 - k) * (m - 1) ^ 3 * (m - 8))
          = 8 * (m ^ (k + r) * m ^ (6 - k)) * (m - 1) ^ 3 * (m - 8) := by ac_rfl
        _ = 8 * m ^ (r + 6) * (m - 1) ^ 3 * (m - 8) := by rw [hmp, hk6]
        _ = m ^ r * (8 * m ^ 6 * (m - 1) ^ 3 * (m - 8)) := by rw [Int.pow_add]; ac_rfl
    have hpow_k : ∀ k r c : Nat, k ≤ 6 →
        m ^ (k + r) * (8 * m ^ (6 - k) * c) = 8 * m ^ (6 + r) * c := by
      intro k r c hk; have hk6 : k + r + (6 - k) = 6 + r := by omega
      calc m ^ (k + r) * (8 * m ^ (6 - k) * c) = 8 * (m ^ (k + r) * m ^ (6 - k)) * c := by ac_rfl
        _ = 8 * m ^ (6 + r) * c := by rw [hmp, hk6]
    by_cases hk3 : U.length ≤ 3
    · simp only [hk3, ↓reduceIte]
      rw [hpoly, hpoly]
      have hb : sgn * m ^ (U.length + ov) * (8 * m ^ (6 - U.length) * (m - 1) ^ 3 * (m - 8)) =
          sgn * (m ^ ov * D0 m) := by
        calc sgn * m ^ (U.length + ov) * (8 * m ^ (6 - U.length) * (m - 1) ^ 3 * (m - 8))
            = sgn * (m ^ (U.length + ov) * (8 * m ^ (6 - U.length) * (m - 1) ^ 3 * (m - 8))) := by ac_rfl
          _ = sgn * (m ^ ov * D0 m) := by rw [hpow_b U.length ov (by omega)]
      rw [hb]
      have hov_cases : ov = 0 ∨ ov = 1 ∨ ov = 2 ∨ ov = 3 := by omega
      rcases hov_cases with rfl | rfl | rfl | rfl <;>
        simp [Int.add_mul, Int.pow_zero, Int.pow_one] <;> omega
    · simp only [hk3, ↓reduceIte]
      have hlen_cases : U.length = 4 ∨ U.length = 5 ∨ U.length = 6 := by omega
      rcases hlen_cases with hk4 | hk5 | hk6
      · simp only [hk4, beq_self_eq_true, ↓reduceIte]
        rw [hpoly, hpoly]
        have hov_cases : ov = 0 ∨ ov = 1 ∨ ov = 2 := by omega
        have hb : sgn * m ^ (4 + ov) * (8 * m ^ 2 * (m - 1) ^ 3 * (m - 8)) = sgn * (m ^ ov * D0 m) := by
          have := hpow_b 4 ov (by omega)
          have h64 : (6 - 4 : Nat) = 2 := rfl; rw [h64] at this
          calc sgn * m ^ (4 + ov) * (8 * m ^ 2 * (m - 1) ^ 3 * (m - 8))
              = sgn * (m ^ (4 + ov) * (8 * m ^ 2 * (m - 1) ^ 3 * (m - 8))) := by ac_rfl
            _ = sgn * (m ^ ov * D0 m) := by rw [this]
        have hp : sgn * m ^ (4 + ov) * (countParasV5 U * (8 * m ^ 2 * (m - 1) ^ 2 * (m - 8))) =
            sgn * countParasV5 U * (8 * m ^ (6 + ov) * (m - 1) ^ 2 * (m - 8)) := by
          have h42 : m ^ (4 + ov) * m ^ 2 = m ^ (6 + ov) := by rw [hmp]; congr 1; omega
          calc sgn * m ^ (4 + ov) * (countParasV5 U * (8 * m ^ 2 * (m - 1) ^ 2 * (m - 8)))
              = sgn * countParasV5 U * (8 * (m ^ (4 + ov) * m ^ 2) * (m - 1) ^ 2 * (m - 8)) := by ac_rfl
            _ = sgn * countParasV5 U * (8 * m ^ (6 + ov) * (m - 1) ^ 2 * (m - 8)) := by rw [h42]
        rw [Int.mul_add, hb, hp]
        rcases hov_cases with rfl | rfl | rfl <;>
          simp [Int.add_mul, Int.pow_zero, Int.pow_one] <;> omega
      · simp only [hk5, beq_self_eq_true, ↓reduceIte]
        have h54 : (5 == 4) = false := rfl; simp only [h54, Bool.false_eq_true, ↓reduceIte]
        rw [hpoly, hpoly]
        have hov_cases : ov = 0 ∨ ov = 1 := by omega
        have hb : sgn * m ^ (5 + ov) * (8 * m * (m - 1) ^ 3 * (m - 8)) = sgn * (m ^ ov * D0 m) := by
          have := hpow_b 5 ov (by omega)
          have hm1 : m = m ^ (6 - 5) := (Int.pow_one m).symm
          calc sgn * m ^ (5 + ov) * (8 * m * (m - 1) ^ 3 * (m - 8))
              = sgn * (m ^ (5 + ov) * (8 * m ^ (6 - 5) * (m - 1) ^ 3 * (m - 8))) := by rw [← hm1]; ac_rfl
            _ = sgn * (m ^ ov * D0 m) := by rw [this]
        have hp : sgn * m ^ (5 + ov) * (countParasV5 U * (8 * m * (m - 1) ^ 2 * (m - 8))) =
            sgn * countParasV5 U * (8 * m ^ (6 + ov) * (m - 1) ^ 2 * (m - 8)) := by
          have h51 : m ^ (5 + ov) * m = m ^ (6 + ov) := by
            rw [← Int.pow_succ]; congr 1; omega
          calc sgn * m ^ (5 + ov) * (countParasV5 U * (8 * m * (m - 1) ^ 2 * (m - 8)))
              = sgn * countParasV5 U * (8 * (m ^ (5 + ov) * m) * (m - 1) ^ 2 * (m - 8)) := by ac_rfl
            _ = sgn * countParasV5 U * (8 * m ^ (6 + ov) * (m - 1) ^ 2 * (m - 8)) := by rw [h51]
        have hs : sgn * m ^ (5 + ov) * (countS5V5 U * (8 * m * (m - 1) * (m - 8))) =
            sgn * countS5V5 U * (8 * m ^ (6 + ov) * (m - 1) * (m - 8)) := by
          have h51 : m ^ (5 + ov) * m = m ^ (6 + ov) := by
            rw [← Int.pow_succ]; congr 1; omega
          calc sgn * m ^ (5 + ov) * (countS5V5 U * (8 * m * (m - 1) * (m - 8)))
              = sgn * countS5V5 U * (8 * (m ^ (5 + ov) * m) * (m - 1) * (m - 8)) := by ac_rfl
            _ = sgn * countS5V5 U * (8 * m ^ (6 + ov) * (m - 1) * (m - 8)) := by rw [h51]
        have hdist5 : ∀ x a b c : Int, x * (a + b - c) = x * a + x * b - x * c := fun x a b c => by
          rw [Int.mul_sub, Int.mul_add]
        rw [hdist5 (sgn * m ^ (5 + ov)), hb, hp, hs]
        rcases hov_cases with rfl | rfl <;>
          simp [Int.add_mul, Int.sub_mul, Int.pow_zero, Int.pow_one] <;> omega
      · simp only [hk6, beq_self_eq_true, ↓reduceIte]
        have h64 : (6 == 4) = false := rfl; have h65 : (6 == 5) = false := rfl
        simp only [h64, h65, Bool.false_eq_true, ↓reduceIte]
        have hov0 : ov = 0 := by omega
        subst hov0
        rw [hpoly, hpoly]
        simp only [Nat.add_zero, beq_self_eq_true, ↓reduceIte]
        have h01 : (0 == 1) = false := rfl
        have h02 : (0 == 2) = false := rfl
        have h0g1 : ¬(0 ≥ 1) := by decide
        have h0g2 : ¬(0 ≥ 2) := by decide
        have h0g3 : ¬(0 ≥ 3) := by decide
        simp only [h01, h02, h0g1, h0g2, h0g3, Bool.false_eq_true, ↓reduceIte]
        have hb : sgn * m ^ 6 * (8 * (m - 1) ^ 3 * (m - 8)) = sgn * D0 m := by unfold D0; ac_rfl
        have hp : sgn * m ^ 6 * (countParasV5 U * (8 * (m - 1) ^ 2 * (m - 8))) =
            sgn * countParasV5 U * (8 * m ^ 6 * (m - 1) ^ 2 * (m - 8)) := by ac_rfl
        have hs : sgn * m ^ 6 * (countS5V5 U * (8 * (m - 1) * (m - 8))) =
            sgn * countS5V5 U * (8 * m ^ 6 * (m - 1) * (m - 8)) := by ac_rfl
        have hr : sgn * m ^ 6 * (count6SplitsV5 U * (8 * (m - 8))) =
            sgn * count6SplitsV5 U * (8 * m ^ 6 * (m - 8)) := by ac_rfl
        have hdist6 : ∀ x a b c d : Int, x * (a + b - c + d) = x * a + x * b - x * c + x * d := fun x a b c d => by
          rw [Int.mul_add, Int.mul_sub, Int.mul_add]
        rw [hdist6 (sgn * m ^ 6), hb, hp, hs, hr]
        simp only [Int.add_mul, Int.sub_mul]; omega
  · simp

theorem sumList_powerList_perm {A1 A2 : List Nat} (hnd1 : A1.Nodup) (hp : A1.Perm A2)
    (F : List Nat → Int)
    (hF : ∀ I1 I2 : List Nat, I1.Nodup → I2.Nodup → (∀ z ∈ I1, z ∈ A1) →
      (∀ z, z ∈ I1 ↔ z ∈ I2) → F I1 = F I2) :
    sumList (powerList A1) F = sumList (powerList A2) F := by
  have hmem_pl : ∀ {L I : List Nat}, L.Nodup → I ∈ powerList L → I.Nodup ∧ ∀ z ∈ I, z ∈ L := by
    intro L I hL hI
    induction L generalizing I with
    | nil => simp [powerList] at hI; subst hI; exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
    | cons x xs ih =>
      rw [List.nodup_cons] at hL
      simp only [powerList, List.mem_append, List.mem_map] at hI
      rcases hI with hI | ⟨J, hJ, rfl⟩
      · obtain ⟨hnd, hsub⟩ := ih hL.2 hI
        exact ⟨hnd, fun z hz => List.mem_cons_of_mem x (hsub z hz)⟩
      · obtain ⟨hnd, hsub⟩ := ih hL.2 hJ
        exact ⟨List.nodup_cons.mpr ⟨fun hx => hL.1 (hsub x hx), hnd⟩,
               fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact List.mem_cons_self ..; exact List.mem_cons_of_mem x (hsub z hz')⟩
  induction hp generalizing F with
  | nil => rfl
  | @cons x l1 l2 hperm ih =>
    rw [List.nodup_cons] at hnd1
    simp only [powerList, sumList_append, sumList_map]
    have h1 := ih hnd1.2 F (fun I1 I2 hn1 hn2 hsub hiff =>
      hF I1 I2 hn1 hn2 (fun z hz => List.mem_cons_of_mem x (hsub z hz)) hiff)
    have h2 := ih hnd1.2 (fun I => F (x :: I)) (fun I1 I2 hn1 hn2 hsub hiff => by
      have hx1 : x ∉ I1 := fun hx => hnd1.1 (hsub x hx)
      have hx2 : x ∉ I2 := fun hx => hx1 ((hiff x).mpr hx)
      exact hF (x :: I1) (x :: I2) (List.nodup_cons.mpr ⟨hx1, hn1⟩) (List.nodup_cons.mpr ⟨hx2, hn2⟩)
        (fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact List.mem_cons_self ..; exact List.mem_cons_of_mem x (hsub z hz'))
        (fun z => by simp [hiff z]))
    omega
  | @swap x y l =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd1
    obtain ⟨⟨hyx, hyl⟩, ⟨hxl, hndl⟩⟩ := hnd1
    simp only [powerList, List.map_append, List.map_map, sumList_append, sumList_map]
    have heq4 : sumList (powerList l) (fun I => F (y :: x :: I)) = sumList (powerList l) (fun I => F (x :: y :: I)) := by
      apply sumList_congr; intro I hI
      obtain ⟨hndI, hsubI⟩ := hmem_pl hndl hI
      have hxn : x ∉ I := fun h => hxl (hsubI x h)
      have hyn : y ∉ I := fun h => hyl (hsubI y h)
      apply hF (y :: x :: I) (x :: y :: I)
      · exact List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hyx rfl; exact hyn h',
          List.nodup_cons.mpr ⟨hxn, hndI⟩⟩
      · exact List.nodup_cons.mpr ⟨fun h => by rcases List.mem_cons.mp h with rfl | h'; exact hyx rfl; exact hxn h',
          List.nodup_cons.mpr ⟨hyn, hndI⟩⟩
      · intro z hz; simp only [List.mem_cons] at hz ⊢
        rcases hz with rfl | rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hsubI z hz'))
      · intro z; simp only [List.mem_cons]
        constructor
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
        · rintro (rfl | rfl | hz)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hz)
    change (sumList (powerList l) F + sumList (powerList l) (fun I => F (x :: I))) +
           (sumList (powerList l) (fun I => F (y :: I)) + sumList (powerList l) (fun I => F (y :: x :: I))) =
           (sumList (powerList l) F + sumList (powerList l) (fun I => F (y :: I))) +
           (sumList (powerList l) (fun I => F (x :: I)) + sumList (powerList l) (fun I => F (x :: y :: I)))
    rw [heq4]; omega
  | @trans l1 l2 l3 hp1 hp2 ih1 ih2 =>
    have hnd2 : l2.Nodup := hp1.nodup_iff.mp hnd1
    have h1 := ih1 hnd1 F hF
    have h2 := ih2 hnd2 F (fun I1 I2 hn1 hn2 hsub hiff =>
      hF I1 I2 hn1 hn2 (fun z hz => hp1.mem_iff.mpr (hsub z hz)) hiff)
    exact h1.trans h2

theorem powerList_map_eq (f : V5 → Nat) (L : List V5) :
    powerList (L.map f) = (powerListV5 L).map (List.map f) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, powerList, powerListV5, List.map_append, List.map_map, ih]
    congr 1

theorem mem_powerListV5_sub {L I : List V5} (hL : L.Nodup) (hI : I ∈ powerListV5 L) :
    I.Nodup ∧ (∀ x ∈ I, x ∈ L) ∧ I.length ≤ L.length := by
  induction L generalizing I with
  | nil => simp [powerListV5] at hI; subst hI; exact ⟨List.nodup_nil, fun _ h => (by cases h), Nat.le_refl 0⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    simp only [powerListV5, List.mem_append, List.mem_map] at hI
    rcases hI with hI | ⟨J, hJ, rfl⟩
    · obtain ⟨hnd, hsub, hlen⟩ := ih hL.2 hI
      exact ⟨hnd, fun z hz => List.mem_cons_of_mem x (hsub z hz), by simp; omega⟩
    · obtain ⟨hnd, hsub, hlen⟩ := ih hL.2 hJ
      exact ⟨List.nodup_cons.mpr ⟨fun hx => hL.1 (hsub x hx), hnd⟩,
             fun z hz => by rcases List.mem_cons.mp hz with rfl | hz'; exact List.mem_cons_self ..; exact List.mem_cons_of_mem x (hsub z hz'),
             by simp; omega⟩

theorem containsV5_iff (xs : List V5) (v : V5) : containsV5 xs v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [containsV5]
  | cons x xr ih =>
    simp only [containsV5, Bool.or_eq_true, V5.beq_iff_eq, ih, List.mem_cons]
    exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy e => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) e)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) heq
    subst this; exact hnd.1 hy

theorem dedupUnionV5_props {I J : List V5} (hI : I.Nodup) (hJ : J.Nodup) :
    (dedupUnionV5 I J).Nodup ∧
    (∀ x, x ∈ dedupUnionV5 I J ↔ x ∈ I ∨ x ∈ J) ∧
    (dedupUnionV5 I J).length ≤ I.length + J.length ∧
    I.length + J.length - (dedupUnionV5 I J).length ≤ I.length := by
  unfold dedupUnionV5
  have hmem : ∀ x, x ∈ I ++ J.filter (fun z => !containsV5 I z) ↔ x ∈ I ∨ x ∈ J := by
    intro x; simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro (hx | ⟨hx, _⟩); exact Or.inl hx; exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl hx
      · by_cases hxi : x ∈ I
        · exact Or.inl hxi
        · refine Or.inr ⟨hx, ?_⟩
          cases hb : containsV5 I x; rfl; exact absurd ((containsV5_iff I x).mp hb) hxi
  have hnd : (I ++ J.filter (fun z => !containsV5 I z)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hI, hJ.filter _, ?_⟩
    intro a ha b hb hab; subst hab
    simp only [List.mem_filter, Bool.not_eq_true'] at hb
    have := (containsV5_iff I a).mpr ha
    rw [hb.2] at this; cases this
  have hlen1 : (I ++ J.filter (fun z => !containsV5 I z)).length ≤ I.length + J.length := by
    rw [List.length_append]; have := List.length_filter_le (fun z => !containsV5 I z) J; omega
  have hlen2 : (I ++ J.filter (fun z => !containsV5 I z)).length ≥ J.length := by
    have hsub : ∀ x ∈ J, x ∈ I ++ J.filter (fun z => !containsV5 I z) := fun x hx => (hmem x).mpr (Or.inr hx)
    exact nodup_length_le_of_subset J _ hJ hsub
  exact ⟨hnd, hmem, hlen1, by omega⟩

theorem neg1_pow_eq_ite (k : Nat) :
    (-1 : Int) ^ k = if k % 2 == 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : k % 2 = 1 := by omega
      have h1 : (k + 1) % 2 = 0 := by omega
      simp [h0, h1]

theorem foldl_evalMuAcc {α : Type} (L : List α) (f : α → MuAcc → MuAcc) (g : α → Int) (m : Int)
    (hstep : ∀ x ∈ L, ∀ acc, evalMuAcc m (f x acc) = evalMuAcc m acc + g x) (init : MuAcc) :
    evalMuAcc m (L.foldl (fun acc x => f x acc) init) = evalMuAcc m init + sumList L g := by
  induction L generalizing init with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [List.foldl_cons, sumList]
    rw [ih (fun y hy => hstep y (List.mem_cons_of_mem x hy)) (f x init), hstep x (List.mem_cons_self ..) init]
    omega

theorem affMap5_MU_eval {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4) (m : Int)
    {A B : List Nat} {A' B' : List V5}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hndA' : A'.Nodup) (hndB' : B'.Nodup)
    (hlenA' : A'.length ≤ 3) (hlenB' : B'.length ≤ 3)
    (hsubA' : ∀ x ∈ A', InSub5 d x) (hsubB' : ∀ x ∈ B', InSub5 d x)
    (hiffA : ∀ z, z ∈ A ↔ z ∈ A'.map (affMap5 n p0 v0 v1 v2 v3 v4))
    (hiffB : ∀ z, z ∈ B ↔ z ∈ B'.map (affMap5 n p0 v0 v1 v2 v3 v4)) :
    MU_eval n m A B = m ^ 3 * polyEval (MU_V5 A' B') (m - 20) := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  have hndA : A.Nodup := pairwise_lt_nodup hAp
  have hndB : B.Nodup := pairwise_lt_nodup hBp
  have hndAm : (A'.map φ).Nodup :=
    nodup_map_of_inj_on hndA' (fun x hx y hy heq => h.aff_inj (hsubA' x hx) (hsubA' y hy) heq)
  have hndBm : (B'.map φ).Nodup :=
    nodup_map_of_inj_on hndB' (fun x hx y hy heq => h.aff_inj (hsubB' x hx) (hsubB' y hy) heq)
  have hpA : A.Perm (A'.map φ) := perm_of_nodup_mem_iff hndA hndAm hiffA
  have hpB : B.Perm (B'.map φ) := perm_of_nodup_mem_iff hndB hndBm hiffB
  have hlenA : A.length = A'.length := by rw [hpA.length_eq, List.length_map]
  have hlenB : B.length = B'.length := by rw [hpB.length_eq, List.length_map]
  have hmu_eq : MU_eval n m A B =
      sumList (powerListV5 A') (fun I => sumList (powerListV5 B') (fun J =>
        (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
        m ^ (I.length + J.length) * muCap3 n m ((dedupUnionV5 I J).map φ))) := by
    unfold MU_eval
    rw [hlenA, hlenB]
    have hsort : sumList (powerList A) (fun I => sumList (powerList B) (fun J =>
        (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
        m ^ (I.length + J.length) * muCap3 n m (unionSorted I J))) =
      sumList (powerList A) (fun I => sumList (powerList B) (fun J =>
        (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
        m ^ (I.length + J.length) * muCap3 n m (sortDedup (I ++ J)))) := by
      apply sumList_congr; intro I hI
      have hIp := ((mem_powerList_iff hAp).mp hI).1
      apply sumList_congr; intro J hJ
      have hJp := ((mem_powerList_iff hBp).mp hJ).1
      congr 1
      apply muCap3_nodup_eq (pairwise_lt_nodup (unionSorted_pairwise hIp hJp))
        (pairwise_lt_nodup (sortDedup_pairwise (I ++ J)))
      intro z; rw [mem_unionSorted, mem_sortDedup, List.mem_append]
    rw [hsort]
    have houter : sumList (powerList A) (fun I => sumList (powerList B) (fun J =>
        (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
        m ^ (I.length + J.length) * muCap3 n m (sortDedup (I ++ J)))) =
      sumList (powerList (A'.map φ)) (fun I => sumList (powerList B) (fun J =>
        (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
        m ^ (I.length + J.length) * muCap3 n m (sortDedup (I ++ J)))) := by
      apply sumList_powerList_perm hndA hpA
      intro I1 I2 hn1 hn2 _ hiff
      have hl : I1.length = I2.length := (perm_of_nodup_mem_iff hn1 hn2 hiff).length_eq
      apply sumList_congr; intro J _
      rw [hl]; congr 1
      apply muCap3_nodup_eq (pairwise_lt_nodup (sortDedup_pairwise _)) (pairwise_lt_nodup (sortDedup_pairwise _))
      intro z; rw [mem_sortDedup, mem_sortDedup, List.mem_append, List.mem_append, hiff z]
    rw [houter, powerList_map_eq φ A', sumList_map]
    apply sumList_congr; intro I hI
    have hinner : sumList (powerList B) (fun J =>
        (-1 : Int) ^ (A'.length - (I.map φ).length + (B'.length - J.length)) *
        m ^ ((I.map φ).length + J.length) * muCap3 n m (sortDedup (I.map φ ++ J))) =
      sumList (powerList (B'.map φ)) (fun J =>
        (-1 : Int) ^ (A'.length - (I.map φ).length + (B'.length - J.length)) *
        m ^ ((I.map φ).length + J.length) * muCap3 n m (sortDedup (I.map φ ++ J))) := by
      apply sumList_powerList_perm hndB hpB
      intro J1 J2 hn1 hn2 _ hiff
      have hl : J1.length = J2.length := (perm_of_nodup_mem_iff hn1 hn2 hiff).length_eq
      rw [hl]; congr 1
      apply muCap3_nodup_eq (pairwise_lt_nodup (sortDedup_pairwise _)) (pairwise_lt_nodup (sortDedup_pairwise _))
      intro z; rw [mem_sortDedup, mem_sortDedup, List.mem_append, List.mem_append, hiff z]
    rw [hinner, powerList_map_eq φ B', sumList_map]
    apply sumList_congr; intro J hJ
    obtain ⟨hndI, hsubI, _⟩ := mem_powerListV5_sub hndA' hI
    obtain ⟨hndJ, hsubJ, _⟩ := mem_powerListV5_sub hndB' hJ
    obtain ⟨hndU, hmemU, _, _⟩ := dedupUnionV5_props hndI hndJ
    have hsubU : ∀ x ∈ dedupUnionV5 I J, InSub5 d x := by
      intro x hx; rcases (hmemU x).mp hx with hxI | hxJ
      · exact hsubA' x (hsubI x hxI)
      · exact hsubB' x (hsubJ x hxJ)
    have hndUm : ((dedupUnionV5 I J).map φ).Nodup :=
      nodup_map_of_inj_on hndU (fun x hx y hy heq => h.aff_inj (hsubU x hx) (hsubU y hy) heq)
    rw [List.length_map, List.length_map]; congr 1
    apply muCap3_nodup_eq (pairwise_lt_nodup (sortDedup_pairwise _)) hndUm
    intro z; rw [mem_sortDedup, List.mem_append]
    simp only [List.mem_map]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨x, (hmemU x).mpr (Or.inl hx), rfl⟩
      · exact ⟨y, (hmemU y).mpr (Or.inr hy), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases (hmemU x).mp hx with hxI | hxJ
      · exact Or.inl ⟨x, hxI, rfl⟩
      · exact Or.inr ⟨x, hxJ, rfl⟩
  rw [hmu_eq]
  unfold MU_V5
  change _ = evalMuAcc m _
  rw [foldl_evalMuAcc (powerListV5 A')
    (fun I acc => (powerListV5 B').foldl (fun acc2 J =>
      let U := dedupUnionV5 I J
      let ov := I.length + J.length - U.length
      let sgn : Int := if (A'.length - I.length + (B'.length - J.length)) % 2 == 0 then 1 else -1
      muAccStepV5 sgn ov U acc2) acc)
    (fun I => sumList (powerListV5 B') (fun J =>
      (-1 : Int) ^ (A'.length - I.length + (B'.length - J.length)) *
      m ^ (I.length + J.length) * muCap3 n m ((dedupUnionV5 I J).map φ))) m]
  · rw [evalMuAcc_zero, Int.zero_add]
  · intro I hI acc
    obtain ⟨hndI, hsubI, hlenI⟩ := mem_powerListV5_sub hndA' hI
    apply foldl_evalMuAcc (powerListV5 B')
    intro J hJ acc2
    obtain ⟨hndJ, hsubJ, hlenJ⟩ := mem_powerListV5_sub hndB' hJ
    obtain ⟨hndU, hmemU, hlenU, hovI⟩ := dedupUnionV5_props hndI hndJ
    have hsubU : ∀ x ∈ dedupUnionV5 I J, InSub5 d x := by
      intro x hx; rcases (hmemU x).mp hx with hxI | hxJ
      · exact hsubA' x (hsubI x hxI)
      · exact hsubB' x (hsubJ x hxJ)
    have hsum_len : (dedupUnionV5 I J).length + (I.length + J.length - (dedupUnionV5 I J).length) =
        I.length + J.length := by omega
    rw [evalMuAcc_step hp0 h m _ hndU (by omega) (by omega) (by omega) hsubU acc2,
        hsum_len, ← neg1_pow_eq_ite]

-- Permutation invariance of `QU_eval` (for lists of length ≤ 3):
theorem dotOfPairs_perm_left {α : Type} [DecidableEq α] {ps1 ps2 qs : List (α × Int)}
    (hp : ps1.Perm ps2) : dotOfPairs ps1 qs = dotOfPairs ps2 qs :=
  sumList_perm hp _

theorem dotOfPairs_perm_right {α : Type} [DecidableEq α] {ps qs1 qs2 : List (α × Int)}
    (hp : qs1.Perm qs2) : dotOfPairs ps qs1 = dotOfPairs ps qs2 := by
  unfold dotOfPairs; apply sumList_congr; intro p _; exact sumList_perm hp _

theorem dotOfPairs_append_left {α : Type} [DecidableEq α] (p1 p2 qs : List (α × Int)) :
    dotOfPairs (p1 ++ p2) qs = dotOfPairs p1 qs + dotOfPairs p2 qs :=
  sumList_append p1 p2 _

theorem dotOfPairs_append_right {α : Type} [DecidableEq α] (ps q1 q2 : List (α × Int)) :
    dotOfPairs ps (q1 ++ q2) = dotOfPairs ps q1 + dotOfPairs ps q2 := by
  unfold dotOfPairs
  rw [sumList_congr (fun p _ => sumList_append q1 q2 _), sumList_add]

theorem perm_swap_pairs2 {α : Type} (x y : α) : ([x, y] : List α).Perm [y, x] :=
  List.Perm.swap y x []

theorem QU_eval_perm_swap2_left (n : Nat) (m : Int) (a b : Nat) (B : List Nat) :
    QU_eval n m [a, b] B = QU_eval n m [b, a] B := by
  unfold QU_eval
  have h0 : pairsQ0 [a, b] = pairsQ0 [b, a] := rfl
  have h1z : pairsQ1z n m [a, b] = pairsQ1z n m [b, a] := by
    unfold pairsQ1z; dsimp only; rw [f3Third_comm]
  have h1d : (pairsQ1d n m [a, b]).Perm (pairsQ1d n m [b, a]) := by
    unfold pairsQ1d; dsimp only; exact List.Perm.swap _ _ []
  have h2l : (pairsQ2line n [a, b]).Perm (pairsQ2line n [b, a]) := by
    unfold pairsQ2line; dsimp only; rw [f3Third_comm n a b]
    exact List.perm_append_comm (l₁ := [((a, b), 1), ((a, f3Third n b a), -1)])
      (l₂ := [((b, a), 1), ((b, f3Third n b a), -1)])
  have hsp : samePairNat [a, b] B = samePairNat [b, a] B := by
    cases B with | nil => rfl | cons c cs => cases cs with | nil => rfl | cons d ds =>
      cases ds with
      | nil =>
        simp only [samePairNat]
        rw [Bool.or_comm, Bool.and_comm (a == d) (b == c), Bool.and_comm (a == c) (b == d)]
      | cons _ _ => rfl
  have h2x : (pairsQ2xz n m [a, b]).Perm (pairsQ2xz n m [b, a]) := by
    unfold pairsQ2xz; dsimp only; exact List.Perm.swap _ _ []
  have h2i : (pairsQ2il n m [a, b]).Perm (pairsQ2il n m [b, a]) := by
    unfold pairsQ2il; dsimp only; exact List.Perm.swap _ _ []
  have hzd : pairsQzd n [a, b] = pairsQzd n [b, a] := rfl
  rw [h0, h1z, hsp, hzd,
      dotOfPairs_perm_left h1d, dotOfPairs_perm_left h2l,
      dotOfPairs_perm_left h2x, dotOfPairs_perm_left h2i]

theorem QU_eval_perm_swap3_ab_left (n : Nat) (m : Int) (a b c : Nat) (B : List Nat) :
    QU_eval n m [a, b, c] B = QU_eval n m [b, a, c] B := by
  unfold QU_eval
  have h0 : pairsQ0 [a, b, c] = pairsQ0 [b, a, c] := rfl
  have h1z : (pairsQ1z n m [a, b, c]).Perm (pairsQ1z n m [b, a, c]) := by
    unfold pairsQ1z; dsimp only; rw [f3Add_comm n a b]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])
  have h1d : pairsQ1d n m [a, b, c] = pairsQ1d n m [b, a, c] := by
    unfold pairsQ1d; dsimp only; rw [f3Add_comm n a b]
  have h2l : pairsQ2line n [a, b, c] = pairsQ2line n [b, a, c] := rfl
  have hsp : samePairNat [a, b, c] B = samePairNat [b, a, c] B := rfl
  have h2x : (pairsQ2xz n m [a, b, c]).Perm (pairsQ2xz n m [b, a, c]) := by
    unfold pairsQ2xz; dsimp only
    rw [f3Third_comm n a b, f3Add_comm n a b]
    let w1 := f3Third n b c; let w2 := f3Third n a c; let w3 := f3Third n b a
    let z1 := f3Sub n (f3Add n b a) c; let z2 := f3Sub n (f3Add n a c) b; let z3 := f3Sub n (f3Add n b c) a
    let c2 := -((m - 1) ^ 2)
    have hu : ([((a, w1), c2), ((w1, a), c2)] ++ [((b, w2), c2), ((w2, b), c2)]).Perm
              ([((b, w2), c2), ((w2, b), c2)] ++ [((a, w1), c2), ((w1, a), c2)]) := List.perm_append_comm
    have hp1 : ([((a, z1), m), ((z1, a), m), ((a, z2), m), ((z2, a), m), ((a, z3), m), ((z3, a), m)]).Perm
               ([((a, z1), m), ((z1, a), m), ((a, z3), m), ((z3, a), m), ((a, z2), m), ((z2, a), m)]) := by
      apply List.Perm.cons; apply List.Perm.cons
      exact List.perm_append_comm (l₁ := [((a, z2), m), ((z2, a), m)]) (l₂ := [((a, z3), m), ((z3, a), m)])
    have hp2 : ([((b, z1), m), ((z1, b), m), ((b, z2), m), ((z2, b), m), ((b, z3), m), ((z3, b), m)]).Perm
               ([((b, z1), m), ((z1, b), m), ((b, z3), m), ((z3, b), m), ((b, z2), m), ((z2, b), m)]) := by
      apply List.Perm.cons; apply List.Perm.cons
      exact List.perm_append_comm (l₁ := [((b, z2), m), ((z2, b), m)]) (l₂ := [((b, z3), m), ((z3, b), m)])
    have hp3 : ([((c, z1), m), ((z1, c), m), ((c, z2), m), ((z2, c), m), ((c, z3), m), ((z3, c), m)]).Perm
               ([((c, z1), m), ((z1, c), m), ((c, z3), m), ((z3, c), m), ((c, z2), m), ((z2, c), m)]) := by
      apply List.Perm.cons; apply List.Perm.cons
      exact List.perm_append_comm (l₁ := [((c, z2), m), ((z2, c), m)]) (l₂ := [((c, z3), m), ((z3, c), m)])
    have hp12 := (List.perm_append_comm
      (l₁ := [((a, z1), m), ((z1, a), m), ((a, z2), m), ((z2, a), m), ((a, z3), m), ((z3, a), m)])
      (l₂ := [((b, z1), m), ((z1, b), m), ((b, z2), m), ((z2, b), m), ((b, z3), m), ((z3, b), m)])).trans
      (List.Perm.append hp2 hp1)
    exact (List.Perm.append hu (List.Perm.cons _ (List.Perm.cons _ (List.Perm.append hp12 hp3))))
  have h2i : (pairsQ2il n m [a, b, c]).Perm (pairsQ2il n m [b, a, c]) := by
    unfold pairsQ2il; dsimp only; rw [f3Third_comm n a b]
    let a1 := f3Third n b c; let b1 := f3Third n a1 a
    let a2 := f3Third n a c; let b2 := f3Third n a2 b
    let a3 := f3Third n b a; let b3 := f3Third n a3 c
    let q := m - 1
    have h1 : ([((a1, b1), 2 * q), ((a2, b2), 2 * q)]).Perm ([((a2, b2), 2 * q), ((a1, b1), 2 * q)]) :=
      List.Perm.swap _ _ []
    have h2 : ([((a3, a2), q), ((a2, a3), q)] ++ [((a3, a1), q), ((a1, a3), q)]).Perm
              ([((a3, a1), q), ((a1, a3), q)] ++ [((a3, a2), q), ((a2, a3), q)]) := List.perm_append_comm
    have h3 : ([((a2, a1), q), ((a1, a2), q)]).Perm ([((a1, a2), q), ((a2, a1), q)]) :=
      List.Perm.swap _ _ []
    exact List.Perm.append h1 (List.Perm.cons _ (List.Perm.append h2 h3))
  have hzd : (pairsQzd n [a, b, c]).Perm (pairsQzd n [b, a, c]) := by
    unfold pairsQzd; dsimp only
    have h1 := List.perm_append_comm
      (l₁ := [((a, f3Sub n c b), (1 : Int)), ((a, f3Sub n b c), 1)])
      (l₂ := [((b, f3Sub n c a), (1 : Int)), ((b, f3Sub n a c), 1)])
    have h2 : ([((c, f3Sub n b a), (1 : Int)), ((c, f3Sub n a b), 1)]).Perm
              ([((c, f3Sub n a b), (1 : Int)), ((c, f3Sub n b a), 1)]) := List.Perm.swap _ _ []
    simpa only [List.cons_append, List.nil_append] using List.Perm.append h1 h2
  rw [h0, h1d, h2l, hsp,
      dotOfPairs_perm_left h1z, dotOfPairs_perm_left h2x,
      dotOfPairs_perm_left h2i, dotOfPairs_perm_left hzd]

theorem QU_eval_perm_swap3_bc_left (n : Nat) (m : Int) (a b c : Nat) (B : List Nat) :
    QU_eval n m [a, b, c] B = QU_eval n m [a, c, b] B := by
  unfold QU_eval
  have h0 : pairsQ0 [a, b, c] = pairsQ0 [a, c, b] := rfl
  have h1z : (pairsQ1z n m [a, b, c]).Perm (pairsQ1z n m [a, c, b]) := by
    unfold pairsQ1z; dsimp only; rw [f3Add_comm n b c]
    exact List.Perm.swap _ _ _
  have h1d : pairsQ1d n m [a, b, c] = pairsQ1d n m [a, c, b] := by
    unfold pairsQ1d; dsimp only
    have hadd : f3Add n (f3Add n a b) c = f3Add n (f3Add n a c) b := by ac_rfl
    rw [hadd]
  have h2l : pairsQ2line n [a, b, c] = pairsQ2line n [a, c, b] := rfl
  have hsp : samePairNat [a, b, c] B = samePairNat [a, c, b] B := rfl
  have h2x : (pairsQ2xz n m [a, b, c]).Perm (pairsQ2xz n m [a, c, b]) := by
    unfold pairsQ2xz; dsimp only
    rw [f3Third_comm n b c, f3Add_comm n b c]
    let w1 := f3Third n c b; let w2 := f3Third n a c; let w3 := f3Third n a b
    let z1 := f3Sub n (f3Add n a b) c; let z2 := f3Sub n (f3Add n a c) b; let z3 := f3Sub n (f3Add n c b) a
    let c2 := -((m - 1) ^ 2)
    have hu : ([((b, w2), c2), ((w2, b), c2)] ++ [((c, w3), c2), ((w3, c), c2)]).Perm
              ([((c, w3), c2), ((w3, c), c2)] ++ [((b, w2), c2), ((w2, b), c2)]) := List.perm_append_comm
    have hswap12 : ∀ x : Nat,
        ([((x, z1), m), ((z1, x), m), ((x, z2), m), ((z2, x), m), ((x, z3), m), ((z3, x), m)]).Perm
        ([((x, z2), m), ((z2, x), m), ((x, z1), m), ((z1, x), m), ((x, z3), m), ((z3, x), m)]) := by
      intro x
      exact List.Perm.append
        (List.perm_append_comm (l₁ := [((x, z1), m), ((z1, x), m)]) (l₂ := [((x, z2), m), ((z2, x), m)]))
        (List.Perm.refl _)
    have hbc := (List.perm_append_comm
      (l₁ := [((b, z1), m), ((z1, b), m), ((b, z2), m), ((z2, b), m), ((b, z3), m), ((z3, b), m)])
      (l₂ := [((c, z1), m), ((z1, c), m), ((c, z2), m), ((z2, c), m), ((c, z3), m), ((z3, c), m)])).trans
      (List.Perm.append (hswap12 c) (hswap12 b))
    exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.append hu (List.Perm.append (hswap12 a) hbc)))
  have h2i : (pairsQ2il n m [a, b, c]).Perm (pairsQ2il n m [a, c, b]) := by
    unfold pairsQ2il; dsimp only; rw [f3Third_comm n b c]
    let a1 := f3Third n c b; let b1 := f3Third n a1 a
    let a2 := f3Third n a c; let b2 := f3Third n a2 b
    let a3 := f3Third n a b; let b3 := f3Third n a3 c
    let q := m - 1
    have h1 : ([((a2, b2), 2 * q), ((a3, b3), 2 * q)]).Perm ([((a3, b3), 2 * q), ((a2, b2), 2 * q)]) :=
      List.Perm.swap _ _ []
    have h2 : ([((a3, a2), q), ((a2, a3), q)]).Perm ([((a2, a3), q), ((a3, a2), q)]) :=
      List.Perm.swap _ _ []
    have h3 : ([((a3, a1), q), ((a1, a3), q)] ++ [((a2, a1), q), ((a1, a2), q)]).Perm
              ([((a2, a1), q), ((a1, a2), q)] ++ [((a3, a1), q), ((a1, a3), q)]) := List.perm_append_comm
    exact List.Perm.cons _ (List.Perm.append h1 (List.Perm.append h2 h3))
  have hzd : (pairsQzd n [a, b, c]).Perm (pairsQzd n [a, c, b]) := by
    unfold pairsQzd; dsimp only
    have h1 : ([((a, f3Sub n c b), (1 : Int)), ((a, f3Sub n b c), 1)]).Perm
              ([((a, f3Sub n b c), (1 : Int)), ((a, f3Sub n c b), 1)]) := List.Perm.swap _ _ []
    have h2 := List.perm_append_comm
      (l₁ := [((b, f3Sub n c a), (1 : Int)), ((b, f3Sub n a c), 1)])
      (l₂ := [((c, f3Sub n b a), (1 : Int)), ((c, f3Sub n a b), 1)])
    simpa only [List.cons_append, List.nil_append] using List.Perm.append h1 h2
  rw [h0, h1d, h2l, hsp,
      dotOfPairs_perm_left h1z, dotOfPairs_perm_left h2x,
      dotOfPairs_perm_left h2i, dotOfPairs_perm_left hzd]

theorem QU_eval_symm (n : Nat) (m : Int) (A B : List Nat) :
    QU_eval n m A B = QU_eval n m B A := by
  have hdot : ∀ {α : Type} [DecidableEq α] (ps qs : List (α × Int)),
      dotOfPairs ps qs = dotOfPairs qs ps := by
    intro α _ ps qs; unfold dotOfPairs; rw [sumList_swap]
    apply sumList_congr; intro q _; apply sumList_congr; intro p _
    by_cases h : p.1 = q.1
    · rw [ite_eq_left h, ite_eq_left h.symm, Int.mul_comm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsp : samePairNat A B = samePairNat B A := by
    match A, B with
    | [a, b], [c, d] =>
      simp only [samePairNat]
      have hb : ∀ x y : Nat, (x == y) = (y == x) := by
        intro x y; by_cases h : x = y
        · subst h; rfl
        · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
      rw [hb a c, hb b d, hb a d, hb b c, Bool.and_comm (d == a) (c == b)]
    | [], [] | [], [_] | [], [_, _] | [], _ :: _ :: _ :: _
    | [_], [] | [_], [_] | [_], [_, _] | [_], _ :: _ :: _ :: _
    | [_, _], [] | [_, _], [_] | [_, _], _ :: _ :: _ :: _
    | _ :: _ :: _ :: _, [] | _ :: _ :: _ :: _, [_] | _ :: _ :: _ :: _, [_, _] | _ :: _ :: _ :: _, _ :: _ :: _ :: _ => rfl
  unfold QU_eval
  rw [hdot (pairsQ0 A), hdot (pairsQ1z n m A), hdot (pairsQ1d n m A), hdot (pairsQ2line n A),
      hdot (pairsQ2xz n m A), hdot (pairsQ2il n m A), hdot (pairsQzd n A), hsp]

theorem RU_eval_symm (n : Nat) (m : Int) {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    RU_eval n m A B = RU_eval n m B A := by
  unfold RU_eval; rw [MU_eval_symm n m hA hB, QU_eval_symm]

theorem QU_eval_perm_left (n : Nat) (m : Int) {A1 A2 : List Nat} (hlen : A1.length ≤ 3)
    (hp : A1.Perm A2) (B : List Nat) : QU_eval n m A1 B = QU_eval n m A2 B := by
  have h2_perm : ∀ (u v p q : Nat), [u, v].Perm [p, q] → [p, q] = [u, v] ∨ [p, q] = [v, u] := by
    intro u v p q hpp
    have hp' : p ∈ [u, v] := hpp.mem_iff.mpr (by simp)
    have hq' : q ∈ [u, v] := hpp.mem_iff.mpr (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp' hq'
    rcases hp' with hpu | hpv <;> rcases hq' with hqu | hqv
    · subst hpu; subst hqu; have hv : v ∈ [q, q] := hpp.mem_iff.mp (by simp); simp at hv; subst hv; left; rfl
    · subst hpu; subst hqv; left; rfl
    · subst hpv; subst hqu; right; rfl
    · subst hpv; subst hqv; have hu : u ∈ [q, q] := hpp.mem_iff.mp (by simp); simp at hu; subst hu; left; rfl
  match A1 with
  | [] => rw [List.Perm.nil_eq hp]
  | [a] => rw [List.Perm.singleton_eq hp]
  | [a, b] =>
    have hl : A2.length = 2 := hp.length_eq.symm
    match A2 with
    | [x, y] =>
      rcases h2_perm a b x y hp with h | h
      · rw [h]
      · rw [h]; exact QU_eval_perm_swap2_left n m a b B
    | [] | [_] | _ :: _ :: _ :: _ => simp at hl
  | [a, b, c] =>
    have hl : A2.length = 3 := hp.length_eq.symm
    match A2 with
    | [x, y, z] =>
      have h6 : [x, y, z] = [a, b, c] ∨ [x, y, z] = [a, c, b] ∨ [x, y, z] = [b, a, c] ∨
                [x, y, z] = [b, c, a] ∨ [x, y, z] = [c, a, b] ∨ [x, y, z] = [c, b, a] := by
        have hx : x ∈ [a, b, c] := hp.mem_iff.mpr (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hxa | hxb | hxc
        · subst hxa
          rcases h2_perm b c y z ((List.perm_cons x).mp hp) with h | h
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inl rfl
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inr (Or.inl rfl)
        · subst hxb
          have hp' : [x, a, c].Perm [x, y, z] := (List.Perm.swap a x [c]).trans hp
          rcases h2_perm a c y z ((List.perm_cons x).mp hp') with h | h
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inr (Or.inr (Or.inl rfl))
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · subst hxc
          have hp' : [x, a, b].Perm [x, y, z] :=
            ((List.Perm.swap a x [b]).trans (List.Perm.cons a (List.Perm.swap b x []))).trans hp
          rcases h2_perm a b y z ((List.perm_cons x).mp hp') with h | h
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · injection h with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rcases h6 with h | h | h | h | h | h
      · rw [h]
      · rw [h]; exact QU_eval_perm_swap3_bc_left n m a b c B
      · rw [h]; exact QU_eval_perm_swap3_ab_left n m a b c B
      · rw [h]; exact (QU_eval_perm_swap3_ab_left n m a b c B).trans (QU_eval_perm_swap3_bc_left n m b a c B)
      · rw [h]; exact (QU_eval_perm_swap3_bc_left n m a b c B).trans (QU_eval_perm_swap3_ab_left n m a c b B)
      · rw [h]; exact ((QU_eval_perm_swap3_ab_left n m a b c B).trans (QU_eval_perm_swap3_bc_left n m b a c B)).trans
                      (QU_eval_perm_swap3_ab_left n m b c a B)
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hl
  | _ :: _ :: _ :: _ :: _ => simp at hlen

-- Helper lemmas for `affMap5_QU_eval`:
theorem dotOfPairs_map_const {α : Type} [DecidableEq α] (f : V5 → α)
    (xs ys : List V5) (hf : ∀ x y, x ∈ xs → y ∈ ys → (f x = f y ↔ x = y))
    (c1 c2 : Int) :
    dotOfPairs (xs.map fun x => (f x, c1)) (ys.map fun y => (f y, c2)) = countV5 xs ys * (c1 * c2) := by
  induction xs with
  | nil => simp [dotOfPairs, countV5, sumList]
  | cons x xr ih =>
    unfold dotOfPairs countV5
    simp only [List.map_cons, sumList]
    have hrow : ∀ ys' : List V5, (∀ y ∈ ys', f x = f y ↔ x = y) →
        sumList (ys'.map fun y => (f y, c2)) (fun q => if f x = q.1 then c1 * q.2 else 0) =
        countV5.go x ys' * (c1 * c2) := by
      intro ys' hy; induction ys' with
      | nil => simp [sumList, countV5.go]
      | cons y yr ihy =>
        simp only [List.map_cons, sumList, countV5.go]
        rw [ihy (fun z hz => hy z (List.mem_cons_of_mem y hz))]
        have heq := hy y (List.mem_cons_self ..)
        by_cases hxy : x = y
        · simp [heq.mpr hxy, (V5.beq_iff_eq _ _).mpr hxy, Int.add_mul]
        · have hne : f x ≠ f y := fun h => hxy (heq.mp h)
          simp [hne, (V5.beq_false_iff_ne _ _).mpr hxy]
    rw [hrow ys (fun y hy => hf x y (List.mem_cons_self ..) hy)]
    have hrest := ih (fun a b ha hb => hf a b (List.mem_cons_of_mem x ha) hb)
    unfold dotOfPairs at hrest
    rw [hrest, Int.add_mul]

theorem dotOfPairs_map_pair_const {α : Type} [DecidableEq α] (f : V5 × V5 → α)
    (xs ys : List (V5 × V5))
    (hf : ∀ x ∈ xs, ∀ y ∈ ys, f x = f y ↔ x = y) (c1 c2 : Int) :
    dotOfPairs (xs.map fun x => (f x, c1)) (ys.map fun y => (f y, c2)) = countPairV5 xs ys * (c1 * c2) := by
  induction xs with
  | nil => simp [dotOfPairs, countPairV5, sumList]
  | cons x xr ih =>
    unfold dotOfPairs countPairV5
    simp only [List.map_cons, sumList]
    have hrow : ∀ ys' : List (V5 × V5), (∀ y ∈ ys', f x = f y ↔ x = y) →
        sumList (ys'.map fun y => (f y, c2)) (fun q => if f x = q.1 then c1 * q.2 else 0) =
        countPairV5.go x ys' * (c1 * c2) := by
      intro ys' hy; induction ys' with
      | nil => simp [sumList, countPairV5.go]
      | cons y yr ihy =>
        simp only [List.map_cons, sumList, countPairV5.go]
        rw [ihy (fun z hz => hy z (List.mem_cons_of_mem y hz))]
        have heq := hy y (List.mem_cons_self ..)
        have hpb : pairV5Beq x y = true ↔ x = y := by
          cases x; cases y; simp [pairV5Beq, V5.beq_iff_eq]
        by_cases hxy : x = y
        · simp [heq.mpr hxy, hpb.mpr hxy, Int.add_mul]
        · have hne : f x ≠ f y := fun h => hxy (heq.mp h)
          have hpf : pairV5Beq x y = false := by
            cases hb : pairV5Beq x y; rfl; exact absurd (hpb.mp hb) hxy
          simp [hne, hpf]
    rw [hrow ys (fun y hy => hf x (List.mem_cons_self ..) y hy)]
    have hrest := ih (fun a ha b hb => hf a (List.mem_cons_of_mem x ha) b hb)
    unfold dotOfPairs at hrest
    rw [hrest, Int.add_mul]

theorem dotOfPairs_map_pair_weighted {α : Type} [DecidableEq α] (f : V5 × V5 → α)
    (xs ys : List ((V5 × V5) × Int))
    (hf : ∀ x ∈ xs, ∀ y ∈ ys, f x.1 = f y.1 ↔ x.1 = y.1) (c1 c2 : Int) :
    dotOfPairs (xs.map fun x => (f x.1, x.2 * c1)) (ys.map fun y => (f y.1, y.2 * c2)) =
    dotPairV5 xs ys * (c1 * c2) := by
  induction xs with
  | nil => simp [dotOfPairs, dotPairV5, sumList]
  | cons x xr ih =>
    cases x with | mk xp xw =>
    unfold dotOfPairs dotPairV5
    simp only [List.map_cons, sumList]
    have hrow : ∀ ys' : List ((V5 × V5) × Int), (∀ y ∈ ys', f xp = f y.1 ↔ xp = y.1) →
        sumList (ys'.map fun y => (f y.1, y.2 * c2)) (fun q => if f xp = q.1 then (xw * c1) * q.2 else 0) =
        dotPairV5.go xp xw ys' * (c1 * c2) := by
      intro ys' hy; induction ys' with
      | nil => simp [sumList, dotPairV5.go]
      | cons y yr ihy =>
        cases y with | mk yp yw =>
        simp only [List.map_cons, sumList, dotPairV5.go]
        rw [ihy (fun z hz => hy z (List.mem_cons_of_mem _ hz))]
        have heq := hy (yp, yw) (List.mem_cons_self ..)
        have hpb : pairV5Beq xp yp = true ↔ xp = yp := by
          cases xp; cases yp; simp [pairV5Beq, V5.beq_iff_eq]
        by_cases hxy : xp = yp
        · simp only [heq.mpr hxy, ↓reduceIte, hpb.mpr hxy, Int.add_mul]
          have hmul : (xw * c1) * (yw * c2) = (xw * yw) * (c1 * c2) := by ac_rfl
          rw [hmul]
        · have hne : f xp ≠ f yp := fun h => hxy (heq.mp h)
          have hpf : pairV5Beq xp yp = false := by
            cases hb : pairV5Beq xp yp; rfl; exact absurd (hpb.mp hb) hxy
          simp [hne, hpf]
    rw [hrow ys (fun y hy => hf (xp, xw) (List.mem_cons_self ..) y hy)]
    have hrest := ih (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b hb)
    unfold dotOfPairs at hrest
    rw [hrest, Int.add_mul]

-- Algebraic identities for the `Q2xz3p` shortcuts (`count2_3pV5`, `count3u_3pV5`, `count3p_3pV5`):
def pairs3pV5 (A : List V5) : List (V5 × V5) :=
  match A with
  | [a, b, c] =>
    let z1 := (a.add b).sub c
    let z2 := (a.add c).sub b
    let z3 := (b.add c).sub a
    [(a, z1), (z1, a), (a, z2), (z2, a), (a, z3), (z3, a),
     (b, z1), (z1, b), (b, z2), (z2, b), (b, z3), (z3, b),
     (c, z1), (z1, c), (c, z2), (z2, c), (c, z3), (z3, c)]
  | _ => []

theorem countPairV5_append_left (xs1 xs2 ys : List (V5 × V5)) :
    countPairV5 (xs1 ++ xs2) ys = countPairV5 xs1 ys + countPairV5 xs2 ys := by
  induction xs1 with
  | nil => simp [countPairV5]
  | cons x xr ih => simp only [List.cons_append, countPairV5, ih]; omega

theorem countPairV5_go_append (x : V5 × V5) (ys1 ys2 : List (V5 × V5)) :
    countPairV5.go x (ys1 ++ ys2) = countPairV5.go x ys1 + countPairV5.go x ys2 := by
  induction ys1 with
  | nil => simp [countPairV5.go]
  | cons y yr ih => simp only [List.cons_append, countPairV5.go, ih]; omega

theorem countPairV5_append_right (xs ys1 ys2 : List (V5 × V5)) :
    countPairV5 xs (ys1 ++ ys2) = countPairV5 xs ys1 + countPairV5 xs ys2 := by
  induction xs with
  | nil => simp [countPairV5]
  | cons x xr ih => simp only [countPairV5, countPairV5_go_append, ih]; omega

theorem countPairV5_symm (xs ys : List (V5 × V5)) :
    countPairV5 xs ys = countPairV5 ys xs := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y yr ih => simp only [countPairV5, countPairV5.go, Int.zero_add]; exact ih
  | cons x xr ih =>
    simp only [countPairV5, ih]
    have hgo : ∀ (ys' : List (V5 × V5)),
        countPairV5.go x ys' + countPairV5 ys' xr = countPairV5 ys' (x :: xr) := by
      intro ys'; induction ys' with
      | nil => simp [countPairV5, countPairV5.go]
      | cons y yr ihy =>
        simp only [countPairV5, countPairV5.go]
        have hsw : pairV5Beq x y = pairV5Beq y x := by
          cases x with | mk x1 x2 => cases y with | mk y1 y2 =>
          simp only [pairV5Beq]
          have h1 : x1.beq y1 = y1.beq x1 := by
            cases hb : x1.beq y1
            · exact ((V5.beq_false_iff_ne _ _).mpr (Ne.symm ((V5.beq_false_iff_ne _ _).mp hb))).symm
            · exact ((V5.beq_iff_eq _ _).mpr ((V5.beq_iff_eq _ _).mp hb).symm).symm
          have h2 : x2.beq y2 = y2.beq x2 := by
            cases hb : x2.beq y2
            · exact ((V5.beq_false_iff_ne _ _).mpr (Ne.symm ((V5.beq_false_iff_ne _ _).mp hb))).symm
            · exact ((V5.beq_iff_eq _ _).mpr ((V5.beq_iff_eq _ _).mp hb).symm).symm
          rw [h1, h2]
        rw [hsw]; omega
    exact hgo ys

theorem countPairV5_single_pairs3p {x y z : V5} (hnd : ([x, y, z] : List V5).Nodup) (u v : V5) :
    countPairV5 [(u, v)] (pairs3pV5 [x, y, z]) =
    (if containsV5 [x, y, z] u && containsV5 [(x.add y).sub z, (x.add z).sub y, (y.add z).sub x] v then 1 else 0) +
    (if containsV5 [x, y, z] v && containsV5 [(x.add y).sub z, (x.add z).sub y, (y.add z).sub x] u then 1 else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hnd
  let z1 := (x.add y).sub z; let z2 := (x.add z).sub y; let z3 := (y.add z).sub x
  have hz_neq : ∀ a b c : V5, b ≠ c → (a.add b).sub c ≠ (a.add c).sub b := by
    intro a b c hbc heq
    have h1 : b.add c.neg = c.add b.neg := V5.add_left_cancel (by
      unfold V5.sub at heq
      have l : (a.add b).add c.neg = a.add (b.add c.neg) := by ac_rfl
      have r : (a.add c).add b.neg = a.add (c.add b.neg) := by ac_rfl
      rw [← l, ← r]; exact heq)
    have h2 : b.add b = c.add c := by
      have : (b.add c.neg).add (b.add c) = (c.add b.neg).add (b.add c) := by rw [h1]
      have hl : (b.add c.neg).add (b.add c) = (b.add b).add (c.add c.neg) := by ac_rfl
      have hr : (c.add b.neg).add (b.add c) = (c.add c).add (b.add b.neg) := by ac_rfl
      rw [hl, hr, V5.add_neg_self, V5.add_neg_self, V5.add_zero, V5.add_zero] at this
      exact this
    rw [V5.add_self_eq_neg, V5.add_self_eq_neg] at h2
    have h3 : b = c := by rw [← V5.neg_neg b, h2, V5.neg_neg]
    exact hbc h3
  have hz12 : z1 ≠ z2 := hz_neq x y z hyz
  have hz13 : z1 ≠ z3 := by
    dsimp only [z1, z3]; rw [V5.add_comm x y]; exact hz_neq y x z hxz
  have hz23 : z2 ≠ z3 := by
    dsimp only [z2, z3]; rw [V5.add_comm x z, V5.add_comm y z]; exact hz_neq z x y hxy
  have h1of3 : ∀ (a b c t : V5), a ≠ b → a ≠ c → b ≠ c →
      (if t.beq a then (1 : Int) else 0) + (if t.beq b then 1 else 0) + (if t.beq c then 1 else 0) =
      if containsV5 [a, b, c] t then 1 else 0 := by
    intro a b c t hab hac hbc
    simp only [containsV5, Bool.or_false]
    by_cases hta : t = a
    · subst hta; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr hab, (V5.beq_false_iff_ne _ _).mpr hac]
    · by_cases htb : t = b
      · subst htb; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr (Ne.symm hab), (V5.beq_false_iff_ne _ _).mpr hbc]
      · by_cases htc : t = c
        · subst htc; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr (Ne.symm hac), (V5.beq_false_iff_ne _ _).mpr (Ne.symm hbc)]
        · simp [(V5.beq_false_iff_ne _ _).mpr hta, (V5.beq_false_iff_ne _ _).mpr htb, (V5.beq_false_iff_ne _ _).mpr htc,
                (V5.beq_false_iff_ne _ _).mpr (Ne.symm hta), (V5.beq_false_iff_ne _ _).mpr (Ne.symm htb), (V5.beq_false_iff_ne _ _).mpr (Ne.symm htc)]
  have hprod : ∀ (a1 a2 a3 b1 b2 b3 u v : V5),
      a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 → b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      (if u.beq a1 && v.beq b1 then (1 : Int) else 0) + (if u.beq a1 && v.beq b2 then 1 else 0) + (if u.beq a1 && v.beq b3 then 1 else 0) +
      (if u.beq a2 && v.beq b1 then 1 else 0) + (if u.beq a2 && v.beq b2 then 1 else 0) + (if u.beq a2 && v.beq b3 then 1 else 0) +
      (if u.beq a3 && v.beq b1 then 1 else 0) + (if u.beq a3 && v.beq b2 then 1 else 0) + (if u.beq a3 && v.beq b3 then 1 else 0) =
      if containsV5 [a1, a2, a3] u && containsV5 [b1, b2, b3] v then 1 else 0 := by
    intro a1 a2 a3 b1 b2 b3 u v ha12 ha13 ha23 hb12 hb13 hb23
    have ha := h1of3 a1 a2 a3 u ha12 ha13 ha23
    have hb := h1of3 b1 b2 b3 v hb12 hb13 hb23
    have hmul : ((if u.beq a1 then (1 : Int) else 0) + (if u.beq a2 then 1 else 0) + (if u.beq a3 then 1 else 0)) *
                ((if v.beq b1 then (1 : Int) else 0) + (if v.beq b2 then 1 else 0) + (if v.beq b3 then 1 else 0)) =
                (if containsV5 [a1, a2, a3] u && containsV5 [b1, b2, b3] v then 1 else 0) := by
      rw [ha, hb]; cases containsV5 [a1, a2, a3] u <;> cases containsV5 [b1, b2, b3] v <;> decide
    have hterm : ∀ p q : Bool, (if p then (1 : Int) else 0) * (if q then 1 else 0) = if p && q then 1 else 0 := by
      intro p q; cases p <;> cases q <;> decide
    rw [← hmul, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    simp only [hterm]; ac_rfl
  simp only [countPairV5, countPairV5.go, pairs3pV5, pairV5Beq]
  have h1 := hprod x y z z1 z2 z3 u v hxy hxz hyz hz12 hz13 hz23
  have h2 := hprod x y z z1 z2 z3 v u hxy hxz hyz hz12 hz13 hz23
  have hsw : ∀ a b : Bool, (a && b) = (b && a) := fun a b => Bool.and_comm a b
  dsimp only [z1, z2, z3] at h1 h2
  simp only [hsw (u.beq ((x.add y).sub z)) (v.beq x), hsw (u.beq ((x.add z).sub y)) (v.beq x), hsw (u.beq ((y.add z).sub x)) (v.beq x),
      hsw (u.beq ((x.add y).sub z)) (v.beq y), hsw (u.beq ((x.add z).sub y)) (v.beq y), hsw (u.beq ((y.add z).sub x)) (v.beq y),
      hsw (u.beq ((x.add y).sub z)) (v.beq z), hsw (u.beq ((x.add z).sub y)) (v.beq z), hsw (u.beq ((y.add z).sub x)) (v.beq z)]
  rw [← h1, ← h2]
  simp only [Int.add_zero]
  ac_rfl

theorem countPairV5_2_3p {a b x y z : V5} (hndB : ([x, y, z] : List V5).Nodup) :
    countPairV5 (idxQ2xz2V5 [a, b]) (pairs3pV5 [x, y, z]) = count2_3pV5 [a, b] [x, y, z] := by
  have hsp : idxQ2xz2V5 [a, b] = [(a, b)] ++ [(b, a)] := rfl
  rw [hsp, countPairV5_append_left, countPairV5_single_pairs3p hndB a b, countPairV5_single_pairs3p hndB b a]
  unfold count2_3pV5; dsimp only
  have h2x : ∀ t : Int, 2 * t = t + t := fun t => by omega
  simp only [h2x]; ac_rfl

theorem countPairV5_3u_3p {a b c x y z : V5} (hndB : ([x, y, z] : List V5).Nodup) :
    countPairV5 (idxQ2xz3uV5 [a, b, c]) (pairs3pV5 [x, y, z]) = count3u_3pV5 [a, b, c] [x, y, z] := by
  let w1 := b.third c; let w2 := a.third c; let w3 := a.third b
  have hsp : idxQ2xz3uV5 [a, b, c] = [(a, w1)] ++ [(w1, a)] ++ [(b, w2)] ++ [(w2, b)] ++ [(c, w3)] ++ [(w3, c)] := rfl
  rw [hsp, countPairV5_append_left, countPairV5_append_left, countPairV5_append_left,
      countPairV5_append_left, countPairV5_append_left,
      countPairV5_single_pairs3p hndB a w1, countPairV5_single_pairs3p hndB w1 a,
      countPairV5_single_pairs3p hndB b w2, countPairV5_single_pairs3p hndB w2 b,
      countPairV5_single_pairs3p hndB c w3, countPairV5_single_pairs3p hndB w3 c]
  unfold count3u_3pV5; dsimp only [w1, w2, w3]
  have h2x : ∀ t : Int, 2 * t = t + t := fun t => by omega
  simp only [h2x]; ac_rfl

theorem countPairV5_3p_3p {a b c x y z : V5}
    (_hndA : ([a, b, c] : List V5).Nodup) (hndB : ([x, y, z] : List V5).Nodup) :
    countPairV5 (pairs3pV5 [a, b, c]) (pairs3pV5 [x, y, z]) = count3p_3pV5 [a, b, c] [x, y, z] := by
  let za1 := (a.add b).sub c; let za2 := (a.add c).sub b; let za3 := (b.add c).sub a
  let zb1 := (x.add y).sub z; let zb2 := (x.add z).sub y; let zb3 := (y.add z).sub x
  have hsp : pairs3pV5 [a, b, c] =
      [(a, za1)] ++ [(za1, a)] ++ [(a, za2)] ++ [(za2, a)] ++ [(a, za3)] ++ [(za3, a)] ++
      [(b, za1)] ++ [(za1, b)] ++ [(b, za2)] ++ [(za2, b)] ++ [(b, za3)] ++ [(za3, b)] ++
      [(c, za1)] ++ [(za1, c)] ++ [(c, za2)] ++ [(za2, c)] ++ [(c, za3)] ++ [(za3, c)] := rfl
  simp only [hsp, countPairV5_append_left, countPairV5_single_pairs3p hndB]
  -- Now compare with `2 * (countV5 [a,b,c] [x,y,z] * countV5 [za1,za2,za3] [zb1,zb2,zb3] + ...)`!
  have hcV5 : ∀ (p q r u v w : V5), ([u, v, w] : List V5).Nodup →
      countV5 [p, q, r] [u, v, w] =
      (if containsV5 [u, v, w] p then 1 else 0) +
      (if containsV5 [u, v, w] q then 1 else 0) +
      (if containsV5 [u, v, w] r then 1 else 0) := by
    intro p q r u v w hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hnd
    obtain ⟨⟨huv, huw⟩, hvw⟩ := hnd
    have h1 : ∀ t : V5, countV5.go t [u, v, w] = if containsV5 [u, v, w] t then 1 else 0 := by
      intro t; simp only [countV5.go, containsV5, Bool.or_false]
      by_cases htu : t = u
      · subst htu; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr huv, (V5.beq_false_iff_ne _ _).mpr huw]
      · by_cases htv : t = v
        · subst htv; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr (Ne.symm huv), (V5.beq_false_iff_ne _ _).mpr hvw]
        · by_cases htw : t = w
          · subst htw; simp [(V5.beq_iff_eq _ _).mpr rfl, (V5.beq_false_iff_ne _ _).mpr (Ne.symm huw), (V5.beq_false_iff_ne _ _).mpr (Ne.symm hvw)]
          · simp [(V5.beq_false_iff_ne _ _).mpr htu, (V5.beq_false_iff_ne _ _).mpr htv, (V5.beq_false_iff_ne _ _).mpr htw,
                  (V5.beq_false_iff_ne _ _).mpr (Ne.symm htu), (V5.beq_false_iff_ne _ _).mpr (Ne.symm htv), (V5.beq_false_iff_ne _ _).mpr (Ne.symm htw)]
    simp only [countV5, h1, Int.add_zero]; ac_rfl
  have hndZB : ([zb1, zb2, zb3] : List V5).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true] at hndB ⊢
    obtain ⟨⟨hxy, hxz⟩, hyz⟩ := hndB
    have hz_neq : ∀ p q r : V5, q ≠ r → (p.add q).sub r ≠ (p.add r).sub q := by
      intro p q r hqr heq
      have h1 : q.add r.neg = r.add q.neg := V5.add_left_cancel (by
        unfold V5.sub at heq
        have l : (p.add q).add r.neg = p.add (q.add r.neg) := by ac_rfl
        have r' : (p.add r).add q.neg = p.add (r.add q.neg) := by ac_rfl
        rw [← l, ← r']; exact heq)
      have h2 : q.add q = r.add r := by
        have : (q.add r.neg).add (q.add r) = (r.add q.neg).add (q.add r) := by rw [h1]
        have hl : (q.add r.neg).add (q.add r) = (q.add q).add (r.add r.neg) := by ac_rfl
        have hr : (r.add q.neg).add (q.add r) = (r.add r).add (q.add q.neg) := by ac_rfl
        rw [hl, hr, V5.add_neg_self, V5.add_neg_self, V5.add_zero, V5.add_zero] at this
        exact this
      rw [V5.add_self_eq_neg, V5.add_self_eq_neg] at h2
      exact hqr (by rw [← V5.neg_neg q, h2, V5.neg_neg])
    exact ⟨⟨hz_neq x y z hyz, by dsimp only [zb1, zb3]; rw [V5.add_comm x y]; exact hz_neq y x z hxz⟩,
           by dsimp only [zb2, zb3]; rw [V5.add_comm x z, V5.add_comm y z]; exact hz_neq z x y hxy⟩
  unfold count3p_3pV5; dsimp only
  rw [hcV5 a b c x y z hndB, hcV5 za1 za2 za3 zb1 zb2 zb3 hndZB,
      hcV5 a b c zb1 zb2 zb3 hndZB, hcV5 za1 za2 za3 x y z hndB]
  have hterm : ∀ p q : Bool, (if p then (1 : Int) else 0) * (if q then 1 else 0) = if p && q then 1 else 0 := by
    intro p q; cases p <;> cases q <;> decide
  have hsw : ∀ p q : Bool, (p && q) = (q && p) := fun p q => Bool.and_comm p q
  simp only [Int.add_mul, Int.mul_add, hterm]
  rw [hsw (containsV5 [zb1, zb2, zb3] a) (containsV5 [x, y, z] za1),
      hsw (containsV5 [zb1, zb2, zb3] a) (containsV5 [x, y, z] za2),
      hsw (containsV5 [zb1, zb2, zb3] a) (containsV5 [x, y, z] za3),
      hsw (containsV5 [zb1, zb2, zb3] b) (containsV5 [x, y, z] za1),
      hsw (containsV5 [zb1, zb2, zb3] b) (containsV5 [x, y, z] za2),
      hsw (containsV5 [zb1, zb2, zb3] b) (containsV5 [x, y, z] za3),
      hsw (containsV5 [zb1, zb2, zb3] c) (containsV5 [x, y, z] za1),
      hsw (containsV5 [zb1, zb2, zb3] c) (containsV5 [x, y, z] za2),
      hsw (containsV5 [zb1, zb2, zb3] c) (containsV5 [x, y, z] za3)]
  have h2x : ∀ t : Int, 2 * t = t + t := fun t => by omega
  simp only [h2x]; ac_rfl

theorem affMap5_QU_eval {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4) (m : Int)
    {A B : List Nat} {A' B' : List V5}
    (hndA : A.Nodup) (hndB : B.Nodup) (hndA' : A'.Nodup) (hndB' : B'.Nodup)
    (hlenA' : A'.length ≤ 3) (hlenB' : B'.length ≤ 3)
    (hsubA' : ∀ x ∈ A', InSub5 d x) (hsubB' : ∀ x ∈ B', InSub5 d x)
    (hiffA : ∀ z, z ∈ A ↔ z ∈ A'.map (affMap5 n p0 v0 v1 v2 v3 v4))
    (hiffB : ∀ z, z ∈ B ↔ z ∈ B'.map (affMap5 n p0 v0 v1 v2 v3 v4)) :
    QU_eval n m A B = m ^ 3 * polyEval (QU_V5 A' B') (m - 20) := by
  let φ := affMap5 n p0 v0 v1 v2 v3 v4
  let L := linMap5 n v0 v1 v2 v3 v4
  have hndAm : (A'.map φ).Nodup :=
    nodup_map_of_inj_on hndA' (fun x hx y hy heq => h.aff_inj (hsubA' x hx) (hsubA' y hy) heq)
  have hndBm : (B'.map φ).Nodup :=
    nodup_map_of_inj_on hndB' (fun x hx y hy heq => h.aff_inj (hsubB' x hx) (hsubB' y hy) heq)
  have hpA : A.Perm (A'.map φ) := perm_of_nodup_mem_iff hndA hndAm hiffA
  have hpB : B.Perm (B'.map φ) := perm_of_nodup_mem_iff hndB hndBm hiffB
  have hlenA : A.length ≤ 3 := by rw [hpA.length_eq, List.length_map]; exact hlenA'
  have hlenB : B.length ≤ 3 := by rw [hpB.length_eq, List.length_map]; exact hlenB'
  rw [QU_eval_perm_left n m hlenA hpA B, QU_eval_symm, QU_eval_perm_left n m hlenB hpB (A'.map φ), QU_eval_symm]
  -- Now compare `QU_eval n m (A'.map φ) (B'.map φ)` and `m ^ 3 * polyEval (QU_V5 A' B') (m - 20)` term by term!
  unfold QU_eval QU_V5; dsimp only
  simp only [polyEval_add, Int.mul_add]
  -- Helper: `InSub5 d` preservation for every `idx*V5` list:
  have hsub_1z : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ u ∈ idxQ1zV5 X, InSub5 d u := by
    intro X hX u hu
    match X with
    | [x] => simp [idxQ1zV5] at hu; subst hu; exact hX u (by simp)
    | [a, b] => simp [idxQ1zV5] at hu; subst hu; exact InSub5_third (hX a (by simp)) (hX b (by simp))
    | [a, b, c] =>
      simp [idxQ1zV5] at hu; rcases hu with rfl | rfl | rfl <;>
        exact InSub5_sub (InSub5_add (hX _ (by simp)) (hX _ (by simp))) (hX _ (by simp))
    | [] | _ :: _ :: _ :: _ :: _ => simp [idxQ1zV5] at hu
  have hsub_1d : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ u ∈ idxQ1dV5 X, InSub5 d u := by
    intro X hX u hu
    match X with
    | [a, b] => simp [idxQ1dV5] at hu; rcases hu with rfl | rfl <;> exact InSub5_sub (hX _ (by simp)) (hX _ (by simp))
    | [a, b, c] =>
      unfold idxQ1dV5 at hu; dsimp only at hu; split at hu
      · cases hu
      · simp at hu; rcases hu with rfl | rfl
        · exact InSub5_add (InSub5_add (hX a (by simp)) (hX b (by simp))) (hX c (by simp))
        · exact InSub5_neg (InSub5_add (InSub5_add (hX a (by simp)) (hX b (by simp))) (hX c (by simp)))
    | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [idxQ1dV5] at hu
  have hsub_2l : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ idxQ2lineV5 X, InSub5 d p.1.1 ∧ InSub5 d p.1.2 := by
    intro X hX p hp
    match X with
    | [a, b] =>
      simp [idxQ2lineV5] at hp; rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hX a (by simp), hX b (by simp)⟩
      · exact ⟨hX a (by simp), InSub5_third (hX a (by simp)) (hX b (by simp))⟩
      · exact ⟨hX b (by simp), hX a (by simp)⟩
      · exact ⟨hX b (by simp), InSub5_third (hX a (by simp)) (hX b (by simp))⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [idxQ2lineV5] at hp
  have hsub_2x2 : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ idxQ2xz2V5 X, InSub5 d p.1 ∧ InSub5 d p.2 := by
    intro X hX p hp
    match X with
    | [a, b] => simp [idxQ2xz2V5] at hp; rcases hp with rfl | rfl <;> exact ⟨hX _ (by simp), hX _ (by simp)⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp [idxQ2xz2V5] at hp
  have hsub_2x3u : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ idxQ2xz3uV5 X, InSub5 d p.1 ∧ InSub5 d p.2 := by
    intro X hX p hp
    match X with
    | [a, b, c] =>
      have ha : InSub5 d a := hX a (by simp)
      have hb : InSub5 d b := hX b (by simp)
      have hc : InSub5 d c := hX c (by simp)
      have hw1 : InSub5 d (b.third c) := InSub5_third hb hc
      have hw2 : InSub5 d (a.third c) := InSub5_third ha hc
      have hw3 : InSub5 d (a.third b) := InSub5_third ha hb
      simp [idxQ2xz3uV5] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [idxQ2xz3uV5] at hp
  have hsub_3p : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ pairs3pV5 X, InSub5 d p.1 ∧ InSub5 d p.2 := by
    intro X hX p hp
    match X with
    | [a, b, c] =>
      have ha : InSub5 d a := hX a (by simp)
      have hb : InSub5 d b := hX b (by simp)
      have hc : InSub5 d c := hX c (by simp)
      have hz1 : InSub5 d ((a.add b).sub c) := InSub5_sub (InSub5_add ha hb) hc
      have hz2 : InSub5 d ((a.add c).sub b) := InSub5_sub (InSub5_add ha hc) hb
      have hz3 : InSub5 d ((b.add c).sub a) := InSub5_sub (InSub5_add hb hc) ha
      simp [pairs3pV5] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [pairs3pV5] at hp
  have hsub_2il : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ idxQ2ilV5 X, InSub5 d p.1.1 ∧ InSub5 d p.1.2 := by
    intro X hX p hp
    match X with
    | [a, b] => simp [idxQ2ilV5] at hp; rcases hp with rfl | rfl <;> exact ⟨hX _ (by simp), hX _ (by simp)⟩
    | [a, b, c] =>
      have ha : InSub5 d a := hX a (by simp)
      have hb : InSub5 d b := hX b (by simp)
      have hc : InSub5 d c := hX c (by simp)
      have ht12 : InSub5 d (a.third b) := InSub5_third ha hb
      have ht13 : InSub5 d (a.third c) := InSub5_third ha hc
      have ht23 : InSub5 d (b.third c) := InSub5_third hb hc
      have hb1 : InSub5 d ((b.third c).third a) := InSub5_third ht23 ha
      have hb2 : InSub5 d ((a.third c).third b) := InSub5_third ht13 hb
      have hb3 : InSub5 d ((a.third b).third c) := InSub5_third ht12 hc
      simp [idxQ2ilV5] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    | [] | [_] | _ :: _ :: _ :: _ :: _ => simp [idxQ2ilV5] at hp
  have hsub_zd : ∀ {X : List V5}, (∀ x ∈ X, InSub5 d x) → ∀ p ∈ idxQzdV5 X, InSub5 d p.1 ∧ InSub5 d p.2 := by
    intro X hX p hp
    match X with
    | [a, b, c] =>
      simp [idxQzdV5] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨hX _ (by simp), InSub5_sub (hX _ (by simp)) (hX _ (by simp))⟩
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [idxQzdV5] at hp
  -- Match all 8 terms individually!
  -- 1. Q0:
  have t0 : wQ0 m * dotOfPairs (pairsQ0 (A'.map φ)) (pairsQ0 (B'.map φ)) =
      m ^ 3 * polyEval (if A'.length == 0 && B'.length == 0 then sB0 else []) (m - 20) := by
    cases A' <;> cases B' <;> simp [pairsQ0, dotOfPairs, sumList, wQ0, eval_sB0, polyEval]
  -- 2. Q1z:
  have h1z_map : ∀ (X : List V5), X.length ≤ 3 →
      pairsQ1z n m (X.map φ) = (idxQ1zV5 X).map (fun x => (φ x,
        match X.length with | 1 => (m - 1) ^ 2 | 2 => -(m - 1) | 3 => 1 | _ => 0)) := by
    intro X hX; match X with
    | [] => rfl
    | [x] => rfl
    | [a, b] => simp [φ, pairsQ1z, idxQ1zV5, affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    | [a, b, c] => simp [φ, pairsQ1z, idxQ1zV5, affMap5_para_pt hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    | _ :: _ :: _ :: _ :: _ => simp at hX
  have t1z : wQ1z m * dotOfPairs (pairsQ1z n m (A'.map φ)) (pairsQ1z n m (B'.map φ)) =
      m ^ 3 * polyEval (let k1z := countV5 (idxQ1zV5 A') (idxQ1zV5 B')
        if k1z == 0 then []
        else match A'.length, B'.length with
          | 1, 1 => polyScale k1z sQ1z_11
          | 1, 2 | 2, 1 => polyScale k1z sQ1z_12
          | 1, 3 | 3, 1 => polyScale k1z sQ1z_13
          | 2, 2 => polyScale k1z sQ1z_22
          | 2, 3 | 3, 2 => polyScale k1z sQ1z_23
          | 3, 3 => polyScale k1z sQ1z_33
          | _, _ => []) (m - 20) := by
    rw [h1z_map A' hlenA', h1z_map B' hlenB',
        dotOfPairs_map_const φ _ _ (fun x y hx hy => h.aff_eq_iff (hsub_1z hsubA' x hx) (hsub_1z hsubB' y hy))]
    dsimp only
    by_cases hk : countV5 (idxQ1zV5 A') (idxQ1zV5 B') = 0
    · simp [hk, polyEval]
    · have hkf : (countV5 (idxQ1zV5 A') (idxQ1zV5 B') == 0) = false := beq_false_of_ne hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      have hA_cases : A'.length = 0 ∨ A'.length = 1 ∨ A'.length = 2 ∨ A'.length = 3 := by omega
      have hB_cases : B'.length = 0 ∨ B'.length = 1 ∨ B'.length = 2 ∨ B'.length = 3 := by omega
      have hcnt0A : A'.length = 0 → countV5 (idxQ1zV5 A') (idxQ1zV5 B') = 0 := by
        intro h0; cases A' with | nil => rfl | cons _ _ => simp at h0
      have hcnt0B : B'.length = 0 → countV5 (idxQ1zV5 A') (idxQ1zV5 B') = 0 := by
        intro h0; cases B' with
        | nil =>
          have hgo : ∀ xs, countV5 xs [] = 0 := by intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [countV5, countV5.go, ih]
          exact hgo _
        | cons _ _ => simp at h0
      rcases hA_cases with hA0 | hA1 | hA2 | hA3
      · exact absurd (hcnt0A hA0) hk
      · rcases hB_cases with hB0 | hB1 | hB2 | hB3
        · exact absurd (hcnt0B hB0) hk
        · rw [hA1, hB1]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_11 m
          have hp4 : (m - 1) ^ 2 * (m - 1) ^ 2 = (m - 1) ^ 4 := by rw [← Int.pow_add]
          rw [hp4]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m - 1) ^ 4)
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 4) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_11 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_11 (m - 20)) := by ac_rfl
        · rw [hA1, hB2]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_12 m
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * ((m - 1) ^ 2 * -(m - 1)))
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_12 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_12 (m - 20)) := by ac_rfl
        · rw [hA1, hB3]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_13 m
          rw [Int.mul_one]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m - 1) ^ 2)
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 2) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_13 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_13 (m - 20)) := by ac_rfl
      · rcases hB_cases with hB0 | hB1 | hB2 | hB3
        · exact absurd (hcnt0B hB0) hk
        · rw [hA2, hB1]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_12 m
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (-(m - 1) * (m - 1) ^ 2))
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 2 * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_12 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_12 (m - 20)) := by ac_rfl
        · rw [hA2, hB2]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_22 m
          have hp2 : -(m - 1) * -(m - 1) = (m - 1) ^ 2 := by
            rw [Int.neg_mul_neg, Int.pow_succ, Int.pow_one]
          rw [hp2]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m - 1) ^ 2)
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 2) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_22 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_22 (m - 20)) := by ac_rfl
        · rw [hA2, hB3]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_23 m
          rw [Int.mul_one]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * -(m - 1))
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_23 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_23 (m - 20)) := by ac_rfl
      · rcases hB_cases with hB0 | hB1 | hB2 | hB3
        · exact absurd (hcnt0B hB0) hk
        · rw [hA3, hB1]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_13 m; rw [Int.one_mul]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m - 1) ^ 2)
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * (m - 1) ^ 2) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_13 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_13 (m - 20)) := by ac_rfl
        · rw [hA3, hB2]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_23 m; rw [Int.one_mul]
          calc 8 * m ^ 6 * (m - 8) * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * -(m - 1))
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8) * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_23 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_23 (m - 20)) := by ac_rfl
        · rw [hA3, hB3]; simp only [polyEval_scale]; unfold wQ1z
          have he := eval_sQ1z_33 m; rw [Int.mul_one, Int.mul_one]
          calc 8 * m ^ 6 * (m - 8) * countV5 (idxQ1zV5 A') (idxQ1zV5 B')
              = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (8 * m ^ 6 * (m - 8)) := by ac_rfl
            _ = countV5 (idxQ1zV5 A') (idxQ1zV5 B') * (m ^ 3 * polyEval sQ1z_33 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1zV5 A') (idxQ1zV5 B') * polyEval sQ1z_33 (m - 20)) := by ac_rfl
  -- 3. Q1d:
  have h1d_map : ∀ (X : List V5), X.length ≤ 3 → (∀ x ∈ X, InSub5 d x) →
      pairsQ1d n m (X.map φ) = (idxQ1dV5 X).map (fun x => (L x,
        match X.length with | 2 => m - 1 | 3 => -1 | _ => 0)) := by
    intro X hX hsubX; match X with
    | [] | [_] => rfl
    | [a, b] => simp [φ, L, pairsQ1d, idxQ1dV5, affMap5_sub h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    | [a, b, c] =>
      simp only [List.map_cons, List.map_nil, pairsQ1d, idxQ1dV5, List.length_cons, List.length_nil]
      dsimp only [φ, L]
      rw [affMap5_sum3 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
      have hs_sub : InSub5 d ((a.add b).add c) :=
        InSub5_add (InSub5_add (hsubX a (by simp)) (hsubX b (by simp))) (hsubX c (by simp))
      have hziff : linMap5 n v0 v1 v2 v3 v4 ((a.add b).add c) = 0 ↔ (a.add b).add c = V5.zero := by
        rw [← linMap5_zero n v0 v1 v2 v3 v4]; exact h.lin_eq_iff hs_sub (InSub5_zero d)
      by_cases hs : (a.add b).add c = V5.zero
      · simp [hziff.mpr hs, (V5.beq_iff_eq _ _).mpr hs]
      · have hne : linMap5 n v0 v1 v2 v3 v4 ((a.add b).add c) ≠ 0 := fun e => hs (hziff.mp e)
        simp [beq_false_of_ne hne, (V5.beq_false_iff_ne _ _).mpr hs, linMap5_neg h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
    | _ :: _ :: _ :: _ :: _ => simp at hX
  have t1d : wQ1d m * dotOfPairs (pairsQ1d n m (A'.map φ)) (pairsQ1d n m (B'.map φ)) =
      m ^ 3 * polyEval (let k1d := countV5 (idxQ1dV5 A') (idxQ1dV5 B')
        if k1d == 0 then []
        else match A'.length, B'.length with
          | 2, 2 => polyScale k1d sQ1d_22
          | 2, 3 | 3, 2 => polyScale k1d sQ1d_23
          | 3, 3 => polyScale k1d sQ1d_33
          | _, _ => []) (m - 20) := by
    rw [h1d_map A' hlenA' hsubA', h1d_map B' hlenB' hsubB',
        dotOfPairs_map_const L _ _ (fun x y hx hy => h.lin_eq_iff (hsub_1d hsubA' x hx) (hsub_1d hsubB' y hy))]
    dsimp only
    by_cases hk : countV5 (idxQ1dV5 A') (idxQ1dV5 B') = 0
    · simp [hk, polyEval]
    · have hkf : (countV5 (idxQ1dV5 A') (idxQ1dV5 B') == 0) = false := beq_false_of_ne hk
      simp only [hkf, Bool.false_eq_true, ↓reduceIte]
      have hcnt0A : A'.length ≤ 1 → countV5 (idxQ1dV5 A') (idxQ1dV5 B') = 0 := by
        intro hl; cases A' with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => simp at hl
      have hcnt0B : B'.length ≤ 1 → countV5 (idxQ1dV5 A') (idxQ1dV5 B') = 0 := by
        intro hl
        have hgo : ∀ xs, countV5 xs [] = 0 := by intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [countV5, countV5.go, ih]
        cases B' with | nil => exact hgo _ | cons _ t => cases t with | nil => exact hgo _ | cons _ _ => simp at hl
      have hA_cases : A'.length ≤ 1 ∨ A'.length = 2 ∨ A'.length = 3 := by omega
      have hB_cases : B'.length ≤ 1 ∨ B'.length = 2 ∨ B'.length = 3 := by omega
      rcases hA_cases with hAl | hA2 | hA3
      · exact absurd (hcnt0A hAl) hk
      · rcases hB_cases with hBl | hB2 | hB3
        · exact absurd (hcnt0B hBl) hk
        · rw [hA2, hB2]; simp only [polyEval_scale]; unfold wQ1d
          have he := eval_sQ1d_22 m
          have hp2 : (m - 1) * (m - 1) = (m - 1) ^ 2 := by rw [Int.pow_succ, Int.pow_one]
          rw [hp2]
          calc 4 * m ^ 6 * (m - 8) * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (m - 1) ^ 2)
              = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (4 * m ^ 6 * (m - 8) * (m - 1) ^ 2) := by ac_rfl
            _ = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (m ^ 3 * polyEval sQ1d_22 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * polyEval sQ1d_22 (m - 20)) := by ac_rfl
        · rw [hA2, hB3]; simp only [polyEval_scale]; unfold wQ1d
          have he := eval_sQ1d_23 m
          have hneg : (m - 1) * (-1 : Int) = -(m - 1) := by omega
          rw [hneg]
          calc 4 * m ^ 6 * (m - 8) * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * -(m - 1))
              = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (4 * m ^ 6 * (m - 8) * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (m ^ 3 * polyEval sQ1d_23 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * polyEval sQ1d_23 (m - 20)) := by ac_rfl
      · rcases hB_cases with hBl | hB2 | hB3
        · exact absurd (hcnt0B hBl) hk
        · rw [hA3, hB2]; simp only [polyEval_scale]; unfold wQ1d
          have he := eval_sQ1d_23 m
          have hneg : (-1 : Int) * (m - 1) = -(m - 1) := by omega
          rw [hneg]
          calc 4 * m ^ 6 * (m - 8) * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * -(m - 1))
              = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (4 * m ^ 6 * (m - 8) * -(m - 1)) := by ac_rfl
            _ = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (m ^ 3 * polyEval sQ1d_23 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * polyEval sQ1d_23 (m - 20)) := by ac_rfl
        · rw [hA3, hB3]; simp only [polyEval_scale]; unfold wQ1d
          have he := eval_sQ1d_33 m
          have h1 : (-1 : Int) * (-1 : Int) = 1 := rfl; rw [h1, Int.mul_one]
          calc 4 * m ^ 6 * (m - 8) * countV5 (idxQ1dV5 A') (idxQ1dV5 B')
              = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (4 * m ^ 6 * (m - 8)) := by ac_rfl
            _ = countV5 (idxQ1dV5 A') (idxQ1dV5 B') * (m ^ 3 * polyEval sQ1d_33 (m - 20)) := by rw [he]
            _ = m ^ 3 * (countV5 (idxQ1dV5 A') (idxQ1dV5 B') * polyEval sQ1d_33 (m - 20)) := by ac_rfl
  -- 4. Q2line:
  have t2l : wQ2line m * dotOfPairs (pairsQ2line n (A'.map φ)) (pairsQ2line n (B'.map φ)) =
      m ^ 3 * polyEval (if A'.length == 2 && B'.length == 2 then polyScale (dotPairV5 (idxQ2lineV5 A') (idxQ2lineV5 B')) sCL_half else []) (m - 20) := by
    have hφ2 : ∀ {x y : V5 × V5}, InSub5 d x.1 → InSub5 d x.2 → InSub5 d y.1 → InSub5 d y.2 →
        ((φ x.1, φ x.2) = (φ y.1, φ y.2) ↔ x = y) := by
      intro x y hx1 hx2 hy1 hy2; cases x; cases y
      dsimp only [φ]; simp only [Prod.mk.injEq, h.aff_eq_iff hx1 hy1, h.aff_eq_iff hx2 hy2]
    have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl
    match A', B' with
    | [a, b], [c, x] =>
      have hmap : ∀ (u v : V5), pairsQ2line n ([u, v].map φ) =
          (idxQ2lineV5 [u, v]).map (fun p => ((φ p.1.1, φ p.1.2), p.2 * 1)) := by
        intro u v; simp [φ, pairsQ2line, idxQ2lineV5, affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
      rw [hmap a b, hmap c x,
          dotOfPairs_map_pair_weighted (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2 (hsub_2l hsubA' p hp).1 (hsub_2l hsubA' p hp).2 (hsub_2l hsubB' q hq).1 (hsub_2l hsubB' q hq).2) 1 1]
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        polyEval_scale, Int.mul_one]
      unfold wQ2line
      have he := eval_sCL_half m
      calc 4 * m ^ 6 * (m - 1) ^ 2 * (m - 8) * ((m - 2) * (m - 1) + 1) * dotPairV5 (idxQ2lineV5 [a, b]) (idxQ2lineV5 [c, x])
          = dotPairV5 (idxQ2lineV5 [a, b]) (idxQ2lineV5 [c, x]) * (m ^ 3 * polyEval sCL_half (m - 20)) := by rw [he]; ac_rfl
        _ = m ^ 3 * (dotPairV5 (idxQ2lineV5 [a, b]) (idxQ2lineV5 [c, x]) * polyEval sCL_half (m - 20)) := by ac_rfl
    | [], _ => simp [pairsQ2line, dotOfPairs, sumList, polyEval]
    | [_], _ => simp [pairsQ2line, dotOfPairs, sumList, polyEval]
    | _ :: _ :: _ :: _, _ => simp [pairsQ2line, dotOfPairs, sumList, polyEval]
    | [_, _], [] => simp [pairsQ2line, hz, polyEval]
    | [_, _], [_] => simp [pairsQ2line, hz, polyEval]
    | [_, _], _ :: _ :: _ :: _ => simp [pairsQ2line, hz, polyEval]
  -- 5. wRem2:
  have t2r : (if samePairNat (A'.map φ) (B'.map φ) then wRem2 m else 0) =
      m ^ 3 * polyEval (if samePairV5 A' B' then sREM2_U else []) (m - 20) := by
    have hsp : samePairNat (A'.map φ) (B'.map φ) = samePairV5 A' B' := by
      match A', B' with
      | [a, b], [c, x] =>
        simp only [List.map_cons, List.map_nil, samePairNat, samePairV5]
        have hbq : ∀ u v : V5, InSub5 d u → InSub5 d v → (φ u == φ v) = u.beq v := by
          intro u v hu hv; by_cases huv : u = v
          · simp [huv, (V5.beq_iff_eq _ _).mpr rfl]
          · have hne : φ u ≠ φ v := fun e => huv (h.aff_inj hu hv e)
            simp [beq_false_of_ne hne, (V5.beq_false_iff_ne _ _).mpr huv]
        rw [hbq a c (hsubA' a (by simp)) (hsubB' c (by simp)),
            hbq b x (hsubA' b (by simp)) (hsubB' x (by simp)),
            hbq a x (hsubA' a (by simp)) (hsubB' x (by simp)),
            hbq b c (hsubA' b (by simp)) (hsubB' c (by simp))]
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _ :: _, _ => rfl
      | [_, _], [] => rfl
      | [_, _], [_] => rfl
      | [_, _], _ :: _ :: _ :: _ => rfl
    rw [hsp]; cases samePairV5 A' B' <;> simp [wRem2, polyEval]
  -- 6. Q2xz:
  have hφ2_inj : ∀ {x y : V5 × V5}, InSub5 d x.1 → InSub5 d x.2 → InSub5 d y.1 → InSub5 d y.2 →
      ((φ x.1, φ x.2) = (φ y.1, φ y.2) ↔ x = y) := by
    intro x y hx1 hx2 hy1 hy2; cases x; cases y
    dsimp only [φ]; simp only [Prod.mk.injEq, h.aff_eq_iff hx1 hy1, h.aff_eq_iff hx2 hy2]
  have h2x_map2 : ∀ a b : V5, pairsQ2xz n m ([a, b].map φ) =
      (idxQ2xz2V5 [a, b]).map (fun p => ((φ p.1, φ p.2), m * (m - 1) * (m - 8))) := by
    intro a b; rfl
  have h2x_map3 : ∀ a b c : V5, pairsQ2xz n m ([a, b, c].map φ) =
      (idxQ2xz3uV5 [a, b, c]).map (fun p => ((φ p.1, φ p.2), -((m - 1) ^ 2))) ++
      (pairs3pV5 [a, b, c]).map (fun p => ((φ p.1, φ p.2), m)) := by
    intro a b c
    simp only [φ, List.map_cons, List.map_nil, pairsQ2xz, idxQ2xz3uV5, pairs3pV5, List.cons_append, List.nil_append,
      affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, affMap5_para_pt hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
  have t2x : wQ2xz m * dotOfPairs (pairsQ2xz n m (A'.map φ)) (pairsQ2xz n m (B'.map φ)) =
      m ^ 3 * polyEval (match A'.length, B'.length with
        | 2, 2 => polyScale (countPairV5 (idxQ2xz2V5 A') (idxQ2xz2V5 B')) sQ2xz_22
        | 2, 3 =>
          polyAdd (polyScale (countPairV5 (idxQ2xz2V5 A') (idxQ2xz3uV5 B')) sQ2xz_2u)
                  (polyScale (count2_3pV5 A' B') sQ2xz_2p)
        | 3, 2 =>
          polyAdd (polyScale (countPairV5 (idxQ2xz3uV5 A') (idxQ2xz2V5 B')) sQ2xz_2u)
                  (polyScale (count2_3pV5 B' A') sQ2xz_2p)
        | 3, 3 =>
          let kuu := countPairV5 (idxQ2xz3uV5 A') (idxQ2xz3uV5 B')
          let kup := count3u_3pV5 A' B' + count3u_3pV5 B' A'
          let kpp := count3p_3pV5 A' B'
          polyAdd (polyScale kuu sQ2xz_uu) (polyAdd (polyScale kup sQ2xz_up) (polyScale kpp sQ2xz_pp))
        | _, _ => []) (m - 20) := by
    match A', B' with
    | [a, b], [c, x] =>
      rw [h2x_map2 a b, h2x_map2 c x,
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x2 hsubA' p hp).1 (hsub_2x2 hsubA' p hp).2 (hsub_2x2 hsubB' q hq).1 (hsub_2x2 hsubB' q hq).2)]
      simp only [List.length_cons, List.length_nil, polyEval_scale]
      unfold wQ2xz; have he := eval_sQ2xz_22 m
      calc 4 * m ^ 5 * (m - 1) * (countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz2V5 [c, x]) * (m * (m - 1) * (m - 8) * (m * (m - 1) * (m - 8))))
          = countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz2V5 [c, x]) * (m ^ 3 * polyEval sQ2xz_22 (m - 20)) := by rw [he]; ac_rfl
        _ = m ^ 3 * (countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz2V5 [c, x]) * polyEval sQ2xz_22 (m - 20)) := by ac_rfl
    | [a, b], [x, y, z] =>
      rw [h2x_map2 a b, h2x_map3 x y z, dotOfPairs_append_right,
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x2 hsubA' p hp).1 (hsub_2x2 hsubA' p hp).2 (hsub_2x3u hsubB' q hq).1 (hsub_2x3u hsubB' q hq).2),
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x2 hsubA' p hp).1 (hsub_2x2 hsubA' p hp).2 (hsub_3p hsubB' q hq).1 (hsub_3p hsubB' q hq).2),
          countPairV5_2_3p hndB']
      simp only [List.length_cons, List.length_nil, polyEval_add, polyEval_scale, Int.mul_add]
      unfold wQ2xz; have heu := eval_sQ2xz_2u m; have hep := eval_sQ2xz_2p m
      have h1 : 4 * m ^ 5 * (m - 1) * (countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz3uV5 [x, y, z]) * (m * (m - 1) * (m - 8) * -(m - 1) ^ 2)) =
          m ^ 3 * (countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz3uV5 [x, y, z]) * polyEval sQ2xz_2u (m - 20)) := by
        calc _ = countPairV5 (idxQ2xz2V5 [a, b]) (idxQ2xz3uV5 [x, y, z]) * (m ^ 3 * polyEval sQ2xz_2u (m - 20)) := by rw [heu]; ac_rfl
          _ = _ := by ac_rfl
      have h2 : 4 * m ^ 5 * (m - 1) * (count2_3pV5 [a, b] [x, y, z] * (m * (m - 1) * (m - 8) * m)) =
          m ^ 3 * (count2_3pV5 [a, b] [x, y, z] * polyEval sQ2xz_2p (m - 20)) := by
        calc _ = count2_3pV5 [a, b] [x, y, z] * (m ^ 3 * polyEval sQ2xz_2p (m - 20)) := by rw [hep]; ac_rfl
          _ = _ := by ac_rfl
      rw [h1, h2]
    | [a, b, c], [x, y] =>
      rw [h2x_map3 a b c, h2x_map2 x y, dotOfPairs_append_left,
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x3u hsubA' p hp).1 (hsub_2x3u hsubA' p hp).2 (hsub_2x2 hsubB' q hq).1 (hsub_2x2 hsubB' q hq).2),
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_3p hsubA' p hp).1 (hsub_3p hsubA' p hp).2 (hsub_2x2 hsubB' q hq).1 (hsub_2x2 hsubB' q hq).2),
          countPairV5_symm (pairs3pV5 [a, b, c]) (idxQ2xz2V5 [x, y]),
          countPairV5_2_3p hndA']
      simp only [List.length_cons, List.length_nil, polyEval_add, polyEval_scale, Int.mul_add]
      unfold wQ2xz; have heu := eval_sQ2xz_2u m; have hep := eval_sQ2xz_2p m
      have h1 : 4 * m ^ 5 * (m - 1) * (countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz2V5 [x, y]) * (-(m - 1) ^ 2 * (m * (m - 1) * (m - 8)))) =
          m ^ 3 * (countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz2V5 [x, y]) * polyEval sQ2xz_2u (m - 20)) := by
        calc _ = countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz2V5 [x, y]) * (m ^ 3 * polyEval sQ2xz_2u (m - 20)) := by rw [heu]; ac_rfl
          _ = _ := by ac_rfl
      have h2 : 4 * m ^ 5 * (m - 1) * (count2_3pV5 [x, y] [a, b, c] * (m * (m * (m - 1) * (m - 8)))) =
          m ^ 3 * (count2_3pV5 [x, y] [a, b, c] * polyEval sQ2xz_2p (m - 20)) := by
        calc _ = count2_3pV5 [x, y] [a, b, c] * (m ^ 3 * polyEval sQ2xz_2p (m - 20)) := by rw [hep]; ac_rfl
          _ = _ := by ac_rfl
      rw [h1, h2]
    | [a, b, c], [x, y, z] =>
      rw [h2x_map3 a b c, h2x_map3 x y z, dotOfPairs_append_left, dotOfPairs_append_right, dotOfPairs_append_right,
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x3u hsubA' p hp).1 (hsub_2x3u hsubA' p hp).2 (hsub_2x3u hsubB' q hq).1 (hsub_2x3u hsubB' q hq).2),
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_2x3u hsubA' p hp).1 (hsub_2x3u hsubA' p hp).2 (hsub_3p hsubB' q hq).1 (hsub_3p hsubB' q hq).2),
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_3p hsubA' p hp).1 (hsub_3p hsubA' p hp).2 (hsub_2x3u hsubB' q hq).1 (hsub_2x3u hsubB' q hq).2),
          dotOfPairs_map_pair_const (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
            hφ2_inj (hsub_3p hsubA' p hp).1 (hsub_3p hsubA' p hp).2 (hsub_3p hsubB' q hq).1 (hsub_3p hsubB' q hq).2),
          countPairV5_3u_3p hndB', countPairV5_symm (pairs3pV5 [a, b, c]) (idxQ2xz3uV5 [x, y, z]),
          countPairV5_3u_3p hndA', countPairV5_3p_3p hndA' hndB']
      simp only [List.length_cons, List.length_nil, polyEval_add, polyEval_scale, Int.mul_add]
      unfold wQ2xz
      have heuu := eval_sQ2xz_uu m; have heup := eval_sQ2xz_up m; have hepp := eval_sQ2xz_pp m
      have huu : 4 * m ^ 5 * (m - 1) * (countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz3uV5 [x, y, z]) * (-(m - 1) ^ 2 * -(m - 1) ^ 2)) =
          m ^ 3 * (countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz3uV5 [x, y, z]) * polyEval sQ2xz_uu (m - 20)) := by
        rw [Int.neg_mul_neg]
        calc _ = countPairV5 (idxQ2xz3uV5 [a, b, c]) (idxQ2xz3uV5 [x, y, z]) * (m ^ 3 * polyEval sQ2xz_uu (m - 20)) := by rw [heuu]; ac_rfl
          _ = _ := by ac_rfl
      have hup1 : 4 * m ^ 5 * (m - 1) * (count3u_3pV5 [a, b, c] [x, y, z] * (-(m - 1) ^ 2 * m)) =
          m ^ 3 * (count3u_3pV5 [a, b, c] [x, y, z] * polyEval sQ2xz_up (m - 20)) := by
        calc _ = count3u_3pV5 [a, b, c] [x, y, z] * (m ^ 3 * polyEval sQ2xz_up (m - 20)) := by rw [heup]; ac_rfl
          _ = _ := by ac_rfl
      have hup2 : 4 * m ^ 5 * (m - 1) * (count3u_3pV5 [x, y, z] [a, b, c] * (m * -(m - 1) ^ 2)) =
          m ^ 3 * (count3u_3pV5 [x, y, z] [a, b, c] * polyEval sQ2xz_up (m - 20)) := by
        calc _ = count3u_3pV5 [x, y, z] [a, b, c] * (m ^ 3 * polyEval sQ2xz_up (m - 20)) := by rw [heup]; ac_rfl
          _ = _ := by ac_rfl
      have hpp : 4 * m ^ 5 * (m - 1) * (count3p_3pV5 [a, b, c] [x, y, z] * (m * m)) =
          m ^ 3 * (count3p_3pV5 [a, b, c] [x, y, z] * polyEval sQ2xz_pp (m - 20)) := by
        calc _ = count3p_3pV5 [a, b, c] [x, y, z] * (m ^ 3 * polyEval sQ2xz_pp (m - 20)) := by rw [hepp]; ac_rfl
          _ = _ := by ac_rfl
      rw [huu, hup1, hup2, hpp]; simp only [Int.add_mul, Int.mul_add]; omega
    | [], _ => simp [pairsQ2xz, dotOfPairs, sumList, polyEval]
    | [_], _ => simp [pairsQ2xz, dotOfPairs, sumList, polyEval]
    | [_, _], [] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQ2xz, hz, polyEval]
    | [_, _], [_] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQ2xz, hz, polyEval]
    | [_, _, _], [] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQ2xz, hz, polyEval]
    | [_, _, _], [_] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQ2xz, hz, polyEval]
    | _ :: _ :: _ :: _ :: _, _ => simp at hlenA'
    | _, _ :: _ :: _ :: _ :: _ => simp at hlenB'
  -- 7. Q2il:
  have h2i_map : ∀ (X : List V5), X.length ≤ 3 →
      pairsQ2il n m (X.map φ) = (idxQ2ilV5 X).map (fun p => ((φ p.1.1, φ p.1.2), p.2 *
        match X.length with | 2 => 2 * m ^ 2 | 3 => m - 1 | _ => 0)) := by
    intro X hX; match X with
    | [] | [_] => rfl
    | [a, b] => simp [pairsQ2il, idxQ2ilV5]
    | [a, b, c] =>
      simp only [φ, List.map_cons, List.map_nil, pairsQ2il, idxQ2ilV5, List.length_cons, List.length_nil,
        affMap5_third hp0 h.hv0 h.hv1 h.hv2 h.hv3 h.hv4, Int.one_mul]
    | _ :: _ :: _ :: _ :: _ => simp at hX
  have t2i : wQ2il m * dotOfPairs (pairsQ2il n m (A'.map φ)) (pairsQ2il n m (B'.map φ)) =
      m ^ 3 * polyEval (match A'.length, B'.length with
        | 2, 2 => polyScale (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B')) sQ2il_22
        | 2, 3 | 3, 2 => polyScale (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B')) sQ2il_23
        | 3, 3 => polyScale (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B')) sQ2il_33
        | _, _ => []) (m - 20) := by
    rw [h2i_map A' hlenA', h2i_map B' hlenB',
        dotOfPairs_map_pair_weighted (fun p => (φ p.1, φ p.2)) _ _ (fun p hp q hq =>
          hφ2_inj (hsub_2il hsubA' p hp).1 (hsub_2il hsubA' p hp).2 (hsub_2il hsubB' q hq).1 (hsub_2il hsubB' q hq).2)]
    have hA_cases : A'.length ≤ 1 ∨ A'.length = 2 ∨ A'.length = 3 := by omega
    have hB_cases : B'.length ≤ 1 ∨ B'.length = 2 ∨ B'.length = 3 := by omega
    have hdot0A : A'.length ≤ 1 → dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') = 0 := by
      intro hl; cases A' with | nil => rfl | cons _ t => cases t with | nil => rfl | cons _ _ => simp at hl
    have hdot0B : B'.length ≤ 1 → dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') = 0 := by
      intro hl
      have hgo : ∀ xs, dotPairV5 xs [] = 0 := by
        intro xs; induction xs with | nil => rfl | cons x _ ih => cases x; simp [dotPairV5, dotPairV5.go, ih]
      cases B' with | nil => exact hgo _ | cons _ t => cases t with | nil => exact hgo _ | cons _ _ => simp at hl
    rcases hA_cases with hAl | hA2 | hA3
    · rw [hdot0A hAl]; cases A' with | nil => simp [polyEval] | cons _ t => cases t with | nil => simp [polyEval] | cons _ _ => simp at hAl
    · rcases hB_cases with hBl | hB2 | hB3
      · rw [hdot0B hBl]; cases B' with | nil => simp [polyEval] | cons _ t => cases t with | nil => simp [polyEval] | cons _ _ => simp at hBl
      · rw [hA2, hB2]; simp only [polyEval_scale]; unfold wQ2il; have he := eval_sQ2il_22 m
        calc 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (2 * m ^ 2 * (2 * m ^ 2)))
            = dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (m ^ 3 * polyEval sQ2il_22 (m - 20)) := by rw [he]; ac_rfl
          _ = m ^ 3 * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * polyEval sQ2il_22 (m - 20)) := by ac_rfl
      · rw [hA2, hB3]; simp only [polyEval_scale]; unfold wQ2il; have he := eval_sQ2il_23 m
        calc 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (2 * m ^ 2 * (m - 1)))
            = dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (m ^ 3 * polyEval sQ2il_23 (m - 20)) := by rw [he]; ac_rfl
          _ = m ^ 3 * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * polyEval sQ2il_23 (m - 20)) := by ac_rfl
    · rcases hB_cases with hBl | hB2 | hB3
      · rw [hdot0B hBl]; cases B' with | nil => simp [polyEval] | cons _ t => cases t with | nil => simp [polyEval] | cons _ _ => simp at hBl
      · rw [hA3, hB2]; simp only [polyEval_scale]; unfold wQ2il; have he := eval_sQ2il_23 m
        calc 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * ((m - 1) * (2 * m ^ 2)))
            = dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (m ^ 3 * polyEval sQ2il_23 (m - 20)) := by rw [he]; ac_rfl
          _ = m ^ 3 * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * polyEval sQ2il_23 (m - 20)) := by ac_rfl
      · rw [hA3, hB3]; simp only [polyEval_scale]; unfold wQ2il; have he := eval_sQ2il_33 m
        calc 2 * m ^ 3 * (m - 1) ^ 3 * (m - 8) * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * ((m - 1) * (m - 1)))
            = dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * (m ^ 3 * polyEval sQ2il_33 (m - 20)) := by rw [he]; ac_rfl
          _ = m ^ 3 * (dotPairV5 (idxQ2ilV5 A') (idxQ2ilV5 B') * polyEval sQ2il_33 (m - 20)) := by ac_rfl
  -- 8. Qzd:
  have tzd : wQzd m * dotOfPairs (pairsQzd n (A'.map φ)) (pairsQzd n (B'.map φ)) =
      m ^ 3 * polyEval (if A'.length == 3 && B'.length == 3 then polyScale (countPairV5 (idxQzdV5 A') (idxQzdV5 B')) sW_QZD else []) (m - 20) := by
    have hzd_inj : ∀ {x y : V5 × V5}, InSub5 d x.1 → InSub5 d x.2 → InSub5 d y.1 → InSub5 d y.2 →
        ((φ x.1, L x.2) = (φ y.1, L y.2) ↔ x = y) := by
      intro x y hx1 hx2 hy1 hy2; cases x; cases y
      dsimp only [φ, L]; simp only [Prod.mk.injEq, h.aff_eq_iff hx1 hy1, h.lin_eq_iff hx2 hy2]
    match A', B' with
    | [a, b, c], [x, y, z] =>
      have hmap : ∀ u v w : V5, pairsQzd n ([u, v, w].map φ) =
          (idxQzdV5 [u, v, w]).map (fun p => ((φ p.1, L p.2), 1)) := by
        intro u v w; simp [φ, L, pairsQzd, idxQzdV5, affMap5_sub h.hv0 h.hv1 h.hv2 h.hv3 h.hv4]
      rw [hmap a b c, hmap x y z,
          dotOfPairs_map_pair_const (fun p => (φ p.1, L p.2)) _ _ (fun p hp q hq =>
            hzd_inj (hsub_zd hsubA' p hp).1 (hsub_zd hsubA' p hp).2 (hsub_zd hsubB' q hq).1 (hsub_zd hsubB' q hq).2) 1 1]
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        polyEval_scale, Int.mul_one]
      unfold wQzd; have he := eval_sW_QZD m
      calc 4 * m ^ 6 * (m - 1) ^ 3 * (m - 8) * countPairV5 (idxQzdV5 [a, b, c]) (idxQzdV5 [x, y, z])
          = countPairV5 (idxQzdV5 [a, b, c]) (idxQzdV5 [x, y, z]) * (m ^ 3 * polyEval sW_QZD (m - 20)) := by rw [he]; ac_rfl
        _ = m ^ 3 * (countPairV5 (idxQzdV5 [a, b, c]) (idxQzdV5 [x, y, z]) * polyEval sW_QZD (m - 20)) := by ac_rfl
    | [], _ => simp [pairsQzd, dotOfPairs, sumList, polyEval]
    | [_], _ => simp [pairsQzd, dotOfPairs, sumList, polyEval]
    | [_, _], _ => simp [pairsQzd, dotOfPairs, sumList, polyEval]
    | [_, _, _], [] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQzd, hz, polyEval]
    | [_, _, _], [_] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQzd, hz, polyEval]
    | [_, _, _], [_, _] => have hz : ∀ ps : List ((Nat × Nat) × Int), dotOfPairs ps [] = 0 := fun ps => sumList_eq_zero fun _ _ => rfl; simp [pairsQzd, hz, polyEval]
    | _ :: _ :: _ :: _ :: _, _ => simp at hlenA'
    | _, _ :: _ :: _ :: _ :: _ => simp at hlenB'
  dsimp only at t1z t1d t2x t2i
  rw [t0, t1z, t1d, t2l, t2r, t2x, t2i, tzd]; ac_rfl

theorem affMap5_RU_eq {n d p0 v0 v1 v2 v3 v4 : Nat}
    (hp0 : p0 < 3 ^ n) (h : Indep5 n d v0 v1 v2 v3 v4) (m : Int)
    {A B : List Nat} {A' B' : List V5}
    (hAp : A.Pairwise (· < ·)) (hBp : B.Pairwise (· < ·))
    (hndA' : A'.Nodup) (hndB' : B'.Nodup)
    (hlenA' : A'.length ≤ 3) (hlenB' : B'.length ≤ 3)
    (hsubA' : ∀ x ∈ A', InSub5 d x) (hsubB' : ∀ x ∈ B', InSub5 d x)
    (hiffA : ∀ z, z ∈ A ↔ z ∈ A'.map (affMap5 n p0 v0 v1 v2 v3 v4))
    (hiffB : ∀ z, z ∈ B ↔ z ∈ B'.map (affMap5 n p0 v0 v1 v2 v3 v4)) :
    RU_eval n m A B = m ^ 3 * polyEval (RU_V5 A' B') (m - 20) := by
  unfold RU_eval RU_V5
  rw [affMap5_MU_eval hp0 h m hAp hBp hndA' hndB' hlenA' hlenB' hsubA' hsubB' hiffA hiffB,
      affMap5_QU_eval hp0 h m (pairwise_lt_nodup hAp) (pairwise_lt_nodup hBp) hndA' hndB' hlenA' hlenB' hsubA' hsubB' hiffA hiffB,
      polyEval_sub, Int.mul_sub]

end Lasserre3CapSet
