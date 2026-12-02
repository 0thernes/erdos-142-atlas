-- SPDX-License-Identifier: Apache-2.0
import SA2DualSoundness

/-!
# Zero-Mathlib Kernel-Verified Round-2 Sherali-Adams (`U_full(N)`) Dual Certificate Engine

Closes the formalization gap in `SA2DualSoundness.SA2Feasible` by defining `SA2FeasibleFull`,
which includes all four exact pair-lifted 3-AP inequalities (`ap2_0 .. ap2_3`, matching
`GrokU.UFull` and `verify_sa_round2_certs.py` bit-for-bit), and builds an O(terms)
depth-6 8-way radix-trie dual certificate checker (`checkSA2Cert`) that verifies
multi-thousand-term rational dual certificates (`N ≤ 60`) directly inside the Lean 4.35.0
kernel (`decide +kernel`, zero `sorry`, zero `native_decide`, zero `Classical.choice`).

Used by `SA2CertsKernel.lean` to move **P1 Theorem 5.13 (`T5.13`)** from `partial` to
unconditionally **`proved`** (all 12 block-cover certificates `N ∈ {10, 12, 17..26}`
plus the new `N = 40` world-record limiting density `94,340,413 / 200,000,000 = 0.471702065`).
-/

namespace SA2CertEngine

open Erdos142Patched MaxCardBitmask SA2DualSoundness

/-! ### 1. Full Round-2 Sherali-Adams Feasibility (`SA2FeasibleFull`) -/

/-- Complete integer-scaled Round-2 Sherali-Adams relaxation `U_full(N)` on `[0, N)`:
    extends `SA2Feasible` with all four exact pair-lifted 3-AP inequalities
    `factor(fkind, u, v) * (2 - x_a - x_b - x_c) ≥ 0` for every 3-AP `(a, a+d, a+2d)`
    and every pair `u < v < N`. -/
structure SA2FeasibleFull (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop extends SA2Feasible N D y1 y2 y3 where
  ap2_0 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v
  ap2_1 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * (y1 u - y2 u v)
          - (y2 a u - y3 a u v)
          - (y2 (a + d) u - y3 (a + d) u v)
          - (y2 (a + 2 * d) u - y3 (a + 2 * d) u v)
  ap2_2 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * (y1 v - y2 u v)
          - (y2 a v - y3 a u v)
          - (y2 (a + d) v - y3 (a + d) u v)
          - (y2 (a + 2 * d) v - y3 (a + 2 * d) u v)
  ap2_3 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * ((D : Int) - y1 u - y1 v + y2 u v)
          - (y1 a - y2 a u - y2 a v + y3 a u v)
          - (y1 (a + d) - y2 (a + d) u - y2 (a + d) v + y3 (a + d) u v)
          - (y1 (a + 2 * d) - y2 (a + 2 * d) u - y2 (a + 2 * d) v + y3 (a + 2 * d) u v)

theorem SA2FeasibleFull.restrictLeft {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull (a + b) D y1 y2 y3) :
    SA2FeasibleFull a D y1 y2 y3 :=
  { toSA2Feasible := h.toSA2Feasible.restrictLeft
    ap2_0 := fun p d u v hd hlt hu hv => h.ap2_0 p d u v hd (by omega) (by omega) (by omega)
    ap2_1 := fun p d u v hd hlt hu hv => h.ap2_1 p d u v hd (by omega) (by omega) (by omega)
    ap2_2 := fun p d u v hd hlt hu hv => h.ap2_2 p d u v hd (by omega) (by omega) (by omega)
    ap2_3 := fun p d u v hd hlt hu hv => h.ap2_3 p d u v hd (by omega) (by omega) (by omega) }

theorem SA2FeasibleFull.restrictRight {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull (a + b) D y1 y2 y3) :
    SA2FeasibleFull b D
      (fun i => y1 (a + i))
      (fun i j => y2 (a + i) (a + j))
      (fun i j k => y3 (a + i) (a + j) (a + k)) :=
  { toSA2Feasible := h.toSA2Feasible.restrictRight
    ap2_0 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]; exact h.ap2_0 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_1 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]; exact h.ap2_1 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_2 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]; exact h.ap2_2 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_3 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]; exact h.ap2_3 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega) }

/-- Every 3-AP-free set `S ⊆ [0, N)` lifts to a `SA2FeasibleFull N 1` point of objective `|S|`. -/
theorem sa2Full_of_admissible {N : Nat} {S : List Nat} (h : IntervalAdmissible 3 N S) :
    ∃ (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FeasibleFull N 1 y1 y2 y3 ∧ sumY1 N y1 = (S.length : Int) := by
  let p : Nat → Bool := fun i => S.elem i
  let y1 : Nat → Int := fun i => if p i then 1 else 0
  let y2 : Nat → Nat → Int := fun i j => if p i && p j then 1 else 0
  let y3 : Nat → Nat → Nat → Int := fun i j k => if p i && p j && p k then 1 else 0
  have hnoap : ∀ a d, 0 < d → a + 2 * d < N →
      ¬ (p a = true ∧ p (a + d) = true ∧ p (a + 2 * d) = true) := by
    intro a d hd _ ⟨h1, h2, h3⟩
    apply h.2.2 a d hd
    intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · simpa using List.mem_of_elem_eq_true h1
    · simpa using List.mem_of_elem_eq_true h2
    · simpa using List.mem_of_elem_eq_true h3
  refine ⟨y1, y2, y3, ?_, sumR_indicator_eq_length h.1 h.2.1⟩
  exact
    { D_pos := by decide
      y2_symm := fun i j _ _ => by dsimp only [y2]; simp only [Bool.and_comm]
      y2_diag := fun i _ => by dsimp only [y1, y2]; simp only [Bool.and_self]
      y3_symm12 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_symm23 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_diag12 := fun i k _ _ => by dsimp only [y2, y3]; cases p i <;> cases p k <;> rfl
      lo1 := fun i _ => by dsimp only [y1]; cases p i <;> decide
      hi1 := fun i _ => by dsimp only [y1]; cases p i <;> decide
      atom111 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom110 := fun i j k _ _ _ => by dsimp only [y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom100 := fun i j k _ _ _ => by dsimp only [y1, y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom000 := fun i j k _ _ _ => by dsimp only [y1, y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      ap_zero := fun a d hd hlt => by
        dsimp only [y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      ap_edge := fun a d hd hlt => by
        dsimp only [y1]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      lift_1 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all
      lift_0 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all
      ap2_0 := fun a d u v hd hlt _ _ => by
        dsimp only [y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_1 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_2 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_3 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all }

theorem sa2Full_ge_half_le_16 {N : Nat} (h1 : 1 ≤ N) (h16 : N ≤ 16) :
    ∃ (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FeasibleFull N 1 y1 y2 y3 ∧ (N : Int) ≤ 2 * sumY1 N y1 := by
  obtain ⟨S, hadm, hsize⟩ := interval_r_attained (k := 3) (by decide) N
  obtain ⟨y1, y2, y3, hfeas, hsum⟩ := sa2Full_of_admissible hadm
  have hr := r3_table_0_to_44 N (by omega)
  have hge : N ≤ 2 * r 3 N := by
    rw [hr]
    have hcases :
        N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨
        N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨y1, y2, y3, hfeas, by omega⟩

/-! ### 2. Canonical Monomial Key Encoding (Base-64 Packed, `N ≤ 60`) -/

def code1 (i : Nat) : Nat := i

def code2 (i j : Nat) : Nat :=
  if i = j then i
  else if i < j then (i + 1) * 64 + j
  else (j + 1) * 64 + i

def code3 (i j k : Nat) : Nat :=
  let (a, b) := if i ≤ j then (i, j) else (j, i)
  let (b', c) := if b ≤ k then (b, k) else (k, b)
  let (a', b'') := if a ≤ b' then (a, b') else (b', a)
  if a' = b'' then code2 b'' c
  else if b'' = c then code2 a' b''
  else (a' + 1) * 4096 + b'' * 64 + c

/-- Decode a packed key `< 262144` back to `y1`, `y2`, or `y3`. -/
def evalCode (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) (code : Nat) : Int :=
  let hi := code / 4096
  if hi = 0 then
    let mid := code / 64
    if mid = 0 then y1 code
    else y2 (mid - 1) (code % 64)
  else
    y3 (hi - 1) ((code / 64) % 64) (code % 64)

/-- True iff `code` encodes a valid 3-AP triple `(a, b, c)` with `a < b < c < N` and `2b = a + c`. -/
def isAP3Code (N code : Nat) : Bool :=
  let hi := code / 4096
  if hi = 0 then false
  else
    let a := hi - 1
    let b := (code / 64) % 64
    let c := code % 64
    decide (a < b ∧ b < c ∧ c < N ∧ b - a = c - b)

/-- True iff `code` encodes a valid monomial on `[0, N)`. -/
def validCode (N code : Nat) : Bool :=
  let hi := code / 4096
  if hi = 0 then
    let mid := code / 64
    if mid = 0 then decide (code < N)
    else decide (mid - 1 < code % 64 ∧ code % 64 < N)
  else
    let a := hi - 1
    let b := (code / 64) % 64
    let c := code % 64
    decide (a < b ∧ b < c ∧ c < N)

theorem code1_lt {N i : Nat} (hN : N ≤ 60) (hi : i < N) : code1 i < 262144 := by
  unfold code1; omega

theorem code2_lt {N i j : Nat} (hN : N ≤ 60) (hi : i < N) (hj : j < N) : code2 i j < 262144 := by
  unfold code2; split <;> (try split) <;> omega

theorem code3_lt {N i j k : Nat} (hN : N ≤ 60) (hi : i < N) (hj : j < N) (hk : k < N) :
    code3 i j k < 262144 := by
  have hsorted : ∀ a b c, a < N → b < N → c < N →
      (if a = b then code2 b c else if b = c then code2 a b else (a + 1) * 4096 + b * 64 + c) < 262144 := by
    intro a b c ha hb hc
    by_cases h1 : a = b
    · subst h1; simp only [↓reduceIte]; exact code2_lt hN hb hc
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b = c
      · subst h2; simp only [↓reduceIte]; exact code2_lt hN ha hb
      · simp only [h2, ↓reduceIte]; omega
  unfold code3
  by_cases h1 : i ≤ j
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j ≤ k
    · simp only [h2, ↓reduceIte, show i ≤ j from h1]; exact hsorted i j k hi hj hk
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i ≤ k
      · simp only [h3, ↓reduceIte]; exact hsorted i k j hi hk hj
      · simp only [h3, ↓reduceIte]; exact hsorted k i j hk hi hj
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i ≤ k
    · simp only [h2, ↓reduceIte, show j ≤ i by omega]; exact hsorted j i k hj hi hk
    · simp only [h2, ↓reduceIte]
      by_cases h3 : j ≤ k
      · simp only [h3, ↓reduceIte]; exact hsorted j k i hj hk hi
      · simp only [h3, ↓reduceIte]; exact hsorted k j i hk hj hi

theorem evalCode_code1 {N : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (hN : N ≤ 60) {i : Nat} (hi : i < N) :
    evalCode y1 y2 y3 (code1 i) = y1 i := by
  unfold evalCode code1
  have h1 : i / 4096 = 0 := by omega
  have h2 : i / 64 = 0 := by omega
  simp [h1, h2]

theorem evalCode_code2 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60) {i j : Nat} (hi : i < N) (hj : j < N) :
    evalCode y1 y2 y3 (code2 i j) = y2 i j := by
  unfold code2
  by_cases heq : i = j
  · subst heq
    simp only [↓reduceIte]
    have h1 := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hi
    unfold code1 at h1
    rw [h1, h.y2_diag i hi]
  · simp only [heq, ↓reduceIte]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceIte, evalCode]
      have h1 : ((i + 1) * 64 + j) / 4096 = 0 := by omega
      have h2 : ((i + 1) * 64 + j) / 64 = i + 1 := by omega
      have h3 : ((i + 1) * 64 + j) % 64 = j := by omega
      simp [h1, h2, h3]
    · simp only [hlt, ↓reduceIte, evalCode]
      have h1 : ((j + 1) * 64 + i) / 4096 = 0 := by omega
      have h2 : ((j + 1) * 64 + i) / 64 = j + 1 := by omega
      have h3 : ((j + 1) * 64 + i) % 64 = i := by omega
      simp [h1, h2, h3, h.y2_symm j i hj hi]

private theorem y3_symm13 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    y3 i j k = y3 k j i := by
  rw [h.y3_symm12 i j k hi hj hk, h.y3_symm23 j i k hj hi hk, h.y3_symm12 j k i hj hk hi]

private theorem y3_diag23 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) {i j : Nat} (hi : i < N) (hj : j < N) :
    y3 i j j = y2 i j := by
  rw [y3_symm13 h hi hj hj, h.y3_diag12 j i hj hi, h.y2_symm j i hj hi]

theorem evalCode_code3 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    evalCode y1 y2 y3 (code3 i j k) = y3 i j k := by
  have hsorted : ∀ a b c, a < N → b < N → c < N → a ≤ b → b ≤ c →
      evalCode y1 y2 y3 (if a = b then code2 b c else if b = c then code2 a b else (a + 1) * 4096 + b * 64 + c) =
      y3 a b c := by
    intro a b c ha hb hc hab hbc
    by_cases h1 : a = b
    · subst h1; simp only [↓reduceIte]
      rw [evalCode_code2 h hN ha hc, h.y3_diag12 a c ha hc]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : b = c
      · subst h2; simp only [↓reduceIte]
        rw [evalCode_code2 h hN ha hb, y3_diag23 h ha hb]
      · simp only [h2, ↓reduceIte, evalCode]
        have e1 : ((a + 1) * 4096 + b * 64 + c) / 4096 = a + 1 := by omega
        have e2 : ((a + 1) * 4096 + b * 64 + c) / 64 % 64 = b := by omega
        have e3 : ((a + 1) * 4096 + b * 64 + c) % 64 = c := by omega
        simp [e1, e2, e3]
  unfold code3
  by_cases h1 : i ≤ j
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j ≤ k
    · simp only [h2, ↓reduceIte, show i ≤ j from h1]
      exact hsorted i j k hi hj hk h1 h2
    · simp only [h2, ↓reduceIte]
      by_cases h3 : i ≤ k
      · simp only [h3, ↓reduceIte]
        rw [hsorted i k j hi hk hj h3 (by omega), h.y3_symm23 i k j hi hk hj]
      · simp only [h3, ↓reduceIte]
        rw [hsorted k i j hk hi hj (by omega) h1, h.y3_symm12 k i j hk hi hj, h.y3_symm23 i k j hi hk hj]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i ≤ k
    · simp only [h2, ↓reduceIte, show j ≤ i by omega]
      rw [hsorted j i k hj hi hk (by omega) h2, h.y3_symm12 j i k hj hi hk]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : j ≤ k
      · simp only [h3, ↓reduceIte]
        rw [hsorted j k i hj hk hi h3 (by omega), h.y3_symm23 j k i hj hk hi, h.y3_symm12 j i k hj hi hk]
      · simp only [h3, ↓reduceIte]
        rw [hsorted k j i hk hj hi (by omega) (by omega), y3_symm13 h hk hj hi]

theorem evalCode_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) {code : Nat} (hv : validCode N code = true) :
    0 ≤ evalCode y1 y2 y3 code ∧ evalCode y1 y2 y3 code ≤ (D : Int) := by
  unfold validCode at hv
  unfold evalCode
  by_cases hhi : code / 4096 = 0
  · simp only [hhi, ↓reduceIte] at hv ⊢
    by_cases hmid : code / 64 = 0
    · simp only [hmid, ↓reduceIte, decide_eq_true_eq] at hv ⊢
      exact ⟨h.lo1 code hv, h.hi1 code hv⟩
    · simp only [hmid, ↓reduceIte, decide_eq_true_eq] at hv ⊢
      have ha : code / 64 - 1 < N := by omega
      have hb : code % 64 < N := hv.2
      have h0 := h.atom111 (code / 64 - 1) (code % 64) (code % 64) ha hb hb
      rw [y3_diag23 h ha hb] at h0
      have h1 := h.atom110 (code / 64 - 1) (code / 64 - 1) (code % 64) ha ha hb
      rw [h.y2_diag _ ha, h.y3_diag12 _ _ ha hb] at h1
      have h2 := h.hi1 (code / 64 - 1) ha
      omega
  · simp only [hhi, ↓reduceIte, decide_eq_true_eq] at hv ⊢
    have ha : code / 4096 - 1 < N := by omega
    have hb : code / 64 % 64 < N := by omega
    have hc : code % 64 < N := hv.2.2
    have h0 := h.atom111 _ _ _ ha hb hc
    have h1 := h.atom110 _ _ _ ha hb hc
    have h2 := h.atom110 (code / 4096 - 1) (code / 4096 - 1) (code / 64 % 64) ha ha hb
    rw [h.y2_diag _ ha, h.y3_diag12 _ _ ha hb] at h2
    have h3 := h.hi1 _ ha
    omega

theorem evalCode_ap3_zero {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) {code : Nat} (hap : isAP3Code N code = true) :
    evalCode y1 y2 y3 code = 0 := by
  unfold isAP3Code at hap
  unfold evalCode
  by_cases hhi : code / 4096 = 0
  · simp [hhi] at hap
  · simp only [hhi, ↓reduceIte, decide_eq_true_eq] at hap ⊢
    obtain ⟨hab, hbc, hcN, hdiff⟩ := hap
    generalize ha : code / 4096 - 1 = a at hab hdiff ⊢
    generalize hb : code / 64 % 64 = b at hab hbc hdiff ⊢
    generalize hc : code % 64 = c at hbc hcN hdiff ⊢
    have hd : 0 < b - a := by omega
    have eb : b = a + (b - a) := by omega
    have ec : c = a + 2 * (b - a) := by omega
    have hlt : a + 2 * (b - a) < N := by omega
    rw [eb, ec]
    exact h.ap_zero a (b - a) hd hlt

/-! ### 3. Depth-6 8-Way Radix Trie (`8^6 = 262,144`) -/

inductive OctTrie where
  | empty : OctTrie
  | leaf (v : Int) : OctTrie
  | node (c0 c1 c2 c3 c4 c5 c6 c7 : OctTrie) : OctTrie

def OctTrie.add : Nat → Nat → Int → OctTrie → OctTrie
  | 0, _, delta, .empty => .leaf delta
  | 0, _, delta, .leaf v => .leaf (v + delta)
  | 0, _, delta, .node .. => .leaf delta
  | d + 1, k, delta, t =>
    let digit := k % 8
    let rest := k / 8
    match t with
    | .empty =>
      match digit with
      | 0 => .node (add d rest delta .empty) .empty .empty .empty .empty .empty .empty .empty
      | 1 => .node .empty (add d rest delta .empty) .empty .empty .empty .empty .empty .empty
      | 2 => .node .empty .empty (add d rest delta .empty) .empty .empty .empty .empty .empty
      | 3 => .node .empty .empty .empty (add d rest delta .empty) .empty .empty .empty .empty
      | 4 => .node .empty .empty .empty .empty (add d rest delta .empty) .empty .empty .empty
      | 5 => .node .empty .empty .empty .empty .empty (add d rest delta .empty) .empty .empty
      | 6 => .node .empty .empty .empty .empty .empty .empty (add d rest delta .empty) .empty
      | _ => .node .empty .empty .empty .empty .empty .empty .empty (add d rest delta .empty)
    | .leaf _ =>
      match digit with
      | 0 => .node (add d rest delta .empty) .empty .empty .empty .empty .empty .empty .empty
      | 1 => .node .empty (add d rest delta .empty) .empty .empty .empty .empty .empty .empty
      | 2 => .node .empty .empty (add d rest delta .empty) .empty .empty .empty .empty .empty
      | 3 => .node .empty .empty .empty (add d rest delta .empty) .empty .empty .empty .empty
      | 4 => .node .empty .empty .empty .empty (add d rest delta .empty) .empty .empty .empty
      | 5 => .node .empty .empty .empty .empty .empty (add d rest delta .empty) .empty .empty
      | 6 => .node .empty .empty .empty .empty .empty .empty (add d rest delta .empty) .empty
      | _ => .node .empty .empty .empty .empty .empty .empty .empty (add d rest delta .empty)
    | .node c0 c1 c2 c3 c4 c5 c6 c7 =>
      match digit with
      | 0 => .node (add d rest delta c0) c1 c2 c3 c4 c5 c6 c7
      | 1 => .node c0 (add d rest delta c1) c2 c3 c4 c5 c6 c7
      | 2 => .node c0 c1 (add d rest delta c2) c3 c4 c5 c6 c7
      | 3 => .node c0 c1 c2 (add d rest delta c3) c4 c5 c6 c7
      | 4 => .node c0 c1 c2 c3 (add d rest delta c4) c5 c6 c7
      | 5 => .node c0 c1 c2 c3 c4 (add d rest delta c5) c6 c7
      | 6 => .node c0 c1 c2 c3 c4 c5 (add d rest delta c6) c7
      | _ => .node c0 c1 c2 c3 c4 c5 c6 (add d rest delta c7)

/-- Structural invariant: all leaves lie at depth `d`. -/
def OctTrie.WF : Nat → OctTrie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .node .. => False
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    WF d c0 ∧ WF d c1 ∧ WF d c2 ∧ WF d c3 ∧ WF d c4 ∧ WF d c5 ∧ WF d c6 ∧ WF d c7

/-- Evaluate `∑ (code, coeff) ∈ t, coeff * f(base + stride * code)`. -/
def OctTrie.eval (f : Nat → Int) : Nat → Nat → Nat → OctTrie → Int
  | _, _, _, .empty => 0
  | 0, base, _, .leaf v => v * f base
  | _ + 1, _, _, .leaf _ => 0
  | 0, _, _, .node .. => 0
  | d + 1, base, stride, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    eval f d base (stride * 8) c0 +
    eval f d (base + stride) (stride * 8) c1 +
    eval f d (base + 2 * stride) (stride * 8) c2 +
    eval f d (base + 3 * stride) (stride * 8) c3 +
    eval f d (base + 4 * stride) (stride * 8) c4 +
    eval f d (base + 5 * stride) (stride * 8) c5 +
    eval f d (base + 6 * stride) (stride * 8) c6 +
    eval f d (base + 7 * stride) (stride * 8) c7

theorem OctTrie.wf_empty (d : Nat) : WF d .empty := by
  cases d <;> trivial

theorem OctTrie.wf_add (d k : Nat) (delta : Int) {t : OctTrie} (hwf : WF d t) :
    WF d (add d k delta t) := by
  induction d generalizing k t with
  | zero =>
    cases t <;> simp [add, WF]
  | succ d ih =>
    cases t with
    | empty =>
      have h0 : WF d (add d (k / 8) delta .empty) := ih (k / 8) (wf_empty d)
      have he : WF d .empty := wf_empty d
      have hmod : k % 8 < 8 := Nat.mod_lt k (by decide)
      match hm : k % 8 with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [add, hm, WF, h0, he]
      | m + 8 => omega
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hwf
      have hmod : k % 8 < 8 := Nat.mod_lt k (by decide)
      match hm : k % 8 with
      | 0 => simp only [add, hm, WF]; exact ⟨ih _ w0, w1, w2, w3, w4, w5, w6, w7⟩
      | 1 => simp only [add, hm, WF]; exact ⟨w0, ih _ w1, w2, w3, w4, w5, w6, w7⟩
      | 2 => simp only [add, hm, WF]; exact ⟨w0, w1, ih _ w2, w3, w4, w5, w6, w7⟩
      | 3 => simp only [add, hm, WF]; exact ⟨w0, w1, w2, ih _ w3, w4, w5, w6, w7⟩
      | 4 => simp only [add, hm, WF]; exact ⟨w0, w1, w2, w3, ih _ w4, w5, w6, w7⟩
      | 5 => simp only [add, hm, WF]; exact ⟨w0, w1, w2, w3, w4, ih _ w5, w6, w7⟩
      | 6 => simp only [add, hm, WF]; exact ⟨w0, w1, w2, w3, w4, w5, ih _ w6, w7⟩
      | 7 => simp only [add, hm, WF]; exact ⟨w0, w1, w2, w3, w4, w5, w6, ih _ w7⟩
      | m + 8 => omega

theorem OctTrie.eval_add (f : Nat → Int) (d k base stride : Nat) (delta : Int)
    {t : OctTrie} (hwf : WF d t) (hk : k < 8 ^ d) :
    eval f d base stride (add d k delta t) = eval f d base stride t + delta * f (base + stride * k) := by
  induction d generalizing k base stride t with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases t with
    | empty => simp [add, eval]
    | leaf v =>
      simp only [add, eval, Nat.mul_zero, Nat.add_zero]
      rw [Int.add_mul]
    | node _ _ _ _ _ _ _ _ => exact False.elim hwf
  | succ d ih =>
    have hrest : k / 8 < 8 ^ d := by
      have : 8 ^ (d + 1) = 8 ^ d * 8 := Nat.pow_succ 8 d
      omega
    have hmod : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hksplit : base + stride * k = (base + (k % 8) * stride) + (stride * 8) * (k / 8) := by
      have hk1 : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
      have h1 : stride * (8 * (k / 8)) = (stride * 8) * (k / 8) := (Nat.mul_assoc stride 8 (k / 8)).symm
      have h2 : stride * (k % 8) = (k % 8) * stride := Nat.mul_comm stride (k % 8)
      calc base + stride * k
          = base + stride * (8 * (k / 8) + k % 8) := by rw [← hk1]
        _ = base + (stride * (8 * (k / 8)) + stride * (k % 8)) := by rw [Nat.mul_add]
        _ = base + ((stride * 8) * (k / 8) + (k % 8) * stride) := by rw [h1, h2]
        _ = (base + (k % 8) * stride) + (stride * 8) * (k / 8) := by omega
    cases t with
    | empty =>
      have he := wf_empty d
      match hm : k % 8 with
      | 0 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) base (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]; simp
      | 1 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]; simp
      | 2 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 2 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | 3 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 3 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | 4 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 4 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | 5 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 5 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | 6 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 6 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | 7 =>
        simp only [add, hm, eval, Int.add_zero, Int.zero_add]
        rw [ih (k / 8) (base + 7 * stride) (stride * 8) he hrest]
        simp only [eval, Int.zero_add]
        rw [hksplit, hm]
      | m + 8 => omega
    | leaf _ => exact False.elim hwf
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7⟩ := hwf
      match hm : k % 8 with
      | 0 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) base (stride * 8) w0 hrest, hksplit, hm]; simp; omega
      | 1 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + stride) (stride * 8) w1 hrest, hksplit, hm]; simp; omega
      | 2 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 2 * stride) (stride * 8) w2 hrest, hksplit, hm]; omega
      | 3 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 3 * stride) (stride * 8) w3 hrest, hksplit, hm]; omega
      | 4 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 4 * stride) (stride * 8) w4 hrest, hksplit, hm]; omega
      | 5 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 5 * stride) (stride * 8) w5 hrest, hksplit, hm]; omega
      | 6 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 6 * stride) (stride * 8) w6 hrest, hksplit, hm]; omega
      | 7 =>
        simp only [add, hm, eval]
        rw [ih (k / 8) (base + 7 * stride) (stride * 8) w7 hrest, hksplit, hm]; omega
      | m + 8 => omega

/-- Check that every non-3-AP leaf in `t` has a valid monomial code and sum positive residuals. -/
def OctTrie.slackCheck (N : Nat) : Nat → Nat → Nat → OctTrie → Option Int
  | _, _, _, .empty => some 0
  | 0, base, _, .leaf v =>
    if isAP3Code N base then some 0
    else if validCode N base then some (if 0 < v then v else 0)
    else none
  | _ + 1, _, _, .leaf _ => none
  | 0, _, _, .node .. => none
  | d + 1, base, stride, .node c0 c1 c2 c3 c4 c5 c6 c7 =>
    match slackCheck N d base (stride * 8) c0,
          slackCheck N d (base + stride) (stride * 8) c1,
          slackCheck N d (base + 2 * stride) (stride * 8) c2,
          slackCheck N d (base + 3 * stride) (stride * 8) c3,
          slackCheck N d (base + 4 * stride) (stride * 8) c4,
          slackCheck N d (base + 5 * stride) (stride * 8) c5,
          slackCheck N d (base + 6 * stride) (stride * 8) c6,
          slackCheck N d (base + 7 * stride) (stride * 8) c7 with
    | some s0, some s1, some s2, some s3, some s4, some s5, some s6, some s7 =>
      some (s0 + s1 + s2 + s3 + s4 + s5 + s6 + s7)
    | _, _, _, _, _, _, _, _ => none

theorem OctTrie.eval_le_slack {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FeasibleFull N D y1 y2 y3)
    (d base stride : Nat) (t : OctTrie) (s : Int)
    (hs : slackCheck N d base stride t = some s) :
    eval (evalCode y1 y2 y3) d base stride t ≤ s * (D : Int) := by
  induction d generalizing base stride t s with
  | zero =>
    cases t with
    | empty =>
      simp only [slackCheck, Option.some.injEq] at hs
      subst hs; simp [eval]
    | leaf v =>
      simp only [slackCheck] at hs
      by_cases hap : isAP3Code N base = true
      · simp only [hap, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        simp only [eval, evalCode_ap3_zero h hap, Int.mul_zero, Int.zero_mul, Int.le_refl]
      · simp only [hap, Bool.false_eq_true, ↓reduceIte] at hs
        by_cases hv : validCode N base = true
        · simp only [hv, ↓reduceIte, Option.some.injEq] at hs
          subst hs
          simp only [eval]
          obtain ⟨hlo, hhi⟩ := evalCode_bounds h hv
          by_cases hpos : 0 < v
          · simp only [hpos, ↓reduceIte]
            exact Int.mul_le_mul_of_nonneg_left hhi (by omega)
          · simp only [hpos, ↓reduceIte, Int.zero_mul]
            have hneg : 0 ≤ -v := by omega
            have hm := Int.mul_nonneg hneg hlo
            have : (-v) * evalCode y1 y2 y3 base = -(v * evalCode y1 y2 y3 base) := Int.neg_mul v _
            omega
        · simp [hv] at hs
    | node _ _ _ _ _ _ _ _ => simp [slackCheck] at hs
  | succ d ih =>
    cases t with
    | empty =>
      simp only [slackCheck, Option.some.injEq] at hs
      subst hs; simp [eval]
    | leaf _ => simp [slackCheck] at hs
    | node c0 c1 c2 c3 c4 c5 c6 c7 =>
      simp only [slackCheck] at hs
      split at hs
      · rename_i s0 s1 s2 s3 s4 s5 s6 s7 h0 h1 h2 h3 h4 h5 h6 h7
        simp only [Option.some.injEq] at hs
        subst hs
        have b0 := ih base (stride * 8) c0 s0 h0
        have b1 := ih (base + stride) (stride * 8) c1 s1 h1
        have b2 := ih (base + 2 * stride) (stride * 8) c2 s2 h2
        have b3 := ih (base + 3 * stride) (stride * 8) c3 s3 h3
        have b4 := ih (base + 4 * stride) (stride * 8) c4 s4 h4
        have b5 := ih (base + 5 * stride) (stride * 8) c5 s5 h5
        have b6 := ih (base + 6 * stride) (stride * 8) c6 s6 h6
        have b7 := ih (base + 7 * stride) (stride * 8) c7 s7 h7
        simp only [eval, Int.add_mul]
        omega
      · simp at hs

/-! ### 4. Dual Terms & Polynomial Expansion into the Radix Trie -/

inductive SA2Term where
  | atom (a b c mask w : Nat) : SA2Term
  | ap0 (a b c w : Nat) : SA2Term
  | ap2 (a b c u v fkind w : Nat) : SA2Term

def add6 (k : Nat) (delta : Int) (t : OctTrie) : OctTrie :=
  OctTrie.add 6 k delta t

/-- Insert initial `+denom * y1 i` for all `i < N`. -/
def initTrie (denom : Nat) : Nat → OctTrie
  | 0 => .empty
  | n + 1 => add6 (code1 n) (denom : Int) (initTrie denom n)

theorem wf_initTrie (denom n : Nat) : OctTrie.WF 6 (initTrie denom n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact OctTrie.wf_add 6 _ _ ih

theorem eval_initTrie {N : Nat} (hN : N ≤ 60) (denom : Nat) (y1 : Nat → Int)
    (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int) :
    ∀ n, n ≤ N →
      OctTrie.eval (evalCode y1 y2 y3) 6 0 1 (initTrie denom n) = (denom : Int) * sumY1 n y1 := by
  intro n hn
  induction n with
  | zero => simp [initTrie, OctTrie.eval, sumY1, sumR]
  | succ n ih =>
    simp only [initTrie, add6, sumY1, sumR]
    rw [OctTrie.eval_add _ 6 (code1 n) 0 1 (denom : Int) (wf_initTrie denom n)
      (by have := code1_lt hN (by omega : n < N); omega)]
    rw [ih (by omega)]
    have hc : 0 + 1 * code1 n = code1 n := by omega
    rw [hc, evalCode_code1 hN (by omega : n < N), sumY1, Int.mul_add]

/-- Check syntactic validity of a term on `[0, N)`. -/
def SA2Term.valid (N : Nat) : SA2Term → Bool
  | .atom a b c mask w => decide (a < b ∧ b < c ∧ c < N ∧ mask < 8 ∧ 0 < w)
  | .ap0 a b c w => decide (a < b ∧ b < c ∧ c < N ∧ b - a = c - b ∧ 0 < w)
  | .ap2 a b c u v fkind w =>
    decide (a < b ∧ b < c ∧ c < N ∧ b - a = c - b ∧ u < v ∧ v < N ∧ fkind < 4 ∧ 0 < w)

/-- Constant-term (`D`) coefficient of `w * poly(y) ≥ 0`. -/
def SA2Term.rhsContrib : SA2Term → Int
  | .atom _ _ _ 0 w => (w : Int)
  | .atom _ _ _ _ _ => 0
  | .ap0 _ _ _ w => 2 * (w : Int)
  | .ap2 _ _ _ _ _ 3 w => 2 * (w : Int)
  | .ap2 _ _ _ _ _ _ _ => 0

/-- Insert a list of `(code, delta)` updates into the depth-6 8-way trie. -/
def addList : List (Nat × Int) → OctTrie → OctTrie
  | [], t => t
  | (k, d) :: rest, t => addList rest (add6 k d t)

/-- Linear evaluation of a `(code, delta)` list. -/
def evalList (f : Nat → Int) : List (Nat × Int) → Int
  | [] => 0
  | (k, d) :: rest => d * f k + evalList f rest

private theorem wf_add6 (k : Nat) (d : Int) {t : OctTrie} (h : OctTrie.WF 6 t) :
    OctTrie.WF 6 (add6 k d t) :=
  OctTrie.wf_add 6 k d h

theorem wf_addList (entries : List (Nat × Int)) {t : OctTrie} (hwf : OctTrie.WF 6 t) :
    OctTrie.WF 6 (addList entries t) := by
  induction entries generalizing t with
  | nil => exact hwf
  | cons p rest ih => exact ih (wf_add6 p.1 p.2 hwf)

private theorem eval_add6 {f : Nat → Int} {k : Nat} (delta : Int) {t : OctTrie}
    (hwf : OctTrie.WF 6 t) (hk : k < 262144) :
    OctTrie.eval f 6 0 1 (add6 k delta t) = OctTrie.eval f 6 0 1 t + delta * f k := by
  have h := OctTrie.eval_add f 6 k 0 1 delta hwf (by omega)
  simpa [add6] using h

theorem eval_addList (f : Nat → Int) (entries : List (Nat × Int)) {t : OctTrie}
    (hwf : OctTrie.WF 6 t) (hlt : ∀ p ∈ entries, p.1 < 262144) :
    OctTrie.eval f 6 0 1 (addList entries t) = OctTrie.eval f 6 0 1 t + evalList f entries := by
  induction entries generalizing t with
  | nil => simp [addList, evalList]
  | cons p rest ih =>
    rcases p with ⟨k, d⟩
    simp only [addList, evalList]
    have hk : k < 262144 := hlt (k, d) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.1 < 262144 := fun q hq => hlt q (List.mem_cons_of_mem _ hq)
    rw [ih (wf_add6 k d hwf) hrest, eval_add6 d hwf hk]
    omega

/-- Non-constant monomial updates `(code, delta)` for `+w * poly(y)`. -/
def SA2Term.entries : SA2Term → List (Nat × Int)
  | .atom a b c 0 w =>
    let wi : Int := w
    [(code1 a, -wi), (code1 b, -wi), (code1 c, -wi),
     (code2 a b, wi), (code2 a c, wi), (code2 b c, wi), (code3 a b c, -wi)]
  | .atom a b c 1 w =>
    let wi : Int := w
    [(code1 a, wi), (code2 a b, -wi), (code2 a c, -wi), (code3 a b c, wi)]
  | .atom a b c 2 w =>
    let wi : Int := w
    [(code1 b, wi), (code2 a b, -wi), (code2 b c, -wi), (code3 a b c, wi)]
  | .atom a b c 3 w =>
    let wi : Int := w
    [(code2 a b, wi), (code3 a b c, -wi)]
  | .atom a b c 4 w =>
    let wi : Int := w
    [(code1 c, wi), (code2 a c, -wi), (code2 b c, -wi), (code3 a b c, wi)]
  | .atom a b c 5 w =>
    let wi : Int := w
    [(code2 a c, wi), (code3 a b c, -wi)]
  | .atom a b c 6 w =>
    let wi : Int := w
    [(code2 b c, wi), (code3 a b c, -wi)]
  | .atom a b c _ w =>
    [(code3 a b c, (w : Int))]
  | .ap0 a b c w =>
    let wi : Int := w
    [(code1 a, -wi), (code1 b, -wi), (code1 c, -wi)]
  | .ap2 a b c u v 0 w =>
    let wi : Int := w
    [(code2 u v, 2 * wi), (code3 a u v, -wi), (code3 b u v, -wi), (code3 c u v, -wi)]
  | .ap2 a b c u v 1 w =>
    let wi : Int := w
    [(code1 u, 2 * wi), (code2 u v, -2 * wi),
     (code2 a u, -wi), (code3 a u v, wi),
     (code2 b u, -wi), (code3 b u v, wi),
     (code2 c u, -wi), (code3 c u v, wi)]
  | .ap2 a b c u v 2 w =>
    let wi : Int := w
    [(code1 v, 2 * wi), (code2 u v, -2 * wi),
     (code2 a v, -wi), (code3 a u v, wi),
     (code2 b v, -wi), (code3 b u v, wi),
     (code2 c v, -wi), (code3 c u v, wi)]
  | .ap2 a b c u v _ w =>
    let wi : Int := w
    [(code1 u, -2 * wi), (code1 v, -2 * wi), (code2 u v, 2 * wi),
     (code1 a, -wi), (code2 a u, wi), (code2 a v, wi), (code3 a u v, -wi),
     (code1 b, -wi), (code2 b u, wi), (code2 b v, wi), (code3 b u v, -wi),
     (code1 c, -wi), (code2 c u, wi), (code2 c v, wi), (code3 c u v, -wi)]

/-- Add all non-constant monomials of `+w * poly(y)` into the radix trie. -/
def SA2Term.addToTrie (t : OctTrie) (term : SA2Term) : OctTrie :=
  addList term.entries t

theorem SA2Term.wf_addToTrie (term : SA2Term) {t : OctTrie} (hwf : OctTrie.WF 6 t) :
    OctTrie.WF 6 (term.addToTrie t) :=
  wf_addList term.entries hwf

/-- Core term soundness: adding any valid term increases `eval + rhs * D` by a nonnegative amount! -/
theorem SA2Term.eval_addToTrie_ge {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60)
    (term : SA2Term) (hv : term.valid N = true) {t : OctTrie} (hwf : OctTrie.WF 6 t) :
    OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t ≤
      OctTrie.eval (evalCode y1 y2 y3) 6 0 1 (term.addToTrie t) + term.rhsContrib * (D : Int) := by
  have wmul_nonneg : ∀ (w : Nat) (x : Int), 0 ≤ x → 0 ≤ (w : Int) * x :=
    fun w x hx => Int.mul_nonneg (by omega) hx
  unfold addToTrie
  cases term with
  | atom a b c mask w =>
    simp only [valid, decide_eq_true_eq] at hv
    obtain ⟨hab, hbc, hcN, hmask, _⟩ := hv
    have ha : a < N := by omega
    have hb : b < N := by omega
    have hc : c < N := hcN
    have c1a := code1_lt hN ha; have c1b := code1_lt hN hb; have c1c := code1_lt hN hc
    have c2ab := code2_lt hN ha hb; have c2ac := code2_lt hN ha hc; have c2bc := code2_lt hN hb hc
    have c3 := code3_lt hN ha hb hc
    have e1a := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN ha
    have e1b := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hb
    have e1c := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hc
    have e2ab := evalCode_code2 h hN ha hb
    have e2ac := evalCode_code2 h hN ha hc
    have e2bc := evalCode_code2 h hN hb hc
    have e3 := evalCode_code3 h hN ha hb hc
    match mask with
    | 0 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1a, c1b, c1c, c2ab, c2ac, c2bc, c3⟩)]
      simp only [entries, evalList, rhsContrib, e1a, e1b, e1c, e2ab, e2ac, e2bc, e3, Int.neg_mul]
      have ha0 := wmul_nonneg w _ (h.atom000 a b c ha hb hc)
      simp only [Int.mul_sub, Int.mul_add] at ha0; omega
    | 1 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1a, c2ab, c2ac, c3⟩)]
      simp only [entries, evalList, rhsContrib, e1a, e2ab, e2ac, e3, Int.neg_mul]
      have ha1 := wmul_nonneg w _ (h.atom100 a b c ha hb hc)
      simp only [Int.mul_sub, Int.mul_add] at ha1; omega
    | 2 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1b, c2ab, c2bc, c3⟩)]
      simp only [entries, evalList, rhsContrib, e1b, e2ab, e2bc, e3, Int.neg_mul]
      have ha2 := h.atom100 b a c hb ha hc
      rw [h.y2_symm b a hb ha, h.y3_symm12 b a c hb ha hc] at ha2
      have hm := wmul_nonneg w _ ha2
      simp only [Int.mul_sub, Int.mul_add] at hm; omega
    | 3 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c2ab, c3⟩)]
      simp only [entries, evalList, rhsContrib, e2ab, e3, Int.neg_mul]
      have hm := wmul_nonneg w _ (h.atom110 a b c ha hb hc)
      simp only [Int.mul_sub] at hm; omega
    | 4 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1c, c2ac, c2bc, c3⟩)]
      simp only [entries, evalList, rhsContrib, e1c, e2ac, e2bc, e3, Int.neg_mul]
      have ha4 := h.atom100 c a b hc ha hb
      rw [h.y2_symm c a hc ha, h.y2_symm c b hc hb,
          h.y3_symm12 c a b hc ha hb, h.y3_symm23 a c b ha hc hb] at ha4
      have hm := wmul_nonneg w _ ha4
      simp only [Int.mul_sub, Int.mul_add] at hm; omega
    | 5 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c2ac, c3⟩)]
      simp only [entries, evalList, rhsContrib, e2ac, e3, Int.neg_mul]
      have ha5 := h.atom110 a c b ha hc hb
      rw [h.y3_symm23 a c b ha hc hb] at ha5
      have hm := wmul_nonneg w _ ha5
      simp only [Int.mul_sub] at hm; omega
    | 6 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c2bc, c3⟩)]
      simp only [entries, evalList, rhsContrib, e2bc, e3, Int.neg_mul]
      have ha6 := h.atom110 b c a hb hc ha
      rw [h.y3_symm23 b c a hb hc ha, h.y3_symm12 b a c hb ha hc] at ha6
      have hm := wmul_nonneg w _ ha6
      simp only [Int.mul_sub] at hm; omega
    | 7 =>
      rw [eval_addList _ _ hwf (by simp [entries]; exact c3)]
      simp only [entries, evalList, rhsContrib, e3]
      have hm := wmul_nonneg w _ (h.atom111 a b c ha hb hc)
      omega
    | _ + 8 => omega
  | ap0 a b c w =>
    simp only [valid, decide_eq_true_eq] at hv
    obtain ⟨hab, hbc, hcN, hdiff, _⟩ := hv
    have ha : a < N := by omega
    have hb : b < N := by omega
    have hc : c < N := hcN
    have c1a := code1_lt hN ha; have c1b := code1_lt hN hb; have c1c := code1_lt hN hc
    have e1a := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN ha
    have e1b := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hb
    have e1c := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hc
    rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1a, c1b, c1c⟩)]
    simp only [entries, evalList, rhsContrib, e1a, e1b, e1c, Int.neg_mul]
    have hed := h.ap_edge a (b - a) (by omega) (by omega)
    have eb : a + (b - a) = b := by omega
    have ec : a + 2 * (b - a) = c := by omega
    rw [eb, ec] at hed
    have hm := wmul_nonneg w (2 * (D : Int) - y1 a - y1 b - y1 c) (by omega)
    simp only [Int.mul_sub] at hm
    have e2 : (w : Int) * (2 * (D : Int)) = 2 * (w : Int) * (D : Int) := by ac_rfl
    rw [e2] at hm; omega
  | ap2 a b c u v fkind w =>
    simp only [valid, decide_eq_true_eq] at hv
    obtain ⟨hab, hbc, hcN, hdiff, huv, hvN, hfk, _⟩ := hv
    have ha : a < N := by omega
    have hb : b < N := by omega
    have hc : c < N := hcN
    have hu : u < N := by omega
    have hv_lt : v < N := hvN
    have eb : a + (b - a) = b := by omega
    have ec : a + 2 * (b - a) = c := by omega
    have c1u := code1_lt hN hu; have c1v := code1_lt hN hv_lt
    have c1a := code1_lt hN ha; have c1b := code1_lt hN hb; have c1c := code1_lt hN hc
    have c2uv := code2_lt hN hu hv_lt
    have c2au := code2_lt hN ha hu; have c2bu := code2_lt hN hb hu; have c2cu := code2_lt hN hc hu
    have c2av := code2_lt hN ha hv_lt; have c2bv := code2_lt hN hb hv_lt; have c2cv := code2_lt hN hc hv_lt
    have c3a := code3_lt hN ha hu hv_lt; have c3b := code3_lt hN hb hu hv_lt; have c3c := code3_lt hN hc hu hv_lt
    have e1u := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hu
    have e1v := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hv_lt
    have e1a := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN ha
    have e1b := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hb
    have e1c := evalCode_code1 (y1 := y1) (y2 := y2) (y3 := y3) hN hc
    have e2uv := evalCode_code2 h hN hu hv_lt
    have e2au := evalCode_code2 h hN ha hu; have e2bu := evalCode_code2 h hN hb hu; have e2cu := evalCode_code2 h hN hc hu
    have e2av := evalCode_code2 h hN ha hv_lt; have e2bv := evalCode_code2 h hN hb hv_lt; have e2cv := evalCode_code2 h hN hc hv_lt
    have e3a := evalCode_code3 h hN ha hu hv_lt; have e3b := evalCode_code3 h hN hb hu hv_lt; have e3c := evalCode_code3 h hN hc hu hv_lt
    match fkind with
    | 0 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c2uv, c3a, c3b, c3c⟩)]
      simp only [entries, evalList, rhsContrib, e2uv, e3a, e3b, e3c, Int.neg_mul]
      have hp := h.ap2_0 a (b - a) u v (by omega) (by omega) hu hv_lt
      rw [eb, ec] at hp
      have hm := wmul_nonneg w _ hp
      simp only [Int.mul_sub] at hm
      have e2 : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
      rw [e2] at hm; omega
    | 1 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1u, c2uv, c2au, c3a, c2bu, c3b, c2cu, c3c⟩)]
      simp only [entries, evalList, rhsContrib, e1u, e2uv, e2au, e2bu, e2cu, e3a, e3b, e3c, Int.neg_mul]
      have hp := h.ap2_1 a (b - a) u v (by omega) (by omega) hu hv_lt
      rw [eb, ec] at hp
      have hm := wmul_nonneg w _ hp
      simp only [Int.mul_sub] at hm
      have e2a : (w : Int) * (2 * y1 u) = 2 * (w : Int) * y1 u := by ac_rfl
      have e2b : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
      rw [e2a, e2b] at hm; omega
    | 2 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1v, c2uv, c2av, c3a, c2bv, c3b, c2cv, c3c⟩)]
      simp only [entries, evalList, rhsContrib, e1v, e2uv, e2av, e2bv, e2cv, e3a, e3b, e3c, Int.neg_mul]
      have hp := h.ap2_2 a (b - a) u v (by omega) (by omega) hu hv_lt
      rw [eb, ec] at hp
      have hm := wmul_nonneg w _ hp
      simp only [Int.mul_sub] at hm
      have e2a : (w : Int) * (2 * y1 v) = 2 * (w : Int) * y1 v := by ac_rfl
      have e2b : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
      rw [e2a, e2b] at hm; omega
    | 3 =>
      rw [eval_addList _ _ hwf (by simp [entries]; refine ⟨c1u, c1v, c2uv, c1a, c2au, c2av, c3a, c1b, c2bu, c2bv, c3b, c1c, c2cu, c2cv, c3c⟩)]
      simp only [entries, evalList, rhsContrib, e1u, e1v, e2uv, e1a, e1b, e1c, e2au, e2bu, e2cu, e2av, e2bv, e2cv, e3a, e3b, e3c, Int.neg_mul]
      have hp := h.ap2_3 a (b - a) u v (by omega) (by omega) hu hv_lt
      rw [eb, ec] at hp
      have hm := wmul_nonneg w _ hp
      simp only [Int.mul_sub, Int.mul_add] at hm
      have e2d : (w : Int) * (2 * (D : Int)) = 2 * (w : Int) * (D : Int) := by ac_rfl
      have e2u : (w : Int) * (2 * y1 u) = 2 * (w : Int) * y1 u := by ac_rfl
      have e2v : (w : Int) * (2 * y1 v) = 2 * (w : Int) * y1 v := by ac_rfl
      have e2uv' : (w : Int) * (2 * y2 u v) = 2 * (w : Int) * y2 u v := by ac_rfl
      rw [e2d, e2u, e2v, e2uv'] at hm; omega
    | _ + 4 => omega

/-! ### 5. Full Dual Certificate Accumulator & Master Kernel Soundness Theorem -/

def accumTerms (N : Nat) : List SA2Term → OctTrie → Int → Option (OctTrie × Int)
  | [], t, rhs => some (t, rhs)
  | term :: rest, t, rhs =>
    if term.valid N then
      accumTerms N rest (term.addToTrie t) (rhs + term.rhsContrib)
    else
      none

theorem accumTerms_sound {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60) :
    ∀ (terms : List SA2Term) (t t' : OctTrie) (rhs rhs' : Int),
      OctTrie.WF 6 t →
      accumTerms N terms t rhs = some (t', rhs') →
      OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t + rhs * (D : Int) ≤
        OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t' + rhs' * (D : Int) := by
  intro terms
  induction terms with
  | nil =>
    intro t t' rhs rhs' _ hacc
    simp only [accumTerms, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact Int.le_refl _
  | cons term rest ih =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTerms] at hacc
    by_cases hv : term.valid N = true
    · simp only [hv, ↓reduceIte] at hacc
      have hstep := term.eval_addToTrie_ge h hN hv hwf
      have htail := ih (term.addToTrie t) t' (rhs + term.rhsContrib) rhs'
        (term.wf_addToTrie hwf) hacc
      rw [Int.add_mul] at htail
      omega
    · simp [hv] at hacc

/-- Decidable kernel certificate check: verifies every term, accumulates into the 8-way
    radix trie, absorbs nonnegative column residuals, and checks `rhs + slack ≤ upperNum`. -/
def checkSA2Cert (N denom upperNum : Nat) (terms : List SA2Term) : Bool :=
  match accumTerms N terms (initTrie denom N) 0 with
  | none => false
  | some (t, rhs) =>
    match OctTrie.slackCheck N 6 0 1 t with
    | none => false
    | some slack => decide (rhs + slack ≤ (upperNum : Int))

/-- **Master Unconditional Kernel Soundness Theorem for Round-2 Sherali-Adams (`U_full`)**:
    Any certificate accepted by `checkSA2Cert N denom upperNum terms = true` proves
    `denom * ∑_{i<N} y1 i ≤ upperNum * D` for EVERY feasible `SA2FeasibleFull N D y1 y2 y3`. -/
theorem sa2Full_of_cert {N denom upperNum : Nat} {terms : List SA2Term}
    (hN : N ≤ 60) (hcheck : checkSA2Cert N denom upperNum terms = true) :
    ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FeasibleFull N D y1 y2 y3 →
      (denom : Int) * sumY1 N y1 ≤ (upperNum : Int) * (D : Int) := by
  intro D y1 y2 y3 h
  unfold checkSA2Cert at hcheck
  cases hacc : accumTerms N terms (initTrie denom N) 0 with
  | none => simp [hacc] at hcheck
  | some p =>
    rcases p with ⟨t, rhs⟩
    simp only [hacc] at hcheck
    cases hsl : OctTrie.slackCheck N 6 0 1 t with
    | none => simp [hsl] at hcheck
    | some slack =>
      simp only [hsl, decide_eq_true_eq] at hcheck
      have hinit := eval_initTrie hN denom y1 y2 y3 N (Nat.le_refl N)
      have hsum := accumTerms_sound h hN terms (initTrie denom N) t 0 rhs (wf_initTrie denom N) hacc
      have hbound := OctTrie.eval_le_slack h 6 0 1 t slack hsl
      have hD_nn : (0 : Int) ≤ (D : Int) := by omega
      have hfin := Int.mul_le_mul_of_nonneg_right hcheck hD_nn
      rw [hinit, Int.zero_mul, Int.add_zero] at hsum
      rw [Int.add_mul] at hfin
      omega

/-- Balanced binary tree of dual terms (`O(log T)` kernel recursion depth for `leanchecker`!). -/
inductive TermTree where
  | empty : TermTree
  | leaf (term : SA2Term) : TermTree
  | node (l r : TermTree) : TermTree

def accumTree (N : Nat) : TermTree → OctTrie → Int → Option (OctTrie × Int)
  | .empty, t, rhs => some (t, rhs)
  | .leaf term, t, rhs =>
    if term.valid N then some (term.addToTrie t, rhs + term.rhsContrib) else none
  | .node l r, t, rhs =>
    match accumTree N l t rhs with
    | none => none
    | some (t1, rhs1) => accumTree N r t1 rhs1

theorem accumTree_wf (N : Nat) : ∀ (tr : TermTree) (t t' : OctTrie) (rhs rhs' : Int),
    OctTrie.WF 6 t → accumTree N tr t rhs = some (t', rhs') → OctTrie.WF 6 t' := by
  intro tr
  induction tr with
  | empty =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTree, Option.some.injEq, Prod.mk.injEq] at hacc
    exact hacc.1 ▸ hwf
  | leaf term =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTree] at hacc
    by_cases hv : term.valid N = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hacc
      exact hacc.1 ▸ term.wf_addToTrie hwf
    · simp [hv] at hacc
  | node l r ihl ihr =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTree] at hacc
    cases hl : accumTree N l t rhs with
    | none => simp [hl] at hacc
    | some p =>
      rcases p with ⟨t1, rhs1⟩
      simp only [hl] at hacc
      exact ihr t1 t' rhs1 rhs' (ihl t t1 rhs rhs1 hwf hl) hacc

theorem accumTree_sound {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60) :
    ∀ (tr : TermTree) (t t' : OctTrie) (rhs rhs' : Int),
      OctTrie.WF 6 t →
      accumTree N tr t rhs = some (t', rhs') →
      OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t + rhs * (D : Int) ≤
        OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t' + rhs' * (D : Int) := by
  intro tr
  induction tr with
  | empty =>
    intro t t' rhs rhs' _ hacc
    simp only [accumTree, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    exact Int.le_refl _
  | leaf term =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTree] at hacc
    by_cases hv : term.valid N = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hacc
      obtain ⟨rfl, rfl⟩ := hacc
      have hstep := term.eval_addToTrie_ge h hN hv hwf
      rw [Int.add_mul]; omega
    · simp [hv] at hacc
  | node l r ihl ihr =>
    intro t t' rhs rhs' hwf hacc
    simp only [accumTree] at hacc
    cases hl : accumTree N l t rhs with
    | none => simp [hl] at hacc
    | some p =>
      rcases p with ⟨t1, rhs1⟩
      simp only [hl] at hacc
      have h1 := ihl t t1 rhs rhs1 hwf hl
      have hwf1 := accumTree_wf N l t t1 rhs rhs1 hwf hl
      have h2 := ihr t1 t' rhs1 rhs' hwf1 hacc
      omega

def checkSA2Tree (N denom upperNum : Nat) (tr : TermTree) : Bool :=
  match accumTree N tr (initTrie denom N) 0 with
  | none => false
  | some (t, rhs) =>
    match OctTrie.slackCheck N 6 0 1 t with
    | none => false
    | some slack => decide (rhs + slack ≤ (upperNum : Int))

theorem sa2Full_of_tree {N denom upperNum : Nat} {tr : TermTree}
    (hN : N ≤ 60) (hcheck : checkSA2Tree N denom upperNum tr = true) :
    ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FeasibleFull N D y1 y2 y3 →
      (denom : Int) * sumY1 N y1 ≤ (upperNum : Int) * (D : Int) := by
  intro D y1 y2 y3 h
  unfold checkSA2Tree at hcheck
  cases hacc : accumTree N tr (initTrie denom N) 0 with
  | none => simp [hacc] at hcheck
  | some p =>
    rcases p with ⟨t, rhs⟩
    simp only [hacc] at hcheck
    cases hsl : OctTrie.slackCheck N 6 0 1 t with
    | none => simp [hsl] at hcheck
    | some slack =>
      simp only [hsl, decide_eq_true_eq] at hcheck
      have hinit := eval_initTrie hN denom y1 y2 y3 N (Nat.le_refl N)
      have hsum := accumTree_sound h hN tr (initTrie denom N) t 0 rhs (wf_initTrie denom N) hacc
      have hbound := OctTrie.eval_le_slack h 6 0 1 t slack hsl
      have hD_nn : (0 : Int) ≤ (D : Int) := by omega
      have hfin := Int.mul_le_mul_of_nonneg_right hcheck hD_nn
      rw [hinit, Int.zero_mul, Int.add_zero] at hsum
      rw [Int.add_mul] at hfin
      omega

/-- Pointwise sum of two well-formed depth-`d` octal tries (`O(log T)` lazy-kernel stack depth!). -/
def OctTrie.merge : OctTrie → OctTrie → OctTrie
  | .empty, b => b
  | a, .empty => a
  | .leaf v1, .leaf v2 => .leaf (v1 + v2)
  | .node a0 a1 a2 a3 a4 a5 a6 a7, .node b0 b1 b2 b3 b4 b5 b6 b7 =>
    .node (merge a0 b0) (merge a1 b1) (merge a2 b2) (merge a3 b3)
          (merge a4 b4) (merge a5 b5) (merge a6 b6) (merge a7 b7)
  | a, _ => a

theorem OctTrie.wf_merge (d : Nat) {a b : OctTrie} (ha : WF d a) (hb : WF d b) :
    WF d (merge a b) := by
  induction d generalizing a b with
  | zero =>
    cases a with
    | empty => simpa [merge] using hb
    | leaf v1 =>
      cases b with
      | empty => simpa [merge] using ha
      | leaf v2 => simp [merge, WF]
      | node _ _ _ _ _ _ _ _ => exact False.elim hb
    | node _ _ _ _ _ _ _ _ => exact False.elim ha
  | succ d ih =>
    cases a with
    | empty => simpa [merge] using hb
    | leaf _ => exact False.elim ha
    | node a0 a1 a2 a3 a4 a5 a6 a7 =>
      cases b with
      | empty => simpa [merge] using ha
      | leaf _ => exact False.elim hb
      | node b0 b1 b2 b3 b4 b5 b6 b7 =>
        obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
        obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
        exact ⟨ih ha0 hb0, ih ha1 hb1, ih ha2 hb2, ih ha3 hb3,
               ih ha4 hb4, ih ha5 hb5, ih ha6 hb6, ih ha7 hb7⟩

theorem OctTrie.eval_merge (f : Nat → Int) (d base stride : Nat) {a b : OctTrie}
    (ha : WF d a) (hb : WF d b) :
    eval f d base stride (merge a b) = eval f d base stride a + eval f d base stride b := by
  induction d generalizing base stride a b with
  | zero =>
    cases a with
    | empty => simp [merge, eval]
    | leaf v1 =>
      cases b with
      | empty => simp [merge, eval]
      | leaf v2 => simp only [merge, eval, Int.add_mul]
      | node _ _ _ _ _ _ _ _ => exact False.elim hb
    | node _ _ _ _ _ _ _ _ => exact False.elim ha
  | succ d ih =>
    cases a with
    | empty => simp [merge, eval]
    | leaf _ => exact False.elim ha
    | node a0 a1 a2 a3 a4 a5 a6 a7 =>
      cases b with
      | empty => simp [merge, eval]
      | leaf _ => exact False.elim hb
      | node b0 b1 b2 b3 b4 b5 b6 b7 =>
        obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := ha
        obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := hb
        simp only [merge, eval]
        rw [ih base (stride * 8) ha0 hb0,
            ih (base + stride) (stride * 8) ha1 hb1,
            ih (base + 2 * stride) (stride * 8) ha2 hb2,
            ih (base + 3 * stride) (stride * 8) ha3 hb3,
            ih (base + 4 * stride) (stride * 8) ha4 hb4,
            ih (base + 5 * stride) (stride * 8) ha5 hb5,
            ih (base + 6 * stride) (stride * 8) ha6 hb6,
            ih (base + 7 * stride) (stride * 8) ha7 hb7]
        omega

/-- Divide-and-conquer tree builder: merges left and right sub-tries in `O(log T)` kernel stack depth! -/
def buildTree (N : Nat) : TermTree → Option (OctTrie × Int)
  | .empty => some (.empty, 0)
  | .leaf term =>
    if term.valid N then some (term.addToTrie .empty, term.rhsContrib) else none
  | .node l r =>
    match buildTree N l, buildTree N r with
    | some (tl, rl), some (tr, rr) => some (OctTrie.merge tl tr, rl + rr)
    | _, _ => none

theorem buildTree_wf (N : Nat) : ∀ (tr : TermTree) (t : OctTrie) (rhs : Int),
    buildTree N tr = some (t, rhs) → OctTrie.WF 6 t := by
  intro tr
  induction tr with
  | empty =>
    intro t rhs h
    simp only [buildTree, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ OctTrie.wf_empty 6
  | leaf term =>
    intro t rhs h
    simp only [buildTree] at h
    by_cases hv : term.valid N = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ term.wf_addToTrie (OctTrie.wf_empty 6)
    · simp [hv] at h
  | node l r ihl ihr =>
    intro t rhs h
    simp only [buildTree] at h
    cases hl : buildTree N l with
    | none => simp [hl] at h
    | some pl =>
      rcases pl with ⟨tl, rl⟩
      cases hr : buildTree N r with
      | none => simp [hl, hr] at h
      | some pr =>
        rcases pr with ⟨tr', rr⟩
        simp only [hl, hr, Option.some.injEq, Prod.mk.injEq] at h
        exact h.1 ▸ OctTrie.wf_merge 6 (ihl tl rl hl) (ihr tr' rr hr)

theorem buildTree_nonneg {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FeasibleFull N D y1 y2 y3) (hN : N ≤ 60) :
    ∀ (tr : TermTree) (t : OctTrie) (rhs : Int),
      buildTree N tr = some (t, rhs) →
      0 ≤ OctTrie.eval (evalCode y1 y2 y3) 6 0 1 t + rhs * (D : Int) := by
  intro tr
  induction tr with
  | empty =>
    intro t rhs hb
    simp only [buildTree, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp [OctTrie.eval]
  | leaf term =>
    intro t rhs hb
    simp only [buildTree] at hb
    by_cases hv : term.valid N = true
    · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hstep := term.eval_addToTrie_ge h hN hv (OctTrie.wf_empty 6)
      simp only [OctTrie.eval] at hstep
      exact hstep
    · simp [hv] at hb
  | node l r ihl ihr =>
    intro t rhs hb
    simp only [buildTree] at hb
    cases hl : buildTree N l with
    | none => simp [hl] at hb
    | some pl =>
      rcases pl with ⟨tl, rl⟩
      cases hr : buildTree N r with
      | none => simp [hl, hr] at hb
      | some pr =>
        rcases pr with ⟨tr', rr⟩
        simp only [hl, hr, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have h1 := ihl tl rl hl
        have h2 := ihr tr' rr hr
        have hwf1 := buildTree_wf N l tl rl hl
        have hwf2 := buildTree_wf N r tr' rr hr
        rw [OctTrie.eval_merge _ 6 0 1 hwf1 hwf2, Int.add_mul]
        omega

def checkSA2Merge (N denom upperNum : Nat) (tr : TermTree) : Bool :=
  match buildTree N tr with
  | none => false
  | some (t, rhs) =>
    match OctTrie.slackCheck N 6 0 1 (OctTrie.merge (initTrie denom N) t) with
    | none => false
    | some slack => decide (rhs + slack ≤ (upperNum : Int))

theorem sa2Full_of_merge {N denom upperNum : Nat} {tr : TermTree}
    (hN : N ≤ 60) (hcheck : checkSA2Merge N denom upperNum tr = true) :
    ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FeasibleFull N D y1 y2 y3 →
      (denom : Int) * sumY1 N y1 ≤ (upperNum : Int) * (D : Int) := by
  intro D y1 y2 y3 h
  unfold checkSA2Merge at hcheck
  cases hb : buildTree N tr with
  | none => simp [hb] at hcheck
  | some p =>
    rcases p with ⟨t, rhs⟩
    simp only [hb] at hcheck
    cases hsl : OctTrie.slackCheck N 6 0 1 (OctTrie.merge (initTrie denom N) t) with
    | none => simp [hsl] at hcheck
    | some slack =>
      simp only [hsl, decide_eq_true_eq] at hcheck
      have hinit := eval_initTrie hN denom y1 y2 y3 N (Nat.le_refl N)
      have hnn := buildTree_nonneg h hN tr t rhs hb
      have hwf_t := buildTree_wf N tr t rhs hb
      have hbound := OctTrie.eval_le_slack h 6 0 1 (OctTrie.merge (initTrie denom N) t) slack hsl
      rw [OctTrie.eval_merge _ 6 0 1 (wf_initTrie denom N) hwf_t, hinit] at hbound
      have hD_nn : (0 : Int) ≤ (D : Int) := by omega
      have hfin := Int.mul_le_mul_of_nonneg_right hcheck hD_nn
      rw [Int.add_mul] at hfin
      omega

/-- Scaled `SA2FullUpper N C` predicate (at scale `Q27 = 270_000_000`, matching `SA2DualSoundness`). -/
def SA2FullUpper (N : Nat) (C : Int) : Prop :=
  ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
    SA2FeasibleFull N D y1 y2 y3 → Q27 * sumY1 N y1 ≤ C * (D : Int)

theorem sa2FullUpper_of_scaled {N denom upperNum : Nat} {C : Int}
    (hbound : ∀ D y1 y2 y3, SA2FeasibleFull N D y1 y2 y3 →
      (denom : Int) * sumY1 N y1 ≤ (upperNum : Int) * (D : Int))
    (hd : 0 < denom)
    (hcmp : Q27 * (upperNum : Int) ≤ C * (denom : Int)) :
    SA2FullUpper N C := by
  intro D y1 y2 y3 h
  have hb := hbound D y1 y2 y3 h
  have h1 := Int.mul_le_mul_of_nonneg_left hb (show (0 : Int) ≤ Q27 by decide)
  have h2 := Int.mul_le_mul_of_nonneg_right hcmp (show (0 : Int) ≤ (D : Int) by omega)
  have e1 : Q27 * ((denom : Int) * sumY1 N y1) = (denom : Int) * (Q27 * sumY1 N y1) := by ac_rfl
  have e2 : Q27 * ((upperNum : Int) * (D : Int)) = Q27 * (upperNum : Int) * (D : Int) := by ac_rfl
  have e3 : C * (denom : Int) * (D : Int) = (denom : Int) * (C * (D : Int)) := by ac_rfl
  rw [e1, e2] at h1
  rw [e3] at h2
  have h3 := Int.le_trans h1 h2
  have hd_pos : (0 : Int) < (denom : Int) := by omega
  exact Int.le_of_mul_le_mul_left h3 hd_pos

theorem sa2FullUpper_add {a b : Nat} {Ca Cb : Int}
    (ha : SA2FullUpper a Ca) (hb : SA2FullUpper b Cb) :
    SA2FullUpper (a + b) (Ca + Cb) := by
  intro D y1 y2 y3 h
  have hL := ha D y1 y2 y3 h.restrictLeft
  have hR := hb D _ _ _ h.restrictRight
  have hsp : sumY1 (a + b) y1 = sumY1 a y1 + sumY1 b (fun i => y1 (a + i)) := sumR_add a b y1
  rw [hsp, Int.mul_add, Int.add_mul]
  omega

theorem sa2FullUpper_1 : SA2FullUpper 1 Q27 :=
  fun D y1 y2 y3 h => sa2Upper_1 D y1 y2 y3 h.toSA2Feasible

theorem sa2FullUpper_3 : SA2FullUpper 3 (2 * Q27) :=
  fun D y1 y2 y3 h => sa2Upper_3 D y1 y2 y3 h.toSA2Feasible

/-- Complete `N ≥ 17` block-cover induction for `SA2FeasibleFull`. -/
theorem sa2Full_below_half_all_ge_17 (hb : CertifiedSA2Blocks SA2FullUpper) :
    ∀ N : Nat, 17 ≤ N →
      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27 := by
  have hbase : ∀ m : Nat, 17 ≤ m → m ≤ 33 → SA2FullUpper m (sa2BaseBound m) := by
    intro m h17 h33
    have hcases :
        m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨
        m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.b17
    · exact hb.b18
    · exact hb.b19
    · exact hb.b20
    · exact hb.b21
    · exact hb.b22
    · exact hb.b23
    · exact hb.b24
    · exact hb.b25
    · exact hb.b26
    · exact sa2FullUpper_add hb.b24 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b25 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b26 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b20 hb.b10
    · exact sa2FullUpper_add hb.b21 hb.b10
    · exact sa2FullUpper_add hb.b20 hb.b12
    · exact sa2FullUpper_add hb.b23 hb.b10
  have hind : ∀ (t m : Nat), 17 ≤ m → m ≤ 33 →
      SA2FullUpper (m + 17 * t) (sa2BaseBound m + (t : Int) * 2237309640) := by
    intro t
    induction t with
    | zero => intro m h17 h33; simpa using hbase m h17 h33
    | succ t ih =>
      intro m h17 h33
      have h1 : m + 17 * (t + 1) = (m + 17 * t) + 17 := by omega
      have h2 : sa2BaseBound m + ((t + 1 : Nat) : Int) * 2237309640 =
          (sa2BaseBound m + (t : Int) * 2237309640) + 2237309640 := by omega
      rw [h1, h2]
      exact sa2FullUpper_add (ih m h17 h33) hb.b17
  intro N hN
  refine ⟨?_, sa2StrictCeiling_lt_half hN⟩
  have hdecomp : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hstep := hind ((N - 17) / 17) (17 + (N - 17) % 17) (by omega) (by omega)
  unfold sa2StrictCeiling
  rw [← hdecomp] at hstep
  exact hstep

/-- General limiting-density theorem from any single block bound `denom * U_full(B) ≤ num`:
    for every `k ≥ 1` and every `N ≥ B * k`,
    `B * denom * k * sumY1 N y1 ≤ (num * k + B * denom) * N * D`,
    proving `lim_{N→∞} U_full(N)/N ≤ num / (B * denom)`. -/
theorem sa2Full_limiting_density_of_block {B denom num : Nat} (hB : 0 < B)
    (hblock : ∀ D y1 y2 y3, SA2FeasibleFull B D y1 y2 y3 →
      (denom : Int) * sumY1 B y1 ≤ (num : Int) * (D : Int))
    (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : B * k ≤ N)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) :
    ((B * denom : Nat) : Int) * (k : Int) * sumY1 N y1 ≤
      ((num : Int) * (k : Int) + ((B * denom : Nat) : Int)) * (N : Int) * (D : Int) := by
  have hadd : ∀ a b Ca Cb,
      (∀ D' y1' y2' y3', SA2FeasibleFull a D' y1' y2' y3' → (denom : Int) * sumY1 a y1' ≤ Ca * (D' : Int)) →
      (∀ D' y1' y2' y3', SA2FeasibleFull b D' y1' y2' y3' → (denom : Int) * sumY1 b y1' ≤ Cb * (D' : Int)) →
      (∀ D' y1' y2' y3', SA2FeasibleFull (a + b) D' y1' y2' y3' → (denom : Int) * sumY1 (a + b) y1' ≤ (Ca + Cb) * (D' : Int)) := by
    intro a b Ca Cb ha hb D' y1' y2' y3' h'
    have hL := ha D' y1' y2' y3' h'.restrictLeft
    have hR := hb D' _ _ _ h'.restrictRight
    have hsp : sumY1 (a + b) y1' = sumY1 a y1' + sumY1 b (fun i => y1' (a + i)) := sumR_add a b y1'
    rw [hsp, Int.mul_add, Int.add_mul]; omega
  have hunit : ∀ r D' y1' y2' y3', SA2FeasibleFull r D' y1' y2' y3' →
      (denom : Int) * sumY1 r y1' ≤ ((r : Int) * (denom : Int)) * (D' : Int) := by
    intro r
    induction r with
    | zero => intro D' y1' _ _ _; simp [sumY1, sumR]
    | succ r ih =>
      have h1 : ∀ D' y1' y2' y3', SA2FeasibleFull 1 D' y1' y2' y3' →
          (denom : Int) * sumY1 1 y1' ≤ (denom : Int) * (D' : Int) := fun D' y1' y2' y3' h1' =>
        Int.mul_le_mul_of_nonneg_left (sa2_unit_upper h1'.toSA2Feasible) (by omega)
      have hc := hadd r 1 ((r : Int) * (denom : Int)) (denom : Int) ih h1
      have heq : ((r + 1 : Nat) : Int) * (denom : Int) = (r : Int) * (denom : Int) + (denom : Int) := by
        rw [Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
      simpa only [heq] using hc
  have hblocks : ∀ q D' y1' y2' y3', SA2FeasibleFull (B * q) D' y1' y2' y3' →
      (denom : Int) * sumY1 (B * q) y1' ≤ ((q : Int) * (num : Int)) * (D' : Int) := by
    intro q
    induction q with
    | zero => intro D' y1' _ _ _; simp [sumY1, sumR]
    | succ q ih =>
      have h1 : B * (q + 1) = B * q + B := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : ((q + 1 : Nat) : Int) * (num : Int) = (q : Int) * (num : Int) + (num : Int) := by
        rw [Int.natCast_add, Int.ofNat_one, Int.add_mul, Int.one_mul]
      rw [h1, h2]
      exact hadd (B * q) B ((q : Int) * (num : Int)) (num : Int) ih hblock
  have hdecomp : N = B * (N / B) + (N % B) := (Nat.div_add_mod N B).symm
  have hub := hadd (B * (N / B)) (N % B) (((N / B : Nat) : Int) * (num : Int))
      (((N % B : Nat) : Int) * (denom : Int)) (hblocks (N / B)) (hunit (N % B))
      D y1 y2 y3 (by rw [← hdecomp]; exact h)
  rw [← hdecomp] at hub
  have hBk_nn : (0 : Int) ≤ (B : Int) * (k : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hub hBk_nn
  have hrem_le : ((N % B : Nat) : Int) ≤ (B : Int) := by
    have := Nat.mod_lt N hB; omega
  have hBq_le : (B : Int) * ((N / B : Nat) : Int) ≤ (N : Int) := by
    have := Nat.mul_div_le N B; omega
  have hrhs_le : (B : Int) * (k : Int) *
      (((N / B : Nat) : Int) * (num : Int) + ((N % B : Nat) : Int) * (denom : Int)) ≤
      ((num : Int) * (k : Int) + ((B * denom : Nat) : Int)) * (N : Int) := by
    have t1 : (num : Int) * (k : Int) * ((B : Int) * ((N / B : Nat) : Int)) ≤
        (num : Int) * (k : Int) * (N : Int) :=
      Int.mul_le_mul_of_nonneg_left hBq_le (Int.mul_nonneg (by omega) (by omega))
    have t2a : ((B : Int) * (k : Int)) * ((N % B : Nat) : Int) ≤ ((B : Int) * (k : Int)) * (B : Int) :=
      Int.mul_le_mul_of_nonneg_left hrem_le hBk_nn
    have hBk_le_N : (B : Int) * (k : Int) ≤ (N : Int) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hN
    have t2b : ((B : Int) * (k : Int)) * (B : Int) ≤ (N : Int) * (B : Int) :=
      Int.mul_le_mul_of_nonneg_right hBk_le_N (by omega)
    have t2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans t2a t2b) (show (0 : Int) ≤ (denom : Int) by omega)
    rw [Int.mul_add, Int.add_mul]
    have e1 : (B : Int) * (k : Int) * (((N / B : Nat) : Int) * (num : Int)) =
        (num : Int) * (k : Int) * ((B : Int) * ((N / B : Nat) : Int)) := by ac_rfl
    have e2 : (B : Int) * (k : Int) * (((N % B : Nat) : Int) * (denom : Int)) =
        (denom : Int) * (((B : Int) * (k : Int)) * ((N % B : Nat) : Int)) := by ac_rfl
    have e3 : ((B * denom : Nat) : Int) * (N : Int) = (denom : Int) * ((N : Int) * (B : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    rw [e1, e2, e3]; omega
  have hrhs_D := Int.mul_le_mul_of_nonneg_right hrhs_le (show (0 : Int) ≤ (D : Int) by omega)
  have eL : (B : Int) * (k : Int) * ((denom : Int) * sumY1 N y1) =
      ((B * denom : Nat) : Int) * (k : Int) * sumY1 N y1 := by rw [Int.natCast_mul]; ac_rfl
  have eR : (B : Int) * (k : Int) *
      ((((N / B : Nat) : Int) * (num : Int) + ((N % B : Nat) : Int) * (denom : Int)) * (D : Int)) =
      (B : Int) * (k : Int) *
      (((N / B : Nat) : Int) * (num : Int) + ((N % B : Nat) : Int) * (denom : Int)) * (D : Int) :=
    (Int.mul_assoc _ _ _).symm
  rw [eL, eR] at hmul
  exact Int.le_trans hmul hrhs_D

end SA2CertEngine
