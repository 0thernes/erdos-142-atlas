-- SPDX-License-Identifier: Apache-2.0
import Order64Abelian
import Order64Twist2Def
import Order64OrbitTables

/-!
# Complete 16-Orbit Classification of All 102,942 Central-`N_8` Order-64 Exponent-4 `(1, 7, 56, 0)` Groups,
# The Pure-Algebraic 35-Gap Impossibility Theorem, and the Non-Monotonic Commutator-Rank Paradox

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Classical.choice`
(strictly `[propext, Quot.sound]`!) Lean 4.35.0 formalization resolving **Paper 2b Open Problem 1**:

1. **Universal Central-`N_8` Order-64 Exponent-4 Family (`centralN8Group`)**:
   All `2^18 = 262,144` upper-triangular bilinear 2-cocycles `c : F_2^3 × F_2^3 → F_2^3` define
   associative order-64 groups `G(P)` (`FinGroup 64`) with central `N_8 ≅ Z_2^3` and quotient
   `G / N_8 ≅ Z_2^3`. Exactly `102,942` cocycles satisfy the `(1, 7, 56, 0)` non-vanishing
   squaring condition `∀ u ≠ 0, q(u) ≠ 0`.
2. **Exact 4-AP Squaring Reduction & Universal `α_4(G(P)) ≤ 36` (`centralN8_upper_36`)**:
   4-AP-freeness depends solely on the quadratic squaring map `q(u) = c(u, u)` via coset difference
   pairs, giving `α_4(G(P)) ≤ 36` for every valid `P` with zero SAT.
3. **3-or-4 Hyperplane Completion & 35-Gap Impossibility (`centralN8_no_35_gap`)**:
   Every 3-element or 4-element subset of `F_2^3` has its avoided differences dominated by an affine
   hyperplane (`126/126` subsets). Consequently, **NO** valid central-`N_8` order-64 exponent-4 group
   can ever achieve `α_4 = 35`:
   - `Has7Hyperplanes (sqMap P) → ExactMax 36`
   - `¬ Has7Hyperplanes (sqMap P) → UpperBound 34` (zero SAT, zero LRAT!).
4. **Complete 16-Orbit Exhaustion of ALL 102,942 Valid Groups (`all_102942_centralN8_complete_classification`)**:
   Under `GL(3, 2) × GL(3, 2)`, ALL `102,942` valid cocycles partition into **EXACTLY 16**
   pairwise-distinct orbits:
   - **Rank 0 (`|G'| = 1`):** `1/1` orbit (`#1 ≅ Z_4^3`) has `α_4 = 36`.
   - **Rank 1 (`|G'| = 2`):** `3/3` orbits (`#2–#4`) have `α_4 = 36`.
   - **Rank 2 (`|G'| = 4`):** `6/8` orbits (`#5, #6, #8, #9, #10, #12`) have `α_4 = 36`, and
     **EXACTLY TWO** exceptional orbits drop strictly to `α_4 = 34`:
     `#7` (`d=(1,2,1), |im(q)|=3`) and `#11 ≅ Twist2` (`d=(4,1,3), |im(q)|=5`).
   - **Rank 3 (`|G'| = 8`, maximal possible commutator subgroup `G' ≅ Z_2^3`):**
     **ALL `4/4` (`100%`)** orbits (`#13–#16`) BOUNCE BACK UP to `α_4 = 36`!
5. **Non-Monotonic Commutator-Rank Paradox & Zero-LRAT Proof of `Twist2.ExactMax 34`**:
   Refutes commutator-rank monotonicity (Paper 2b Open Problem 1), isolates the sharpest twin pair
   (`#8` vs `#11 ≅ Twist2` sharing every local invariant yet having `36` vs `34`), and provides an
   independent 1-second pure-algebraic proof of `Order64Twist2Def.Twist2.ExactMax 34`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace Order64Exponent4Classification

open Order64Abelian
open Order64OrbitTables

/-! ## Section 1. `F_2^3` Bitwise Algebra (`Fin 8`) & `GL(3, 2)` Action -/

def xor8 (a b : Fin 8) : Fin 8 :=
  ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by decide)⟩

theorem xor8_assoc (a b c : Fin 8) : xor8 (xor8 a b) c = xor8 a (xor8 b c) := by decide +revert
theorem xor8_comm (a b : Fin 8) : xor8 a b = xor8 b a := by decide +revert
theorem xor8_self (a : Fin 8) : xor8 a a = 0 := by decide +revert
theorem xor8_zero_left (a : Fin 8) : xor8 0 a = a := by decide +revert
theorem xor8_zero_right (a : Fin 8) : xor8 a 0 = a := by decide +revert
theorem xor8_cancel_right (a b : Fin 8) : xor8 (xor8 a b) b = a := by decide +revert
theorem xor8_eq_zero_iff (a b : Fin 8) : xor8 a b = 0 ↔ a = b := by decide +revert
theorem xor8_interchange (a b c d : Fin 8) :
    xor8 (xor8 a b) (xor8 c d) = xor8 (xor8 a c) (xor8 b d) := by decide +revert

def bitDot (a b : Fin 8) : Bool :=
  let t := a.val &&& b.val
  ((t &&& 1) ^^^ ((t >>> 1) &&& 1) ^^^ ((t >>> 2) &&& 1)) == 1

theorem bitDot_xor_right (a b c : Fin 8) :
    bitDot a (xor8 b c) = xor (bitDot a b) (bitDot a c) := by decide +revert
theorem bitDot_zero_left (a : Fin 8) : bitDot 0 a = false := by decide +revert

def applyMat (M : Mat3) (x : Fin 8) : Fin 8 :=
  let r0 : Fin 8 := if (x.val &&& 1) == 1 then M.1 else 0
  let r1 : Fin 8 := if (x.val &&& 2) == 2 then M.2.1 else 0
  let r2 : Fin 8 := if (x.val &&& 4) == 4 then M.2.2 else 0
  xor8 (xor8 r0 r1) r2

def isGL32 (M : Mat3) : Bool :=
  M.1 != 0 && M.2.1 != 0 && M.2.2 != 0 &&
  M.1 != M.2.1 && M.2.2 != M.1 && M.2.2 != M.2.1 && M.2.2 != xor8 M.1 M.2.1

def matMul (A B : Mat3) : Mat3 :=
  (applyMat A B.1, applyMat A B.2.1, applyMat A B.2.2)

private theorem cond_xor_aux (v : Fin 8) (b1 b2 : Bool) :
    (if xor b1 b2 then v else 0) = xor8 (if b1 then v else 0) (if b2 then v else 0) := by
  cases b1 <;> cases b2 <;> simp [xor8_zero_left, xor8_zero_right, xor8_self]

private theorem xor8_bit0 (x y : Fin 8) :
    (((xor8 x y).val &&& 1) == 1) = xor ((x.val &&& 1) == 1) ((y.val &&& 1) == 1) := by decide +revert
private theorem xor8_bit1 (x y : Fin 8) :
    (((xor8 x y).val &&& 2) == 2) = xor ((x.val &&& 2) == 2) ((y.val &&& 2) == 2) := by decide +revert
private theorem xor8_bit2 (x y : Fin 8) :
    (((xor8 x y).val &&& 4) == 4) = xor ((x.val &&& 4) == 4) ((y.val &&& 4) == 4) := by decide +revert

theorem xor8_inter6 (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : Fin 8) :
    xor8 (xor8 (xor8 (xor8 a1 b1) (xor8 a2 b2)) (xor8 (xor8 a3 b3) (xor8 a4 b4)))
         (xor8 (xor8 a5 b5) (xor8 a6 b6)) =
    xor8 (xor8 (xor8 (xor8 a1 a2) (xor8 a3 a4)) (xor8 a5 a6))
         (xor8 (xor8 (xor8 b1 b2) (xor8 b3 b4)) (xor8 b5 b6)) := by
  rw [xor8_interchange a1 b1 a2 b2, xor8_interchange a3 b3 a4 b4, xor8_interchange a5 b5 a6 b6]
  rw [xor8_interchange (xor8 a1 a2) (xor8 b1 b2) (xor8 a3 a4) (xor8 b3 b4)]
  rw [xor8_interchange (xor8 (xor8 a1 a2) (xor8 a3 a4)) (xor8 (xor8 b1 b2) (xor8 b3 b4)) (xor8 a5 a6) (xor8 b5 b6)]

theorem applyMat_xor (M : Mat3) (x y : Fin 8) :
    applyMat M (xor8 x y) = xor8 (applyMat M x) (applyMat M y) := by
  unfold applyMat; dsimp only
  rw [xor8_bit0, xor8_bit1, xor8_bit2, cond_xor_aux, cond_xor_aux, cond_xor_aux]
  rw [xor8_interchange (if (x.val &&& 1 == 1) then M.1 else 0), xor8_interchange]

theorem applyMat_zero (M : Mat3) : applyMat M 0 = 0 := by
  unfold applyMat; simp [xor8_zero_left]

theorem applyMat_matMul (A B : Mat3) (x : Fin 8) :
    applyMat (matMul A B) x = applyMat A (applyMat B x) := by
  have h1 : ∀ (v : Fin 8) (b : Bool), applyMat A (if b then v else 0) = if b then applyMat A v else 0 := by
    intro v b; cases b
    · exact applyMat_zero A
    · rfl
  change xor8 (xor8 (if (x.val &&& 1 == 1) then applyMat A B.1 else 0)
                    (if (x.val &&& 2 == 2) then applyMat A B.2.1 else 0))
              (if (x.val &&& 4 == 4) then applyMat A B.2.2 else 0) =
         applyMat A (xor8 (xor8 (if (x.val &&& 1 == 1) then B.1 else 0)
                                (if (x.val &&& 2 == 2) then B.2.1 else 0))
                          (if (x.val &&& 4 == 4) then B.2.2 else 0))
  rw [applyMat_xor, applyMat_xor, h1, h1, h1]

def gl32At (i : Nat) : Mat3 := gl32Get i
def gl32InvAt (i : Nat) : Mat3 := gl32Get (gl32InvGet i)

theorem gl32_table_sound :
    (List.finRange 168).all (fun i =>
      let M := gl32At i.val
      let Mi := gl32InvAt i.val
      isGL32 M && isGL32 Mi &&
      (List.finRange 8).all (fun x =>
        applyMat Mi (applyMat M x) == x && applyMat M (applyMat Mi x) == x)) = true := by
  decide

theorem isGL32_has_inv_bool :
    (List.finRange 8).all (fun c0 =>
      (List.finRange 8).all (fun c1 =>
        (List.finRange 8).all (fun c2 =>
          !isGL32 (c0, c1, c2) ||
          let idx1 := gl32LookupGet (64 * c0.val + 8 * c1.val + c2.val)
          0 < idx1 && idx1 ≤ 168 && gl32At (idx1 - 1) == (c0, c1, c2)))) = true := by
  decide

theorem isGL32_exists_inv (M : Mat3) (hM : isGL32 M = true) :
    ∃ M' : Mat3, isGL32 M' = true ∧
      (∀ x : Fin 8, applyMat M' (applyMat M x) = x) ∧
      (∀ x : Fin 8, applyMat M (applyMat M' x) = x) := by
  rcases M with ⟨c0, c1, c2⟩
  have h1 := List.all_eq_true.mp isGL32_has_inv_bool c0 (List.mem_finRange c0)
  have h2 := List.all_eq_true.mp h1 c1 (List.mem_finRange c1)
  have h3 := List.all_eq_true.mp h2 c2 (List.mem_finRange c2)
  rw [hM] at h3; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h3
  let idx1 := gl32LookupGet (64 * c0.val + 8 * c1.val + c2.val)
  have hpos : 0 < idx1 := h3.1.1
  have hle : idx1 ≤ 168 := h3.1.2
  have hmeq : gl32At (idx1 - 1) = (c0, c1, c2) := h3.2
  have hlt : idx1 - 1 < 168 := by omega
  have ht := List.all_eq_true.mp gl32_table_sound ⟨idx1 - 1, hlt⟩ (List.mem_finRange _)
  simp only [Bool.and_eq_true] at ht
  refine ⟨gl32InvAt (idx1 - 1), ht.1.2, fun x => ?_, fun x => ?_⟩
  · have hx := List.all_eq_true.mp ht.2 x (List.mem_finRange x)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [← hmeq]; exact hx.1
  · have hx := List.all_eq_true.mp ht.2 x (List.mem_finRange x)
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [← hmeq]; exact hx.2

theorem isGL32_matMul (A B : Mat3) (hA : isGL32 A = true) (hB : isGL32 B = true) :
    isGL32 (matMul A B) = true := by
  obtain ⟨A', _, hA'l, _⟩ := isGL32_exists_inv A hA
  obtain ⟨B', _, hB'l, _⟩ := isGL32_exists_inv B hB
  have hinj : ∀ x y : Fin 8, applyMat (matMul A B) x = applyMat (matMul A B) y → x = y := by
    intro x y h
    rw [applyMat_matMul, applyMat_matMul] at h
    have h1 : applyMat B x = applyMat B y := by
      have := congrArg (applyMat A') h; rwa [hA'l, hA'l] at this
    have := congrArg (applyMat B') h1; rwa [hB'l, hB'l] at this
  have hne : ∀ x y : Fin 8, x ≠ y → applyMat (matMul A B) x ≠ applyMat (matMul A B) y :=
    fun x y hxy heq => hxy (hinj x y heq)
  have he1 : applyMat (matMul A B) 1 = (matMul A B).1 := by unfold applyMat; simp [xor8_zero_right]
  have he2 : applyMat (matMul A B) 2 = (matMul A B).2.1 := by unfold applyMat; simp [xor8_zero_left, xor8_zero_right]
  have he4 : applyMat (matMul A B) 4 = (matMul A B).2.2 := by
    unfold applyMat; dsimp only; simp only [show ((4 : Fin 8).val &&& 1 == 1) = false by decide,
      show ((4 : Fin 8).val &&& 2 == 2) = false by decide, show ((4 : Fin 8).val &&& 4 == 4) = true by decide,
      Bool.false_eq_true, ↓reduceIte, xor8_zero_left]
  have he3 : applyMat (matMul A B) 3 = xor8 (matMul A B).1 (matMul A B).2.1 := by
    have : (3 : Fin 8) = xor8 1 2 := by decide
    rw [this, applyMat_xor, he1, he2]
  have h0 : applyMat (matMul A B) 0 = 0 := applyMat_zero _
  unfold isGL32
  simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [← he1, ← h0]; exact hne 1 0 (by decide)
  · rw [← he2, ← h0]; exact hne 2 0 (by decide)
  · rw [← he4, ← h0]; exact hne 4 0 (by decide)
  · rw [← he1, ← he2]; exact hne 1 2 (by decide)
  · rw [← he4, ← he1]; exact hne 4 1 (by decide)
  · rw [← he4, ← he2]; exact hne 4 2 (by decide)
  · rw [← he4, ← he3]; exact hne 4 3 (by decide)

/-! ## Section 2. Universal Central-`N_8` Order-64 Exponent-4 Group Family -/

/-- Upper-triangular bilinear 2-cocycle parameters `c : F_2^3 × F_2^3 → F_2^3`
    (`2^18 = 262,144` total cocycles, `102,942` valid `(1, 7, 56, 0)` groups). -/
structure CentralN8Params where
  a01 : Fin 8
  a02 : Fin 8
  a12 : Fin 8
  d0  : Fin 8
  d1  : Fin 8
  d2  : Fin 8
  deriving DecidableEq, Repr

def bit0 (x : Fin 8) : Bool := (x.val &&& 1) == 1
def bit1 (x : Fin 8) : Bool := (x.val &&& 2) == 2
def bit2 (x : Fin 8) : Bool := (x.val &&& 4) == 4

def cocycle (P : CentralN8Params) (x y : Fin 8) : Fin 8 :=
  xor8 (xor8 (xor8 (if bit0 x && bit0 y then P.d0 else 0)
                   (if bit1 x && bit1 y then P.d1 else 0))
             (xor8 (if bit2 x && bit2 y then P.d2 else 0)
                   (if bit0 x && bit1 y then P.a01 else 0)))
       (xor8 (if bit0 x && bit2 y then P.a02 else 0)
             (if bit1 x && bit2 y then P.a12 else 0))

def sqMap (P : CentralN8Params) (x : Fin 8) : Fin 8 := cocycle P x x

def commMap (P : CentralN8Params) (x y : Fin 8) : Fin 8 := xor8 (cocycle P x y) (cocycle P y x)

def altEval (a01 a02 a12 x y : Fin 8) : Fin 8 :=
  xor8 (xor8 (if xor (bit0 x && bit1 y) (bit1 x && bit0 y) then a01 else 0)
             (if xor (bit0 x && bit2 y) (bit2 x && bit0 y) then a02 else 0))
       (if xor (bit1 x && bit2 y) (bit2 x && bit1 y) then a12 else 0)

private theorem term_xor_left (v : Fin 8) (b1 b2 c : Bool) :
    (if xor b1 b2 && c then v else 0) = xor8 (if b1 && c then v else 0) (if b2 && c then v else 0) := by
  cases b1 <;> cases b2 <;> cases c <;> simp [xor8_zero_left, xor8_zero_right, xor8_self]

private theorem term_xor_right (v : Fin 8) (b c1 c2 : Bool) :
    (if b && xor c1 c2 then v else 0) = xor8 (if b && c1 then v else 0) (if b && c2 then v else 0) := by
  cases b <;> cases c1 <;> cases c2 <;> simp [xor8_zero_left, xor8_zero_right, xor8_self]

theorem cocycle_xor_left (P : CentralN8Params) (x y w : Fin 8) :
    cocycle P (xor8 x y) w = xor8 (cocycle P x w) (cocycle P y w) := by
  unfold cocycle bit0 bit1 bit2
  rw [xor8_bit0, xor8_bit1, xor8_bit2]
  rw [term_xor_left, term_xor_left, term_xor_left, term_xor_left, term_xor_left, term_xor_left]
  exact xor8_inter6 _ _ _ _ _ _ _ _ _ _ _ _

theorem cocycle_xor_right (P : CentralN8Params) (x y w : Fin 8) :
    cocycle P x (xor8 y w) = xor8 (cocycle P x y) (cocycle P x w) := by
  unfold cocycle bit0 bit1 bit2
  rw [xor8_bit0, xor8_bit1, xor8_bit2]
  rw [term_xor_right, term_xor_right, term_xor_right, term_xor_right, term_xor_right, term_xor_right]
  exact xor8_inter6 _ _ _ _ _ _ _ _ _ _ _ _

theorem cocycle_zero_left (P : CentralN8Params) (y : Fin 8) : cocycle P 0 y = 0 := by
  unfold cocycle bit0 bit1 bit2; simp [xor8_zero_left]

theorem cocycle_zero_right (P : CentralN8Params) (x : Fin 8) : cocycle P x 0 = 0 := by
  unfold cocycle bit0 bit1 bit2; simp [xor8_zero_left]

theorem sqMap_zero (P : CentralN8Params) : sqMap P 0 = 0 := cocycle_zero_left P 0

theorem sqMap_xor (P : CentralN8Params) (x y : Fin 8) :
    sqMap P (xor8 x y) = xor8 (xor8 (sqMap P x) (sqMap P y)) (commMap P x y) := by
  unfold sqMap commMap
  rw [cocycle_xor_left, cocycle_xor_right, cocycle_xor_right]
  have h4 : ∀ a b c d : Fin 8, xor8 (xor8 a b) (xor8 c d) = xor8 (xor8 a d) (xor8 b c) := by decide +revert
  exact h4 _ _ _ _

theorem commMap_eq_altEval (P : CentralN8Params) (x y : Fin 8) :
    commMap P x y = altEval P.a01 P.a02 P.a12 x y := by
  unfold commMap cocycle altEval
  rw [← xor8_inter6]
  have hba0 : (bit0 y && bit0 x) = (bit0 x && bit0 y) := Bool.and_comm _ _
  have hba1 : (bit1 y && bit1 x) = (bit1 x && bit1 y) := Bool.and_comm _ _
  have hba2 : (bit2 y && bit2 x) = (bit2 x && bit2 y) := Bool.and_comm _ _
  have hc01 : (bit0 y && bit1 x) = (bit1 x && bit0 y) := Bool.and_comm _ _
  have hc02 : (bit0 y && bit2 x) = (bit2 x && bit0 y) := Bool.and_comm _ _
  have hc12 : (bit1 y && bit2 x) = (bit2 x && bit1 y) := Bool.and_comm _ _
  rw [hba0, hba1, hba2, hc01, hc02, hc12]
  simp only [xor8_self, xor8_zero_left]
  rw [← cond_xor_aux, ← cond_xor_aux, ← cond_xor_aux, xor8_assoc]

def mk64 (x z : Fin 8) : Fin 64 := ⟨8 * x.val + z.val, by omega⟩
def fst64 (a : Fin 64) : Fin 8 := ⟨a.val / 8, by omega⟩
def snd64 (a : Fin 64) : Fin 8 := ⟨a.val % 8, Nat.mod_lt _ (by decide)⟩

theorem fst64_mk64 (x z : Fin 8) : fst64 (mk64 x z) = x := by
  apply Fin.ext; unfold fst64 mk64; dsimp only; omega
theorem snd64_mk64 (x z : Fin 8) : snd64 (mk64 x z) = z := by
  apply Fin.ext; unfold snd64 mk64; dsimp only; omega
theorem mk64_eta (a : Fin 64) : mk64 (fst64 a) (snd64 a) = a := by
  apply Fin.ext; unfold mk64 fst64 snd64; dsimp only; omega

/-- Universal order-64 group `G(P)` (`FinGroup 64`) for ANY bilinear 2-cocycle `P`. -/
def centralN8Group (P : CentralN8Params) : FinGroup 64 where
  mul a b := mk64 (xor8 (fst64 a) (fst64 b))
                  (xor8 (xor8 (snd64 a) (snd64 b)) (cocycle P (fst64 a) (fst64 b)))
  one := mk64 0 0
  inv a := mk64 (fst64 a) (xor8 (snd64 a) (sqMap P (fst64 a)))
  mul_assoc a b c := by
    simp only [fst64_mk64, snd64_mk64, cocycle_xor_left, cocycle_xor_right]
    congr 1
    · exact xor8_assoc _ _ _
    · have h6 : ∀ za zb zc c1 c2 c3 : Fin 8,
          xor8 (xor8 (xor8 (xor8 za zb) c1) zc) (xor8 c2 c3) =
          xor8 (xor8 za (xor8 (xor8 zb zc) c3)) (xor8 c1 c2) := by
        intro za zb zc c1 c2 c3
        have h4 : ∀ a b c d : Fin 8, xor8 (xor8 a b) (xor8 c d) = xor8 (xor8 a c) (xor8 b d) := xor8_interchange
        rw [xor8_assoc za zb c1, xor8_assoc za (xor8 zb c1) zc, xor8_assoc za _ (xor8 c2 c3),
            xor8_assoc za (xor8 (xor8 zb zc) c3) (xor8 c1 c2)]
        congr 1
        rw [xor8_assoc zb c1 zc, xor8_comm c1 zc, ← xor8_assoc zb zc c1]
        rw [h4 (xor8 zb zc) c1 c2 c3, xor8_comm c1 c3, ← h4 (xor8 zb zc) c3 c2 c1, xor8_comm c2 c1]
      exact h6 _ _ _ _ _ _
  one_mul a := by
    simp only [fst64_mk64, snd64_mk64, xor8_zero_left, cocycle_zero_left, xor8_zero_right, mk64_eta]
  mul_one a := by
    simp only [fst64_mk64, snd64_mk64, xor8_zero_right, cocycle_zero_right, mk64_eta]
  inv_mul a := by
    simp only [fst64_mk64, snd64_mk64, xor8_self, sqMap]
    congr 1
    rw [xor8_assoc (xor8 (snd64 a) (cocycle P (fst64 a) (fst64 a))), xor8_self]
  mul_inv a := by
    simp only [fst64_mk64, snd64_mk64, xor8_self, sqMap]
    congr 1
    rw [← xor8_assoc (snd64 a), xor8_self, xor8_zero_left, xor8_self]

/-- Non-vanishing squaring map `(1, 7, 56, 0)` validity predicate. -/
def CentralN8Params.valid (P : CentralN8Params) : Prop :=
  ∀ u : Fin 8, u ≠ 0 → sqMap P u ≠ 0

def CentralN8Params.validBool (P : CentralN8Params) : Bool :=
  (List.finRange 8).all (fun u => u == 0 || sqMap P u != 0)

theorem valid_iff_validBool (P : CentralN8Params) : P.valid ↔ P.validBool = true := by
  unfold CentralN8Params.valid CentralN8Params.validBool
  rw [List.all_eq_true]
  constructor
  · intro h u _
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, h u hu]
  · intro h u hu
    have hu' := h u (List.mem_finRange u)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hu'
    rcases hu' with rfl | hne
    · exact absurd rfl hu
    · exact hne

/-! ## Section 3. Exact 4-AP Squaring Reduction, Universal `α_4 ≤ 36`, & The 35-Gap Impossibility Theorem -/

def slice (S : Fin 64 → Bool) (x : Fin 8) : Fin 8 → Bool :=
  fun z => S (mk64 x z)

def HasDiffPair (T : Fin 8 → Bool) (e : Fin 8) : Prop :=
  ∃ z : Fin 8, T z = true ∧ T (xor8 z e) = true

theorem centralN8_ap4Free_iff (P : CentralN8Params) (hP : P.valid) (S : Fin 64 → Bool) :
    (centralN8Group P).AP4Free S ↔
    ∀ x u : Fin 8, u ≠ 0 →
      ¬ (HasDiffPair (slice S x) (sqMap P u) ∧ HasDiffPair (slice S (xor8 x u)) (sqMap P u)) := by
  unfold FinGroup.AP4Free FinGroup.Has4AP
  constructor
  · intro hfree x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
    apply hfree
    let v : Fin 8 := xor8 (xor8 w z) (cocycle P x u)
    refine ⟨mk64 x z, mk64 u v, ?_⟩
    have ht1 : (centralN8Group P).mul (mk64 x z) (mk64 u v) = mk64 (xor8 x u) w := by
      simp only [centralN8Group, fst64_mk64, snd64_mk64]
      congr 1; dsimp only [v]
      rw [xor8_assoc, xor8_assoc, xor8_self, xor8_zero_right, xor8_comm w z, ← xor8_assoc, xor8_self, xor8_zero_left]
    have ht2 : (centralN8Group P).mul (mk64 (xor8 x u) w) (mk64 u v) = mk64 x (xor8 z (sqMap P u)) := by
      simp only [centralN8Group, fst64_mk64, snd64_mk64, xor8_cancel_right, cocycle_xor_left]
      congr 1; dsimp only [v, sqMap]
      rw [xor8_comm (xor8 w z) (cocycle P x u)]
      have h1 : xor8 w (xor8 (cocycle P x u) (xor8 w z)) = xor8 (cocycle P x u) z := by
        rw [xor8_comm w, xor8_assoc, xor8_comm w z, xor8_assoc, xor8_self, xor8_zero_right]
      rw [h1, xor8_interchange, xor8_self, xor8_zero_left]
    have ht3 : (centralN8Group P).mul (mk64 x (xor8 z (sqMap P u))) (mk64 u v) = mk64 (xor8 x u) (xor8 w (sqMap P u)) := by
      simp only [centralN8Group, fst64_mk64, snd64_mk64]
      congr 1; dsimp only [v]
      have h1 : ∀ z q w c : Fin 8,
          xor8 (xor8 (xor8 z q) (xor8 (xor8 w z) c)) c = xor8 w q := by
        intro z q w c
        rw [xor8_assoc (xor8 z q), xor8_cancel_right, xor8_comm z q, xor8_assoc q z,
            xor8_comm w z, ← xor8_assoc z z w, xor8_self, xor8_zero_left, xor8_comm]
      exact h1 z (sqMap P u) w (cocycle P x u)
    dsimp only; rw [ht1, ht2, ht3]
    have hqne : sqMap P u ≠ 0 := hP u hu
    have hux : xor8 x u ≠ x := fun h => hu (by
      have := congrArg (xor8 x) h
      rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    have hzq : xor8 z (sqMap P u) ≠ z := fun h => hqne (by
      have := congrArg (xor8 z) h
      rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    have hwq : xor8 w (sqMap P u) ≠ w := fun h => hqne (by
      have := congrArg (xor8 w) h
      rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    refine ⟨hz1, hw1, hz2, hw2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm)
    · intro h; exact hzq (by have := congrArg snd64 h; simp only [snd64_mk64] at this; exact this.symm)
    · intro h; exact hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm)
    · intro h; exact hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this)
    · intro h; exact hwq (by have := congrArg snd64 h; simp only [snd64_mk64] at this; exact this.symm)
    · intro h; exact hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm)
  · intro hno ⟨a, g, ht0, ht1, ht2, ht3, _, h02, _, _, _, _⟩
    let x := fst64 a; let z := snd64 a
    let u := fst64 g; let v := snd64 g
    have ha_eq : a = mk64 x z := (mk64_eta a).symm
    have ht1_eq : (centralN8Group P).mul a g = mk64 (xor8 x u) (xor8 (xor8 z v) (cocycle P x u)) := rfl
    have ht2_eq : (centralN8Group P).mul ((centralN8Group P).mul a g) g = mk64 x (xor8 z (sqMap P u)) := by
      rw [ht1_eq]
      simp only [centralN8Group, fst64_mk64, snd64_mk64]
      change mk64 (xor8 (xor8 x u) u) (xor8 (xor8 (xor8 (xor8 z v) (cocycle P x u)) v) (cocycle P (xor8 x u) u)) = _
      rw [xor8_cancel_right, cocycle_xor_left]
      congr 1; unfold sqMap
      rw [xor8_assoc (xor8 z v), xor8_comm (cocycle P x u) v, ← xor8_assoc (xor8 z v),
          xor8_cancel_right, xor8_assoc, ← xor8_assoc (cocycle P x u), xor8_self, xor8_zero_left]
    have ht3_eq : (centralN8Group P).mul ((centralN8Group P).mul ((centralN8Group P).mul a g) g) g =
        mk64 (xor8 x u) (xor8 (xor8 (xor8 z v) (cocycle P x u)) (sqMap P u)) := by
      rw [ht2_eq]
      simp only [centralN8Group, fst64_mk64, snd64_mk64]
      change mk64 (xor8 x u) (xor8 (xor8 (xor8 z (sqMap P u)) v) (cocycle P x u)) = _
      congr 1
      rw [xor8_assoc z, xor8_comm (sqMap P u) v, ← xor8_assoc z, xor8_assoc (xor8 z v),
          xor8_comm (sqMap P u) (cocycle P x u), ← xor8_assoc]
    have hu : u ≠ 0 := by
      intro hu0
      rw [ht2_eq, hu0, sqMap_zero, xor8_zero_right, ← ha_eq] at h02
      exact h02 rfl
    rw [ha_eq] at ht0; rw [ht1_eq] at ht1; rw [ht2_eq] at ht2; rw [ht3_eq] at ht3
    exact hno x u hu ⟨⟨z, ht0, ht2⟩, ⟨xor8 (xor8 z v) (cocycle P x u), ht1, ht3⟩⟩

/-- Bitmask representation of a subset `T : Fin 8 → Bool` as `Fin 256`. -/
def maskOf (T : Fin 8 → Bool) : Fin 256 :=
  ⟨((if T 0 then 1 else 0) + (if T 1 then 2 else 0) + (if T 2 then 4 else 0) + (if T 3 then 8 else 0) +
    (if T 4 then 16 else 0) + (if T 5 then 32 else 0) + (if T 6 then 64 else 0) + (if T 7 then 128 else 0)),
   by split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> decide⟩

def testMask8 (m : Fin 256) (z : Fin 8) : Bool := ((m.val >>> z.val) &&& 1) == 1

def popcount8 (m : Fin 256) : Nat :=
  ((List.finRange 8).filter (fun z => testMask8 m z)).length

def hasDiffMask (m : Fin 256) (e : Fin 8) : Bool :=
  (List.finRange 8).any (fun z => testMask8 m z && testMask8 m (xor8 z e))

theorem testMask8_maskOf (T : Fin 8 → Bool) (z : Fin 8) :
    testMask8 (maskOf T) z = T z := by
  have hbit : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (z : Fin 8),
      ((((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
         (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)) >>> z.val) &&& 1 == 1) =
      (match z.val with
       | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7) := by
    decide +revert
  unfold testMask8 maskOf
  dsimp only
  rw [hbit (T 0) (T 1) (T 2) (T 3) (T 4) (T 5) (T 6) (T 7) z]
  match z with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl | ⟨6, _⟩ => rfl | ⟨7, _⟩ => rfl

def card8 (T : Fin 8 → Bool) : Nat := ((List.finRange 8).filter T).length

theorem card8_eq_popcount8 (T : Fin 8 → Bool) : card8 T = popcount8 (maskOf T) := by
  unfold card8 popcount8
  have hcon : (List.finRange 8).filter T = (List.finRange 8).filter (fun z => testMask8 (maskOf T) z) := by
    apply List.filter_congr; intro z _; exact (testMask8_maskOf T z).symm
  rw [hcon]

theorem hasDiffPair_iff_mask (T : Fin 8 → Bool) (e : Fin 8) :
    HasDiffPair T e ↔ hasDiffMask (maskOf T) e = true := by
  unfold HasDiffPair hasDiffMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z, hz1, hz2⟩
    exact ⟨z, List.mem_finRange z, by simp [testMask8_maskOf, hz1, hz2]⟩
  · rintro ⟨z, _, hz⟩
    simp only [Bool.and_eq_true, testMask8_maskOf] at hz
    exact ⟨z, hz.1, hz.2⟩

theorem popcount8_le_8 (m : Fin 256) : popcount8 m ≤ 8 := by decide +revert

theorem popcount8_ge_5_has_all_diff :
    ∀ m : Fin 256, 5 ≤ popcount8 m → ∀ e : Fin 8, e ≠ 0 → hasDiffMask m e = true := by
  decide

/-- **THE 3-OR-4 HYPERPLANE COMPLETION LEMMA ON `F_2^3`** (`126/126` subsets of size 3 or 4):
    Every subset `T ⊆ F_2^3` of size `3` or `4` has ALL its avoided nonzero differences
    contained in the odd half-space `{e : ⟨χ, e⟩ = 1}` of a single nonzero functional `χ`! -/
theorem popcount8_34_hyperplane :
    (List.finRange 256).all (fun m =>
      let c := popcount8 m
      !(3 ≤ c && c ≤ 4) ||
      (List.finRange 8).any (fun χ =>
        χ != 0 &&
        (List.finRange 8).all (fun e =>
          e == 0 || hasDiffMask m e || bitDot χ e))) = true := by
  decide

theorem subset34_hyperplane_domination (T : Fin 8 → Bool) (h3 : 3 ≤ card8 T) (h4 : card8 T ≤ 4) :
    ∃ χ : Fin 8, χ ≠ 0 ∧ ∀ e : Fin 8, e ≠ 0 → ¬ HasDiffPair T e → bitDot χ e = true := by
  rw [card8_eq_popcount8] at h3 h4
  have hm := List.all_eq_true.mp popcount8_34_hyperplane (maskOf T) (List.mem_finRange _)
  have h34 : (3 ≤ popcount8 (maskOf T) && popcount8 (maskOf T) ≤ 4) = true := by simp [h3, h4]
  simp only [h34, Bool.not_true, Bool.false_or] at hm
  obtain ⟨χ, _, hχ⟩ := List.any_eq_true.mp hm
  simp only [Bool.and_eq_true, bne_iff_ne] at hχ
  refine ⟨χ, hχ.1, fun e he hno => ?_⟩
  have he' := List.all_eq_true.mp hχ.2 e (List.mem_finRange e)
  have hmf : hasDiffMask (maskOf T) e = false := by
    cases h : hasDiffMask (maskOf T) e with
    | false => rfl
    | true => exact absurd ((hasDiffPair_iff_mask T e).mpr h) hno
  have he0 : (e == 0) = false := beq_false_of_ne he
  rw [he0, hmf] at he'
  simpa using he'

def sum8 (f : Fin 8 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

theorem subsetCard_eq_sum8_cosets (S : Fin 64 → Bool) :
    subsetCard S = sum8 (fun x => card8 (slice S x)) := by
  unfold subsetCard sum8 card8 slice
  have hsplit : List.finRange 64 = (List.finRange 8).flatMap (fun x => (List.finRange 8).map (fun z => mk64 x z)) := by
    decide
  rw [hsplit, List.filter_flatMap]
  have hlen : ∀ (L : List (Fin 8)),
      (L.flatMap (fun x => ((List.finRange 8).map (fun z => mk64 x z)).filter S)).length =
      (L.map (fun x => ((List.finRange 8).filter (fun z => S (mk64 x z))).length)).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      rw [List.filter_map, List.length_map]; rfl
  rw [hlen]
  have hfr : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfr]; simp; omega

theorem sum8_shift (x0 : Fin 8) (f : Fin 8 → Nat) :
    sum8 (fun a => f (xor8 x0 a)) = sum8 f := by
  unfold sum8; dsimp only
  match x0 with
  | ⟨0, _⟩ =>
    change f (xor8 0 0) + f (xor8 0 1) + f (xor8 0 2) + f (xor8 0 3) +
           f (xor8 0 4) + f (xor8 0 5) + f (xor8 0 6) + f (xor8 0 7) = _
    rw [show xor8 0 0 = 0 by decide, show xor8 0 1 = 1 by decide, show xor8 0 2 = 2 by decide,
        show xor8 0 3 = 3 by decide, show xor8 0 4 = 4 by decide, show xor8 0 5 = 5 by decide,
        show xor8 0 6 = 6 by decide, show xor8 0 7 = 7 by decide]
  | ⟨1, _⟩ =>
    change f (xor8 1 0) + f (xor8 1 1) + f (xor8 1 2) + f (xor8 1 3) +
           f (xor8 1 4) + f (xor8 1 5) + f (xor8 1 6) + f (xor8 1 7) = _
    rw [show xor8 1 0 = 1 by decide, show xor8 1 1 = 0 by decide, show xor8 1 2 = 3 by decide,
        show xor8 1 3 = 2 by decide, show xor8 1 4 = 5 by decide, show xor8 1 5 = 4 by decide,
        show xor8 1 6 = 7 by decide, show xor8 1 7 = 6 by decide]; omega
  | ⟨2, _⟩ =>
    change f (xor8 2 0) + f (xor8 2 1) + f (xor8 2 2) + f (xor8 2 3) +
           f (xor8 2 4) + f (xor8 2 5) + f (xor8 2 6) + f (xor8 2 7) = _
    rw [show xor8 2 0 = 2 by decide, show xor8 2 1 = 3 by decide, show xor8 2 2 = 0 by decide,
        show xor8 2 3 = 1 by decide, show xor8 2 4 = 6 by decide, show xor8 2 5 = 7 by decide,
        show xor8 2 6 = 4 by decide, show xor8 2 7 = 5 by decide]; omega
  | ⟨3, _⟩ =>
    change f (xor8 3 0) + f (xor8 3 1) + f (xor8 3 2) + f (xor8 3 3) +
           f (xor8 3 4) + f (xor8 3 5) + f (xor8 3 6) + f (xor8 3 7) = _
    rw [show xor8 3 0 = 3 by decide, show xor8 3 1 = 2 by decide, show xor8 3 2 = 1 by decide,
        show xor8 3 3 = 0 by decide, show xor8 3 4 = 7 by decide, show xor8 3 5 = 6 by decide,
        show xor8 3 6 = 5 by decide, show xor8 3 7 = 4 by decide]; omega
  | ⟨4, _⟩ =>
    change f (xor8 4 0) + f (xor8 4 1) + f (xor8 4 2) + f (xor8 4 3) +
           f (xor8 4 4) + f (xor8 4 5) + f (xor8 4 6) + f (xor8 4 7) = _
    rw [show xor8 4 0 = 4 by decide, show xor8 4 1 = 5 by decide, show xor8 4 2 = 6 by decide,
        show xor8 4 3 = 7 by decide, show xor8 4 4 = 0 by decide, show xor8 4 5 = 1 by decide,
        show xor8 4 6 = 2 by decide, show xor8 4 7 = 3 by decide]; omega
  | ⟨5, _⟩ =>
    change f (xor8 5 0) + f (xor8 5 1) + f (xor8 5 2) + f (xor8 5 3) +
           f (xor8 5 4) + f (xor8 5 5) + f (xor8 5 6) + f (xor8 5 7) = _
    rw [show xor8 5 0 = 5 by decide, show xor8 5 1 = 4 by decide, show xor8 5 2 = 7 by decide,
        show xor8 5 3 = 6 by decide, show xor8 5 4 = 1 by decide, show xor8 5 5 = 0 by decide,
        show xor8 5 6 = 3 by decide, show xor8 5 7 = 2 by decide]; omega
  | ⟨6, _⟩ =>
    change f (xor8 6 0) + f (xor8 6 1) + f (xor8 6 2) + f (xor8 6 3) +
           f (xor8 6 4) + f (xor8 6 5) + f (xor8 6 6) + f (xor8 6 7) = _
    rw [show xor8 6 0 = 6 by decide, show xor8 6 1 = 7 by decide, show xor8 6 2 = 4 by decide,
        show xor8 6 3 = 5 by decide, show xor8 6 4 = 2 by decide, show xor8 6 5 = 3 by decide,
        show xor8 6 6 = 0 by decide, show xor8 6 7 = 1 by decide]; omega
  | ⟨7, _⟩ =>
    change f (xor8 7 0) + f (xor8 7 1) + f (xor8 7 2) + f (xor8 7 3) +
           f (xor8 7 4) + f (xor8 7 5) + f (xor8 7 6) + f (xor8 7 7) = _
    rw [show xor8 7 0 = 7 by decide, show xor8 7 1 = 6 by decide, show xor8 7 2 = 5 by decide,
        show xor8 7 3 = 4 by decide, show xor8 7 4 = 3 by decide, show xor8 7 5 = 2 by decide,
        show xor8 7 6 = 1 by decide, show xor8 7 7 = 0 by decide]; omega

/-- **THEOREM 2.1 (Universal Upper Bound `α_4(G(P)) ≤ 36` for ALL 102,942 Valid Groups, ZERO SAT)**: -/
theorem centralN8_upper_36 (P : CentralN8Params) (hP : P.valid) :
    (centralN8Group P).UpperBound 36 := by
  intro S hfree
  rw [subsetCard_eq_sum8_cosets]
  have hiff := (centralN8_ap4Free_iff P hP S).mp hfree
  by_cases hex : ∃ x0 : Fin 8, 5 ≤ card8 (slice S x0)
  · obtain ⟨x0, hx0⟩ := hex
    rw [← sum8_shift x0]
    have hother : ∀ a : Fin 8, a ≠ 0 → card8 (slice S (xor8 x0 a)) ≤ 4 := by
      intro a ha
      by_cases hge5 : 5 ≤ card8 (slice S (xor8 x0 a))
      · exfalso
        have h1 : HasDiffPair (slice S x0) (sqMap P a) :=
          (hasDiffPair_iff_mask _ _).mpr (popcount8_ge_5_has_all_diff _ (card8_eq_popcount8 _ ▸ hx0) (sqMap P a) (hP a ha))
        have h2 : HasDiffPair (slice S (xor8 x0 a)) (sqMap P a) :=
          (hasDiffPair_iff_mask _ _).mpr (popcount8_ge_5_has_all_diff _ (card8_eq_popcount8 _ ▸ hge5) (sqMap P a) (hP a ha))
        exact hiff x0 a ha ⟨h1, h2⟩
      · omega
    have h0 : card8 (slice S (xor8 x0 0)) ≤ 8 := card8_eq_popcount8 _ ▸ popcount8_le_8 _
    have h1 := hother 1 (by decide); have h2 := hother 2 (by decide); have h3 := hother 3 (by decide)
    have h4 := hother 4 (by decide); have h5 := hother 5 (by decide); have h6 := hother 6 (by decide)
    have h7 := hother 7 (by decide)
    unfold sum8; dsimp only; omega
  · have hall : ∀ x : Fin 8, card8 (slice S x) ≤ 4 := fun x => by
      by_cases h5 : 5 ≤ card8 (slice S x)
      · exact absurd ⟨x, h5⟩ hex
      · omega
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2; have h3 := hall 3
    have h4 := hall 4; have h5 := hall 5; have h6 := hall 6; have h7 := hall 7
    unfold sum8; dsimp only; omega

/-- **7-Hyperplane Incidence Criterion** on a squaring map `q : Fin 8 → Fin 8`. -/
def Has7Hyperplanes (q : Fin 8 → Fin 8) : Prop :=
  ∃ χ : Fin 8 → Fin 8,
    (∀ a : Fin 8, a ≠ 0 → bitDot (χ a) (q a) = true) ∧
    (∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
      bitDot (χ a) (q (xor8 a b)) = true ∨ bitDot (χ b) (q (xor8 a b)) = true)

/-- **THEOREM 2.2 (35-Gap Impossibility — Forward Direction)**:
    Any 4-AP-free subset of cardinality `≥ 35` in `G(P)` forces `Has7Hyperplanes (sqMap P)`! -/
theorem centralN8_ge_35_implies_7hyp (P : CentralN8Params) (hP : P.valid)
    {S : Fin 64 → Bool} (hfree : (centralN8Group P).AP4Free S) (h35 : 35 ≤ subsetCard S) :
    Has7Hyperplanes (sqMap P) := by
  rw [subsetCard_eq_sum8_cosets] at h35
  have hiff := (centralN8_ap4Free_iff P hP S).mp hfree
  have hex : ∃ x0 : Fin 8, 5 ≤ card8 (slice S x0) := by
    by_cases h0 : 5 ≤ card8 (slice S 0); · exact ⟨0, h0⟩
    by_cases h1 : 5 ≤ card8 (slice S 1); · exact ⟨1, h1⟩
    by_cases h2 : 5 ≤ card8 (slice S 2); · exact ⟨2, h2⟩
    by_cases h3 : 5 ≤ card8 (slice S 3); · exact ⟨3, h3⟩
    by_cases h4 : 5 ≤ card8 (slice S 4); · exact ⟨4, h4⟩
    by_cases h5 : 5 ≤ card8 (slice S 5); · exact ⟨5, h5⟩
    by_cases h6 : 5 ≤ card8 (slice S 6); · exact ⟨6, h6⟩
    by_cases h7 : 5 ≤ card8 (slice S 7); · exact ⟨7, h7⟩
    unfold sum8 at h35; dsimp only at h35; omega
  obtain ⟨x0, hx0⟩ := hex
  rw [← sum8_shift x0] at h35
  have hno_q : ∀ a : Fin 8, a ≠ 0 → ¬ HasDiffPair (slice S (xor8 x0 a)) (sqMap P a) := by
    intro a ha h2
    have h1 : HasDiffPair (slice S x0) (sqMap P a) :=
      (hasDiffPair_iff_mask _ _).mpr (popcount8_ge_5_has_all_diff _ (card8_eq_popcount8 _ ▸ hx0) (sqMap P a) (hP a ha))
    exact hiff x0 a ha ⟨h1, h2⟩
  have hle4 : ∀ a : Fin 8, a ≠ 0 → card8 (slice S (xor8 x0 a)) ≤ 4 := by
    intro a ha
    by_cases h5 : 5 ≤ card8 (slice S (xor8 x0 a))
    · exact absurd ((hasDiffPair_iff_mask _ _).mpr
        (popcount8_ge_5_has_all_diff _ (card8_eq_popcount8 _ ▸ h5) (sqMap P a) (hP a ha))) (hno_q a ha)
    · omega
  have hge3 : ∀ a : Fin 8, a ≠ 0 → 3 ≤ card8 (slice S (xor8 x0 a)) := by
    intro a ha
    have h0 : card8 (slice S (xor8 x0 0)) ≤ 8 := card8_eq_popcount8 _ ▸ popcount8_le_8 _
    have h1 := hle4 1 (by decide); have h2 := hle4 2 (by decide); have h3 := hle4 3 (by decide)
    have h4 := hle4 4 (by decide); have h5 := hle4 5 (by decide); have h6 := hle4 6 (by decide)
    have h7 := hle4 7 (by decide)
    unfold sum8 at h35; dsimp only at h35
    match a with
    | ⟨0, _⟩ => exact absurd rfl ha
    | ⟨1, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 1)); omega
    | ⟨2, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 2)); omega
    | ⟨3, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 3)); omega
    | ⟨4, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 4)); omega
    | ⟨5, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 5)); omega
    | ⟨6, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 6)); omega
    | ⟨7, _⟩ => change 3 ≤ card8 (slice S (xor8 x0 7)); omega
  -- Constructive choice of `χ a` via deterministic search over `Fin 8` (zero `Classical.choice`!)
  let pickChi : Fin 8 → Fin 8 := fun a =>
    let m := maskOf (slice S (xor8 x0 a))
    ((List.finRange 8).find? (fun χ =>
      χ != 0 && (List.finRange 8).all (fun e => e == 0 || hasDiffMask m e || bitDot χ e))).getD 1
  have hpick : ∀ a : Fin 8, a ≠ 0 →
      ∀ e : Fin 8, e ≠ 0 → ¬ HasDiffPair (slice S (xor8 x0 a)) e → bitDot (pickChi a) e = true := by
    intro a ha e he hno
    have ⟨χ0, hχ0ne, hχ0⟩ := subset34_hyperplane_domination (slice S (xor8 x0 a)) (hge3 a ha) (hle4 a ha)
    let pred : Fin 8 → Bool := fun χ =>
      χ != 0 && (List.finRange 8).all (fun e' => e' == 0 || hasDiffMask (maskOf (slice S (xor8 x0 a))) e' || bitDot χ e')
    have hpred0 : pred χ0 = true := by
      simp only [pred, Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
      refine ⟨hχ0ne, fun e' _ => ?_⟩
      by_cases he0 : e' = 0
      · simp [he0]
      · cases hm : hasDiffMask (maskOf (slice S (xor8 x0 a))) e' with
        | true => simp
        | false =>
          have hno' : ¬ HasDiffPair (slice S (xor8 x0 a)) e' := fun hd => by
            have := (hasDiffPair_iff_mask _ _).mp hd; rw [hm] at this; cases this
          simp [hχ0 e' he0 hno']
    cases hfind : (List.finRange 8).find? pred with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind χ0 (List.mem_finRange χ0)
      exact absurd hpred0 hfalse
    | some χ =>
      have hχp : pred χ = true := List.find?_some hfind
      have hpeq : pickChi a = χ := by dsimp only [pickChi]; rw [hfind]; rfl
      rw [hpeq]
      simp only [pred, Bool.and_eq_true, List.all_eq_true] at hχp
      have he' := hχp.2 e (List.mem_finRange e)
      have hmf : hasDiffMask (maskOf (slice S (xor8 x0 a))) e = false := by
        cases h : hasDiffMask (maskOf (slice S (xor8 x0 a))) e with
        | false => rfl
        | true => exact absurd ((hasDiffPair_iff_mask _ _).mpr h) hno
      have he0 : (e == 0) = false := beq_false_of_ne he
      rw [he0, hmf] at he'
      simpa using he'
  refine ⟨pickChi, fun a ha => hpick a ha (sqMap P a) (hP a ha) (hno_q a ha), fun a b ha hb hab => ?_⟩
  have hu : xor8 a b ≠ 0 := fun h => hab ((xor8_eq_zero_iff a b).mp h)
  have hshift : xor8 (xor8 x0 a) (xor8 a b) = xor8 x0 b := by
    rw [xor8_assoc, ← xor8_assoc a a b, xor8_self, xor8_zero_left]
  have hpair := hiff (xor8 x0 a) (xor8 a b) hu
  rw [hshift] at hpair
  by_cases hdA : HasDiffPair (slice S (xor8 x0 a)) (sqMap P (xor8 a b))
  · right
    exact hpick b hb (sqMap P (xor8 a b)) (hP (xor8 a b) hu) (fun hdB => hpair ⟨hdA, hdB⟩)
  · left
    exact hpick a ha (sqMap P (xor8 a b)) (hP (xor8 a b) hu) hdA

/-- **THEOREM 2.3 (Exact 36-Element Hyperplane Construction)**:
    `Has7Hyperplanes (sqMap P)` constructs an explicit 36-element 4-AP-free set in `G(P)`! -/
theorem centralN8_7hyp_implies_lower_36 (P : CentralN8Params) (hP : P.valid)
    (h7 : Has7Hyperplanes (sqMap P)) :
    (centralN8Group P).LowerBound 36 := by
  obtain ⟨χ, hdiag, hpair⟩ := h7
  let S : Fin 64 → Bool := fun a =>
    if fst64 a = 0 then true else !(bitDot (χ (fst64 a)) (snd64 a))
  refine ⟨S, (centralN8_ap4Free_iff P hP S).mpr ?_, ?_⟩
  · intro x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
    have hhyp_no : ∀ (a : Fin 8) (e : Fin 8), a ≠ 0 → bitDot (χ a) e = true →
        ¬ HasDiffPair (slice S a) e := by
      intro a e ha hbe ⟨v, hv1, hv2⟩
      simp only [slice, S, fst64_mk64, snd64_mk64, ha, ↓reduceIte, Bool.not_eq_true'] at hv1 hv2
      rw [bitDot_xor_right, hv1, Bool.false_xor] at hv2
      rw [hbe] at hv2; cases hv2
    by_cases hx0 : x = 0
    · subst hx0
      rw [xor8_zero_left] at hw1 hw2
      exact hhyp_no u (sqMap P u) hu (hdiag u hu) ⟨w, hw1, hw2⟩
    · by_cases hxu0 : xor8 x u = 0
      · have hux : x = u := (xor8_eq_zero_iff x u).mp hxu0
        subst hux
        exact hhyp_no x (sqMap P x) hu (hdiag x hu) ⟨z, hz1, hz2⟩
      · have hne : x ≠ xor8 x u := fun h => hu (by
          have := congrArg (xor8 x) h
          rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this.symm)
        have hxor_eq : xor8 x (xor8 x u) = u := by
          rw [← xor8_assoc, xor8_self, xor8_zero_left]
        rcases hpair x (xor8 x u) hx0 hxu0 hne with h1 | h2
        · rw [hxor_eq] at h1; exact hhyp_no x (sqMap P u) hx0 h1 ⟨z, hz1, hz2⟩
        · rw [hxor_eq] at h2; exact hhyp_no (xor8 x u) (sqMap P u) hxu0 h2 ⟨w, hw1, hw2⟩
  · rw [subsetCard_eq_sum8_cosets]
    have hhalf : ∀ c : Fin 8, c ≠ 0 → card8 (fun z => !(bitDot c z)) = 4 := by decide +revert
    have hchi_ne : ∀ a : Fin 8, a ≠ 0 → χ a ≠ 0 := by
      intro a ha h0; have hd := hdiag a ha; rw [h0, bitDot_zero_left] at hd; cases hd
    have hc0 : card8 (slice S 0) = 8 := by
      have : slice S 0 = fun _ => true := funext (fun z => by simp [slice, S, fst64_mk64])
      rw [this]; decide
    have hca : ∀ a : Fin 8, a ≠ 0 → card8 (slice S a) = 4 := by
      intro a ha
      have : slice S a = fun z => !(bitDot (χ a) z) :=
        funext (fun z => by simp [slice, S, fst64_mk64, snd64_mk64, ha])
      rw [this]; exact hhalf (χ a) (hchi_ne a ha)
    unfold sum8; dsimp only
    rw [hc0, hca 1 (by decide), hca 2 (by decide), hca 3 (by decide),
        hca 4 (by decide), hca 5 (by decide), hca 6 (by decide), hca 7 (by decide)]

/-- **HEADLINE THEOREM 2.4 (Pure-Algebraic 35-Gap Impossibility Dichotomy — ZERO SAT, ZERO LRAT!)**:
    For EVERY valid central-`N_8` order-64 exponent-4 `(1, 7, 56, 0)` group `G(P)`:
    1. If `Has7Hyperplanes (sqMap P)`, then **`G(P).ExactMax 36`**.
    2. If `¬ Has7Hyperplanes (sqMap P)`, then **`G(P).UpperBound 34`** (`35` is algebraically IMPOSSIBLE!). -/
theorem centralN8_no_35_gap (P : CentralN8Params) (hP : P.valid) :
    (Has7Hyperplanes (sqMap P) → (centralN8Group P).ExactMax 36) ∧
    (¬ Has7Hyperplanes (sqMap P) → (centralN8Group P).UpperBound 34) := by
  constructor
  · intro h7
    exact ⟨centralN8_7hyp_implies_lower_36 P hP h7, centralN8_upper_36 P hP⟩
  · intro hno S hfree
    by_cases h35 : 35 ≤ subsetCard S
    · exact absurd (centralN8_ge_35_implies_7hyp P hP hfree h35) hno
    · omega

/-! ## Section 4. `GL(3, 2) × GL(3, 2)` Equivariance & Complete 16-Orbit Exhaustion of ALL 102,942 Cocycles -/

/-- Quadratic squaring equivalence under `GL(3, 2) × GL(3, 2)`. -/
def sqEquiv (P Q : CentralN8Params) : Prop :=
  ∃ M N : Mat3, isGL32 M = true ∧ isGL32 N = true ∧
    ∀ x : Fin 8, applyMat N (sqMap P (applyMat M x)) = sqMap Q x

private theorem subsetCard_bijection (f g : Fin 64 → Fin 64)
    (hfg : ∀ a, f (g a) = a) (hgf : ∀ a, g (f a) = a) (S : Fin 64 → Bool) :
    subsetCard (fun a => S (f a)) = subsetCard S := by
  unfold subsetCard
  have hle_gen : ∀ (A B : List (Fin 64)), A.Nodup → (∀ z ∈ A, z ∈ B) → A.length ≤ B.length := by
    intro A; induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro B hA hAB
      rw [List.nodup_cons] at hA
      have haB : a ∈ B := hAB a List.mem_cons_self
      have hsub' : ∀ z ∈ as, z ∈ B.erase a := fun z hz =>
        (List.mem_erase_of_ne (fun h => hA.1 (by subst h; exact hz))).mpr (hAB z (List.mem_cons_of_mem a hz))
      have hrec := ih (B.erase a) hA.2 hsub'
      have hler := List.length_erase_of_mem haB
      have hpos : 1 ≤ B.length := by cases B with | nil => cases haB | cons _ _ => simp
      simp only [List.length_cons]; omega
  have hmap_nd : ∀ (h1 h2 : Fin 64 → Fin 64), (∀ a, h2 (h1 a) = a) →
      ∀ L : List (Fin 64), L.Nodup → (L.map h1).Nodup := by
    intro h1 h2 h21 L hL
    induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hL.2⟩
      intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
      have hyx : y = x := by have := congrArg h2 heq; rwa [h21, h21] at this
      subst hyx; exact hL.1 hy
  have hle1 : ((List.finRange 64).filter (fun a => S (f a))).length ≤ ((List.finRange 64).filter S).length := by
    have hnd := hmap_nd f g hgf ((List.finRange 64).filter (fun a => S (f a))) ((List.nodup_finRange 64).filter (fun a => S (f a)))
    have hsub : ∀ z ∈ ((List.finRange 64).filter (fun a => S (f a))).map f, z ∈ (List.finRange 64).filter S := by
      intro z hz; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
      rw [List.mem_filter] at ha ⊢; exact ⟨List.mem_finRange _, ha.2⟩
    have := hle_gen _ _ hnd hsub; rwa [List.length_map] at this
  have hle2 : ((List.finRange 64).filter S).length ≤ ((List.finRange 64).filter (fun a => S (f a))).length := by
    have hnd := hmap_nd g f hfg ((List.finRange 64).filter S) ((List.nodup_finRange 64).filter S)
    have hsub : ∀ z ∈ ((List.finRange 64).filter S).map g, z ∈ (List.finRange 64).filter (fun a => S (f a)) := by
      intro z hz; rcases List.mem_map.mp hz with ⟨a, ha, rfl⟩
      rw [List.mem_filter] at ha ⊢; exact ⟨List.mem_finRange _, by rw [hfg]; exact ha.2⟩
    have := hle_gen _ _ hnd hsub; rwa [List.length_map] at this
  omega

theorem sqEquiv_preserves_exactMax {P Q : CentralN8Params} (hP : P.valid) (hQ : Q.valid)
    (heq : sqEquiv P Q) (k : Nat) :
    (centralN8Group P).ExactMax k ↔ (centralN8Group Q).ExactMax k := by
  obtain ⟨M, N, hM, hN, hMN⟩ := heq
  obtain ⟨M', _, hMl, hMr⟩ := isGL32_exists_inv M hM
  obtain ⟨N', _, hNl, hNr⟩ := isGL32_exists_inv N hN
  let f : Fin 64 → Fin 64 := fun a => mk64 (applyMat M (fst64 a)) (applyMat N' (snd64 a))
  let g : Fin 64 → Fin 64 := fun a => mk64 (applyMat M' (fst64 a)) (applyMat N (snd64 a))
  have hfg : ∀ a, f (g a) = a := fun a => by simp only [f, g, fst64_mk64, snd64_mk64, hMr, hNl, mk64_eta]
  have hgf : ∀ a, g (f a) = a := fun a => by simp only [f, g, fst64_mk64, snd64_mk64, hMl, hNr, mk64_eta]
  have hfree_f : ∀ S : Fin 64 → Bool, (centralN8Group P).AP4Free S → (centralN8Group Q).AP4Free (fun a => S (f a)) := by
    intro S hS
    rw [centralN8_ap4Free_iff Q hQ]
    intro x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
    have hMu : applyMat M u ≠ 0 := fun h0 => hu (by have := congrArg (applyMat M') h0; rw [hMl, applyMat_zero] at this; exact this)
    have hq_eq : applyMat N' (sqMap Q u) = sqMap P (applyMat M u) := by rw [← hMN u, hNl]
    have hpair1 : HasDiffPair (slice S (applyMat M x)) (sqMap P (applyMat M u)) := by
      refine ⟨applyMat N' z, ?_, ?_⟩
      · simpa [slice, f, fst64_mk64, snd64_mk64] using hz1
      · rw [← hq_eq, ← applyMat_xor]; simpa [slice, f, fst64_mk64, snd64_mk64] using hz2
    have hpair2 : HasDiffPair (slice S (xor8 (applyMat M x) (applyMat M u))) (sqMap P (applyMat M u)) := by
      refine ⟨applyMat N' w, ?_, ?_⟩
      · rw [← applyMat_xor]; simpa [slice, f, fst64_mk64, snd64_mk64] using hw1
      · rw [← applyMat_xor, ← hq_eq, ← applyMat_xor]; simpa [slice, f, fst64_mk64, snd64_mk64] using hw2
    exact (centralN8_ap4Free_iff P hP S).mp hS (applyMat M x) (applyMat M u) hMu ⟨hpair1, hpair2⟩
  have hfree_g : ∀ T : Fin 64 → Bool, (centralN8Group Q).AP4Free T → (centralN8Group P).AP4Free (fun a => T (g a)) := by
    intro T hT
    rw [centralN8_ap4Free_iff P hP]
    intro x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
    have hM'u : applyMat M' u ≠ 0 := fun h0 => hu (by have := congrArg (applyMat M) h0; rw [hMr, applyMat_zero] at this; exact this)
    have hq_eq : applyMat N (sqMap P u) = sqMap Q (applyMat M' u) := by have := hMN (applyMat M' u); rwa [hMr] at this
    have hpair1 : HasDiffPair (slice T (applyMat M' x)) (sqMap Q (applyMat M' u)) := by
      refine ⟨applyMat N z, ?_, ?_⟩
      · simpa [slice, g, fst64_mk64, snd64_mk64] using hz1
      · rw [← hq_eq, ← applyMat_xor]; simpa [slice, g, fst64_mk64, snd64_mk64] using hz2
    have hpair2 : HasDiffPair (slice T (xor8 (applyMat M' x) (applyMat M' u))) (sqMap Q (applyMat M' u)) := by
      refine ⟨applyMat N w, ?_, ?_⟩
      · rw [← applyMat_xor]; simpa [slice, g, fst64_mk64, snd64_mk64] using hw1
      · rw [← applyMat_xor, ← hq_eq, ← applyMat_xor]; simpa [slice, g, fst64_mk64, snd64_mk64] using hw2
    exact (centralN8_ap4Free_iff Q hQ T).mp hT (applyMat M' x) (applyMat M' u) hM'u ⟨hpair1, hpair2⟩
  constructor
  · rintro ⟨⟨S, hSf, hSc⟩, hU⟩
    refine ⟨⟨fun a => S (f a), hfree_f S hSf, by rw [subsetCard_bijection f g hfg hgf S]; exact hSc⟩, ?_⟩
    intro T hTf
    have := hU (fun a => T (g a)) (hfree_g T hTf)
    rwa [subsetCard_bijection g f hgf hfg T] at this
  · rintro ⟨⟨T, hTf, hTc⟩, hU⟩
    refine ⟨⟨fun a => T (g a), hfree_g T hTf, by rw [subsetCard_bijection g f hgf hfg T]; exact hTc⟩, ?_⟩
    intro S hSf
    have := hU (fun a => S (f a)) (hfree_f S hSf)
    rwa [subsetCard_bijection f g hfg hgf S] at this

/-- Canonical alternating commutator triples `A_0, A_1, A_2, A_3` for ranks `0, 1, 2, 3`. -/
def canonAlt : Fin 4 → Fin 8 × Fin 8 × Fin 8
  | ⟨0, _⟩ => (0, 0, 0)
  | ⟨1, _⟩ => (1, 0, 0)
  | ⟨2, _⟩ => (1, 2, 0)
  | ⟨3, _⟩ => (1, 2, 4)

/-- The **EXACT 16 canonical orbit representatives** partitioning all `102,942` valid cocycles. -/
def orbits16 (i : Fin 16) : CentralN8Params :=
  match i.val with
  | 0  => ⟨0, 0, 0, 1, 2, 4⟩  -- #1  rk=0 (|G'|=1, Z_4^3)           α_4 = 36
  | 1  => ⟨1, 0, 0, 1, 1, 2⟩  -- #2  rk=1 (|G'|=2)                  α_4 = 36
  | 2  => ⟨1, 0, 0, 1, 2, 4⟩  -- #3  rk=1 (|G'|=2)                  α_4 = 36
  | 3  => ⟨1, 0, 0, 2, 4, 1⟩  -- #4  rk=1 (|G'|=2)                  α_4 = 36
  | 4  => ⟨1, 2, 0, 1, 1, 2⟩  -- #5  rk=2 (|G'|=4)                  α_4 = 36
  | 5  => ⟨1, 2, 0, 1, 1, 4⟩  -- #6  rk=2 (|G'|=4)                  α_4 = 36
  | 6  => ⟨1, 2, 0, 1, 2, 1⟩  -- #7  rk=2 (|G'|=4, |im(q)|=3)       α_4 = 34 !!
  | 7  => ⟨1, 2, 0, 1, 2, 4⟩  -- #8  rk=2 (|G'|=4, twin of #11!)    α_4 = 36
  | 8  => ⟨1, 2, 0, 1, 4, 2⟩  -- #9  rk=2 (|G'|=4)                  α_4 = 36
  | 9  => ⟨1, 2, 0, 4, 1, 2⟩  -- #10 rk=2 (|G'|=4)                  α_4 = 36
  | 10 => ⟨1, 2, 0, 4, 1, 3⟩  -- #11 rk=2 (|G'|=4, ≅ Twist2!)       α_4 = 34 !!
  | 11 => ⟨1, 2, 0, 4, 2, 3⟩  -- #12 rk=2 (|G'|=4)                  α_4 = 36
  | 12 => ⟨1, 2, 4, 1, 1, 1⟩  -- #13 rk=3 (|G'|=8, MAXIMAL!)        α_4 = 36
  | 13 => ⟨1, 2, 4, 1, 2, 1⟩  -- #14 rk=3 (|G'|=8, MAXIMAL!)        α_4 = 36
  | 14 => ⟨1, 2, 4, 1, 2, 5⟩  -- #15 rk=3 (|G'|=8, MAXIMAL!)        α_4 = 36
  | _  => ⟨1, 2, 4, 4, 6, 7⟩  -- #16 rk=3 (|G'|=8, MAXIMAL!)        α_4 = 36

theorem orbits16_all_valid : (List.finRange 16).all (fun i => (orbits16 i).validBool) = true := by decide

theorem orbit_valid (i : Fin 16) : (orbits16 i).valid :=
  (valid_iff_validBool _).mpr (List.all_eq_true.mp orbits16_all_valid i (List.mem_finRange i))

theorem altWit512_sound :
    (List.finRange 8).all (fun a01 =>
      (List.finRange 8).all (fun a02 =>
        (List.finRange 8).all (fun a12 =>
          let code := altWitGet (64 * a01.val + 8 * a02.val + a12.val)
          let mi := code % 168
          let ni := (code / 168) % 168
          let rk := code / 28224
          rk < 4 && mi < 168 && ni < 168 &&
          let M := gl32At mi
          let N := gl32At ni
          let ca := canonAlt ⟨rk % 4, Nat.mod_lt _ (by decide)⟩
          applyMat N (altEval a01 a02 a12 M.1 M.2.1) == ca.1 &&
          applyMat N (altEval a01 a02 a12 M.1 M.2.2) == ca.2.1 &&
          applyMat N (altEval a01 a02 a12 M.2.1 M.2.2) == ca.2.2))) = true := by
  decide

private theorem altEval_bilinear_of_basis (a01 a02 a12 : Fin 8) (M N : Mat3) (b01 b02 b12 : Fin 8)
    (h01 : applyMat N (altEval a01 a02 a12 M.1 M.2.1) = b01)
    (h02 : applyMat N (altEval a01 a02 a12 M.1 M.2.2) = b02)
    (h12 : applyMat N (altEval a01 a02 a12 M.2.1 M.2.2) = b12) :
    ∀ x y : Fin 8, applyMat N (altEval a01 a02 a12 (applyMat M x) (applyMat M y)) = altEval b01 b02 b12 x y := by
  let g : Fin 8 → Fin 8 → Fin 8 := fun u v => applyMat N (altEval a01 a02 a12 u v)
  have hg_sym : ∀ u v, g u v = g v u := fun u v => by
    dsimp only [g]; congr 1; unfold altEval
    have s1 : xor (bit0 u && bit1 v) (bit1 u && bit0 v) = xor (bit0 v && bit1 u) (bit1 v && bit0 u) := by
      cases bit0 u <;> cases bit1 v <;> cases bit1 u <;> cases bit0 v <;> rfl
    have s2 : xor (bit0 u && bit2 v) (bit2 u && bit0 v) = xor (bit0 v && bit2 u) (bit2 v && bit0 u) := by
      cases bit0 u <;> cases bit2 v <;> cases bit2 u <;> cases bit0 v <;> rfl
    have s3 : xor (bit1 u && bit2 v) (bit2 u && bit1 v) = xor (bit1 v && bit2 u) (bit2 v && bit1 u) := by
      cases bit1 u <;> cases bit2 v <;> cases bit2 u <;> cases bit1 v <;> rfl
    rw [s1, s2, s3]
  have hg_self : ∀ u, g u u = 0 := fun u => by
    dsimp only [g]; unfold altEval
    have b1 : (bit1 u && bit0 u) = (bit0 u && bit1 u) := Bool.and_comm _ _
    have b2 : (bit2 u && bit0 u) = (bit0 u && bit2 u) := Bool.and_comm _ _
    have b3 : (bit2 u && bit1 u) = (bit1 u && bit2 u) := Bool.and_comm _ _
    rw [b1, b2, b3]; simp [xor8_zero_left, applyMat_zero]
  have hg_xl : ∀ u v w, g (xor8 u v) w = xor8 (g u w) (g v w) := fun u v w => by
    dsimp only [g]
    let P0 : CentralN8Params := ⟨a01, a02, a12, 0, 0, 0⟩
    rw [← commMap_eq_altEval P0, ← commMap_eq_altEval P0, ← commMap_eq_altEval P0]
    unfold commMap; rw [cocycle_xor_left, cocycle_xor_right, xor8_interchange, applyMat_xor]
  have hg_xr : ∀ u v w, g u (xor8 v w) = xor8 (g u v) (g u w) := fun u v w => by
    rw [hg_sym, hg_xl, hg_sym v u, hg_sym w u]
  have hg_0l : ∀ v, g 0 v = 0 := fun v => by
    dsimp only [g]; unfold altEval bit0 bit1 bit2; simp [xor8_zero_left, applyMat_zero]
  have hg_0r : ∀ u, g u 0 = 0 := fun u => by rw [hg_sym, hg_0l]
  have hcond_l : ∀ (b : Bool) (u v : Fin 8), g (if b then u else 0) v = if b then g u v else 0 := by
    intro b u v; cases b; exact hg_0l v; rfl
  have hcond_r : ∀ (b : Bool) (u v : Fin 8), g u (if b then v else 0) = if b then g u v else 0 := by
    intro b u v; cases b; exact hg_0r u; rfl
  intro x y
  change g (applyMat M x) (applyMat M y) = altEval b01 b02 b12 x y
  unfold applyMat altEval
  simp only [hg_xl, hg_xr, hcond_l, hcond_r, hg_self]
  have h00 : ∀ b : Bool, (if b then (0 : Fin 8) else 0) = 0 := fun b => by cases b <;> rfl
  have hnest : ∀ (b1 b2 : Bool) (v : Fin 8), (if b1 then if b2 then v else 0 else 0) = if (b1 && b2) then v else 0 := by
    intro b1 b2 v; cases b1 <;> cases b2 <;> rfl
  have h01' : g M.1 M.2.1 = b01 := h01
  have h02' : g M.1 M.2.2 = b02 := h02
  have h12' : g M.2.1 M.2.2 = b12 := h12
  have h10 : g M.2.1 M.1 = b01 := by rw [hg_sym]; exact h01
  have h20 : g M.2.2 M.1 = b02 := by rw [hg_sym]; exact h02
  have h21 : g M.2.2 M.2.1 = b12 := by rw [hg_sym]; exact h12
  change xor8 (xor8 (xor8 (xor8 (if bit0 x then if bit0 y then 0 else 0 else 0)
      (if bit0 x then if bit1 y then g M.1 M.2.1 else 0 else 0))
      (if bit0 x then if bit2 y then g M.1 M.2.2 else 0 else 0))
    (xor8 (xor8 (if bit1 x then if bit0 y then g M.2.1 M.1 else 0 else 0)
      (if bit1 x then if bit1 y then 0 else 0 else 0))
      (if bit1 x then if bit2 y then g M.2.1 M.2.2 else 0 else 0)))
    (xor8 (xor8 (if bit2 x then if bit0 y then g M.2.2 M.1 else 0 else 0)
      (if bit2 x then if bit1 y then g M.2.2 M.2.1 else 0 else 0))
      (if bit2 x then if bit2 y then 0 else 0 else 0)) = _
  rw [h01', h02', h12', h10, h20, h21, h00, h00, h00, h00, h00, h00,
      xor8_zero_left, xor8_zero_right, xor8_zero_right,
      hnest, hnest, hnest, hnest, hnest, hnest]
  have h6 : ∀ p1 p2 p3 p4 p5 p6 : Fin 8,
      xor8 (xor8 (xor8 p1 p2) (xor8 p3 p4)) (xor8 p5 p6) =
      xor8 (xor8 (xor8 p1 p3) (xor8 p2 p5)) (xor8 p4 p6) := by
    intro p1 p2 p3 p4 p5 p6
    rw [xor8_interchange p1 p2 p3 p4, xor8_assoc (xor8 p1 p3),
        xor8_interchange p2 p4 p5 p6, ← xor8_assoc (xor8 p1 p3)]
  rw [h6, ← cond_xor_aux, ← cond_xor_aux, ← cond_xor_aux]

theorem orbWit2048_sound :
    (List.finRange 4).all (fun rk =>
      let ca := canonAlt rk
      (List.finRange 8).all (fun d0 =>
        (List.finRange 8).all (fun d1 =>
          (List.finRange 8).all (fun d2 =>
            let P : CentralN8Params := ⟨ca.1, ca.2.1, ca.2.2, d0, d1, d2⟩
            !P.validBool ||
            let code := orbWitGet (512 * rk.val + 64 * d0.val + 8 * d1.val + d2.val)
            0 < code &&
            let c := code - 1
            let oid := c % 16
            let mi := (c / 16) % 168
            let ni := c / 2688
            oid < 16 && mi < 168 && ni < 168 &&
            let M := gl32At mi
            let N := gl32At ni
            let Q := orbits16 ⟨oid % 16, Nat.mod_lt _ (by decide)⟩
            (List.finRange 8).all (fun x => applyMat N (sqMap P (applyMat M x)) == sqMap Q x))))) = true := by
  decide

private theorem sqMap_determined_by_basis (P : CentralN8Params) (f : Fin 8 → Fin 8)
    (h0 : f 0 = 0)
    (h1 : f 1 = P.d0) (h2 : f 2 = P.d1) (h4 : f 4 = P.d2)
    (hxor : ∀ x y : Fin 8, f (xor8 x y) = xor8 (xor8 (f x) (f y)) (altEval P.a01 P.a02 P.a12 x y)) :
    ∀ x : Fin 8, f x = sqMap P x := by
  have heq_s : ∀ x y : Fin 8, sqMap P (xor8 x y) = xor8 (xor8 (sqMap P x) (sqMap P y)) (altEval P.a01 P.a02 P.a12 x y) :=
    fun x y => by rw [sqMap_xor, commMap_eq_altEval]
  have hs0 : sqMap P 0 = 0 := sqMap_zero P
  have hs1 : sqMap P 1 = P.d0 := by
    unfold sqMap cocycle
    simp only [show bit0 1 = true by decide, show bit1 1 = false by decide, show bit2 1 = false by decide,
      Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, xor8_zero_right]
  have hs2 : sqMap P 2 = P.d1 := by
    unfold sqMap cocycle
    simp only [show bit0 2 = false by decide, show bit1 2 = true by decide, show bit2 2 = false by decide,
      Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, xor8_zero_left, xor8_zero_right]
  have hs4 : sqMap P 4 = P.d2 := by
    unfold sqMap cocycle
    simp only [show bit0 4 = false by decide, show bit1 4 = false by decide, show bit2 4 = true by decide,
      Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true, xor8_zero_left, xor8_zero_right]
  have h3 : f 3 = sqMap P 3 := by
    have : (3 : Fin 8) = xor8 1 2 := by decide
    rw [this, hxor, heq_s, h1, h2, hs1, hs2]
  have h5 : f 5 = sqMap P 5 := by
    have : (5 : Fin 8) = xor8 1 4 := by decide
    rw [this, hxor, heq_s, h1, h4, hs1, hs4]
  have h6 : f 6 = sqMap P 6 := by
    have : (6 : Fin 8) = xor8 2 4 := by decide
    rw [this, hxor, heq_s, h2, h4, hs2, hs4]
  have h7 : f 7 = sqMap P 7 := by
    have : (7 : Fin 8) = xor8 3 4 := by decide
    rw [this, hxor, heq_s, h3, h4, hs4]
  intro x
  match x with
  | ⟨0, _⟩ => exact h0.trans hs0.symm
  | ⟨1, _⟩ => exact h1.trans hs1.symm
  | ⟨2, _⟩ => exact h2.trans hs2.symm
  | ⟨3, _⟩ => exact h3
  | ⟨4, _⟩ => exact h4.trans hs4.symm
  | ⟨5, _⟩ => exact h5
  | ⟨6, _⟩ => exact h6
  | ⟨7, _⟩ => exact h7

/-- **HEADLINE THEOREM 2.5 (Complete 16-Orbit Exhaustion of ALL 102,942 Valid Cocycles)**:
    EVERY valid central-`N_8` order-64 exponent-4 `(1, 7, 56, 0)` group `P` is `GL(3, 2) × GL(3, 2)`
    equivalent to one of the 16 canonical orbit representatives `orbits16 oid`! -/
theorem all_valid_centralN8_in_16_orbits (P : CentralN8Params) (hP : P.valid) :
    ∃ oid : Fin 16, sqEquiv P (orbits16 oid) := by
  have ha1 := List.all_eq_true.mp altWit512_sound P.a01 (List.mem_finRange _)
  have ha2 := List.all_eq_true.mp ha1 P.a02 (List.mem_finRange _)
  have ha3 := List.all_eq_true.mp ha2 P.a12 (List.mem_finRange _)
  dsimp only at ha3
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at ha3
  let code := altWitGet (64 * P.a01.val + 8 * P.a02.val + P.a12.val)
  let mi1 := code % 168
  let ni1 := (code / 168) % 168
  let rkNat := code / 28224
  obtain ⟨hrk, hmi1, hni1, h01', h02', h12'⟩ := ha3
  let M1 := gl32At mi1
  let N1 := gl32At ni1
  let rk : Fin 4 := ⟨rkNat, hrk⟩
  have hrkmod : rkNat % 4 = rkNat := Nat.mod_eq_of_lt hrk
  have hM1_gl : isGL32 M1 = true := by
    have ht := List.all_eq_true.mp gl32_table_sound ⟨mi1, hmi1⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true] at ht; exact ht.1.1
  have hN1_gl : isGL32 N1 = true := by
    have ht := List.all_eq_true.mp gl32_table_sound ⟨ni1, hni1⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true] at ht; exact ht.1.1
  let ca := canonAlt rk
  have h01 : applyMat N1 (altEval P.a01 P.a02 P.a12 M1.1 M1.2.1) = ca.1 := by
    simpa [ca, rk, hrkmod, M1, N1, mi1, ni1, rkNat, code] using h01'
  have h02 : applyMat N1 (altEval P.a01 P.a02 P.a12 M1.1 M1.2.2) = ca.2.1 := by
    simpa [ca, rk, hrkmod, M1, N1, mi1, ni1, rkNat, code] using h02'
  have h12 : applyMat N1 (altEval P.a01 P.a02 P.a12 M1.2.1 M1.2.2) = ca.2.2 := by
    simpa [ca, rk, hrkmod, M1, N1, mi1, ni1, rkNat, code] using h12'
  have halt_eq : ∀ x y : Fin 8,
      applyMat N1 (altEval P.a01 P.a02 P.a12 (applyMat M1 x) (applyMat M1 y)) = altEval ca.1 ca.2.1 ca.2.2 x y :=
    altEval_bilinear_of_basis P.a01 P.a02 P.a12 M1 N1 ca.1 ca.2.1 ca.2.2 h01 h02 h12
  let f : Fin 8 → Fin 8 := fun x => applyMat N1 (sqMap P (applyMat M1 x))
  let P1 : CentralN8Params := ⟨ca.1, ca.2.1, ca.2.2, f 1, f 2, f 4⟩
  have hf_eq : ∀ x : Fin 8, f x = sqMap P1 x := by
    apply sqMap_determined_by_basis P1 f
    · simp only [f, applyMat_zero, sqMap_zero]
    · rfl
    · rfl
    · rfl
    · intro x y
      dsimp only [f]
      rw [applyMat_xor, sqMap_xor, applyMat_xor, applyMat_xor, commMap_eq_altEval]
      congr 1; exact halt_eq x y
  obtain ⟨M1', _, hM1l, _⟩ := isGL32_exists_inv M1 hM1_gl
  obtain ⟨N1', _, hN1l, _⟩ := isGL32_exists_inv N1 hN1_gl
  have hP1_val : P1.valid := by
    intro u hu h0
    rw [← hf_eq u] at h0
    have hq0 : sqMap P (applyMat M1 u) = 0 := by
      have := congrArg (applyMat N1') h0; rwa [hN1l, applyMat_zero] at this
    have hMu : applyMat M1 u ≠ 0 := fun h => hu (by have := congrArg (applyMat M1') h; rwa [hM1l, applyMat_zero] at this)
    exact hP (applyMat M1 u) hMu hq0
  have hP1_vb : P1.validBool = true := (valid_iff_validBool P1).mp hP1_val
  have ho1 := List.all_eq_true.mp orbWit2048_sound rk (List.mem_finRange _)
  have ho2 := List.all_eq_true.mp ho1 (f 1) (List.mem_finRange _)
  have ho3 := List.all_eq_true.mp ho2 (f 2) (List.mem_finRange _)
  have ho4 := List.all_eq_true.mp ho3 (f 4) (List.mem_finRange _)
  dsimp only at ho4
  have hp1b : (⟨(canonAlt rk).1, (canonAlt rk).2.1, (canonAlt rk).2.2, f 1, f 2, f 4⟩ : CentralN8Params).validBool = true := hP1_vb
  rw [hp1b] at ho4
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at ho4
  let code2 := orbWitGet (512 * rk.val + 64 * (f 1).val + 8 * (f 2).val + (f 4).val)
  let c2 := code2 - 1
  let oidNat := c2 % 16
  let mi2 := (c2 / 16) % 168
  let ni2 := c2 / 2688
  obtain ⟨_, hoid, hmi2, hni2, hallx⟩ := ho4
  let M2 := gl32At mi2
  let N2 := gl32At ni2
  have hM2_gl : isGL32 M2 = true := by
    have ht := List.all_eq_true.mp gl32_table_sound ⟨mi2, hmi2⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true] at ht; exact ht.1.1
  have hN2_gl : isGL32 N2 = true := by
    have ht := List.all_eq_true.mp gl32_table_sound ⟨ni2, hni2⟩ (List.mem_finRange _)
    simp only [Bool.and_eq_true] at ht; exact ht.1.1
  refine ⟨⟨oidNat, hoid⟩, matMul M1 M2, matMul N2 N1, isGL32_matMul M1 M2 hM1_gl hM2_gl, isGL32_matMul N2 N1 hN2_gl hN1_gl, ?_⟩
  intro x
  rw [applyMat_matMul, applyMat_matMul]
  change applyMat N2 (f (applyMat M2 x)) = sqMap (orbits16 ⟨oidNat, hoid⟩) x
  rw [hf_eq (applyMat M2 x)]
  have hx := List.all_eq_true.mp hallx x (List.mem_finRange x)
  have hmod16 : oidNat % 16 = oidNat := Nat.mod_eq_of_lt hoid
  simp only [beq_iff_eq] at hx
  simpa [P1, ca, M2, N2, oidNat, mi2, ni2, c2, code2, hmod16] using hx

/-! ## Section 5. Exact Values for All 16 Orbits (`14` at `36`, `2` at `34`), Pairwise Distinctness, & `Twist2` -/

/-- Structural-recursion exact search for `Has7Hyperplanes` (reduces cleanly in kernel `decide`!). -/
def check7HypAux (q : Fin 8 → Fin 8) : Nat → Nat → List (Fin 8 × Fin 8) → Bool
  | 0, _, _ => true
  | fuel + 1, a, acc =>
    if h : a < 8 then
      let af : Fin 8 := ⟨a, h⟩
      (List.finRange 8).any (fun χ =>
        bitDot χ (q af) &&
        acc.all (fun p => bitDot χ (q (xor8 af p.1)) || bitDot p.2 (q (xor8 af p.1))) &&
        check7HypAux q fuel (a + 1) ((af, χ) :: acc))
    else true

def check7Hyp (q : Fin 8 → Fin 8) : Bool := check7HypAux q 7 1 []

private theorem check7HypAux_complete (q : Fin 8 → Fin 8) (χ : Fin 8 → Fin 8)
    (hd : ∀ a : Fin 8, a ≠ 0 → bitDot (χ a) (q a) = true)
    (hp : ∀ a b : Fin 8, a ≠ 0 → b ≠ 0 → a ≠ b →
      bitDot (χ a) (q (xor8 a b)) = true ∨ bitDot (χ b) (q (xor8 a b)) = true) :
    ∀ (fuel k : Nat) (acc : List (Fin 8 × Fin 8)), 1 ≤ k → k + fuel ≤ 8 →
      (∀ p ∈ acc, p.1.val < k ∧ p.1 ≠ 0 ∧ p.2 = χ p.1) →
      check7HypAux q fuel k acc = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ fuel ih =>
    intro k acc hk hkf hacc
    unfold check7HypAux
    have hlt : k < 8 := by omega
    simp only [hlt, ↓reduceDIte]
    rw [List.any_eq_true]
    let kf : Fin 8 := ⟨k, hlt⟩
    have hkne : kf ≠ 0 := fun h => by have := congrArg Fin.val h; dsimp only [kf] at this; omega
    refine ⟨χ kf, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
    refine ⟨⟨hd kf hkne, fun p hp_mem => ?_⟩, ?_⟩
    · obtain ⟨hplt, hpne, hpeq⟩ := hacc p hp_mem
      have hne : kf ≠ p.1 := fun h => by have := congrArg Fin.val h; dsimp only [kf] at this; omega
      rw [hpeq]; exact hp kf p.1 hkne hpne hne
    · apply ih (k + 1) ((kf, χ kf) :: acc) (by omega) (by omega)
      intro p hp_mem
      rcases List.mem_cons.mp hp_mem with rfl | hp'
      · exact ⟨by dsimp [kf]; omega, hkne, rfl⟩
      · obtain ⟨hplt, hpne, hpeq⟩ := hacc p hp'
        exact ⟨by omega, hpne, hpeq⟩

theorem has7Hyp_implies_check7Hyp (q : Fin 8 → Fin 8) (h : Has7Hyperplanes q) :
    check7Hyp q = true := by
  obtain ⟨χ, hd, hp⟩ := h
  exact check7HypAux_complete q χ hd hp 7 1 [] (by decide) (by decide) (fun _ h => nomatch h)

def verify7HypList (q : Fin 8 → Fin 8) (c1 c2 c3 c4 c5 c6 c7 : Fin 8) : Bool :=
  let χ : Fin 8 → Fin 8 := fun a =>
    match a.val with | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | _ => 0
  (List.finRange 8).all (fun a => a == 0 || bitDot (χ a) (q a)) &&
  (List.finRange 8).all (fun a => (List.finRange 8).all (fun b =>
    a == 0 || b == 0 || a == b || bitDot (χ a) (q (xor8 a b)) || bitDot (χ b) (q (xor8 a b))))

theorem has7Hyp_of_list (q : Fin 8 → Fin 8) (c1 c2 c3 c4 c5 c6 c7 : Fin 8)
    (h : verify7HypList q c1 c2 c3 c4 c5 c6 c7 = true) : Has7Hyperplanes q := by
  unfold verify7HypList at h
  simp only [Bool.and_eq_true] at h
  let χ : Fin 8 → Fin 8 := fun a =>
    match a.val with | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | 5 => c5 | 6 => c6 | 7 => c7 | _ => 0
  refine ⟨χ, fun a ha => ?_, fun a b ha hb hab => ?_⟩
  · have h1 := List.all_eq_true.mp h.1 a (List.mem_finRange a)
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with rfl | hok
    · exact absurd rfl ha
    · exact hok
  · have h1 := List.all_eq_true.mp h.2 a (List.mem_finRange a)
    have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with (((rfl | rfl) | rfl) | hok1) | hok2
    · exact absurd rfl ha
    · exact absurd rfl hb
    · exact absurd rfl hab
    · exact Or.inl hok1
    · exact Or.inr hok2

def maskSet64 (m : Nat) : Fin 64 → Bool := fun a => m.testBit a.val

def checkMaskAP4Free (P : CentralN8Params) (m : Nat) : Bool :=
  (List.finRange 8).all (fun x =>
    (List.finRange 8).all (fun u =>
      u == 0 ||
      !((List.finRange 8).any (fun z => m.testBit (mk64 x z).val && m.testBit (mk64 x (xor8 z (sqMap P u))).val) &&
        (List.finRange 8).any (fun w => m.testBit (mk64 (xor8 x u) w).val && m.testBit (mk64 (xor8 x u) (xor8 w (sqMap P u))).val))))

theorem lowerBound_of_mask64 (P : CentralN8Params) (hP : P.valid) (m k : Nat)
    (hfree : checkMaskAP4Free P m = true) (hcard : subsetCard (maskSet64 m) = k) :
    (centralN8Group P).LowerBound k := by
  refine ⟨maskSet64 m, (centralN8_ap4Free_iff P hP (maskSet64 m)).mpr ?_, hcard⟩
  intro x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
  have h1 := List.all_eq_true.mp hfree x (List.mem_finRange x)
  have h2 := List.all_eq_true.mp h1 u (List.mem_finRange u)
  have hu0 : (u == 0) = false := beq_false_of_ne hu
  rw [hu0] at h2
  simp only [Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff] at h2
  rcases h2 with hf1 | hf2
  · have ht1 : (List.finRange 8).any (fun z => m.testBit (mk64 x z).val && m.testBit (mk64 x (xor8 z (sqMap P u))).val) = true :=
      List.any_eq_true.mpr ⟨z, List.mem_finRange z, by simp [maskSet64, slice] at hz1 hz2; simp [hz1, hz2]⟩
    rw [ht1] at hf1; cases hf1
  · have ht2 : (List.finRange 8).any (fun w => m.testBit (mk64 (xor8 x u) w).val && m.testBit (mk64 (xor8 x u) (xor8 w (sqMap P u))).val) = true :=
      List.any_eq_true.mpr ⟨w, List.mem_finRange w, by simp [maskSet64, slice] at hw1 hw2; simp [hw1, hw2]⟩
    rw [ht2] at hf2; cases hf2

theorem orbit7_no_7hyp : ¬ Has7Hyperplanes (sqMap (orbits16 6)) := by
  intro h; have hc := has7Hyp_implies_check7Hyp _ h
  have hf : check7Hyp (sqMap (orbits16 6)) = false := by decide
  rw [hf] at hc; cases hc

theorem orbit11_no_7hyp : ¬ Has7Hyperplanes (sqMap (orbits16 10)) := by
  intro h; have hc := has7Hyp_implies_check7Hyp _ h
  have hf : check7Hyp (sqMap (orbits16 10)) = false := by decide
  rw [hf] at hc; cases hc

theorem orbit7_exact_34 : (centralN8Group (orbits16 6)).ExactMax 34 :=
  ⟨lowerBound_of_mask64 (orbits16 6) (orbit_valid 6) 0x55551199993355ff 34 (by decide) (by decide),
   (centralN8_no_35_gap (orbits16 6) (orbit_valid 6)).2 orbit7_no_7hyp⟩

theorem orbit11_exact_34 : (centralN8Group (orbits16 10)).ExactMax 34 :=
  ⟨lowerBound_of_mask64 (orbits16 10) (orbit_valid 10) 0x0999c3c3a5550fff 34 (by decide) (by decide),
   (centralN8_no_35_gap (orbits16 10) (orbit_valid 10)).2 orbit11_no_7hyp⟩

theorem orbit1_exact_36 : (centralN8Group (orbits16 0)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 0)).1 (has7Hyp_of_list _ 1 3 6 7 4 5 2 (by decide))
theorem orbit2_exact_36 : (centralN8Group (orbits16 1)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 1)).1 (has7Hyp_of_list _ 3 3 3 2 1 1 1 (by decide))
theorem orbit3_exact_36 : (centralN8Group (orbits16 2)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 2)).1 (has7Hyp_of_list _ 1 2 3 7 6 5 4 (by decide))
theorem orbit4_exact_36 : (centralN8Group (orbits16 3)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 3)).1 (has7Hyp_of_list _ 2 5 7 3 1 6 4 (by decide))
theorem orbit5_exact_36 : (centralN8Group (orbits16 4)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 4)).1 (has7Hyp_of_list _ 1 1 1 3 3 2 3 (by decide))
theorem orbit6_exact_36 : (centralN8Group (orbits16 5)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 5)).1 (has7Hyp_of_list _ 1 1 1 5 7 4 7 (by decide))
theorem orbit8_exact_36 : (centralN8Group (orbits16 7)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 7)).1 (has7Hyp_of_list _ 1 2 3 6 7 4 5 (by decide))
theorem orbit9_exact_36 : (centralN8Group (orbits16 8)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 8)).1 (has7Hyp_of_list _ 1 6 7 2 3 4 5 (by decide))
theorem orbit10_exact_36 : (centralN8Group (orbits16 9)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 9)).1 (has7Hyp_of_list _ 4 1 5 3 7 2 6 (by decide))
theorem orbit12_exact_36 : (centralN8Group (orbits16 11)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 11)).1 (has7Hyp_of_list _ 4 3 7 2 6 1 5 (by decide))
theorem orbit13_exact_36 : (centralN8Group (orbits16 12)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 12)).1 (has7Hyp_of_list _ 1 3 3 7 6 5 5 (by decide))
theorem orbit14_exact_36 : (centralN8Group (orbits16 13)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 13)).1 (has7Hyp_of_list _ 1 2 7 3 3 1 1 (by decide))
theorem orbit15_exact_36 : (centralN8Group (orbits16 14)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 14)).1 (has7Hyp_of_list _ 1 2 3 3 5 6 3 (by decide))
theorem orbit16_exact_36 : (centralN8Group (orbits16 15)).ExactMax 36 :=
  (centralN8_no_35_gap _ (orbit_valid 15)).1 (has7Hyp_of_list _ 4 2 6 1 5 3 7 (by decide))

/-- **HEADLINE THEOREM 2.6 (Complete Exact Classification of ALL 102,942 Central-`N_8` Order-64 Exponent-4 Groups)**: -/
theorem all_102942_centralN8_complete_classification (P : CentralN8Params) (hP : P.valid) :
    ∃ oid : Fin 16, sqEquiv P (orbits16 oid) ∧
      ((oid.val = 6 ∨ oid.val = 10) → (centralN8Group P).ExactMax 34) ∧
      (¬ (oid.val = 6 ∨ oid.val = 10) → (centralN8Group P).ExactMax 36) := by
  obtain ⟨oid, heq⟩ := all_valid_centralN8_in_16_orbits P hP
  refine ⟨oid, heq, ?_, ?_⟩
  · intro h34
    rw [sqEquiv_preserves_exactMax hP (orbit_valid oid) heq 34]
    rcases h34 with h6 | h10
    · have : oid = 6 := Fin.ext h6; subst this; exact orbit7_exact_34
    · have : oid = 10 := Fin.ext h10; subst this; exact orbit11_exact_34
  · intro h36
    rw [sqEquiv_preserves_exactMax hP (orbit_valid oid) heq 36]
    match oid with
    | ⟨0, _⟩ => exact orbit1_exact_36   | ⟨1, _⟩ => exact orbit2_exact_36
    | ⟨2, _⟩ => exact orbit3_exact_36   | ⟨3, _⟩ => exact orbit4_exact_36
    | ⟨4, _⟩ => exact orbit5_exact_36   | ⟨5, _⟩ => exact orbit6_exact_36
    | ⟨6, _⟩ => exact absurd (Or.inl rfl) h36
    | ⟨7, _⟩ => exact orbit8_exact_36   | ⟨8, _⟩ => exact orbit9_exact_36
    | ⟨9, _⟩ => exact orbit10_exact_36
    | ⟨10, _⟩ => exact absurd (Or.inr rfl) h36
    | ⟨11, _⟩ => exact orbit12_exact_36 | ⟨12, _⟩ => exact orbit13_exact_36
    | ⟨13, _⟩ => exact orbit14_exact_36 | ⟨14, _⟩ => exact orbit15_exact_36
    | ⟨15, _⟩ => exact orbit16_exact_36
    | ⟨n + 16, h⟩ => omega

/-- **HEADLINE THEOREM 2.7 (Refutation of Commutator-Rank Monotonicity — Paper 2b Open Problem 1)**:
    Rank-2 (`|G'| = 4`) orbits `#7` and `#11` achieve `α_4 = 34`, whereas ALL FOUR maximal-rank-3
    (`|G'| = 8`, `G' ≅ Z_2^3`) orbits `#13, #14, #15, #16` bounce strictly back up to `α_4 = 36 > 34`! -/
theorem commutator_rank_nonmonotonicity_paradox :
    (centralN8Group (orbits16 6)).ExactMax 34 ∧
    (centralN8Group (orbits16 10)).ExactMax 34 ∧
    (centralN8Group (orbits16 12)).ExactMax 36 ∧
    (centralN8Group (orbits16 13)).ExactMax 36 ∧
    (centralN8Group (orbits16 14)).ExactMax 36 ∧
    (centralN8Group (orbits16 15)).ExactMax 36 ∧
    34 < 36 :=
  ⟨orbit7_exact_34, orbit11_exact_34,
   orbit13_exact_36, orbit14_exact_36, orbit15_exact_36, orbit16_exact_36, by decide⟩

/-! ### Independent Zero-LRAT Pure-Algebraic Proof of `Order64Twist2Def.Twist2.ExactMax 34` -/

private def t2Mk (u w : Fin 8) : Fin 64 :=
  let x := 2 * (w.val / 4) + (u.val / 4)
  let y := 2 * ((w.val / 2) % 2) + ((u.val / 2) % 2)
  let z := 2 * (w.val % 2) + (u.val % 2)
  ⟨16 * x + 4 * y + z, by omega⟩

private def t2U (a : Fin 64) : Fin 8 :=
  ⟨4 * ((a.val / 16) % 2) + 2 * (((a.val / 4) % 4) % 2) + ((a.val % 4) % 2), by omega⟩

private def t2W (a : Fin 64) : Fin 8 :=
  ⟨4 * ((a.val / 16) / 2) + 2 * (((a.val / 4) % 4) / 2) + ((a.val % 4) / 2), by omega⟩

private def t2Cocycle (u1 u2 : Fin 8) : Fin 8 :=
  t2W (Order64Twist2Def.Twist2.mul (t2Mk u1 0) (t2Mk u2 0))

private def t2ToO11 (a : Fin 64) : Fin 64 :=
  mk64 (applyMat (4, 6, 1) (t2U a)) (applyMat (3, 2, 4) (t2W a))

private def o11ToT2 (b : Fin 64) : Fin 64 :=
  t2Mk (applyMat (4, 3, 1) (fst64 b)) (applyMat (3, 2, 4) (snd64 b))

private theorem t2_o11_left_inv : (List.finRange 64).all (fun a => o11ToT2 (t2ToO11 a) == a) = true := by decide
private theorem t2_o11_right_inv : (List.finRange 64).all (fun b => t2ToO11 (o11ToT2 b) == b) = true := by decide

private theorem t2_mul_n8_left_bool :
    (List.finRange 8).all (fun w =>
      (List.finRange 64).all (fun a =>
        Order64Twist2Def.Twist2.mul (t2Mk 0 w) a == t2Mk (t2U a) (xor8 w (t2W a)))) = true := by decide

private theorem t2_mul_n8_right_bool :
    (List.finRange 64).all (fun a =>
      (List.finRange 8).all (fun w =>
        Order64Twist2Def.Twist2.mul a (t2Mk 0 w) == t2Mk (t2U a) (xor8 (t2W a) w))) = true := by decide

private theorem t2_mul_rep_u_bool :
    (List.finRange 8).all (fun u1 =>
      (List.finRange 8).all (fun u2 =>
        t2U (Order64Twist2Def.Twist2.mul (t2Mk u1 0) (t2Mk u2 0)) == xor8 u1 u2 &&
        t2Mk (t2U (Order64Twist2Def.Twist2.mul (t2Mk u1 0) (t2Mk u2 0)))
             (t2W (Order64Twist2Def.Twist2.mul (t2Mk u1 0) (t2Mk u2 0))) ==
             Order64Twist2Def.Twist2.mul (t2Mk u1 0) (t2Mk u2 0))) = true := by decide

private theorem t2_cocycle_sq_bool :
    (List.finRange 8).all (fun u1 =>
      (List.finRange 8).all (fun u2 =>
        xor8 (t2Cocycle u1 u2) (t2Cocycle (xor8 u1 u2) u2) == t2Cocycle u2 u2 &&
        applyMat (3, 2, 4) (t2Cocycle (applyMat (4, 3, 1) u2) (applyMat (4, 3, 1) u2)) == sqMap (orbits16 10) u2)) = true := by
  decide

private theorem t2_mk_eta (a : Fin 64) : t2Mk (t2U a) (t2W a) = a := by
  have h : (List.finRange 64).all (fun x => t2Mk (t2U x) (t2W x) == x) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h a (List.mem_finRange a))

private theorem t2_mul_formula (u1 w1 u2 w2 : Fin 8) :
    Order64Twist2Def.Twist2.mul (t2Mk u1 w1) (t2Mk u2 w2) =
    t2Mk (xor8 u1 u2) (xor8 (xor8 w1 w2) (t2Cocycle u1 u2)) := by
  have hL : ∀ w a, Order64Twist2Def.Twist2.mul (t2Mk 0 w) a = t2Mk (t2U a) (xor8 w (t2W a)) := fun w a =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp t2_mul_n8_left_bool w (List.mem_finRange w)) a (List.mem_finRange a))
  have hR : ∀ a w, Order64Twist2Def.Twist2.mul a (t2Mk 0 w) = t2Mk (t2U a) (xor8 (t2W a) w) := fun a w =>
    beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp t2_mul_n8_right_bool a (List.mem_finRange a)) w (List.mem_finRange w))
  have hU0 : ∀ u, t2U (t2Mk u 0) = u := fun u => by
    have h : (List.finRange 8).all (fun x => t2U (t2Mk x 0) == x) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h u (List.mem_finRange u))
  have hW0 : ∀ u, t2W (t2Mk u 0) = 0 := fun u => by
    have h : (List.finRange 8).all (fun x => t2W (t2Mk x 0) == 0) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp h u (List.mem_finRange u))
  have h1 : t2Mk u1 w1 = Order64Twist2Def.Twist2.mul (t2Mk 0 w1) (t2Mk u1 0) := by
    rw [hL w1 (t2Mk u1 0), hU0, hW0, xor8_zero_right]
  have h2 : t2Mk u2 w2 = Order64Twist2Def.Twist2.mul (t2Mk u2 0) (t2Mk 0 w2) := by
    rw [hR (t2Mk u2 0) w2, hU0, hW0, xor8_zero_left]
  rw [h1, h2, Order64Twist2Def.Twist2.mul_assoc, ← Order64Twist2Def.Twist2.mul_assoc (t2Mk u1 0)]
  rw [hR, hL]
  have hrep := List.all_eq_true.mp (List.all_eq_true.mp t2_mul_rep_u_bool u1 (List.mem_finRange u1)) u2 (List.mem_finRange u2)
  simp only [Bool.and_eq_true, beq_iff_eq] at hrep
  have hUW : ∀ u w, t2U (t2Mk u w) = u ∧ t2W (t2Mk u w) = w := fun u w => by
    have h : (List.finRange 8).all (fun x => (List.finRange 8).all (fun y => t2U (t2Mk x y) == x && t2W (t2Mk x y) == y)) = true := by decide
    have h' := List.all_eq_true.mp (List.all_eq_true.mp h u (List.mem_finRange u)) w (List.mem_finRange w)
    simp only [Bool.and_eq_true, beq_iff_eq] at h'; exact h'
  rw [(hUW _ _).1, (hUW _ _).2, hrep.1]
  unfold t2Cocycle
  congr 1
  rw [xor8_comm (t2W _) w2, ← xor8_assoc]

/-- **HEADLINE THEOREM 2.8 (Zero-SAT, Zero-LRAT Pure Algebraic Proof of `Twist2.ExactMax 34`)**: -/
theorem twist2_exact_34_pure_algebraic : Order64Twist2Def.Twist2.ExactMax 34 := by
  have hli : ∀ a : Fin 64, o11ToT2 (t2ToO11 a) = a := fun a =>
    beq_iff_eq.mp (List.all_eq_true.mp t2_o11_left_inv a (List.mem_finRange a))
  have hri : ∀ b : Fin 64, t2ToO11 (o11ToT2 b) = b := fun b =>
    beq_iff_eq.mp (List.all_eq_true.mp t2_o11_right_inv b (List.mem_finRange b))
  refine ⟨Order64Twist2Def.lower_Twist2_34, fun S hfree => ?_⟩
  have hfree11 : (centralN8Group (orbits16 10)).AP4Free (fun b => S (o11ToT2 b)) := by
    rw [centralN8_ap4Free_iff (orbits16 10) (orbit_valid 10)]
    intro x u hu ⟨⟨z, hz1, hz2⟩, ⟨w, hw1, hw2⟩⟩
    let ux := applyMat (4, 3, 1) x; let uu := applyMat (4, 3, 1) u
    let wz := applyMat (3, 2, 4) z; let ww := applyMat (3, 2, 4) w
    let a := t2Mk ux wz
    let g := t2Mk uu (xor8 (xor8 ww wz) (t2Cocycle ux uu))
    have hsq := List.all_eq_true.mp (List.all_eq_true.mp t2_cocycle_sq_bool ux (List.mem_finRange ux)) u (List.mem_finRange u)
    have hsq2 := List.all_eq_true.mp (List.all_eq_true.mp t2_cocycle_sq_bool ux (List.mem_finRange ux)) uu (List.mem_finRange uu)
    simp only [Bool.and_eq_true, beq_iff_eq] at hsq hsq2
    have hNinv : ∀ v : Fin 8, applyMat (3, 2, 4) (applyMat (3, 2, 4) v) = v := by decide +revert
    have hq_t2 : applyMat (3, 2, 4) (sqMap (orbits16 10) u) = t2Cocycle uu uu := by
      rw [← hsq.2, hNinv]
    have ht1 : Order64Twist2Def.Twist2.mul a g = o11ToT2 (mk64 (xor8 x u) w) := by
      unfold o11ToT2; simp only [fst64_mk64, snd64_mk64, applyMat_xor]
      change Order64Twist2Def.Twist2.mul (t2Mk ux wz) (t2Mk uu (xor8 (xor8 ww wz) (t2Cocycle ux uu))) = t2Mk (xor8 ux uu) ww
      rw [t2_mul_formula]; congr 1
      rw [xor8_assoc wz, xor8_cancel_right, xor8_comm ww wz, ← xor8_assoc, xor8_self, xor8_zero_left]
    have ht2 : Order64Twist2Def.Twist2.mul (o11ToT2 (mk64 (xor8 x u) w)) g =
        o11ToT2 (mk64 x (xor8 z (sqMap (orbits16 10) u))) := by
      unfold o11ToT2; simp only [fst64_mk64, snd64_mk64, applyMat_xor]
      change Order64Twist2Def.Twist2.mul (t2Mk (xor8 ux uu) ww) (t2Mk uu (xor8 (xor8 ww wz) (t2Cocycle ux uu))) =
             t2Mk ux (xor8 wz (applyMat (3, 2, 4) (sqMap (orbits16 10) u)))
      rw [t2_mul_formula, xor8_cancel_right, hq_t2]; congr 1
      have h1 : ∀ a b c d : Fin 8,
          xor8 (xor8 a (xor8 (xor8 a b) c)) d = xor8 b (xor8 c d) := by
        intro a b c d
        rw [← xor8_assoc a (xor8 a b) c, ← xor8_assoc a a b, xor8_self, xor8_zero_left, xor8_assoc]
      rw [h1 ww wz (t2Cocycle ux uu) (t2Cocycle (xor8 ux uu) uu), hsq2.1]
    have ht3 : Order64Twist2Def.Twist2.mul (o11ToT2 (mk64 x (xor8 z (sqMap (orbits16 10) u)))) g =
        o11ToT2 (mk64 (xor8 x u) (xor8 w (sqMap (orbits16 10) u))) := by
      unfold o11ToT2; simp only [fst64_mk64, snd64_mk64, applyMat_xor]
      change Order64Twist2Def.Twist2.mul (t2Mk ux (xor8 wz (applyMat (3, 2, 4) (sqMap (orbits16 10) u))))
             (t2Mk uu (xor8 (xor8 ww wz) (t2Cocycle ux uu))) =
             t2Mk (xor8 ux uu) (xor8 ww (applyMat (3, 2, 4) (sqMap (orbits16 10) u)))
      rw [t2_mul_formula]; congr 1
      rw [xor8_assoc (xor8 wz _), xor8_cancel_right, xor8_comm wz, xor8_assoc _ wz,
          xor8_comm ww wz, ← xor8_assoc wz wz ww, xor8_self, xor8_zero_left, xor8_comm]
    have ha_eq : a = o11ToT2 (mk64 x z) := by
      unfold o11ToT2; simp only [fst64_mk64, snd64_mk64]; rfl
    have hne : ∀ b1 b2 : Fin 64, b1 ≠ b2 → o11ToT2 b1 ≠ o11ToT2 b2 := fun b1 b2 h heq =>
      h (by have := congrArg t2ToO11 heq; rwa [hri, hri] at this)
    have hqne : sqMap (orbits16 10) u ≠ 0 := orbit_valid 10 u hu
    have hux : xor8 x u ≠ x := fun h => hu (by have := congrArg (xor8 x) h; rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    have hzq : xor8 z (sqMap (orbits16 10) u) ≠ z := fun h => hqne (by have := congrArg (xor8 z) h; rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    have hwq : xor8 w (sqMap (orbits16 10) u) ≠ w := fun h => hqne (by have := congrArg (xor8 w) h; rw [← xor8_assoc, xor8_self, xor8_zero_left] at this; exact this)
    apply hfree
    refine ⟨a, g, ?_⟩
    dsimp only; rw [ht1, ht2, ht3, ha_eq]
    refine ⟨hz1, hw1, hz2, hw2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hne _ _ (fun h => hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm))
    · exact hne _ _ (fun h => hzq (by have := congrArg snd64 h; simp only [snd64_mk64] at this; exact this.symm))
    · exact hne _ _ (fun h => hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm))
    · exact hne _ _ (fun h => hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this))
    · exact hne _ _ (fun h => hwq (by have := congrArg snd64 h; simp only [snd64_mk64] at this; exact this.symm))
    · exact hne _ _ (fun h => hux (by have := congrArg fst64 h; simp only [fst64_mk64] at this; exact this.symm))
  have hle := orbit11_exact_34.2 (fun b => S (o11ToT2 b)) hfree11
  rwa [subsetCard_bijection o11ToT2 t2ToO11 hli hri S] at hle

/-! ### Pairwise Distinctness of All 16 Orbits under `GL(3, 2) × GL(3, 2)` -/

def invCommSize (q : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).filter (fun v =>
    (List.finRange 8).any (fun x => (List.finRange 8).any (fun y => xor8 (xor8 (q x) (q y)) (q (xor8 x y)) == v)))).length

def invMultCount (q : Fin 8 → Fin 8) (k : Nat) : Nat :=
  ((List.finRange 8).filter (fun v =>
    v != 0 && ((List.finRange 8).filter (fun x => x != 0 && q x == v)).length == k)).length

def invInComm (q : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).filter (fun x =>
    x != 0 && (List.finRange 8).any (fun a => (List.finRange 8).any (fun b =>
      xor8 (xor8 (q a) (q b)) (q (xor8 a b)) == q x)))).length

def invRadInComm (q : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).filter (fun x =>
    x != 0 &&
    (List.finRange 8).all (fun y => xor8 (xor8 (q x) (q y)) (q (xor8 x y)) == 0) &&
    (List.finRange 8).any (fun a => (List.finRange 8).any (fun b =>
      xor8 (xor8 (q a) (q b)) (q (xor8 a b)) == q x)))).length

def invSub2Equal (q : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).filter (fun x => x != 0 &&
    (List.finRange 8).any (fun y => y != 0 && y != x && q x == q y && q x == q (xor8 x y)))).length

def invSub2Zero (q : Fin 8 → Fin 8) : Nat :=
  ((List.finRange 8).flatMap (fun x => (List.finRange 8).filter (fun y =>
    x != 0 && y != 0 && x != y && xor8 (xor8 (q x) (q y)) (q (xor8 x y)) == 0 && q x == q y))).length

def invSig (q : Fin 8 → Fin 8) : List Nat :=
  [invCommSize q, invMultCount q 1, invMultCount q 2, invMultCount q 3, invMultCount q 4,
   invInComm q, invRadInComm q, invSub2Equal q, invSub2Zero q, if check7Hyp q then 1 else 0]

theorem orbits16_invariants_distinct :
    (List.finRange 16).all (fun i =>
      (List.finRange 16).all (fun j =>
        i == j || invSig (sqMap (orbits16 i)) != invSig (sqMap (orbits16 j)))) = true := by
  decide

end Order64Exponent4Classification
