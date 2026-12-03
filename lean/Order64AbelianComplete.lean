/-
SPDX-License-Identifier: Apache-2.0
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0
formalization completing **11 / 11 = 100% of the Order-64 Abelian Group 4-AP-Free Census**
(P1 Proposition 5.21 / `Order64Abelian.lean`).

Closes the **final three open abelian groups of order 64** with pure kernel `by decide`
proofs (axioms strictly within `[propext, Quot.sound]` on all three new exact theorems!):
1. **`exact_Z64 : Z64.ExactMax 24`** (Group #9/11; improves prior upper bound 26 → 24)
   - Index-2 parity split `Z_64 = E ∪ O` (`Z_32` cosets, `|E|, |O| ≤ 13`),
   - Sub-coset canonicalization of `E` (`|E| = 13`) via `19` `Z_16` orbits → `178` raw
     `(E_0, E_2)` pairs → `78` `AGL(1, Z_32)` orbits,
   - `78` dynamic clique-cover `RefuteTree32` certificates (`3,567` total branches) refuting `|O| ≥ 12`.
2. **`exact_Z8xZ8 : Z8xZ8.ExactMax 28`** (Group #10/11)
   - Index-2 split `Z_8 × Z_8 = E ∪ O` (`Z_4 × Z_8` cosets, `|E|, |O| ≤ 16`),
   - Shared canonicalization via `43` `Z_2 × Z_8` orbits (`|E_0| ≥ 8`) → `2,944` raw `(E_0, E_1)`
     pairs → `176` `Aut`-subgroup orbits → `88` full `Aut(Z_4 × Z_8)` orbits (all `128`
     automorphisms lift to `GL(2, Z_8)`!),
   - `88` dynamic clique-cover `RefuteTree32` certificates (`8,305` total branches) refuting `|O| ≥ 29 - |E|`.
3. **`z2x16_no_7_7` & `exact_Z4xZ16 : Z4xZ16.ExactMax 26`** (Group #11/11)
   - **Structural Parity Obstruction (`z2x16_no_7_7`)**: In `Z_2 × Z_16`, NO 4-AP-free subset
     can simultaneously contain `≥ 7` elements with even `Z_16`-coordinate and `≥ 7` elements
     with odd `Z_16`-coordinate (pure 16-bit parity DFS across the `19` `Z_16` orbits).
   - **Zero-Search Arithmetic Collapse**: Applying `z2x16_no_7_7` to the four index-2 cosets
     `H_2, O_2, H_3, O_3 ≅ Z_2 × Z_16` forces EVERY 4-AP-free `S ⊆ Z_4 × Z_16` with `|S| ≥ 27`
     to satisfy (WLOG after shifting `b ↦ b + 1`):
       `15 ≤ |H_1| ∧ |O_1 ∩ C_01| ≤ 6 ∧ |O_1 ∩ C_11| ≤ 6`,
     completely eliminating all other index-2 and balanced `(7, 7, 7, 6)` cases AND yielding
     free `(6, 6)` subcoset caps on `O_1`!
   - Reuses the exact same `176`-orbit canonicalization of `H_1 ≅ Z_4 × Z_8` under the
     `64`-element extending automorphism subgroup (which preserves `{C_01, C_11}` up to swap!),
     plus `176` dynamic clique-cover `RefuteTree32` certificates (`12,447` total branches)
     refuting `|O_1| ≥ 27 - |H_1|`.
4. **Grand Closure Theorem (`all_eleven_order64_abelian_exact`)**:
   Combines all 11 abelian groups of order 64 (`64, 48, 40, 40, 32, 26, 32, 36, 24, 28, 26`)
   into one unconditional machine-checked theorem, plus explicit negative controls.
-/

import Order64Abelian
import Order64AbelianExt
import Exponent4GroupBound
import Order64TreeEngine
import Order64DataZ64
import Order64DataZ8xZ8
import Order64DataZ4xZ16
import Order64VerifyZ64
import Order64VerifyZ8xZ8
import Order64VerifyZ4xZ16A
import Order64VerifyZ4xZ16B

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Order64AbelianComplete

open Order64Abelian
open Order64AbelianExt
open Exponent4GroupBound
open Order64TreeEngine
open Order64DataZ64
open Order64DataZ8xZ8
open Order64DataZ4xZ16
open Order64VerifyZ64 (encE64 encO64 encE32 encO32 interleave16 checkOrb16 checkLeafZ32 checkZ64Item
  byMax16_valid dfsAll_Z16_orbits adj16Z32_all_valid dfsAll_Z32_orbits z64_orbits_match z64_all_refuted)
open Order64VerifyZ8xZ8 (Z2xZ8 encE88 encO88 encE48 encO48 interleaveZ48 permZ48_64 permZ48_128 permZ28
  checkOrb28_8 checkLeafZ48_64 checkMap176to88 checkZ8x8Item
  byMax28_valid dfsAll_Z2xZ8_8 adj16Z4xZ8_all_valid dfsAll_Z4xZ8_64_orbits map176to88_valid
  z8x8_orbits_match z8x8_all_refuted)
open Order64VerifyZ4xZ16A (encE416 encO416 checkZ4x16Item)
open Order64VerifyZ4xZ16B (Z2xZ16 encL0 encL1 countBits16
  adj16Z2xZ16_all_valid z2x16_no_7_7_all_refuted z4x16_orbits_match)

/-! ## Section 1. Shared Permutation-Mask, Splitting, and 16-Bit Adjacency Helpers -/

private theorem applyPerm_Z64_eq_maskN {n : Nat} (f : Nat → Nat) (hb : ∀ k < n, f k < n)
    (E : Fin n → Bool) :
    Order64VerifyZ64.applyPerm n f (maskN E) = maskN (fun x : Fin n => E ⟨f x.val, hb x.val x.isLt⟩) := by
  have haux : ∀ k (hk : k ≤ n) (acc : Nat),
      Order64VerifyZ64.applyPermAux f (maskN E) k acc =
      maskNAux (fun x : Fin n => E ⟨f x.val, hb x.val x.isLt⟩) k hk + acc := by
    intro k
    induction k with
    | zero => intro _ acc; simp [Order64VerifyZ64.applyPermAux, maskNAux]
    | succ k ih =>
      intro hk acc
      unfold Order64VerifyZ64.applyPermAux maskNAux
      dsimp only
      have hfk : f k < n := hb k (by omega)
      rw [maskN_bit E ⟨f k, hfk⟩]
      rw [ih (by omega)]
      cases E ⟨f k, hfk⟩ <;> simp <;> omega
  have h := haux n (Nat.le_refl n) 0
  simpa [Order64VerifyZ64.applyPerm, maskN] using h

private theorem applyPerm_Z8xZ8_eq_Z64 (n : Nat) (f : Nat → Nat) (m : Nat) :
    Order64VerifyZ8xZ8.applyPerm n f m = Order64VerifyZ64.applyPerm n f m := by
  have haux : ∀ k acc, Order64VerifyZ8xZ8.applyPermAux f m k acc = Order64VerifyZ64.applyPermAux f m k acc := by
    intro k
    induction k with
    | zero => intro acc; rfl
    | succ k ih => intro acc; unfold Order64VerifyZ8xZ8.applyPermAux Order64VerifyZ64.applyPermAux; exact ih _
  exact haux n 0

private theorem applyPerm_Z8xZ8_eq_maskN {n : Nat} (f : Nat → Nat) (hb : ∀ k < n, f k < n)
    (E : Fin n → Bool) :
    Order64VerifyZ8xZ8.applyPerm n f (maskN E) = maskN (fun x : Fin n => E ⟨f x.val, hb x.val x.isLt⟩) := by
  rw [applyPerm_Z8xZ8_eq_Z64]; exact applyPerm_Z64_eq_maskN f hb E

private theorem all_of_split {α : Type} (p : α → Bool) (l : List α) (k : Nat)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  have h := List.take_append_drop k l
  rw [← h, List.all_append, h1, h2]
  rfl

private theorem odd_sq_mod8 (u : Nat) (hodd : u % 2 = 1) (hlt : u < 8) : (u * u) % 8 = 1 := by
  have : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem odd_inv_mod16 (u : Nat) (hodd : u % 2 = 1) (hlt : u < 16) :
    (u * (u ^ 3 % 16)) % 16 = 1 := by
  have : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem odd_inv_mod32 (u : Nat) (hodd : u % 2 = 1) (hlt : u < 32) :
    (u * (u ^ 7 % 32)) % 32 = 1 := by
  have : u = 1 ∨ u = 3 ∨ u = 5 ∨ u = 7 ∨ u = 9 ∨ u = 11 ∨ u = 13 ∨ u = 15 ∨
         u = 17 ∨ u = 19 ∨ u = 21 ∨ u = 23 ∨ u = 25 ∨ u = 27 ∨ u = 29 ∨ u = 31 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem odd_inv_mod64 (u : Nat) (hodd : u % 2 = 1) (hlt : u < 64) :
    (u * (u ^ 15 % 64)) % 64 = 1 := by
  have hall : ∀ x : Fin 64, x.val % 2 = 1 → (x.val * (x.val ^ 15 % 64)) % 64 = 1 := by decide
  exact hall ⟨u, hlt⟩ hodd

private theorem checkAdj16In32_sound (G32 : FinGroup 32) (encE encO : Fin 16 → Fin 32)
    (E O : Fin 16 → Bool) (S : Fin 32 → Bool)
    (hE : ∀ w : Fin 16, S (encE w) = E w)
    (hO : ∀ u : Fin 16, S (encO u) = O u)
    (hfree : G32.AP4Free S)
    (adj : List Nat)
    (hchk : Order64VerifyZ64.checkAdj16In32 G32 encE encO (maskN E) adj = true) :
    ∀ (p : Nat) (hp : p < 16) (q : Fin 16),
      O ⟨p, hp⟩ = true → (adj.getD p 0).testBit q.val = true → O q = false := by
  intro p hp q hOp hbit
  cases hOq : O q
  · rfl
  · exfalso
    unfold Order64VerifyZ64.checkAdj16In32 at hchk
    rw [Bool.and_eq_true] at hchk
    have hu := List.all_eq_true.mp hchk.2 ⟨p, hp⟩ (List.mem_finRange _)
    have hv := List.all_eq_true.mp hu q (List.mem_finRange _)
    simp only [hbit, ↓reduceIte] at hv
    obtain ⟨g, _, htry⟩ := List.any_eq_true.mp hv
    rw [Bool.or_eq_true] at htry
    have hkill : ∀ a : Fin 32,
        let t0 := a
        let t1 := G32.mul t0 g
        let t2 := G32.mul t1 g
        let t3 := G32.mul t2 g
        ((t0 != t1) && (t0 != t2) && (t0 != t3) &&
         (t1 != t2) && (t1 != t3) && (t2 != t3) &&
         [t0, t1, t2, t3].all fun t =>
           (t == encO ⟨p, hp⟩) || (t == encO q) ||
           (List.finRange 16).any (fun w => (t == encE w) && (maskN E).testBit w.val)) = true →
        False := by
      intro a
      dsimp only
      intro hcond
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
      obtain ⟨⟨⟨⟨⟨⟨d01, d02⟩, d03⟩, d12⟩, d13⟩, d23⟩, hall⟩ := hcond
      have hmemS : ∀ t : Fin 32,
          ((t == encO ⟨p, hp⟩) || (t == encO q) ||
           (List.finRange 16).any (fun w => (t == encE w) && (maskN E).testBit w.val)) = true →
          S t = true := by
        intro t ht
        simp only [Bool.or_eq_true, beq_iff_eq] at ht
        rcases ht with (rfl | rfl) | hany
        · rw [hO]; exact hOp
        · rw [hO]; exact hOq
        · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hany
          rw [Bool.and_eq_true, beq_iff_eq, maskN_bit E w] at hw
          rw [hw.1, hE]; exact hw.2
      have hall' := List.all_eq_true.mp hall
      exact hfree ⟨a, g,
        hmemS _ (hall' _ (by simp)),
        hmemS _ (hall' _ (by simp)),
        hmemS _ (hall' _ (by simp)),
        hmemS _ (hall' _ (by simp)),
        d01, d02, d03, d12, d13, d23⟩
    rcases htry with h1 | h2
    · exact hkill (encO ⟨p, hp⟩) h1
    · exact hkill (encO q) h2

private theorem exact_Z2xZ8 : Z2xZ8.ExactMax 10 :=
  z2_doubling Z8 Z8_noOrder3 exact_Z8

/-! ## Section 2. Exact Maximum `alpha4(Z_64) = 24` (Order-64 Group #9/11) -/

private theorem card_z64_split (S : Fin 64 → Bool) :
    subsetCard S = subsetCard (fun i => S (encE64 i)) + subsetCard (fun i => S (encO64 i)) :=
  card_split_two encE64 encO64
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encE64] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encO64] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; dsimp [encE64, encO64] at this; omega)
    (fun z => by
      by_cases hp : z.val % 2 = 0
      · exact Or.inl ⟨⟨z.val / 2, by omega⟩, Fin.ext (by dsimp [encE64]; omega)⟩
      · exact Or.inr ⟨⟨z.val / 2, by omega⟩, Fin.ext (by dsimp [encO64]; omega)⟩) S

private theorem card_z32_split (E : Fin 32 → Bool) :
    subsetCard E = subsetCard (fun i => E (encE32 i)) + subsetCard (fun i => E (encO32 i)) :=
  card_split_two encE32 encO32
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encE32] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encO32] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; dsimp [encE32, encO32] at this; omega)
    (fun z => by
      by_cases hp : z.val % 2 = 0
      · exact Or.inl ⟨⟨z.val / 2, by omega⟩, Fin.ext (by dsimp [encE32]; omega)⟩
      · exact Or.inr ⟨⟨z.val / 2, by omega⟩, Fin.ext (by dsimp [encO32]; omega)⟩) E

private theorem z64_coset_ap4Free (S : Fin 64 → Bool) (hfree : Z64.AP4Free S) (r : Nat) (hr : r < 2) :
    Z32.AP4Free (fun i : Fin 32 => S ⟨2 * i.val + r, by omega⟩) :=
  ap4Free_of_emb Z32 Z64 (fun i => ⟨2 * i.val + r, by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun a g => ⟨⟨2 * g.val, by omega⟩,
      Fin.ext (by change 2 * ((a.val + g.val) % 32) + r = (2 * a.val + r + 2 * g.val) % 64; omega),
      Fin.ext (by change 2 * (((a.val + g.val) % 32 + g.val) % 32) + r = ((2 * a.val + r + 2 * g.val) % 64 + 2 * g.val) % 64; omega),
      Fin.ext (by change 2 * ((((a.val + g.val) % 32 + g.val) % 32 + g.val) % 32) + r = (((2 * a.val + r + 2 * g.val) % 64 + 2 * g.val) % 64 + 2 * g.val) % 64; omega)⟩)
    hfree

private theorem z32_coset_ap4Free (E : Fin 32 → Bool) (hfree : Z32.AP4Free E) (r : Nat) (hr : r < 2) :
    Z16.AP4Free (fun i : Fin 16 => E ⟨2 * i.val + r, by omega⟩) :=
  ap4Free_of_emb Z16 Z32 (fun i => ⟨2 * i.val + r, by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun a g => ⟨⟨2 * g.val, by omega⟩,
      Fin.ext (by change 2 * ((a.val + g.val) % 16) + r = (2 * a.val + r + 2 * g.val) % 32; omega),
      Fin.ext (by change 2 * (((a.val + g.val) % 16 + g.val) % 16) + r = ((2 * a.val + r + 2 * g.val) % 32 + 2 * g.val) % 32; omega),
      Fin.ext (by change 2 * ((((a.val + g.val) % 16 + g.val) % 16 + g.val) % 16) + r = (((2 * a.val + r + 2 * g.val) % 32 + 2 * g.val) % 32 + 2 * g.val) % 32; omega)⟩)
    hfree

private theorem z64_affine_equiv (u t : Nat) (hodd : u % 2 = 1) (hlt : u < 64)
    (S : Fin 64 → Bool) (hfree : Z64.AP4Free S) :
    Z64.AP4Free (fun z : Fin 64 => S ⟨(u * z.val + t) % 64, Nat.mod_lt _ (by decide)⟩) ∧
    subsetCard (fun z : Fin 64 => S ⟨(u * z.val + t) % 64, Nat.mod_lt _ (by decide)⟩) = subsetCard S := by
  let v := u ^ 15 % 64
  have huv : (u * v) % 64 = 1 := odd_inv_mod64 u hodd hlt
  have hvu : (v * u) % 64 = 1 := by rw [Nat.mul_comm]; exact huv
  let f : Fin 64 → Fin 64 := fun z => ⟨(u * z.val + t) % 64, Nat.mod_lt _ (by decide)⟩
  let fInv : Fin 64 → Fin 64 := fun w => ⟨(v * (w.val + 64 - t % 64)) % 64, Nat.mod_lt _ (by decide)⟩
  have hleft : ∀ x : Fin 64, fInv (f x) = x := by
    intro x; apply Fin.ext; dsimp only [f, fInv]
    have hsub : ((u * x.val + t) % 64 + 64 - t % 64) % 64 = (u * x.val) % 64 := by omega
    rw [Nat.mul_mod, hsub, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hvu]
    simp [Nat.mod_eq_of_lt x.isLt]
  have hright : ∀ y : Fin 64, f (fInv y) = y := by
    intro y; apply Fin.ext; dsimp only [f, fInv]
    have h1 : (u * ((v * (y.val + 64 - t % 64)) % 64)) % 64 = (y.val + 64 - t % 64) % 64 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, huv]; simp
    rw [Nat.add_mod, h1]; have hy := y.isLt; omega
  have hpres : ∀ a g : Fin 64, ∃ g' : Fin 64,
      f (Z64.mul a g) = Z64.mul (f a) g' ∧
      f (Z64.mul (Z64.mul a g) g) = Z64.mul (Z64.mul (f a) g') g' ∧
      f (Z64.mul (Z64.mul (Z64.mul a g) g) g) = Z64.mul (Z64.mul (Z64.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 64 := ⟨(u * g.val) % 64, Nat.mod_lt _ (by decide)⟩
    have hstep : ∀ x : Fin 64, f (Z64.mul x g) = Z64.mul (f x) g' := by
      intro x; apply Fin.ext
      change (u * ((x.val + g.val) % 64) + t) % 64 = ((u * x.val + t) % 64 + (u * g.val) % 64) % 64
      have hm : (u * ((x.val + g.val) % 64)) % 64 = (u * x.val + u * g.val) % 64 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, hm]; omega
    exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩
  exact ap4Free_comp_equiv Z64 f fInv hleft hright hpres hfree

private theorem maskNAux_succ {n : Nat} (E : Fin n → Bool) (m : Nat) (hm : m + 1 ≤ n) :
    maskNAux E (m + 1) hm = maskNAux E m (by omega) + (E ⟨m, by omega⟩).toNat * 2 ^ m := rfl

private theorem interleave16_go_zero (m0 m1 b acc : Nat) :
    Order64VerifyZ64.interleave16.go m0 m1 0 b acc = acc := rfl

private theorem interleave16_go_succ (m0 m1 k b acc : Nat) :
    Order64VerifyZ64.interleave16.go m0 m1 (k + 1) b acc =
    Order64VerifyZ64.interleave16.go m0 m1 k b
      (if m1.testBit k then (if m0.testBit k then acc + 2 ^ (2 * k) else acc) + 2 ^ (2 * k + 1)
       else (if m0.testBit k then acc + 2 ^ (2 * k) else acc)) := rfl

private theorem maskNAux_congr {n : Nat} (E : Fin n → Bool) {k1 k2 : Nat} (h : k1 = k2) (h1 : k1 ≤ n) (h2 : k2 ≤ n) :
    maskNAux E k1 h1 = maskNAux E k2 h2 := by
  subst h; rfl

private theorem interleave16_def (m0 m1 : Nat) :
    interleave16 m0 m1 = Order64VerifyZ64.interleave16.go m0 m1 16 0 0 := rfl

private theorem interleave16_eq_maskN (E : Fin 32 → Bool) :
    interleave16 (maskN (fun i : Fin 16 => E (encE32 i))) (maskN (fun i : Fin 16 => E (encO32 i))) = maskN E := by
  have hgo : ∀ k (hk : k ≤ 16) (acc : Nat),
      Order64VerifyZ64.interleave16.go (maskN (fun i : Fin 16 => E (encE32 i))) (maskN (fun i : Fin 16 => E (encO32 i))) k 0 acc =
      maskNAux E (2 * k) (by omega) + acc := by
    intro k
    induction k with
    | zero => intro _ acc; rw [interleave16_go_zero]; simp [maskNAux]
    | succ k ih =>
      intro hk acc
      rw [interleave16_go_succ]
      have hk16 : k < 16 := by omega
      rw [maskN_bit _ ⟨k, hk16⟩, maskN_bit _ ⟨k, hk16⟩]
      rw [ih (by omega)]
      have h2k : maskNAux E (2 * (k + 1)) (by omega) =
          maskNAux E (2 * k) (by omega) +
          (E (encE32 ⟨k, hk16⟩)).toNat * 2 ^ (2 * k) +
          (E (encO32 ⟨k, hk16⟩)).toNat * 2 ^ (2 * k + 1) := by
        have hstep2 := maskNAux_succ E (2 * k + 1) (by omega)
        have hstep1 := maskNAux_succ E (2 * k) (by omega)
        have heq := maskNAux_congr E (show 2 * (k + 1) = 2 * k + 1 + 1 by omega) (by omega) (by omega)
        rw [heq, hstep2, hstep1]; rfl
      rw [h2k]
      cases E (encE32 ⟨k, hk16⟩) <;> cases E (encO32 ⟨k, hk16⟩) <;> simp <;> omega
  rw [interleave16_def]
  have h := hgo 16 (Nat.le_refl 16) 0
  rw [Nat.add_zero] at h
  exact h.trans (maskNAux_congr E (by decide) (by omega) (Nat.le_refl 32))

private theorem z32_part_mask : ∀ i : Fin 32,
    ((0x55555555 : Nat).testBit i.val = true ∧ (0xAAAAAAAA : Nat).testBit i.val = false) ∨
    ((0x55555555 : Nat).testBit i.val = false ∧ (0xAAAAAAAA : Nat).testBit i.val = true) := by decide

private theorem cardMask32_even32 (O : Fin 32 → Bool) :
    cardMask32 O 0x55555555 = subsetCard (fun i : Fin 16 => O (encE32 i)) := by
  unfold cardMask32 subsetCard
  let L1 := ((List.finRange 16).filter (fun i => O (encE32 i))).map encE32
  let L2 := (List.finRange 32).filter (fun i => (0x55555555 : Nat).testBit i.val && O i)
  have hbit : ∀ i : Fin 32, (0x55555555 : Nat).testBit i.val = decide (i.val % 2 = 0) := by decide
  have hinj : ∀ x y : Fin 16, encE32 x = encE32 y → x = y := fun x y h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [encE32] at this; omega)
  have hnod1 : L1.Nodup := nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange 16))
  have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange 32)
  have hsub1 : ∀ z ∈ L1, z ∈ L2 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hOx := (List.mem_filter.mp hx).2
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    rw [hbit, hOx]; simp [encE32]
  have hsub2 : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    have hp := (List.mem_filter.mp hz).2
    rw [Bool.and_eq_true, hbit, decide_eq_true_eq] at hp
    refine List.mem_map.mpr ⟨⟨z.val / 2, by omega⟩, ?_, Fin.ext (by dsimp [encE32]; omega)⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    have hzEq : encE32 ⟨z.val / 2, by omega⟩ = z := Fin.ext (by dsimp [encE32]; omega)
    rw [hzEq]; exact hp.2
  have hlen : L1.length = L2.length :=
    Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
  simpa [L1, L2, List.length_map] using hlen.symm

private theorem cardMask32_odd32 (O : Fin 32 → Bool) :
    cardMask32 O 0xAAAAAAAA = subsetCard (fun i : Fin 16 => O (encO32 i)) := by
  have hsp1 := card_z32_split O
  have hsp2 := subsetCard_eq_add_partition O 0x55555555 0xAAAAAAAA z32_part_mask
  have he := cardMask32_even32 O
  omega

/-- **Unconditional Kernel Upper Bound**: `alpha4(Z_64) ≤ 24`. -/
theorem upper_Z64_24 : Z64.UpperBound 24 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 24
  · exact hle
  · exfalso
    have hcardS : 25 ≤ subsetCard S := by omega
    -- Step 1: WLOG |E| = 13 and |O| ≥ 12
    have hex1 : ∃ S1 : Fin 64 → Bool, Z64.AP4Free S1 ∧ 25 ≤ subsetCard S1 ∧
        subsetCard (fun i : Fin 32 => S1 (encE64 i)) = 13 := by
      have hsp := card_z64_split S
      have hEu : subsetCard (fun i : Fin 32 => S (encE64 i)) ≤ 13 := by
        simpa [encE64] using upper_Z32_13 _ (z64_coset_ap4Free S hfree 0 (by decide))
      have hOu : subsetCard (fun i : Fin 32 => S (encO64 i)) ≤ 13 := by
        simpa [encO64] using upper_Z32_13 _ (z64_coset_ap4Free S hfree 1 (by decide))
      by_cases hE13 : subsetCard (fun i : Fin 32 => S (encE64 i)) = 13
      · exact ⟨S, hfree, hcardS, hE13⟩
      · have hO13 : subsetCard (fun i : Fin 32 => S (encO64 i)) = 13 := by omega
        have haff := z64_affine_equiv 1 1 (by decide) (by decide) S hfree
        refine ⟨fun z => S ⟨(1 * z.val + 1) % 64, Nat.mod_lt _ (by decide)⟩,
          haff.1, by rw [haff.2]; exact hcardS, ?_⟩
        have heq : (fun i : Fin 32 => S ⟨(1 * (encE64 i).val + 1) % 64, Nat.mod_lt _ (by decide)⟩) =
            (fun i : Fin 32 => S (encO64 i)) := by
          funext i; congr 1; apply Fin.ext; dsimp [encE64, encO64]; omega
        rw [heq]; exact hO13
    obtain ⟨S1, hfree1, hcard1, hE1card⟩ := hex1
    -- Step 2: Inside E1 (size 13), WLOG |E0| ≥ 7 (shift +2 preserves E1)
    have hex2 : ∃ S2 : Fin 64 → Bool, Z64.AP4Free S2 ∧ 25 ≤ subsetCard S2 ∧
        subsetCard (fun i : Fin 32 => S2 (encE64 i)) = 13 ∧
        7 ≤ subsetCard (fun x : Fin 16 => S2 (encE64 (encE32 x))) := by
      let E1 : Fin 32 → Bool := fun i => S1 (encE64 i)
      have hsp := card_z32_split E1
      have hE1c : subsetCard E1 = 13 := hE1card
      by_cases h7 : 7 ≤ subsetCard (fun x : Fin 16 => E1 (encE32 x))
      · exact ⟨S1, hfree1, hcard1, hE1card, h7⟩
      · have h7o : 7 ≤ subsetCard (fun x : Fin 16 => E1 (encO32 x)) := by omega
        have haff := z64_affine_equiv 1 2 (by decide) (by decide) S1 hfree1
        let S2 : Fin 64 → Bool := fun z => S1 ⟨(1 * z.val + 2) % 64, Nat.mod_lt _ (by decide)⟩
        have hE2fn : (fun i : Fin 32 => S2 (encE64 i)) = fun i : Fin 32 => E1 ⟨(i.val + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
          funext i; dsimp only [S2, E1]; congr 1; apply Fin.ext; dsimp [encE64]; omega
        have hE2c : subsetCard (fun i : Fin 32 => S2 (encE64 i)) = 13 := by
          rw [hE2fn]
          rw [subsetCard_comp_bij
            (fun i : Fin 32 => ⟨(i.val + 1) % 32, Nat.mod_lt _ (by decide)⟩)
            (fun j : Fin 32 => ⟨(j.val + 31) % 32, Nat.mod_lt _ (by decide)⟩)
            (fun x => Fin.ext (by dsimp; omega)) (fun y => Fin.ext (by dsimp; omega)) E1]
          exact hE1card
        have hE20 : (fun x : Fin 16 => S2 (encE64 (encE32 x))) = fun x : Fin 16 => E1 (encO32 x) := by
          funext x; dsimp only [S2, E1]; congr 1; apply Fin.ext; dsimp [encE64, encE32, encO32]; omega
        exact ⟨S2, haff.1, by rw [haff.2]; exact hcard1, hE2c, by rw [hE20]; exact h7o⟩
    obtain ⟨S2, hfree2, hcard2, hE2card, hE20card⟩ := hex2
    -- Step 3: Shift by 4 * x0 so 0 ∈ E0
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x : Fin 16 => S2 (encE64 (encE32 x))) by omega)
    have haff3 := z64_affine_equiv 1 (4 * x0.val) (by decide) (by decide) S2 hfree2
    let S3 : Fin 64 → Bool := fun z => S2 ⟨(1 * z.val + 4 * x0.val) % 64, Nat.mod_lt _ (by decide)⟩
    have hfree3 : Z64.AP4Free S3 := haff3.1
    have hcard3 : 25 ≤ subsetCard S3 := by rw [haff3.2]; exact hcard2
    let E3 : Fin 32 → Bool := fun i => S3 (encE64 i)
    let E30 : Fin 16 → Bool := fun x => E3 (encE32 x)
    have hE3card : subsetCard E3 = 13 := by
      have hfn : E3 = fun i : Fin 32 => S2 (encE64 ⟨(i.val + 2 * x0.val) % 32, Nat.mod_lt _ (by decide)⟩) := by
        funext i; dsimp only [E3, S3]; congr 1; apply Fin.ext; dsimp [encE64]; omega
      rw [hfn, subsetCard_comp_bij
        (fun i : Fin 32 => ⟨(i.val + 2 * x0.val) % 32, Nat.mod_lt _ (by decide)⟩)
        (fun j : Fin 32 => ⟨(j.val + 32 - (2 * x0.val) % 32) % 32, Nat.mod_lt _ (by decide)⟩)
        (fun x => Fin.ext (by dsimp; omega)) (fun y => Fin.ext (by dsimp; omega)) (fun i => S2 (encE64 i))]
      exact hE2card
    have hE30card : 7 ≤ subsetCard E30 := by
      have hfn : E30 = fun x : Fin 16 => S2 (encE64 (encE32 ⟨(x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩)) := by
        funext x; dsimp only [E30, E3, S3]; congr 1; apply Fin.ext; dsimp [encE64, encE32]; omega
      rw [hfn, subsetCard_comp_bij
        (fun x : Fin 16 => ⟨(x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩)
        (fun y : Fin 16 => ⟨(y.val + 16 - x0.val) % 16, Nat.mod_lt _ (by decide)⟩)
        (fun x => Fin.ext (by dsimp; omega)) (fun y => Fin.ext (by dsimp; omega)) (fun x => S2 (encE64 (encE32 x)))]
      exact hE20card
    have hE30_0 : E30 ⟨0, by decide⟩ = true := by
      dsimp only [E30, E3, S3]
      have : (⟨(1 * (encE64 (encE32 ⟨0, by decide⟩)).val + 4 * x0.val) % 64, Nat.mod_lt _ (by decide)⟩ : Fin 64) =
          encE64 (encE32 x0) := Fin.ext (by dsimp [encE64, encE32]; omega)
      rw [this]; exact hx0
    have hE3free : Z32.AP4Free E3 := z64_coset_ap4Free S3 hfree3 0 (by decide)
    have hE30free : Z16.AP4Free E30 := z32_coset_ap4Free E3 hE3free 0 (by decide)
    -- Step 4: Canonicalize E30 into orbits16 via witTree16
    have hchk16 : checkOrb16 (subsetCard E30) (maskN E30) = true :=
      dfsAll16From1_sound byMax16 7 checkOrb16 E30 hE30_0
        (byMax16_legal_of_ap4Free Z16 byMax16 byMax16_valid E30 hE30free)
        hE30card dfsAll_Z16_orbits
    unfold checkOrb16 at hchk16
    cases hlu16 : witLookup witTree16 (maskN E30) with
    | none => rw [hlu16] at hchk16; cases hchk16
    | some code16 =>
      rw [hlu16] at hchk16
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk16
      obtain ⟨⟨hu16_odd, hu16_lt⟩, hmem16⟩ := hchk16
      let u16 := code16 / 16
      let t16 := code16 % 16
      have haff4 := z64_affine_equiv u16 (4 * t16) hu16_odd (by omega) S3 hfree3
      let S4 : Fin 64 → Bool := fun z => S3 ⟨(u16 * z.val + 4 * t16) % 64, Nat.mod_lt _ (by decide)⟩
      have hfree4 : Z64.AP4Free S4 := haff4.1
      have hcard4 : 25 ≤ subsetCard S4 := by rw [haff4.2]; exact hcard3
      let E4 : Fin 32 → Bool := fun i => S4 (encE64 i)
      let E40 : Fin 16 → Bool := fun x => E4 (encE32 x)
      let E42 : Fin 16 → Bool := fun x => E4 (encO32 x)
      have hE4free : Z32.AP4Free E4 := z64_coset_ap4Free S4 hfree4 0 (by decide)
      have hE42free : Z16.AP4Free E42 := z32_coset_ap4Free E4 hE4free 1 (by decide)
      have hE40fn : E40 = fun x : Fin 16 => E30 ⟨(u16 * x.val + t16) % 16, Nat.mod_lt _ (by decide)⟩ := by
        funext x; dsimp only [E40, E4, S4, E30, E3]; congr 1; apply Fin.ext; dsimp [encE64, encE32]
        have h4 : u16 * (2 * (2 * x.val)) = 4 * (u16 * x.val) := by ac_rfl
        omega
      have hE40mask : maskN E40 = Order64VerifyZ64.applyPerm 16 (fun k => (u16 * k + t16) % 16) (maskN E30) := by
        rw [hE40fn, applyPerm_Z64_eq_maskN (fun k => (u16 * k + t16) % 16) (fun k _ => Nat.mod_lt _ (by decide)) E30]
      have hE4card : subsetCard E4 = 13 := by
        have hfn : E4 = fun i : Fin 32 => E3 ⟨(u16 * i.val + 2 * t16) % 32, Nat.mod_lt _ (by decide)⟩ := by
          funext i; dsimp only [E4, S4, E3]; congr 1; apply Fin.ext; dsimp [encE64]
          have h2 : u16 * (2 * i.val) = 2 * (u16 * i.val) := by ac_rfl
          omega
        let v32 := u16 ^ 7 % 32
        have huv32 : (u16 * v32) % 32 = 1 := odd_inv_mod32 u16 hu16_odd (by omega)
        have hvu32 : (v32 * u16) % 32 = 1 := by rw [Nat.mul_comm]; exact huv32
        rw [hfn, subsetCard_comp_bij
          (fun i : Fin 32 => ⟨(u16 * i.val + 2 * t16) % 32, Nat.mod_lt _ (by decide)⟩)
          (fun j : Fin 32 => ⟨(v32 * (j.val + 32 - (2 * t16) % 32)) % 32, Nat.mod_lt _ (by decide)⟩)
          (fun x => Fin.ext (by
            dsimp only
            have hs : ((u16 * x.val + 2 * t16) % 32 + 32 - (2 * t16) % 32) % 32 = (u16 * x.val) % 32 := by omega
            rw [Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hvu32]
            simp [Nat.mod_eq_of_lt x.isLt]))
          (fun y => Fin.ext (by
            dsimp only
            have h1 : (u16 * ((v32 * (y.val + 32 - (2 * t16) % 32)) % 32)) % 32 = (y.val + 32 - (2 * t16) % 32) % 32 := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, huv32]; simp
            rw [Nat.add_mod, h1]; have := y.isLt; omega)) E3]
        exact hE3card
      have hE40card : subsetCard E40 = subsetCard E30 := by
        let v16 := u16 ^ 3 % 16
        have huv16 : (u16 * v16) % 16 = 1 := odd_inv_mod16 u16 hu16_odd hu16_lt
        have hvu16 : (v16 * u16) % 16 = 1 := by rw [Nat.mul_comm]; exact huv16
        rw [hE40fn, subsetCard_comp_bij
          (fun x : Fin 16 => ⟨(u16 * x.val + t16) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun y : Fin 16 => ⟨(v16 * (y.val + 16 - t16 % 16)) % 16, Nat.mod_lt _ (by decide)⟩)
          (fun x => Fin.ext (by
            dsimp only
            have hs : ((u16 * x.val + t16) % 16 + 16 - t16 % 16) % 16 = (u16 * x.val) % 16 := by omega
            rw [Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hvu16]
            simp [Nat.mod_eq_of_lt x.isLt]))
          (fun y => Fin.ext (by
            dsimp only
            have h1 : (u16 * ((v16 * (y.val + 16 - t16 % 16)) % 16)) % 16 = (y.val + 16 - t16 % 16) % 16 := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, huv16]; simp
            rw [Nat.add_mod, h1]; have := y.isLt; omega)) E30]
      have hin16 : (subsetCard E40, maskN E40) ∈ orbits16 := by
        rw [hE40card, hE40mask]; exact List.contains_iff_mem.mp hmem16
      -- Step 5: Canonicalize E4 into orbitsZ32 via witTreeZ32
      have hadj16 : Order64VerifyZ64.checkAdj16In32 Z32 encE32 encO32 (maskN E40) (adj16Z32 (maskN E40)) = true :=
        List.all_eq_true.mp adj16Z32_all_valid (subsetCard E40, maskN E40) hin16
      have hdfs32 : dfsAll16Adj byMax16 (adj16Z32 (maskN E40)) (13 - subsetCard E40)
          (checkLeafZ32 (maskN E40)) 16 0 0 0 0 = true :=
        List.all_eq_true.mp dfsAll_Z32_orbits (subsetCard E40, maskN E40) hin16
      have hE42card : 13 - subsetCard E40 ≤ subsetCard E42 := by
        have hsp := card_z32_split E4
        dsimp only [E40, E42]; omega
      have hchk32 : checkLeafZ32 (maskN E40) (subsetCard E42) (maskN E42) = true :=
        dfsAll16Adj_sound byMax16 (adj16Z32 (maskN E40)) (13 - subsetCard E40)
          (checkLeafZ32 (maskN E40)) E42
          (byMax16_legal_of_ap4Free Z16 byMax16 byMax16_valid E42 hE42free)
          (checkAdj16In32_sound Z32 encE32 encO32 E40 E42 E4 (fun _ => rfl) (fun _ => rfl) hE4free _ hadj16)
          hE42card hdfs32
      unfold checkLeafZ32 at hchk32
      dsimp only at hchk32
      have hinter : interleave16 (maskN E40) (maskN E42) = maskN E4 := interleave16_eq_maskN E4
      rw [hinter] at hchk32
      cases hlu32 : witLookup witTreeZ32 (maskN E4) with
      | none => rw [hlu32] at hchk32; cases hchk32
      | some code32 =>
        rw [hlu32] at hchk32
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk32
        obtain ⟨⟨hu32_odd, hu32_lt⟩, hmem32⟩ := hchk32
        let u32 := code32 / 32
        let t32 := code32 % 32
        have haff5 := z64_affine_equiv u32 (2 * t32) hu32_odd (by omega) S4 hfree4
        let S5 : Fin 64 → Bool := fun z => S4 ⟨(u32 * z.val + 2 * t32) % 64, Nat.mod_lt _ (by decide)⟩
        have hfree5 : Z64.AP4Free S5 := haff5.1
        have hcard5 : 25 ≤ subsetCard S5 := by rw [haff5.2]; exact hcard4
        let E5 : Fin 32 → Bool := fun i => S5 (encE64 i)
        let O5 : Fin 32 → Bool := fun i => S5 (encO64 i)
        have hE5fn : E5 = fun i : Fin 32 => E4 ⟨(u32 * i.val + t32) % 32, Nat.mod_lt _ (by decide)⟩ := by
          funext i; dsimp only [E5, S5, E4]; congr 1; apply Fin.ext; dsimp [encE64]
          have h2 : u32 * (2 * i.val) = 2 * (u32 * i.val) := by ac_rfl
          omega
        have hE5mask : maskN E5 = Order64VerifyZ64.applyPerm 32 (fun k => (u32 * k + t32) % 32) (maskN E4) := by
          rw [hE5fn, applyPerm_Z64_eq_maskN (fun k => (u32 * k + t32) % 32) (fun k _ => Nat.mod_lt _ (by decide)) E4]
        have hin32 : maskN E5 ∈ orbitsZ32 := by
          rw [hE5mask]; exact List.contains_iff_mem.mp hmem32
        -- Step 6: Look up matching certificate in z64OrbitsData and refute |O5| ≥ 12!
        have hany := List.all_eq_true.mp z64_orbits_match (maskN E5) hin32
        obtain ⟨⟨m', wits, tree⟩, hmemData, hmeq⟩ := List.any_eq_true.mp hany
        have hmEq : maskN E5 = m' := beq_iff_eq.mp hmeq
        have hitem := List.all_eq_true.mp z64_all_refuted (m', wits, tree) hmemData
        unfold checkZ64Item at hitem
        rw [Bool.and_eq_true, ← hmEq] at hitem
        have hadjS5 : AdjSound32 O5 (buildAdjFromWits32 wits) :=
          buildAdjFromWits32_sound Z64 encE64 encO64 E5 O5 S5 (fun _ => rfl) (fun _ => rfl) hfree5 wits hitem.1
        have hO5free : Z32.AP4Free O5 := z64_coset_ap4Free S5 hfree5 1 (by decide)
        have hO5cap0 : cardMask32 O5 0x55555555 ≤ 8 := by
          rw [cardMask32_even32]; exact exact_Z16.2 _ (z32_coset_ap4Free O5 hO5free 0 (by decide))
        have hO5cap1 : cardMask32 O5 0xAAAAAAAA ≤ 8 := by
          rw [cardMask32_odd32]; exact exact_Z16.2 _ (z32_coset_ap4Free O5 hO5free 1 (by decide))
        have hO5lt : subsetCard O5 < 12 :=
          checkRefute32_sound Z32 0x55555555 0xAAAAAAAA 8 8 12 O5 hO5free z32_part_mask hO5cap0 hO5cap1 tree
            0 0 (buildAdjFromWits32 wits) ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ hadjS5 hitem.2
        have hE5u : subsetCard E5 ≤ 13 := upper_Z32_13 E5 (z64_coset_ap4Free S5 hfree5 0 (by decide))
        have hsp5 := card_z64_split S5
        dsimp only [E5, O5] at hE5u hO5lt
        omega

/-- **Exact maximum (Order-64 Group #9/11)**: `alpha4(Z_64) = 24`. -/
theorem exact_Z64 : Z64.ExactMax 24 := ⟨lower_Z64_24, upper_Z64_24⟩

/-! ## Section 3. Shared `Z_4 × Z_8` Index-2 Helpers & `Z_8 × Z_8 = 28` (Order-64 Group #10/11) -/

private theorem z48_mul_val (a b : Fin 32) :
    (Z4xZ8.mul a b).val = ((a.val / 8 + b.val / 8) % 4) * 8 + (a.val % 8 + b.val % 8) % 8 := rfl

private theorem z88_mul_val (a b : Fin 64) :
    (Z8xZ8.mul a b).val = ((a.val / 8 + b.val / 8) % 8) * 8 + (a.val % 8 + b.val % 8) % 8 := rfl

private theorem z28_mul_val (a b : Fin 16) :
    (Z2xZ8.mul a b).val = ((a.val / 8 + b.val / 8) % 2) * 8 + (a.val % 8 + b.val % 8) % 8 := by
  have ha := a.isLt; have hb := b.isLt
  by_cases ha8 : 8 ≤ a.val <;> by_cases hb8 : 8 ≤ b.val
  all_goals simp [Z2xZ8, z2Prod, encZ2, decBit, decElem, Z8, cyclicGroup, ha8, hb8] <;> omega

private theorem card_z88_split (S : Fin 64 → Bool) :
    subsetCard S = subsetCard (fun i => S (encE88 i)) + subsetCard (fun i => S (encO88 i)) :=
  card_split_two encE88 encO88
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encE88] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encO88] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; dsimp [encE88, encO88] at this; omega)
    (fun z => by
      by_cases hp : (z.val % 8) % 2 = 0
      · exact Or.inl ⟨⟨((z.val % 8) / 2) * 8 + z.val / 8, by omega⟩, Fin.ext (by dsimp [encE88]; omega)⟩
      · exact Or.inr ⟨⟨((z.val % 8) / 2) * 8 + z.val / 8, by omega⟩, Fin.ext (by dsimp [encO88]; omega)⟩) S

private theorem card_z48_split (E : Fin 32 → Bool) :
    subsetCard E = subsetCard (fun x => E (encE48 x)) + subsetCard (fun x => E (encO48 x)) :=
  card_split_two encE48 encO48
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encE48] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encO48] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; dsimp [encE48, encO48] at this; omega)
    (fun z => by
      by_cases hp : (z.val / 8) % 2 = 0
      · exact Or.inl ⟨⟨((z.val / 8) / 2) * 8 + z.val % 8, by omega⟩, Fin.ext (by dsimp [encE48]; omega)⟩
      · exact Or.inr ⟨⟨((z.val / 8) / 2) * 8 + z.val % 8, by omega⟩, Fin.ext (by dsimp [encO48]; omega)⟩) E

private theorem z88_coset_ap4Free (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S) (r : Nat) (hr : r < 2) :
    Z4xZ8.AP4Free (fun i : Fin 32 => S ⟨(i.val % 8) * 8 + (2 * (i.val / 8) + r), by omega⟩) :=
  ap4Free_of_emb Z4xZ8 Z8xZ8 (fun i => ⟨(i.val % 8) * 8 + (2 * (i.val / 8) + r), by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun a g => by
      let g' : Fin 64 := ⟨(g.val % 8) * 8 + 2 * (g.val / 8), by omega⟩
      have hstep : ∀ x : Fin 32,
          (⟨((Z4xZ8.mul x g).val % 8) * 8 + (2 * ((Z4xZ8.mul x g).val / 8) + r), by omega⟩ : Fin 64) =
          Z8xZ8.mul ⟨(x.val % 8) * 8 + (2 * (x.val / 8) + r), by omega⟩ g' := by
        intro x; apply Fin.ext; dsimp only; rw [z48_mul_val, z88_mul_val]; dsimp only [g']
        have := x.isLt; have := g.isLt
        have h1 : (x.val % 8 * 8 + (2 * (x.val / 8) + r)) / 8 = x.val % 8 := by omega
        have h2 : (x.val % 8 * 8 + (2 * (x.val / 8) + r)) % 8 = 2 * (x.val / 8) + r := by omega
        have h3 : (g.val % 8 * 8 + 2 * (g.val / 8)) / 8 = g.val % 8 := by omega
        have h4 : (g.val % 8 * 8 + 2 * (g.val / 8)) % 8 = 2 * (g.val / 8) := by omega
        rw [h1, h2, h3, h4]; omega
      exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩) hfree

private theorem z48_coset_ap4Free (E : Fin 32 → Bool) (hfree : Z4xZ8.AP4Free E) (r : Nat) (hr : r < 2) :
    Z2xZ8.AP4Free (fun x : Fin 16 => E ⟨(2 * (x.val / 8) + r) * 8 + x.val % 8, by omega⟩) :=
  ap4Free_of_emb Z2xZ8 Z4xZ8 (fun x => ⟨(2 * (x.val / 8) + r) * 8 + x.val % 8, by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun a g => by
      let g' : Fin 32 := ⟨(2 * (g.val / 8)) * 8 + g.val % 8, by omega⟩
      have hstep : ∀ x : Fin 16,
          (⟨(2 * ((Z2xZ8.mul x g).val / 8) + r) * 8 + (Z2xZ8.mul x g).val % 8, by omega⟩ : Fin 32) =
          Z4xZ8.mul ⟨(2 * (x.val / 8) + r) * 8 + x.val % 8, by omega⟩ g' := by
        intro x; apply Fin.ext; dsimp only; rw [z28_mul_val, z48_mul_val]; dsimp only [g']
        have := x.isLt; have := g.isLt; omega
      exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩) hfree

private theorem z48_part_mask : ∀ i : Fin 32,
    ((0x00FF00FF : Nat).testBit i.val = true ∧ (0xFF00FF00 : Nat).testBit i.val = false) ∨
    ((0x00FF00FF : Nat).testBit i.val = false ∧ (0xFF00FF00 : Nat).testBit i.val = true) := by decide

private theorem cardMask32_evenA (O : Fin 32 → Bool) :
    cardMask32 O 0x00FF00FF = subsetCard (fun x : Fin 16 => O (encE48 x)) := by
  unfold cardMask32 subsetCard
  let L1 := ((List.finRange 16).filter (fun x => O (encE48 x))).map encE48
  let L2 := (List.finRange 32).filter (fun i => (0x00FF00FF : Nat).testBit i.val && O i)
  have hbit : ∀ i : Fin 32, (0x00FF00FF : Nat).testBit i.val = decide ((i.val / 8) % 2 = 0) := by decide
  have hinj : ∀ x y : Fin 16, encE48 x = encE48 y → x = y := fun x y h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [encE48] at this; omega)
  have hnod1 : L1.Nodup := nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange 16))
  have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange 32)
  have hsub1 : ∀ z ∈ L1, z ∈ L2 := by
    intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have hOx := (List.mem_filter.mp hx).2
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    rw [hbit, hOx, Bool.and_true, decide_eq_true_eq]; dsimp [encE48]; omega
  have hsub2 : ∀ z ∈ L2, z ∈ L1 := by
    intro z hz
    have hp := (List.mem_filter.mp hz).2
    rw [Bool.and_eq_true, hbit, decide_eq_true_eq] at hp
    refine List.mem_map.mpr ⟨⟨((z.val / 8) / 2) * 8 + z.val % 8, by omega⟩, ?_, Fin.ext (by dsimp [encE48]; omega)⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    have hzEq : encE48 ⟨((z.val / 8) / 2) * 8 + z.val % 8, by omega⟩ = z := Fin.ext (by dsimp [encE48]; omega)
    rw [hzEq]; exact hp.2
  have hlen : L1.length = L2.length :=
    Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
  simpa [L1, L2, List.length_map] using hlen.symm

private theorem cardMask32_oddA (O : Fin 32 → Bool) :
    cardMask32 O 0xFF00FF00 = subsetCard (fun x : Fin 16 => O (encO48 x)) := by
  have hsp1 := card_z48_split O
  have hsp2 := subsetCard_eq_add_partition O 0x00FF00FF 0xFF00FF00 z48_part_mask
  have he := cardMask32_evenA O
  omega

private theorem interleaveZ48_go_zero (m0 m1 acc : Nat) :
    Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 0 acc = acc := rfl

private theorem interleaveZ48_go_succ (m0 m1 k acc : Nat) :
    Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 (k + 1) acc =
    Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 k
      (if m1.testBit k then
         (if m0.testBit k then acc + 2 ^ ((2 * (k / 8)) * 8 + k % 8) else acc) + 2 ^ ((2 * (k / 8) + 1) * 8 + k % 8)
       else
         (if m0.testBit k then acc + 2 ^ ((2 * (k / 8)) * 8 + k % 8) else acc)) := rfl

private theorem add_two_pow_of_testBit_false (x idx : Nat) (hx0 : x.testBit idx = false) :
    (∀ B, idx < B → x < 2 ^ B → x + 2 ^ idx < 2 ^ B) ∧
    ∀ j : Nat, (x + 2 ^ idx).testBit j = (x.testBit j || decide (j = idx)) := by
  have hbit_eq : ∀ n k : Nat, n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
    intro n k
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    cases h : (n / 2 ^ k) % 2 with
    | zero => simp
    | succ m => cases m with | zero => simp | succ _ => omega
  have hbit0 : (x / 2 ^ idx) % 2 = 0 := by
    rw [hbit_eq, decide_eq_false_iff_not] at hx0; omega
  have hx_decomp : x = (x / 2 ^ (idx + 1)) * 2 ^ (idx + 1) + x % 2 ^ idx := by
    have h1 := Nat.div_add_mod x (2 ^ idx)
    have h2 := Nat.div_add_mod (x / 2 ^ idx) 2
    have hpow : 2 ^ (idx + 1) = 2 ^ idx * 2 := Nat.pow_succ 2 idx
    have hdiv : x / 2 ^ (idx + 1) = (x / 2 ^ idx) / 2 := by rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [hdiv, hpow]
    have hmul : (x / 2 ^ idx / 2) * (2 ^ idx * 2) = 2 ^ idx * (2 * (x / 2 ^ idx / 2)) := by ac_rfl
    have hmul2 : 2 ^ idx * (2 * (x / 2 ^ idx / 2)) = 2 ^ idx * (x / 2 ^ idx) := by
      congr 1; omega
    rw [hmul, hmul2]; omega
  have hpow_pos : 0 < 2 ^ idx := Nat.pow_pos (by decide)
  have hmod_lt : x % 2 ^ idx < 2 ^ idx := Nat.mod_lt x hpow_pos
  have hpow_s : 2 ^ (idx + 1) = 2 * 2 ^ idx := by rw [Nat.pow_succ, Nat.mul_comm]
  refine ⟨fun B hlt hxlt => ?_, fun j => ?_⟩
  · have hq_lt : x / 2 ^ (idx + 1) < 2 ^ (B - (idx + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hxlt
    have hle : (x / 2 ^ (idx + 1) + 1) * 2 ^ (idx + 1) ≤ 2 ^ B := by
      have h1 : (x / 2 ^ (idx + 1) + 1) * 2 ^ (idx + 1) ≤ 2 ^ (B - (idx + 1)) * 2 ^ (idx + 1) :=
        Nat.mul_le_mul_right _ hq_lt
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)] at h1
      exact h1
    rw [hx_decomp]
    have hsum : (x / 2 ^ (idx + 1)) * 2 ^ (idx + 1) + x % 2 ^ idx + 2 ^ idx <
        (x / 2 ^ (idx + 1) + 1) * 2 ^ (idx + 1) := by
      rw [Nat.add_mul, Nat.one_mul, hpow_s]; omega
    omega
  · rw [hbit_eq, hbit_eq]
    by_cases hlt : j < idx
    · have hpow : 2 ^ idx = 2 ^ (idx - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv : (x + 2 ^ idx) / 2 ^ j = x / 2 ^ j + 2 ^ (idx - j) := by
        rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide))]
      have hev : 2 ^ (idx - j) % 2 = 0 := by
        have : idx - j = (idx - j - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hne : j ≠ idx := by omega
      rw [hdiv]; simp only [hne, decide_false, Bool.or_false]
      have hmod : (x / 2 ^ j + 2 ^ (idx - j)) % 2 = (x / 2 ^ j) % 2 := by omega
      rw [hmod]
    · by_cases heq : j = idx
      · subst heq
        have hdiv : (x + 2 ^ j) / 2 ^ j = x / 2 ^ j + 1 := by
          have := Nat.add_mul_div_right x 1 (Nat.pow_pos (a := 2) (n := j) (by decide))
          simpa using this
        rw [hdiv]; simp [hbit0]; omega
      · have hgt : idx + 1 ≤ j := by omega
        have hpow : 2 ^ j = 2 ^ (idx + 1) * 2 ^ (j - (idx + 1)) := by
          rw [← Nat.pow_add, Nat.add_sub_of_le hgt]
        have hdiv_eq : (x + 2 ^ idx) / 2 ^ j = x / 2 ^ j := by
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          congr 1
          have h1 : (x + 2 ^ idx) / 2 ^ (idx + 1) = x / 2 ^ (idx + 1) := by
            conv => lhs; rw [hx_decomp]
            have ha : x / 2 ^ (idx + 1) * 2 ^ (idx + 1) + x % 2 ^ idx + 2 ^ idx =
                (x % 2 ^ idx + 2 ^ idx) + x / 2 ^ (idx + 1) * 2 ^ (idx + 1) := by omega
            rw [ha, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [h1]
        rw [hdiv_eq]; simp [heq]

private theorem interleaveZ48_def (m0 m1 : Nat) :
    interleaveZ48 m0 m1 = Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 16 0 := rfl

private theorem interleaveZ48_eq_maskN (E : Fin 32 → Bool) :
    interleaveZ48 (maskN (fun x : Fin 16 => E (encE48 x))) (maskN (fun x : Fin 16 => E (encO48 x))) = maskN E := by
  rw [interleaveZ48_def]
  let m0 := maskN (fun x : Fin 16 => E (encE48 x))
  let m1 := maskN (fun x : Fin 16 => E (encO48 x))
  -- Prove directly via `maskN_eq_of_bits` by tracking exact bits of `interleaveZ48.go`!
  have hgo : ∀ k (hk : k ≤ 16) (acc : Nat),
      (∀ j < 32, acc.testBit j = false ∨ k ≤ (j / 16) * 8 + j % 8) →
      acc < 2 ^ 32 →
      Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 k acc < 2 ^ 32 ∧
      ∀ j : Fin 32, (Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 k acc).testBit j.val =
        if (j.val / 16) * 8 + j.val % 8 < k then E j else acc.testBit j.val := by
    intro k
    induction k with
    | zero =>
      intro _ acc _ hacc_lt
      rw [interleaveZ48_go_zero]
      exact ⟨hacc_lt, fun j => by simp⟩
    | succ k ih =>
      intro hk acc hdisj hacc_lt
      rw [interleaveZ48_go_succ]
      have hk16 : k < 16 := by omega
      let p := k / 8
      let c := k % 8
      let idx0 := (2 * p) * 8 + c
      let idx1 := (2 * p + 1) * 8 + c
      have hidx0 : idx0 < 32 := by dsimp [idx0, p, c]; omega
      have hidx1 : idx1 < 32 := by dsimp [idx1, p, c]; omega
      have hne01 : idx0 ≠ idx1 := by dsimp [idx0, idx1, p, c]; omega
      have hacc0 : acc.testBit idx0 = false := by
        rcases hdisj idx0 hidx0 with h | h
        · exact h
        · dsimp [idx0, p, c] at h; omega
      have hacc1 : acc.testBit idx1 = false := by
        rcases hdisj idx1 hidx1 with h | h
        · exact h
        · dsimp [idx1, p, c] at h; omega
      have hadd_bit : ∀ (x idx : Nat), x.testBit idx = false → idx < 32 → x < 2 ^ 32 →
          x + 2 ^ idx < 2 ^ 32 ∧ ∀ j : Nat, (x + 2 ^ idx).testBit j = (x.testBit j || decide (j = idx)) :=
        fun x idx hx0 hlt hxlt =>
          let h := add_two_pow_of_testBit_false x idx hx0
          ⟨h.1 32 hlt hxlt, h.2⟩
      have hm0 : m0.testBit k = E ⟨idx0, hidx0⟩ := by
        dsimp only [m0]; rw [maskN_bit _ ⟨k, hk16⟩]; rfl
      have hm1 : m1.testBit k = E ⟨idx1, hidx1⟩ := by
        dsimp only [m1]; rw [maskN_bit _ ⟨k, hk16⟩]; rfl
      let a1 := if m0.testBit k then acc + 2 ^ idx0 else acc
      let a2 := if m1.testBit k then a1 + 2 ^ idx1 else a1
      have ha1 : a1 < 2 ^ 32 ∧ ∀ j : Nat, a1.testBit j = if j = idx0 then E ⟨idx0, hidx0⟩ else acc.testBit j := by
        dsimp only [a1]; rw [hm0]
        cases hE0 : E ⟨idx0, hidx0⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hacc_lt, fun j => ?_⟩
          by_cases hj : j = idx0
          · subst hj; simp [hacc0]
          · simp [hj]
        · simp only [↓reduceIte]
          obtain ⟨hlt1, hbits1⟩ := hadd_bit acc idx0 hacc0 hidx0 hacc_lt
          refine ⟨hlt1, fun j => ?_⟩
          rw [hbits1]
          by_cases hj : j = idx0
          · subst hj; simp
          · simp [hj]
      have ha1_idx1 : a1.testBit idx1 = false := by
        rw [ha1.2 idx1]; simp [hne01.symm, hacc1]
      have ha2 : a2 < 2 ^ 32 ∧ ∀ j : Nat, a2.testBit j =
          if j = idx1 then E ⟨idx1, hidx1⟩ else if j = idx0 then E ⟨idx0, hidx0⟩ else acc.testBit j := by
        dsimp only [a2]; rw [hm1]
        cases hE1 : E ⟨idx1, hidx1⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨ha1.1, fun j => ?_⟩
          by_cases hj : j = idx1
          · subst hj; simp [ha1_idx1]
          · simp [hj, ha1.2]
        · simp only [↓reduceIte]
          obtain ⟨hlt2, hbits2⟩ := hadd_bit a1 idx1 ha1_idx1 hidx1 ha1.1
          refine ⟨hlt2, fun j => ?_⟩
          rw [hbits2, ha1.2]
          by_cases hj : j = idx1
          · subst hj; simp
          · simp [hj]
      have hdisj2 : ∀ j < 32, a2.testBit j = false ∨ k ≤ (j / 16) * 8 + j % 8 := by
        intro j hj
        rw [ha2.2 j]
        by_cases h1 : j = idx1
        · subst h1; right; dsimp [idx1, p, c]; omega
        · by_cases h0 : j = idx0
          · subst h0; right; dsimp [idx0, p, c]; omega
          · simp only [h1, h0, ↓reduceIte]
            rcases hdisj j hj with hf | hge
            · exact Or.inl hf
            · exact Or.inr (by omega)
      have hrec := ih (by omega) a2 hdisj2 ha2.1
      change Order64VerifyZ8xZ8.interleaveZ48.go m0 m1 k a2 < 2 ^ 32 ∧ _
      refine ⟨hrec.1, fun j => ?_⟩
      rw [hrec.2 j, ha2.2 j.val]
      by_cases hlt : (j.val / 16) * 8 + j.val % 8 < k
      · have hlt2 : (j.val / 16) * 8 + j.val % 8 < k + 1 := by omega
        simp [hlt, hlt2]
      · by_cases heq : (j.val / 16) * 8 + j.val % 8 = k
        · have hlt2 : (j.val / 16) * 8 + j.val % 8 < k + 1 := by omega
          simp only [hlt, hlt2, ↓reduceIte]
          by_cases hpar : (j.val / 8) % 2 = 0
          · have hj0 : j.val = idx0 := by dsimp [idx0, p, c]; omega
            have hjEq : j = ⟨idx0, hidx0⟩ := Fin.ext hj0
            simp [hjEq, hne01]
          · have hj1 : j.val = idx1 := by dsimp [idx1, p, c]; omega
            have hjEq : j = ⟨idx1, hidx1⟩ := Fin.ext hj1
            simp [hjEq]
        · have hnot2 : ¬ (j.val / 16) * 8 + j.val % 8 < k + 1 := by omega
          have hne0 : j.val ≠ idx0 := by intro h; rw [h] at heq; dsimp [idx0, p, c] at heq; omega
          have hne1 : j.val ≠ idx1 := by intro h; rw [h] at heq; dsimp [idx1, p, c] at heq; omega
          simp [hlt, hnot2, hne0, hne1]
  have hres := hgo 16 (Nat.le_refl 16) 0 (fun _ _ => Or.inl (by simp)) (by decide)
  apply maskN_eq_of_bits hres.1 E
  intro j
  have hj := hres.2 j
  have hlt : (j.val / 16) * 8 + j.val % 8 < 16 := by have := j.isLt; omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)] at hj
  exact hj

private theorem int_mod_mul {m a b c d : Int} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a * b) % m = (c * d) % m := by rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem int_mod_add {m a b c d : Int} (h1 : a % m = c % m) (h2 : b % m = d % m) :
    (a + b) % m = (c + d) % m := by rw [Int.add_emod, h1, h2, ← Int.add_emod]

/-- Closed-form inverse witness for general affine automorphisms of `Z_8 × Z_8`:
`f(x, y) = ((s*x + r*y + tb) % 8, (2*q*x + p*y + sy) % 8)` with `p, s` odd. -/
private theorem z88_affine_bij (p q r s sy tb : Nat)
    (hp_odd : p % 2 = 1) (hs_odd : s % 2 = 1) (_hp_lt : p < 8) (_hs_lt : s < 8) :
    let f : Fin 64 → Fin 64 := fun z =>
      ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
        (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩
    ∃ fInv : Fin 64 → Fin 64, (∀ z : Fin 64, fInv (f z) = z) ∧ (∀ w : Fin 64, f (fInv w) = w) := by
  let det := (s * p + 6 * q * r) % 8
  have hdet_odd : det % 2 = 1 := by
    dsimp only [det]
    have hsp : (s * p) % 2 = 1 := by rw [Nat.mul_mod, hs_odd, hp_odd]
    have h6 : (6 * q * r) % 2 = 0 := by
      have : 6 * q * r = 2 * (3 * q * r) := by ac_rfl
      omega
    omega
  have hdet_sq : (det * det) % 8 = 1 := odd_sq_mod8 det hdet_odd (Nat.mod_lt _ (by decide))
  let pZ : Int := p; let qZ : Int := q; let rZ : Int := r; let sZ : Int := s
  let detZ : Int := sZ * pZ - 2 * qZ * rZ
  have hdetZ : ((det : Nat) : Int) % 8 = detZ % 8 := by
    dsimp only [det, detZ, pZ, qZ, rZ, sZ]
    have hcast : ((s * p + 6 * q * r : Nat) : Int) = (s : Int) * p + 6 * ((q : Int) * r) := by
      simp [Int.natCast_add, Int.natCast_mul]; ac_rfl
    have hqr : (2 : Int) * (q : Int) * (r : Int) = 2 * ((q : Int) * r) := by ac_rfl
    have hmod : (((s * p + 6 * q * r) % 8 : Nat) : Int) % 8 = ((s * p + 6 * q * r : Nat) : Int) % 8 := by omega
    rw [hmod, hcast, hqr]; omega
  have hdetZ_sq : (detZ * detZ) % 8 = (1 : Int) % 8 := by
    have h1 : (detZ * detZ) % 8 = (((det * det : Nat) : Int)) % 8 := by
      rw [Int.natCast_mul]; exact int_mod_mul hdetZ.symm hdetZ.symm
    rw [h1]; omega
  have hnegR : (((8 - r % 8 : Nat) : Int)) % 8 = (-rZ) % 8 := by dsimp only [rZ]; omega
  have hneg2Q : (((8 - (2 * q) % 8 : Nat) : Int)) % 8 = (-(2 * qZ)) % 8 := by dsimp only [qZ]; omega
  let f : Fin 64 → Fin 64 := fun z =>
    ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
      (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩
  let fInv : Fin 64 → Fin 64 := fun w =>
    let ux := (w.val / 8 + 8 - tb % 8) % 8
    let uy := (w.val % 8 + 8 - sy % 8) % 8
    let nx := (det * (p * ux + (8 - r % 8) * uy)) % 8
    let ny := (det * ((8 - (2 * q) % 8) * ux + s * uy)) % 8
    ⟨nx * 8 + ny, by omega⟩
  have hlin_id_x : ∀ x y : Nat, x < 8 → y < 8 →
      (det * (p * ((s * x + r * y) % 8) + (8 - r % 8) * ((2 * q * x + p * y) % 8))) % 8 = x := by
    intro x y hx hy
    let xZ : Int := x; let yZ : Int := y
    have hZ : ((det * (p * ((s * x + r * y) % 8) + (8 - r % 8) * ((2 * q * x + p * y) % 8)) : Nat) : Int) % 8 = xZ := by
      have hcast : ((det * (p * ((s * x + r * y) % 8) + (8 - r % 8) * ((2 * q * x + p * y) % 8)) : Nat) : Int) =
          (det : Int) * (pZ * (((s * x + r * y) % 8 : Nat) : Int) + ((8 - r % 8 : Nat) : Int) * (((2 * q * x + p * y) % 8 : Nat) : Int)) := by
        simp [Int.natCast_add, Int.natCast_mul, pZ]
      have ha : (((s * x + r * y) % 8 : Nat) : Int) % 8 = (sZ * xZ + rZ * yZ) % 8 := by
        have : ((s * x + r * y : Nat) : Int) = sZ * xZ + rZ * yZ := by simp [Int.natCast_add, Int.natCast_mul, sZ, rZ, xZ, yZ]
        omega
      have hb : (((2 * q * x + p * y) % 8 : Nat) : Int) % 8 = (2 * qZ * xZ + pZ * yZ) % 8 := by
        have : ((2 * q * x + p * y : Nat) : Int) = 2 * qZ * xZ + pZ * yZ := by simp [Int.natCast_add, Int.natCast_mul, qZ, pZ, xZ, yZ]
        omega
      rw [hcast]
      rw [int_mod_mul hdetZ (int_mod_add (int_mod_mul rfl ha) (int_mod_mul hnegR hb))]
      have halg : pZ * (sZ * xZ + rZ * yZ) + -rZ * (2 * qZ * xZ + pZ * yZ) = detZ * xZ := by
        dsimp only [detZ]
        have t1 : pZ * (sZ * xZ) = sZ * pZ * xZ := by ac_rfl
        have t2 : pZ * (rZ * yZ) = rZ * (pZ * yZ) := by ac_rfl
        have t3 : -rZ * (2 * qZ * xZ) = -(2 * qZ * rZ * xZ) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have t4 : -rZ * (pZ * yZ) = -(rZ * (pZ * yZ)) := by rw [Int.neg_mul]
        rw [Int.mul_add, Int.mul_add, Int.sub_mul, t1, t2, t3, t4]; omega
      rw [halg, ← Int.mul_assoc, int_mod_mul hdetZ_sq rfl, Int.one_mul]; dsimp only [xZ]; omega
    omega
  have hlin_id_y : ∀ x y : Nat, x < 8 → y < 8 →
      (det * ((8 - (2 * q) % 8) * ((s * x + r * y) % 8) + s * ((2 * q * x + p * y) % 8))) % 8 = y := by
    intro x y hx hy
    let xZ : Int := x; let yZ : Int := y
    have hZ : ((det * ((8 - (2 * q) % 8) * ((s * x + r * y) % 8) + s * ((2 * q * x + p * y) % 8)) : Nat) : Int) % 8 = yZ := by
      have hcast : ((det * ((8 - (2 * q) % 8) * ((s * x + r * y) % 8) + s * ((2 * q * x + p * y) % 8)) : Nat) : Int) =
          (det : Int) * (((8 - (2 * q) % 8 : Nat) : Int) * (((s * x + r * y) % 8 : Nat) : Int) + sZ * (((2 * q * x + p * y) % 8 : Nat) : Int)) := by
        simp [Int.natCast_add, Int.natCast_mul, sZ]
      have ha : (((s * x + r * y) % 8 : Nat) : Int) % 8 = (sZ * xZ + rZ * yZ) % 8 := by
        have : ((s * x + r * y : Nat) : Int) = sZ * xZ + rZ * yZ := by simp [Int.natCast_add, Int.natCast_mul, sZ, rZ, xZ, yZ]
        omega
      have hb : (((2 * q * x + p * y) % 8 : Nat) : Int) % 8 = (2 * qZ * xZ + pZ * yZ) % 8 := by
        have : ((2 * q * x + p * y : Nat) : Int) = 2 * qZ * xZ + pZ * yZ := by simp [Int.natCast_add, Int.natCast_mul, qZ, pZ, xZ, yZ]
        omega
      rw [hcast]
      rw [int_mod_mul hdetZ (int_mod_add (int_mod_mul hneg2Q ha) (int_mod_mul rfl hb))]
      have halg : -(2 * qZ) * (sZ * xZ + rZ * yZ) + sZ * (2 * qZ * xZ + pZ * yZ) = detZ * yZ := by
        dsimp only [detZ]
        have t1 : -(2 * qZ) * (sZ * xZ) = -(sZ * (2 * qZ * xZ)) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have t2 : -(2 * qZ) * (rZ * yZ) = -(2 * qZ * rZ * yZ) := by rw [Int.neg_mul]; congr 1; ac_rfl
        have t3 : sZ * (pZ * yZ) = sZ * pZ * yZ := by ac_rfl
        rw [Int.mul_add, Int.mul_add, Int.sub_mul, t1, t2, t3]; omega
      rw [halg, ← Int.mul_assoc, int_mod_mul hdetZ_sq rfl, Int.one_mul]; dsimp only [yZ]; omega
    omega
  have hleft : ∀ z : Fin 64, fInv (f z) = z := by
    intro z; apply Fin.ext; dsimp only [f, fInv]
    have hz := z.isLt
    have hdiv : (((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
        (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8) / 8 =
        (s * (z.val / 8) + r * (z.val % 8) + tb) % 8 := by omega
    have hmod : (((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
        (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8) % 8 =
        (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8 := by omega
    rw [hdiv, hmod]
    have hux : ((s * (z.val / 8) + r * (z.val % 8) + tb) % 8 + 8 - tb % 8) % 8 =
        (s * (z.val / 8) + r * (z.val % 8)) % 8 := by omega
    have huy : ((2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8 + 8 - sy % 8) % 8 =
        (2 * q * (z.val / 8) + p * (z.val % 8)) % 8 := by omega
    rw [hux, huy, hlin_id_x (z.val / 8) (z.val % 8) (by omega) (by omega),
        hlin_id_y (z.val / 8) (z.val % 8) (by omega) (by omega)]
    omega
  have hright : ∀ w : Fin 64, f (fInv w) = w := by
    -- Injectivity of f on Fin 64 follows from hleft; surjectivity follows from Pigeonhole or direct calc!
    -- Direct calc using the exact same mod-8 linear identity:
    intro w; apply Fin.ext; dsimp only [f, fInv]
    have hw := w.isLt
    let ux := (w.val / 8 + 8 - tb % 8) % 8
    let uy := (w.val % 8 + 8 - sy % 8) % 8
    have hux8 : ux < 8 := Nat.mod_lt _ (by decide)
    have huy8 : uy < 8 := Nat.mod_lt _ (by decide)
    let nx := (det * (p * ux + (8 - r % 8) * uy)) % 8
    let ny := (det * ((8 - (2 * q) % 8) * ux + s * uy)) % 8
    have hdiv : (nx * 8 + ny) / 8 = nx := by dsimp [nx, ny]; omega
    have hmod : (nx * 8 + ny) % 8 = ny := by dsimp [nx, ny]; omega
    rw [hdiv, hmod]
    have hrx : (s * nx + r * ny) % 8 = ux := by
      let uxZ : Int := ux; let uyZ : Int := uy
      have hnxZ : ((nx : Nat) : Int) % 8 = (detZ * (pZ * uxZ + (-rZ) * uyZ)) % 8 := by
        dsimp only [nx]
        have hc : ((det * (p * ux + (8 - r % 8) * uy) : Nat) : Int) =
            (det : Int) * (pZ * uxZ + ((8 - r % 8 : Nat) : Int) * uyZ) := by
          simp [Int.natCast_add, Int.natCast_mul, pZ, uxZ, uyZ]
        have hm : (((det * (p * ux + (8 - r % 8) * uy)) % 8 : Nat) : Int) % 8 =
            ((det * (p * ux + (8 - r % 8) * uy) : Nat) : Int) % 8 := by omega
        rw [hm, hc]; exact int_mod_mul hdetZ (int_mod_add rfl (int_mod_mul hnegR rfl))
      have hnyZ : ((ny : Nat) : Int) % 8 = (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) % 8 := by
        dsimp only [ny]
        have hc : ((det * ((8 - (2 * q) % 8) * ux + s * uy) : Nat) : Int) =
            (det : Int) * (((8 - (2 * q) % 8 : Nat) : Int) * uxZ + sZ * uyZ) := by
          simp [Int.natCast_add, Int.natCast_mul, sZ, uxZ, uyZ]
        have hm : (((det * ((8 - (2 * q) % 8) * ux + s * uy)) % 8 : Nat) : Int) % 8 =
            ((det * ((8 - (2 * q) % 8) * ux + s * uy) : Nat) : Int) % 8 := by omega
        rw [hm, hc]; exact int_mod_mul hdetZ (int_mod_add (int_mod_mul hneg2Q rfl) rfl)
      have hZ : ((s * nx + r * ny : Nat) : Int) % 8 = uxZ := by
        have hc : ((s * nx + r * ny : Nat) : Int) = sZ * (nx : Int) + rZ * (ny : Int) := by
          simp [Int.natCast_add, Int.natCast_mul, sZ, rZ]
        rw [hc, int_mod_add (int_mod_mul rfl hnxZ) (int_mod_mul rfl hnyZ)]
        have halg : sZ * (detZ * (pZ * uxZ + -rZ * uyZ)) + rZ * (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) =
            (detZ * detZ) * uxZ := by
          have h1 : sZ * (detZ * (pZ * uxZ + -rZ * uyZ)) = detZ * (sZ * pZ * uxZ - sZ * rZ * uyZ) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_neg]
            have a1 : sZ * (detZ * (pZ * uxZ)) = detZ * (sZ * pZ * uxZ) := by ac_rfl
            have a2 : sZ * (detZ * (rZ * uyZ)) = detZ * (sZ * rZ * uyZ) := by ac_rfl
            rw [a1, a2]; omega
          have h2 : rZ * (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) = detZ * (-(2 * qZ * rZ * uxZ) + sZ * rZ * uyZ) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg]
            have a1 : rZ * (detZ * (2 * qZ * uxZ)) = detZ * (2 * qZ * rZ * uxZ) := by ac_rfl
            have a2 : rZ * (detZ * (sZ * uyZ)) = detZ * (sZ * rZ * uyZ) := by ac_rfl
            rw [a1, a2]
          rw [h1, h2, ← Int.mul_add]
          have h3 : sZ * pZ * uxZ - sZ * rZ * uyZ + (-(2 * qZ * rZ * uxZ) + sZ * rZ * uyZ) = detZ * uxZ := by
            dsimp only [detZ]; rw [Int.sub_mul]; omega
          rw [h3, Int.mul_assoc]
        rw [halg, int_mod_mul hdetZ_sq rfl, Int.one_mul]; dsimp only [uxZ]; omega
      omega
    have hry : (2 * q * nx + p * ny) % 8 = uy := by
      let uxZ : Int := ux; let uyZ : Int := uy
      have hnxZ : ((nx : Nat) : Int) % 8 = (detZ * (pZ * uxZ + (-rZ) * uyZ)) % 8 := by
        dsimp only [nx]
        have hc : ((det * (p * ux + (8 - r % 8) * uy) : Nat) : Int) =
            (det : Int) * (pZ * uxZ + ((8 - r % 8 : Nat) : Int) * uyZ) := by
          simp [Int.natCast_add, Int.natCast_mul, pZ, uxZ, uyZ]
        have hm : (((det * (p * ux + (8 - r % 8) * uy)) % 8 : Nat) : Int) % 8 =
            ((det * (p * ux + (8 - r % 8) * uy) : Nat) : Int) % 8 := by omega
        rw [hm, hc]; exact int_mod_mul hdetZ (int_mod_add rfl (int_mod_mul hnegR rfl))
      have hnyZ : ((ny : Nat) : Int) % 8 = (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) % 8 := by
        dsimp only [ny]
        have hc : ((det * ((8 - (2 * q) % 8) * ux + s * uy) : Nat) : Int) =
            (det : Int) * (((8 - (2 * q) % 8 : Nat) : Int) * uxZ + sZ * uyZ) := by
          simp [Int.natCast_add, Int.natCast_mul, sZ, uxZ, uyZ]
        have hm : (((det * ((8 - (2 * q) % 8) * ux + s * uy)) % 8 : Nat) : Int) % 8 =
            ((det * ((8 - (2 * q) % 8) * ux + s * uy) : Nat) : Int) % 8 := by omega
        rw [hm, hc]; exact int_mod_mul hdetZ (int_mod_add (int_mod_mul hneg2Q rfl) rfl)
      have hZ : ((2 * q * nx + p * ny : Nat) : Int) % 8 = uyZ := by
        have hc : ((2 * q * nx + p * ny : Nat) : Int) = (2 * qZ) * (nx : Int) + pZ * (ny : Int) := by
          simp [Int.natCast_add, Int.natCast_mul, qZ, pZ]
        rw [hc, int_mod_add (int_mod_mul rfl hnxZ) (int_mod_mul rfl hnyZ)]
        have halg : (2 * qZ) * (detZ * (pZ * uxZ + -rZ * uyZ)) + pZ * (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) =
            (detZ * detZ) * uyZ := by
          have h1 : (2 * qZ) * (detZ * (pZ * uxZ + -rZ * uyZ)) = detZ * (2 * qZ * pZ * uxZ - 2 * qZ * rZ * uyZ) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.mul_neg]
            have a1 : (2 * qZ) * (detZ * (pZ * uxZ)) = detZ * (2 * qZ * pZ * uxZ) := by ac_rfl
            have a2 : (2 * qZ) * (detZ * (rZ * uyZ)) = detZ * (2 * qZ * rZ * uyZ) := by ac_rfl
            rw [a1, a2]; omega
          have h2 : pZ * (detZ * (-(2 * qZ) * uxZ + sZ * uyZ)) = detZ * (-(2 * qZ * pZ * uxZ) + sZ * pZ * uyZ) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.mul_neg]
            have a1 : pZ * (detZ * (2 * qZ * uxZ)) = detZ * (2 * qZ * pZ * uxZ) := by ac_rfl
            have a2 : pZ * (detZ * (sZ * uyZ)) = detZ * (sZ * pZ * uyZ) := by ac_rfl
            rw [a1, a2]
          rw [h1, h2, ← Int.mul_add]
          have h3 : 2 * qZ * pZ * uxZ - 2 * qZ * rZ * uyZ + (-(2 * qZ * pZ * uxZ) + sZ * pZ * uyZ) = detZ * uyZ := by
            dsimp only [detZ]; rw [Int.sub_mul]; omega
          rw [h3, Int.mul_assoc]
        rw [halg, int_mod_mul hdetZ_sq rfl, Int.one_mul]; dsimp only [uyZ]; omega
      omega
    have hfx : (s * nx + r * ny + tb) % 8 = w.val / 8 := by
      rw [Nat.add_mod, hrx]; dsimp only [ux]; omega
    have hfy : (2 * q * nx + p * ny + sy) % 8 = w.val % 8 := by
      rw [Nat.add_mod, hry]; dsimp only [uy]; omega
    rw [hfx, hfy]; omega
  exact ⟨fInv, hleft, hright⟩

private theorem z88_affine_card (p q r s sy tb : Nat)
    (hp_odd : p % 2 = 1) (hs_odd : s % 2 = 1) (hp_lt : p < 8) (hs_lt : s < 8)
    (S : Fin 64 → Bool) :
    subsetCard (fun z : Fin 64 =>
      S ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
          (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩) = subsetCard S := by
  obtain ⟨fInv, hleft, hright⟩ := z88_affine_bij p q r s sy tb hp_odd hs_odd hp_lt hs_lt
  exact subsetCard_comp_bij _ fInv hleft hright S

private theorem z88_affine_equiv (p q r s sy tb : Nat)
    (hp_odd : p % 2 = 1) (hs_odd : s % 2 = 1) (hp_lt : p < 8) (hs_lt : s < 8)
    (S : Fin 64 → Bool) (hfree : Z8xZ8.AP4Free S) :
    Z8xZ8.AP4Free (fun z : Fin 64 =>
      S ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
          (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩) ∧
    subsetCard (fun z : Fin 64 =>
      S ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
          (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩) = subsetCard S := by
  obtain ⟨fInv, hleft, hright⟩ := z88_affine_bij p q r s sy tb hp_odd hs_odd hp_lt hs_lt
  let f : Fin 64 → Fin 64 := fun z =>
    ⟨((s * (z.val / 8) + r * (z.val % 8) + tb) % 8) * 8 +
      (2 * q * (z.val / 8) + p * (z.val % 8) + sy) % 8, by omega⟩
  have hpres : ∀ a g : Fin 64, ∃ g' : Fin 64,
      f (Z8xZ8.mul a g) = Z8xZ8.mul (f a) g' ∧
      f (Z8xZ8.mul (Z8xZ8.mul a g) g) = Z8xZ8.mul (Z8xZ8.mul (f a) g') g' ∧
      f (Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul a g) g) g) = Z8xZ8.mul (Z8xZ8.mul (Z8xZ8.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 64 := ⟨((s * (g.val / 8) + r * (g.val % 8)) % 8) * 8 +
                        (2 * q * (g.val / 8) + p * (g.val % 8)) % 8, by omega⟩
    have hstep : ∀ x : Fin 64, f (Z8xZ8.mul x g) = Z8xZ8.mul (f x) g' := by
      intro x; apply Fin.ext
      rw [z88_mul_val]; dsimp only [f, g']; rw [z88_mul_val]
      have hdivL : (((x.val / 8 + g.val / 8) % 8) * 8 + (x.val % 8 + g.val % 8) % 8) / 8 =
          (x.val / 8 + g.val / 8) % 8 := by omega
      have hmodL : (((x.val / 8 + g.val / 8) % 8) * 8 + (x.val % 8 + g.val % 8) % 8) % 8 =
          (x.val % 8 + g.val % 8) % 8 := by omega
      have hdivR1 : (((s * (x.val / 8) + r * (x.val % 8) + tb) % 8) * 8 +
          (2 * q * (x.val / 8) + p * (x.val % 8) + sy) % 8) / 8 =
          (s * (x.val / 8) + r * (x.val % 8) + tb) % 8 := by omega
      have hmodR1 : (((s * (x.val / 8) + r * (x.val % 8) + tb) % 8) * 8 +
          (2 * q * (x.val / 8) + p * (x.val % 8) + sy) % 8) % 8 =
          (2 * q * (x.val / 8) + p * (x.val % 8) + sy) % 8 := by omega
      have hdivR2 : (((s * (g.val / 8) + r * (g.val % 8)) % 8) * 8 +
          (2 * q * (g.val / 8) + p * (g.val % 8)) % 8) / 8 =
          (s * (g.val / 8) + r * (g.val % 8)) % 8 := by omega
      have hmodR2 : (((s * (g.val / 8) + r * (g.val % 8)) % 8) * 8 +
          (2 * q * (g.val / 8) + p * (g.val % 8)) % 8) % 8 =
          (2 * q * (g.val / 8) + p * (g.val % 8)) % 8 := by omega
      rw [hdivL, hmodL, hdivR1, hmodR1, hdivR2, hmodR2]
      have hmul8 : ∀ c u v : Nat, (c * ((u + v) % 8)) % 8 = (c * u + c * v) % 8 := fun c u v => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      have h1 : (s * ((x.val / 8 + g.val / 8) % 8) + r * ((x.val % 8 + g.val % 8) % 8) + tb) % 8 =
          ((s * (x.val / 8) + r * (x.val % 8) + tb) % 8 + (s * (g.val / 8) + r * (g.val % 8)) % 8) % 8 := by
        rw [Nat.add_mod (s * _ + _), Nat.add_mod (s * _), hmul8 s, hmul8 r]; omega
      have h2 : (2 * q * ((x.val / 8 + g.val / 8) % 8) + p * ((x.val % 8 + g.val % 8) % 8) + sy) % 8 =
          ((2 * q * (x.val / 8) + p * (x.val % 8) + sy) % 8 + (2 * q * (g.val / 8) + p * (g.val % 8)) % 8) % 8 := by
        rw [Nat.add_mod (2 * q * _ + _), Nat.add_mod (2 * q * _), hmul8 (2 * q), hmul8 p]; omega
      rw [h1, h2]
    exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩
  exact ap4Free_comp_equiv Z8xZ8 f fInv hleft hright hpres hfree

/-- Closed-form bijection cardinality invariance for `permZ48_128` on `Fin 32` (`p, s` odd),
derived directly by restricting `z88_affine_card` to the even `Z_4 × Z_8` coset `encE88`! -/
private theorem z48_perm128_bij (p q r s ta tc : Nat)
    (hp : p % 2 = 1) (hs : s % 2 = 1) (hplt : p < 8) (hslt : s < 8)
    (E : Fin 32 → Bool) :
    subsetCard (fun i : Fin 32 => E ⟨permZ48_128 p q r s ta tc i.val, by dsimp [permZ48_128]; omega⟩) =
    subsetCard E := by
  let S : Fin 64 → Bool := fun z =>
    if (z.val % 8) % 2 = 0 then E ⟨((z.val % 8) / 2) * 8 + z.val / 8, by omega⟩ else false
  let f : Fin 64 → Fin 64 := fun z =>
    ⟨((s * (z.val / 8) + r * (z.val % 8) + tc) % 8) * 8 +
      (2 * q * (z.val / 8) + p * (z.val % 8) + 2 * ta) % 8, by omega⟩
  have hcard : subsetCard (fun z => S (f z)) = subsetCard S :=
    z88_affine_card p q r s (2 * ta) tc hp hs hplt hslt S
  have hS0 : (fun i : Fin 32 => S (encE88 i)) = E := by
    funext i; dsimp only [S]
    have hpar : ((encE88 i).val % 8) % 2 = 0 := by dsimp [encE88]; have := i.isLt; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpar)]
    congr 1; apply Fin.ext; dsimp [encE88]; have := i.isLt; omega
  have hS1 : (fun i : Fin 32 => S (encO88 i)) = fun _ => false := by
    funext i; dsimp only [S]
    have hne : ((encO88 i).val % 8) % 2 ≠ 0 := by dsimp [encO88]; have := i.isLt; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have hSf0 : (fun i : Fin 32 => S (f (encE88 i))) =
      fun i : Fin 32 => E ⟨permZ48_128 p q r s ta tc i.val, by dsimp [permZ48_128]; omega⟩ := by
    funext i; dsimp only [S]
    have hi := i.isLt
    have hp2 : p * (2 * (i.val / 8)) = 2 * (p * (i.val / 8)) := by ac_rfl
    have hr2 : r * (2 * (i.val / 8)) = 2 * r * (i.val / 8) := by ac_rfl
    have hq2 : 2 * q * (i.val % 8) = 2 * (q * (i.val % 8)) := by ac_rfl
    have hfdiv : (f (encE88 i)).val / 8 = (2 * r * (i.val / 8) + s * (i.val % 8) + tc) % 8 := by
      dsimp only [f, encE88]
      have hm0 : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
      have hd0 : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
      rw [hm0, hd0, hr2]; omega
    have hfmod : (f (encE88 i)).val % 8 = 2 * ((p * (i.val / 8) + q * (i.val % 8) + ta) % 4) := by
      dsimp only [f, encE88]
      have hm0 : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
      have hd0 : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
      rw [hm0, hd0, hp2, hq2]; omega
    have hpar : ((f (encE88 i)).val % 8) % 2 = 0 := by rw [hfmod]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpar)]
    congr 1; apply Fin.ext; dsimp only [permZ48_128]; rw [hfdiv, hfmod]; omega
  have hSf1 : (fun i : Fin 32 => S (f (encO88 i))) = fun _ => false := by
    funext i; dsimp only [S]
    have hi := i.isLt
    have hp1 : p * (2 * (i.val / 8) + 1) = 2 * (p * (i.val / 8)) + p := by
      rw [Nat.mul_add, Nat.mul_one]; ac_rfl
    have hq2 : 2 * q * (i.val % 8) = 2 * (q * (i.val % 8)) := by ac_rfl
    have hne : ((f (encO88 i)).val % 8) % 2 ≠ 0 := by
      dsimp only [f, encO88]
      have hm0 : ((i.val % 8) * 8 + (2 * (i.val / 8) + 1)) % 8 = 2 * (i.val / 8) + 1 := by omega
      have hd0 : ((i.val % 8) * 8 + (2 * (i.val / 8) + 1)) / 8 = i.val % 8 := by omega
      rw [hm0, hd0, hp1, hq2]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
  have hsp1 := card_z88_split (fun z => S (f z))
  have hsp2 := card_z88_split S
  rw [hSf0, hSf1] at hsp1
  rw [hS0, hS1] at hsp2
  omega

private theorem z48_perm64_bij (p q r s ta tc : Nat)
    (hp : p % 2 = 1) (hs : s % 2 = 1) (hplt : p < 8) (hslt : s < 8)
    (E : Fin 32 → Bool) :
    subsetCard (fun i : Fin 32 => E ⟨permZ48_64 p q r s ta tc i.val, by dsimp [permZ48_64]; omega⟩) =
    subsetCard E := by
  have heq : (fun i : Fin 32 => E ⟨permZ48_64 p q r s ta tc i.val, by dsimp [permZ48_64]; omega⟩) =
      (fun i : Fin 32 => E ⟨permZ48_128 p (2 * q) r s ta tc i.val, by dsimp [permZ48_128]; omega⟩) := by
    funext i; rfl
  rw [heq]
  exact z48_perm128_bij p (2 * q) r s ta tc hp hs hplt hslt E

private theorem z28_perm_bij (s q ta tc : Nat) (hs : s % 2 = 1) (hslt : s < 8) (E : Fin 16 → Bool) :
    subsetCard (fun x : Fin 16 => E ⟨permZ28 s q ta tc x.val, by dsimp [permZ28]; omega⟩) =
    subsetCard E := by
  have hs8 : (s * s) % 8 = 1 := odd_sq_mod8 s hs hslt
  exact subsetCard_comp_bij
    (fun x : Fin 16 => ⟨permZ28 s q ta tc x.val, by dsimp [permZ28]; omega⟩)
    (fun y : Fin 16 =>
      let c := (s * (y.val % 8 + 8 - tc % 8)) % 8
      ⟨((y.val / 8 + q * c + ta) % 2) * 8 + c, by omega⟩)
    (fun x => Fin.ext (by
      dsimp only [permZ28]
      have hc : (s * (((s * (x.val % 8) + tc) % 8) + 8 - tc % 8)) % 8 = x.val % 8 := by
        have h1 : ((s * (x.val % 8) + tc) % 8 + 8 - tc % 8) % 8 = (s * (x.val % 8)) % 8 := by omega
        rw [Nat.mul_mod, h1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hs8]
        have : x.val % 8 < 8 := Nat.mod_lt _ (by decide)
        simp [Nat.mod_eq_of_lt this]
      have hmod : (((x.val / 8 + q * (x.val % 8) + ta) % 2) * 8 + (s * (x.val % 8) + tc) % 8) % 8 =
          (s * (x.val % 8) + tc) % 8 := by omega
      have hdiv : (((x.val / 8 + q * (x.val % 8) + ta) % 2) * 8 + (s * (x.val % 8) + tc) % 8) / 8 =
          (x.val / 8 + q * (x.val % 8) + ta) % 2 := by omega
      rw [hmod, hdiv, hc]; have := x.isLt; omega))
    (fun y => Fin.ext (by
      dsimp only [permZ28]
      let c := (s * (y.val % 8 + 8 - tc % 8)) % 8
      have hc2 : (s * c + tc) % 8 = y.val % 8 := by
        dsimp only [c]
        have h1 : (s * ((s * (y.val % 8 + 8 - tc % 8)) % 8)) % 8 = (y.val % 8 + 8 - tc % 8) % 8 := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hs8]; simp
        rw [Nat.add_mod, h1]; omega
      have hdiv : (((y.val / 8 + q * c + ta) % 2) * 8 + c) / 8 = (y.val / 8 + q * c + ta) % 2 := by
        have : c < 8 := Nat.mod_lt _ (by decide); omega
      have hmod : (((y.val / 8 + q * c + ta) % 2) * 8 + c) % 8 = c := by
        have : c < 8 := Nat.mod_lt _ (by decide); omega
      rw [hdiv, hmod, hc2]; have := y.isLt; omega)) E


/-- **Unconditional Kernel Upper Bound**: `alpha4(Z_8 × Z_8) ≤ 28`. -/
theorem upper_Z8xZ8_28 : Z8xZ8.UpperBound 28 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 28
  · exact hle
  · exfalso
    have hcardS : 29 ≤ subsetCard S := by omega
    have hex1 : ∃ S1 : Fin 64 → Bool, Z8xZ8.AP4Free S1 ∧ 29 ≤ subsetCard S1 ∧
        15 ≤ subsetCard (fun i : Fin 32 => S1 (encE88 i)) := by
      have hsp := card_z88_split S
      by_cases hE15 : 15 ≤ subsetCard (fun i : Fin 32 => S (encE88 i))
      · exact ⟨S, hfree, hcardS, hE15⟩
      · have hO15 : 15 ≤ subsetCard (fun i : Fin 32 => S (encO88 i)) := by omega
        have haff := z88_affine_equiv 1 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide) S hfree
        refine ⟨_, haff.1, by rw [haff.2]; exact hcardS, ?_⟩
        have heq : (fun i : Fin 32 =>
            S ⟨((1 * ((encE88 i).val / 8) + 0 * ((encE88 i).val % 8) + 0) % 8) * 8 +
               (2 * 0 * ((encE88 i).val / 8) + 1 * ((encE88 i).val % 8) + 1) % 8, by omega⟩) =
            (fun i : Fin 32 => S (encO88 i)) := by
          funext i; congr 1; apply Fin.ext; dsimp [encE88, encO88]; have := i.isLt
          have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
          have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
          rw [hd, hm]; omega
        rw [heq]; exact hO15
    obtain ⟨S1, hfree1, hcard1, hE1card⟩ := hex1
    have hex2 : ∃ S2 : Fin 64 → Bool, Z8xZ8.AP4Free S2 ∧ 29 ≤ subsetCard S2 ∧
        15 ≤ subsetCard (fun i : Fin 32 => S2 (encE88 i)) ∧
        8 ≤ subsetCard (fun x : Fin 16 => S2 (encE88 (encE48 x))) := by
      let E1 : Fin 32 → Bool := fun i => S1 (encE88 i)
      have hsp := card_z48_split E1
      have hE1c : 15 ≤ subsetCard E1 := hE1card
      by_cases h8 : 8 ≤ subsetCard (fun x : Fin 16 => E1 (encE48 x))
      · exact ⟨S1, hfree1, hcard1, hE1card, h8⟩
      · have h8o : 8 ≤ subsetCard (fun x : Fin 16 => E1 (encO48 x)) := by omega
        have haff := z88_affine_equiv 1 0 0 1 2 0 (by decide) (by decide) (by decide) (by decide) S1 hfree1
        let S2 : Fin 64 → Bool := fun z =>
          S1 ⟨((1 * (z.val / 8) + 0 * (z.val % 8) + 0) % 8) * 8 +
              (2 * 0 * (z.val / 8) + 1 * (z.val % 8) + 2) % 8, by omega⟩
        have hE2fn : (fun i : Fin 32 => S2 (encE88 i)) =
            fun i : Fin 32 => E1 ⟨permZ48_128 1 0 0 1 1 0 i.val, by dsimp [permZ48_128]; omega⟩ := by
          funext i; dsimp only [S2, E1, permZ48_128]; congr 1; apply Fin.ext; dsimp [encE88]; have := i.isLt
          have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
          have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
          rw [hd, hm]; omega
        have hE2c : 15 ≤ subsetCard (fun i : Fin 32 => S2 (encE88 i)) := by
          rw [hE2fn, z48_perm128_bij 1 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide) E1]
          exact hE1card
        have hE20 : (fun x : Fin 16 => S2 (encE88 (encE48 x))) = fun x : Fin 16 => E1 (encO48 x) := by
          funext x; dsimp only [S2, E1]; congr 1; apply Fin.ext; dsimp [encE88, encE48, encO48]; have := x.isLt
          have h1 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
          have h2 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
          have h3 : ((2 * (x.val / 8) + 1) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
          have h4 : ((2 * (x.val / 8) + 1) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) + 1 := by omega
          rw [h1, h2, h3, h4]
          have hd : (x.val % 8 * 8 + 2 * (2 * (x.val / 8))) / 8 = x.val % 8 := by omega
          have hm : (x.val % 8 * 8 + 2 * (2 * (x.val / 8))) % 8 = 2 * (2 * (x.val / 8)) := by omega
          rw [hd, hm]; omega
        exact ⟨S2, haff.1, by rw [haff.2]; exact hcard1, hE2c, by rw [hE20]; exact h8o⟩
    obtain ⟨S2, hfree2, hcard2, hE2card, hE20card⟩ := hex2
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x : Fin 16 => S2 (encE88 (encE48 x))) by omega)
    let p0 := x0.val / 8
    let c0 := x0.val % 8
    have haff3 := z88_affine_equiv 1 0 0 1 (4 * p0) c0 (by decide) (by decide) (by decide) (by decide) S2 hfree2
    let S3 : Fin 64 → Bool := fun z =>
      S2 ⟨((1 * (z.val / 8) + 0 * (z.val % 8) + c0) % 8) * 8 +
          (2 * 0 * (z.val / 8) + 1 * (z.val % 8) + 4 * p0) % 8, by omega⟩
    have hfree3 : Z8xZ8.AP4Free S3 := haff3.1
    have hcard3 : 29 ≤ subsetCard S3 := by rw [haff3.2]; exact hcard2
    let E3 : Fin 32 → Bool := fun i => S3 (encE88 i)
    let E30 : Fin 16 → Bool := fun x => E3 (encE48 x)
    have hE3card : 15 ≤ subsetCard E3 := by
      have hfn : E3 = fun i : Fin 32 => S2 (encE88 ⟨permZ48_128 1 0 0 1 (2 * p0) c0 i.val, by dsimp [permZ48_128]; omega⟩) := by
        funext i; dsimp only [E3, S3, permZ48_128]; congr 1; apply Fin.ext; dsimp [encE88, p0, c0]; have := i.isLt
        have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
        have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
        rw [hd, hm]; omega
      rw [hfn, z48_perm128_bij 1 0 0 1 (2 * p0) c0 (by decide) (by decide) (by decide) (by decide) (fun i => S2 (encE88 i))]
      exact hE2card
    have hE30card : 8 ≤ subsetCard E30 := by
      have hfn : E30 = fun x : Fin 16 => S2 (encE88 (encE48 ⟨permZ28 1 0 p0 c0 x.val, by dsimp [permZ28]; omega⟩)) := by
        funext x; dsimp only [E30, E3, S3, permZ28]; congr 1; apply Fin.ext; dsimp [encE88, encE48, p0, c0]; have := x.isLt
        have h1 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
        have h2 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
        rw [h1, h2]
        have hd : (x.val % 8 * 8 + 2 * (2 * (x.val / 8))) / 8 = x.val % 8 := by omega
        have hm : (x.val % 8 * 8 + 2 * (2 * (x.val / 8))) % 8 = 2 * (2 * (x.val / 8)) := by omega
        rw [hd, hm]; omega
      rw [hfn, z28_perm_bij 1 0 p0 c0 (by decide) (by decide) (fun x => S2 (encE88 (encE48 x)))]
      exact hE20card
    have hE30_0 : E30 ⟨0, by decide⟩ = true := by
      dsimp only [E30, E3, S3]
      have : (⟨((1 * ((encE88 (encE48 ⟨0, by decide⟩)).val / 8) + 0 * ((encE88 (encE48 ⟨0, by decide⟩)).val % 8) + c0) % 8) * 8 +
          (2 * 0 * ((encE88 (encE48 ⟨0, by decide⟩)).val / 8) + 1 * ((encE88 (encE48 ⟨0, by decide⟩)).val % 8) + 4 * p0) % 8, by omega⟩ : Fin 64) =
          encE88 (encE48 x0) := Fin.ext (by dsimp [encE88, encE48, p0, c0]; have := x0.isLt; omega)
      rw [this]; exact hx0
    have hE3free : Z4xZ8.AP4Free E3 := z88_coset_ap4Free S3 hfree3 0 (by decide)
    have hE30free : Z2xZ8.AP4Free E30 := z48_coset_ap4Free E3 hE3free 0 (by decide)
    have hchk28 : checkOrb28_8 (subsetCard E30) (maskN E30) = true :=
      dfsAll16From1_sound byMax28 8 checkOrb28_8 E30 hE30_0
        (byMax16_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid E30 hE30free)
        hE30card dfsAll_Z2xZ8_8
    unfold checkOrb28_8 at hchk28
    cases hlu28 : witLookup witTree28_8 (maskN E30) with
    | none => rw [hlu28] at hchk28; cases hchk28
    | some code28 =>
      rw [hlu28] at hchk28
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk28
      obtain ⟨⟨hs28_odd, hs28_lt⟩, hmem28⟩ := hchk28
      let tc28 := code28 % 8
      let ta28 := (code28 / 8) % 2
      let q28 := (code28 / 16) % 2
      let s28 := code28 / 32
      have haff4 := z88_affine_equiv 1 (2 * q28) 0 s28 (4 * ta28) tc28 (by decide) hs28_odd (by decide) hs28_lt S3 hfree3
      let S4 : Fin 64 → Bool := fun z =>
        S3 ⟨((s28 * (z.val / 8) + 0 * (z.val % 8) + tc28) % 8) * 8 +
            (2 * (2 * q28) * (z.val / 8) + 1 * (z.val % 8) + 4 * ta28) % 8, by omega⟩
      have hfree4 : Z8xZ8.AP4Free S4 := haff4.1
      have hcard4 : 29 ≤ subsetCard S4 := by rw [haff4.2]; exact hcard3
      let E4 : Fin 32 → Bool := fun i => S4 (encE88 i)
      let E40 : Fin 16 → Bool := fun x => E4 (encE48 x)
      let E41 : Fin 16 → Bool := fun x => E4 (encO48 x)
      have hE4free : Z4xZ8.AP4Free E4 := z88_coset_ap4Free S4 hfree4 0 (by decide)
      have hE41free : Z2xZ8.AP4Free E41 := z48_coset_ap4Free E4 hE4free 1 (by decide)
      have hE4card : 15 ≤ subsetCard E4 := by
        have hfn : E4 = fun i : Fin 32 => E3 ⟨permZ48_64 1 q28 0 s28 (2 * ta28) tc28 i.val, by dsimp [permZ48_64]; omega⟩ := by
          funext i; dsimp only [E4, S4, E3, permZ48_64]; congr 1; apply Fin.ext; dsimp [encE88]
          have := i.isLt
          have hq : 2 * (2 * q28) * (i.val % 8) = 2 * (2 * q28 * (i.val % 8)) := by ac_rfl
          have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
          have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
          rw [hd, hm, hq]; omega
        rw [hfn, z48_perm64_bij 1 q28 0 s28 (2 * ta28) tc28 (by decide) hs28_odd (by decide) hs28_lt E3]
        exact hE3card
      have hE40fn : E40 = fun x : Fin 16 => E30 ⟨permZ28 s28 q28 ta28 tc28 x.val, by dsimp [permZ28]; omega⟩ := by
        funext x; dsimp only [E40, E4, S4, E30, E3, permZ28]; congr 1; apply Fin.ext; dsimp [encE88, encE48]
        have := x.isLt
        have h1 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
        have h2 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
        rw [h1, h2]
        have hd : ((x.val % 8) * 8 + 2 * (2 * (x.val / 8))) / 8 = x.val % 8 := by omega
        have hm : ((x.val % 8) * 8 + 2 * (2 * (x.val / 8))) % 8 = 2 * (2 * (x.val / 8)) := by omega
        have hq : 2 * (2 * q28) * (x.val % 8) = 4 * (q28 * (x.val % 8)) := by
          have h22 : 2 * (2 * q28) = 4 * q28 := by omega
          rw [h22, Nat.mul_assoc]
        rw [hd, hm, hq]; omega
      have hE40mask : maskN E40 = Order64VerifyZ8xZ8.applyPerm 16 (permZ28 s28 q28 ta28 tc28) (maskN E30) := by
        rw [hE40fn, applyPerm_Z8xZ8_eq_maskN (permZ28 s28 q28 ta28 tc28) (fun k _ => by dsimp [permZ28]; omega) E30]
      have hE40card : subsetCard E40 = subsetCard E30 := by
        rw [hE40fn]; exact z28_perm_bij s28 q28 ta28 tc28 hs28_odd hs28_lt E30
      have hin28 : (subsetCard E40, maskN E40) ∈ orbits28_8 := by
        rw [hE40card, hE40mask]; exact List.contains_iff_mem.mp hmem28
      have hadj16 : Order64VerifyZ64.checkAdj16In32 Z4xZ8 encE48 encO48 (maskN E40) (adj16Z4xZ8 (maskN E40)) = true :=
        List.all_eq_true.mp adj16Z4xZ8_all_valid (subsetCard E40, maskN E40) hin28
      have hdfs64 : dfsAll16Adj byMax28 (adj16Z4xZ8 (maskN E40)) (15 - subsetCard E40)
          (checkLeafZ48_64 (subsetCard E40) (maskN E40)) 16 0 0 0 0 = true :=
        List.all_eq_true.mp dfsAll_Z4xZ8_64_orbits (subsetCard E40, maskN E40) hin28
      have hE41card : 15 - subsetCard E40 ≤ subsetCard E41 := by
        have hsp := card_z48_split E4; dsimp only [E40, E41]; omega
      have hchk64 : checkLeafZ48_64 (subsetCard E40) (maskN E40) (subsetCard E41) (maskN E41) = true :=
        dfsAll16Adj_sound byMax28 (adj16Z4xZ8 (maskN E40)) (15 - subsetCard E40)
          (checkLeafZ48_64 (subsetCard E40) (maskN E40)) E41
          (byMax16_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid E41 hE41free)
          (checkAdj16In32_sound Z4xZ8 encE48 encO48 E40 E41 E4 (fun _ => rfl) (fun _ => rfl) hE4free _ hadj16)
          hE41card hdfs64
      unfold checkLeafZ48_64 at hchk64
      dsimp only at hchk64
      have hinter : interleaveZ48 (maskN E40) (maskN E41) = maskN E4 := interleaveZ48_eq_maskN E4
      rw [hinter] at hchk64
      cases hlu64 : witLookup witTreeZ4xZ8_64 (maskN E4) with
      | none => rw [hlu64] at hchk64; cases hchk64
      | some code64 =>
        rw [hlu64] at hchk64
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk64
        obtain ⟨hp64_lt, hmem176⟩ := hchk64
        let tc64 := code64 % 8
        let ta64 := (code64 / 8) % 4
        let s64 := 2 * ((code64 / 32) % 4) + 1
        let r64 := (code64 / 128) % 4
        let q64 := (code64 / 512) % 2
        let p64 := 2 * (code64 / 1024) + 1
        have haff5 := z88_affine_equiv p64 (2 * q64) r64 s64 (2 * ta64) tc64
          (by dsimp [p64]; omega) (by dsimp [s64]; omega) (by dsimp [p64]; omega) (by dsimp [s64]; omega) S4 hfree4
        let S5 : Fin 64 → Bool := fun z =>
          S4 ⟨((s64 * (z.val / 8) + r64 * (z.val % 8) + tc64) % 8) * 8 +
              (2 * (2 * q64) * (z.val / 8) + p64 * (z.val % 8) + 2 * ta64) % 8, by omega⟩
        have hfree5 : Z8xZ8.AP4Free S5 := haff5.1
        have hcard5 : 29 ≤ subsetCard S5 := by rw [haff5.2]; exact hcard4
        let E5 : Fin 32 → Bool := fun i => S5 (encE88 i)
        have hE5fn : E5 = fun i : Fin 32 => E4 ⟨permZ48_64 p64 q64 r64 s64 ta64 tc64 i.val, by dsimp [permZ48_64]; omega⟩ := by
          funext i; dsimp only [E5, S5, E4, permZ48_64]; congr 1; apply Fin.ext; dsimp [encE88]
          have := i.isLt
          have hp2 : p64 * (2 * (i.val / 8)) = 2 * (p64 * (i.val / 8)) := by ac_rfl
          have hr2 : r64 * (2 * (i.val / 8)) = 2 * r64 * (i.val / 8) := by ac_rfl
          have hq2 : 2 * (2 * q64) * (i.val % 8) = 2 * (2 * q64 * (i.val % 8)) := by ac_rfl
          have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
          have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
          rw [hd, hm, hp2, hr2, hq2]; omega
        have hE5mask : maskN E5 = Order64VerifyZ8xZ8.applyPerm 32 (permZ48_64 p64 q64 r64 s64 ta64 tc64) (maskN E4) := by
          rw [hE5fn, applyPerm_Z8xZ8_eq_maskN (permZ48_64 p64 q64 r64 s64 ta64 tc64) (fun k _ => by dsimp [permZ48_64]; omega) E4]
        have hE5card : subsetCard E5 = subsetCard E40 + subsetCard E41 := by
          rw [hE5fn, z48_perm64_bij p64 q64 r64 s64 ta64 tc64 (by dsimp [p64]; omega) (by dsimp [s64]; omega)
            (by dsimp [p64]; omega) (by dsimp [s64]; omega) E4]
          exact card_z48_split E4
        have hin176 : (subsetCard E5, maskN E5) ∈ orbitsZ4xZ8_64 := by
          rw [hE5card, hE5mask]; exact List.contains_iff_mem.mp hmem176
        have hmap := List.all_eq_true.mp map176to88_valid (subsetCard E5, maskN E5) hin176
        unfold checkMap176to88 at hmap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hmap
        obtain ⟨hp88_lt, hmem88⟩ := hmap
        let code88 := map176to88 (maskN E5)
        let tc88 := code88 % 8
        let ta88 := (code88 / 8) % 4
        let s88 := 2 * ((code88 / 32) % 4) + 1
        let r88 := (code88 / 128) % 4
        let q88 := (code88 / 512) % 4
        let p88 := 2 * (code88 / 2048) + 1
        have haff6 := z88_affine_equiv p88 q88 r88 s88 (2 * ta88) tc88
          (by dsimp [p88]; omega) (by dsimp [s88]; omega) (by dsimp [p88]; omega) (by dsimp [s88]; omega) S5 hfree5
        let S6 : Fin 64 → Bool := fun z =>
          S5 ⟨((s88 * (z.val / 8) + r88 * (z.val % 8) + tc88) % 8) * 8 +
              (2 * q88 * (z.val / 8) + p88 * (z.val % 8) + 2 * ta88) % 8, by omega⟩
        have hfree6 : Z8xZ8.AP4Free S6 := haff6.1
        have hcard6 : 29 ≤ subsetCard S6 := by rw [haff6.2]; exact hcard5
        let E6 : Fin 32 → Bool := fun i => S6 (encE88 i)
        let O6 : Fin 32 → Bool := fun i => S6 (encO88 i)
        have hE6fn : E6 = fun i : Fin 32 => E5 ⟨permZ48_128 p88 q88 r88 s88 ta88 tc88 i.val, by dsimp [permZ48_128]; omega⟩ := by
          funext i; dsimp only [E6, S6, E5, permZ48_128]; congr 1; apply Fin.ext; dsimp [encE88]
          have := i.isLt
          have hp2 : p88 * (2 * (i.val / 8)) = 2 * (p88 * (i.val / 8)) := by ac_rfl
          have hr2 : r88 * (2 * (i.val / 8)) = 2 * r88 * (i.val / 8) := by ac_rfl
          have hq2 : 2 * q88 * (i.val % 8) = 2 * (q88 * (i.val % 8)) := by ac_rfl
          have hd : ((i.val % 8) * 8 + 2 * (i.val / 8)) / 8 = i.val % 8 := by omega
          have hm : ((i.val % 8) * 8 + 2 * (i.val / 8)) % 8 = 2 * (i.val / 8) := by omega
          rw [hd, hm, hp2, hr2, hq2]; omega
        have hE6mask : maskN E6 = Order64VerifyZ8xZ8.applyPerm 32 (permZ48_128 p88 q88 r88 s88 ta88 tc88) (maskN E5) := by
          rw [hE6fn, applyPerm_Z8xZ8_eq_maskN (permZ48_128 p88 q88 r88 s88 ta88 tc88) (fun k _ => by dsimp [permZ48_128]; omega) E5]
        have hE6card : subsetCard E6 = subsetCard E5 := by
          rw [hE6fn]
          exact z48_perm128_bij p88 q88 r88 s88 ta88 tc88 (by dsimp [p88]; omega) (by dsimp [s88]; omega)
            (by dsimp [p88]; omega) (by dsimp [s88]; omega) E5
        have hin88 : (subsetCard E6, maskN E6) ∈ orbitsZ8xZ8 := by
          rw [hE6card, hE6mask]; exact List.contains_iff_mem.mp hmem88
        have hany := List.all_eq_true.mp z8x8_orbits_match (subsetCard E6, maskN E6) hin88
        obtain ⟨⟨sz', m', wits, tree⟩, hmemData, hmeq⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hmeq
        obtain ⟨hszEq, hmEq⟩ := hmeq
        have hitem := List.all_eq_true.mp z8x8_all_refuted (sz', m', wits, tree) hmemData
        unfold checkZ8x8Item at hitem
        rw [Bool.and_eq_true, ← hszEq, ← hmEq] at hitem
        have hadjS6 : AdjSound32 O6 (buildAdjFromWits32 wits) :=
          buildAdjFromWits32_sound Z8xZ8 encE88 encO88 E6 O6 S6 (fun _ => rfl) (fun _ => rfl) hfree6 wits hitem.1
        have hO6free : Z4xZ8.AP4Free O6 := z88_coset_ap4Free S6 hfree6 1 (by decide)
        have hO6cap0 : cardMask32 O6 0x00FF00FF ≤ 10 := by
          rw [cardMask32_evenA]; exact exact_Z2xZ8.2 _ (z48_coset_ap4Free O6 hO6free 0 (by decide))
        have hO6cap1 : cardMask32 O6 0xFF00FF00 ≤ 10 := by
          rw [cardMask32_oddA]; exact exact_Z2xZ8.2 _ (z48_coset_ap4Free O6 hO6free 1 (by decide))
        have hO6lt : subsetCard O6 < 29 - subsetCard E6 :=
          checkRefute32_sound Z4xZ8 0x00FF00FF 0xFF00FF00 10 10 (29 - subsetCard E6) O6 hO6free z48_part_mask
            hO6cap0 hO6cap1 tree 0 0 (buildAdjFromWits32 wits)
            ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ hadjS6 hitem.2
        have hsp6 := card_z88_split S6
        dsimp only [E6, O6] at hO6lt
        omega

/-- **Exact maximum (Order-64 Group #10/11)**: `alpha4(Z_8 × Z_8) = 28`. -/
theorem exact_Z8xZ8 : Z8xZ8.ExactMax 28 := ⟨lower_Z8xZ8_28, upper_Z8xZ8_28⟩

/-! ## Section 4. Structural Obstruction `z2x16_no_7_7` & `Z_4 × Z_16 = 26` (Order-64 Group #11/11) -/

private def cardEven16 (A : Fin 16 → Bool) : Nat :=
  ((List.finRange 16).filter (fun i => (0x5555 : Nat).testBit i.val && A i)).length

private def cardOdd16 (A : Fin 16 → Bool) : Nat :=
  ((List.finRange 16).filter (fun i => (0xAAAA : Nat).testBit i.val && A i)).length

private theorem z216_mul_val (a b : Fin 32) :
    (Z2xZ16.mul a b).val = ((a.val / 16 + b.val / 16) % 2) * 16 + (a.val % 16 + b.val % 16) % 16 := by
  have ha := a.isLt; have hb := b.isLt
  by_cases ha16 : 16 ≤ a.val <;> by_cases hb16 : 16 ≤ b.val
  all_goals simp [Z2xZ16, z2Prod, encZ2, decBit, decElem, Z16, cyclicGroup, ha16, hb16] <;> omega

private theorem z216_layer_ap4Free (T : Fin 32 → Bool) (hfree : Z2xZ16.AP4Free T) (b : Bool) :
    Z16.AP4Free (fun x : Fin 16 => T (encZ2 b x)) :=
  ap4Free_of_emb Z16 Z2xZ16 (encZ2 b)
    (fun _ _ h => (encZ2_inj h).2)
    (fun a g => by
      let g' : Fin 32 := encZ2 false g
      have hstep : ∀ x : Fin 16, encZ2 b (Z16.mul x g) = Z2xZ16.mul (encZ2 b x) g' := by
        intro x; apply Fin.ext
        rw [z216_mul_val]; cases b <;> simp [encZ2, g', Z16, cyclicGroup] <;> omega
      exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩) hfree

private theorem z216_affine_equiv (u t : Nat) (flip : Bool) (hodd : u % 2 = 1) (hlt : u < 16)
    (T : Fin 32 → Bool) (hfree : Z2xZ16.AP4Free T) :
    Z2xZ16.AP4Free (fun z : Fin 32 =>
      T (encZ2 (xor (decBit (n := 16) z) flip) ⟨(u * (decElem (n := 16) z).val + t) % 16, Nat.mod_lt _ (by decide)⟩)) ∧
    subsetCard (fun z : Fin 32 =>
      T (encZ2 (xor (decBit (n := 16) z) flip) ⟨(u * (decElem (n := 16) z).val + t) % 16, Nat.mod_lt _ (by decide)⟩)) = subsetCard T := by
  let v := u ^ 3 % 16
  have huv : (u * v) % 16 = 1 := odd_inv_mod16 u hodd hlt
  have hvu : (v * u) % 16 = 1 := by rw [Nat.mul_comm]; exact huv
  let f : Fin 32 → Fin 32 := fun z =>
    encZ2 (xor (decBit (n := 16) z) flip) ⟨(u * (decElem (n := 16) z).val + t) % 16, Nat.mod_lt _ (by decide)⟩
  let fInv : Fin 32 → Fin 32 := fun w =>
    encZ2 (xor (decBit (n := 16) w) flip) ⟨(v * ((decElem (n := 16) w).val + 16 - t % 16)) % 16, Nat.mod_lt _ (by decide)⟩
  have hxor2 : ∀ b : Bool, xor (xor b flip) flip = b := fun b => by cases b <;> cases flip <;> rfl
  have hleft : ∀ x : Fin 32, fInv (f x) = x := by
    intro x; dsimp only [f, fInv]; rw [decBit_encZ2, decElem_encZ2, hxor2]
    have hx : (⟨(v * ((u * (decElem (n := 16) x).val + t) % 16 + 16 - t % 16)) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = decElem (n := 16) x := by
      apply Fin.ext; dsimp only
      have hs : ((u * (decElem (n := 16) x).val + t) % 16 + 16 - t % 16) % 16 = (u * (decElem (n := 16) x).val) % 16 := by omega
      rw [Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hvu]
      simp [Nat.mod_eq_of_lt (decElem (n := 16) x).isLt]
    rw [hx, encZ2_dec]
  have hright : ∀ y : Fin 32, f (fInv y) = y := by
    intro y; dsimp only [f, fInv]; rw [decBit_encZ2, decElem_encZ2, hxor2]
    have hy : (⟨(u * ((v * ((decElem (n := 16) y).val + 16 - t % 16)) % 16) + t) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = decElem (n := 16) y := by
      apply Fin.ext; dsimp only
      have h1 : (u * ((v * ((decElem (n := 16) y).val + 16 - t % 16)) % 16)) % 16 = ((decElem (n := 16) y).val + 16 - t % 16) % 16 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, huv]; simp
      rw [Nat.add_mod, h1]; have := (decElem (n := 16) y).isLt; omega
    rw [hy, encZ2_dec]
  have hpres : ∀ a g : Fin 32, ∃ g' : Fin 32,
      f (Z2xZ16.mul a g) = Z2xZ16.mul (f a) g' ∧
      f (Z2xZ16.mul (Z2xZ16.mul a g) g) = Z2xZ16.mul (Z2xZ16.mul (f a) g') g' ∧
      f (Z2xZ16.mul (Z2xZ16.mul (Z2xZ16.mul a g) g) g) = Z2xZ16.mul (Z2xZ16.mul (Z2xZ16.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 32 := encZ2 (decBit (n := 16) g) ⟨(u * (decElem (n := 16) g).val) % 16, Nat.mod_lt _ (by decide)⟩
    have hstep : ∀ x : Fin 32, f (Z2xZ16.mul x g) = Z2xZ16.mul (f x) g' := by
      intro x; dsimp only [f, g', Z2xZ16, z2Prod]; rw [decBit_encZ2, decElem_encZ2, decBit_encZ2, decElem_encZ2, decBit_encZ2, decElem_encZ2]
      have hxb : xor (xor (decBit (n := 16) x) (decBit (n := 16) g)) flip = xor (xor (decBit (n := 16) x) flip) (decBit (n := 16) g) := by
        cases decBit (n := 16) x <;> cases decBit (n := 16) g <;> cases flip <;> rfl
      rw [hxb]; congr 1; apply Fin.ext
      change (u * (((decElem (n := 16) x).val + (decElem (n := 16) g).val) % 16) + t) % 16 =
             ((u * (decElem (n := 16) x).val + t) % 16 + (u * (decElem (n := 16) g).val) % 16) % 16
      have hm : (u * (((decElem (n := 16) x).val + (decElem (n := 16) g).val) % 16)) % 16 =
          (u * (decElem (n := 16) x).val + u * (decElem (n := 16) g).val) % 16 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [Nat.add_mod, hm]; omega
    exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩
  exact ap4Free_comp_equiv Z2xZ16 f fInv hleft hright hpres hfree

private theorem cardEvenOdd16_affine (u t : Nat) (hodd : u % 2 = 1) (hlt : u < 16) (A : Fin 16 → Bool) :
    let A' : Fin 16 → Bool := fun x => A ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩
    (t % 2 = 0 → cardEven16 A' = cardEven16 A ∧ cardOdd16 A' = cardOdd16 A) ∧
    (t % 2 = 1 → cardEven16 A' = cardOdd16 A ∧ cardOdd16 A' = cardEven16 A) := by
  let v := u ^ 3 % 16
  have huv : (u * v) % 16 = 1 := odd_inv_mod16 u hodd hlt
  have hvu : (v * u) % 16 = 1 := by rw [Nat.mul_comm]; exact huv
  let f : Fin 16 → Fin 16 := fun x => ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩
  let fInv : Fin 16 → Fin 16 := fun y => ⟨(v * (y.val + 16 - t % 16)) % 16, Nat.mod_lt _ (by decide)⟩
  have hleft : ∀ x : Fin 16, fInv (f x) = x := by
    intro x; apply Fin.ext; dsimp only [f, fInv]
    have hs : ((u * x.val + t) % 16 + 16 - t % 16) % 16 = (u * x.val) % 16 := by omega
    rw [Nat.mul_mod, hs, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hvu]
    simp [Nat.mod_eq_of_lt x.isLt]
  have hright : ∀ y : Fin 16, f (fInv y) = y := by
    intro y; apply Fin.ext; dsimp only [f, fInv]
    have h1 : (u * ((v * (y.val + 16 - t % 16)) % 16)) % 16 = (y.val + 16 - t % 16) % 16 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, huv]; simp
    rw [Nat.add_mod, h1]; have := y.isLt; omega
  have hevBit : ∀ i : Fin 16, (0x5555 : Nat).testBit i.val = decide (i.val % 2 = 0) := by decide
  have hodBit : ∀ i : Fin 16, (0xAAAA : Nat).testBit i.val = decide (i.val % 2 = 1) := by decide
  have hpar : ∀ x : Fin 16, (f x).val % 2 = (x.val + t) % 2 := by
    intro x; dsimp only [f]
    have h1 : (u * x.val + t) % 16 % 2 = (u * x.val + t) % 2 := by omega
    rw [h1, Nat.add_mod, Nat.mul_mod, hodd]; omega
  have hbij_gen : ∀ (m1 m2 : Nat),
      (∀ x : Fin 16, m1.testBit x.val = m2.testBit (f x).val) →
      ((List.finRange 16).filter (fun i => m1.testBit i.val && A (f i))).length =
      ((List.finRange 16).filter (fun i => m2.testBit i.val && A i)).length := by
    intro m1 m2 hmatch
    have h := subsetCard_comp_bij f fInv hleft hright (fun i => m2.testBit i.val && A i)
    unfold subsetCard at h
    have hfn : (fun i : Fin 16 => m1.testBit i.val && A (f i)) = (fun i : Fin 16 => m2.testBit (f i).val && A (f i)) := by
      funext i; rw [hmatch i]
    rw [hfn]; exact h
  refine ⟨fun ht0 => ⟨?_, ?_⟩, fun ht1 => ⟨?_, ?_⟩⟩
  · exact hbij_gen 0x5555 0x5555 (fun x => by rw [hevBit, hevBit, hpar]; congr 1; apply propext; omega)
  · exact hbij_gen 0xAAAA 0xAAAA (fun x => by rw [hodBit, hodBit, hpar]; congr 1; apply propext; omega)
  · exact hbij_gen 0x5555 0xAAAA (fun x => by rw [hevBit, hodBit, hpar]; congr 1; apply propext; omega)
  · exact hbij_gen 0xAAAA 0x5555 (fun x => by rw [hodBit, hevBit, hpar]; congr 1; apply propext; omega)

private theorem cardEven16_eq_countBits (A : Fin 16 → Bool) :
    cardEven16 A = countBits16 (maskN A &&& 0x5555) := by
  unfold cardEven16 countBits16
  apply congrArg List.length; apply List.filter_congr; intro i _
  rw [Nat.testBit_and, maskN_bit A i, Bool.and_comm]

private theorem cardOdd16_eq_countBits (A : Fin 16 → Bool) :
    cardOdd16 A = countBits16 (maskN A &&& 0xAAAA) := by
  unfold cardOdd16 countBits16
  apply congrArg List.length; apply List.filter_congr; intro i _
  rw [Nat.testBit_and, maskN_bit A i, Bool.and_comm]

private theorem card16_eq_even_add_odd (A : Fin 16 → Bool) :
    subsetCard A = cardEven16 A + cardOdd16 A := by
  unfold subsetCard cardEven16 cardOdd16
  have hpar : ∀ i : Fin 16,
      ((0x5555 : Nat).testBit i.val = true ∧ (0xAAAA : Nat).testBit i.val = false) ∨
      ((0x5555 : Nat).testBit i.val = false ∧ (0xAAAA : Nat).testBit i.val = true) := by decide
  have haux : ∀ l : List (Fin 16),
      (l.filter A).length =
      (l.filter (fun i => (0x5555 : Nat).testBit i.val && A i)).length +
      (l.filter (fun i => (0xAAAA : Nat).testBit i.val && A i)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      rcases hpar x with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · simp only [h0, h1, Bool.true_and, Bool.false_and]; cases A x <;> simp <;> omega
      · simp only [h0, h1, Bool.true_and, Bool.false_and]; cases A x <;> simp <;> omega
  exact haux (List.finRange 16)

/-- **Structural Parity Obstruction (`z2x16_no_7_7`)**:
In `Z_2 × Z_16`, NO 4-AP-free subset can contain both `≥ 7` elements of even `Z_16`-residue
and `≥ 7` elements of odd `Z_16`-residue. -/
theorem z2x16_no_7_7 (T : Fin 32 → Bool) (hfree : Z2xZ16.AP4Free T) :
    cardEven16 (fun x => T (encL0 x)) + cardEven16 (fun x => T (encL1 x)) ≤ 6 ∨
    cardOdd16 (fun x => T (encL0 x)) + cardOdd16 (fun x => T (encL1 x)) ≤ 6 := by
  by_cases hle :
      cardEven16 (fun x => T (encL0 x)) + cardEven16 (fun x => T (encL1 x)) ≤ 6 ∨
      cardOdd16 (fun x => T (encL0 x)) + cardOdd16 (fun x => T (encL1 x)) ≤ 6
  · exact hle
  · exfalso
    have hev : 7 ≤ cardEven16 (fun x => T (encL0 x)) + cardEven16 (fun x => T (encL1 x)) := by omega
    have hod : 7 ≤ cardOdd16 (fun x => T (encL0 x)) + cardOdd16 (fun x => T (encL1 x)) := by omega
    have hcardT : 14 ≤ subsetCard T := by
      have hsp := card_z2_split (n := 16) T
      have h0 := card16_eq_even_add_odd (fun x => T (encL0 x))
      have h1 := card16_eq_even_add_odd (fun x => T (encL1 x))
      dsimp only [encL0, encL1] at h0 h1 hev hod; omega
    have hex1 : ∃ T1 : Fin 32 → Bool, Z2xZ16.AP4Free T1 ∧
        7 ≤ cardEven16 (fun x => T1 (encL0 x)) + cardEven16 (fun x => T1 (encL1 x)) ∧
        7 ≤ cardOdd16 (fun x => T1 (encL0 x)) + cardOdd16 (fun x => T1 (encL1 x)) ∧
        7 ≤ subsetCard (fun x => T1 (encL0 x)) := by
      have hsp := card_z2_split (n := 16) T
      by_cases h0 : 7 ≤ subsetCard (fun x => T (encL0 x))
      · exact ⟨T, hfree, hev, hod, h0⟩
      · have h1 : 7 ≤ subsetCard (fun x => T (encL1 x)) := by dsimp only [encL0, encL1] at h0 ⊢; omega
        have haff := z216_affine_equiv 1 0 true (by decide) (by decide) T hfree
        let T1 : Fin 32 → Bool := fun z => T (encZ2 (xor (decBit (n := 16) z) true) ⟨(1 * (decElem (n := 16) z).val + 0) % 16, Nat.mod_lt _ (by decide)⟩)
        have hL0 : (fun x => T1 (encL0 x)) = fun x => T (encL1 x) := by
          funext x; dsimp only [T1, encL0, encL1]; rw [decBit_encZ2, decElem_encZ2]
          congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
        have hL1 : (fun x => T1 (encL1 x)) = fun x => T (encL0 x) := by
          funext x; dsimp only [T1, encL0, encL1]; rw [decBit_encZ2, decElem_encZ2]
          congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt x.isLt]
        exact ⟨T1, haff.1, by rw [hL0, hL1]; omega, by rw [hL0, hL1]; omega, by rw [hL0]; exact h1⟩
    obtain ⟨T1, hfree1, hev1, hod1, hL0card1⟩ := hex1
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x => T1 (encL0 x)) by omega)
    have haff2 := z216_affine_equiv 1 x0.val false (by decide) (by decide) T1 hfree1
    let T2 : Fin 32 → Bool := fun z => T1 (encZ2 (xor (decBit (n := 16) z) false) ⟨(1 * (decElem (n := 16) z).val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩)
    have hfree2 : Z2xZ16.AP4Free T2 := haff2.1
    let A2 : Fin 16 → Bool := fun x => T2 (encL0 x)
    let B2 : Fin 16 → Bool := fun x => T2 (encL1 x)
    have hA2fn : A2 = fun x => T1 (encL0 ⟨(1 * x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩) := by
      funext x; dsimp only [A2, T2, encL0]; rw [decBit_encZ2, decElem_encZ2]; rfl
    have hB2fn : B2 = fun x => T1 (encL1 ⟨(1 * x.val + x0.val) % 16, Nat.mod_lt _ (by decide)⟩) := by
      funext x; dsimp only [B2, T2, encL1]; rw [decBit_encZ2, decElem_encZ2]; rfl
    have hEO2 : 7 ≤ cardEven16 A2 + cardEven16 B2 ∧ 7 ≤ cardOdd16 A2 + cardOdd16 B2 := by
      have ha := cardEvenOdd16_affine 1 x0.val (by decide) (by decide) (fun x => T1 (encL0 x))
      have hb := cardEvenOdd16_affine 1 x0.val (by decide) (by decide) (fun x => T1 (encL1 x))
      rw [hA2fn, hB2fn]
      by_cases hp : x0.val % 2 = 0
      · rw [(ha.1 hp).1, (hb.1 hp).1, (ha.1 hp).2, (hb.1 hp).2]; exact ⟨hev1, hod1⟩
      · have hp1 : x0.val % 2 = 1 := by omega
        rw [(ha.2 hp1).1, (hb.2 hp1).1, (ha.2 hp1).2, (hb.2 hp1).2]; exact ⟨hod1, hev1⟩
    have hA2card : 7 ≤ subsetCard A2 := by
      have h1 := card16_eq_even_add_odd A2
      have h2 := card16_eq_even_add_odd (fun x => T1 (encL0 x))
      have ha := cardEvenOdd16_affine 1 x0.val (by decide) (by decide) (fun x => T1 (encL0 x))
      by_cases hp : x0.val % 2 = 0
      · have hev : cardEven16 A2 = cardEven16 (fun x => T1 (encL0 x)) := by rw [hA2fn]; exact (ha.1 hp).1
        have hod : cardOdd16 A2 = cardOdd16 (fun x => T1 (encL0 x)) := by rw [hA2fn]; exact (ha.1 hp).2
        omega
      · have hp1 : x0.val % 2 = 1 := by omega
        have hev : cardEven16 A2 = cardOdd16 (fun x => T1 (encL0 x)) := by rw [hA2fn]; exact (ha.2 hp1).1
        have hod : cardOdd16 A2 = cardEven16 (fun x => T1 (encL0 x)) := by rw [hA2fn]; exact (ha.2 hp1).2
        omega
    have hA2_0 : A2 ⟨0, by decide⟩ = true := by
      rw [hA2fn]; dsimp only
      have : (⟨(1 * 0 + x0.val) % 16, Nat.mod_lt _ (by decide)⟩ : Fin 16) = x0 := Fin.ext (by simp [Nat.mod_eq_of_lt x0.isLt])
      rw [this]; exact hx0
    have hchk16 : checkOrb16 (subsetCard A2) (maskN A2) = true :=
      dfsAll16From1_sound byMax16 7 checkOrb16 A2 hA2_0
        (byMax16_legal_of_ap4Free Z16 byMax16 byMax16_valid A2 (z216_layer_ap4Free T2 hfree2 false))
        hA2card dfsAll_Z16_orbits
    unfold checkOrb16 at hchk16
    cases hlu : witLookup witTree16 (maskN A2) with
    | none => rw [hlu] at hchk16; cases hchk16
    | some code =>
      rw [hlu] at hchk16
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk16
      obtain ⟨⟨hu_odd, hu_lt⟩, hmem16⟩ := hchk16
      let u := code / 16
      let t := code % 16
      have haff3 := z216_affine_equiv u t false hu_odd hu_lt T2 hfree2
      let T3 : Fin 32 → Bool := fun z => T2 (encZ2 (xor (decBit (n := 16) z) false) ⟨(u * (decElem (n := 16) z).val + t) % 16, Nat.mod_lt _ (by decide)⟩)
      have hfree3 : Z2xZ16.AP4Free T3 := haff3.1
      let A3 : Fin 16 → Bool := fun x => T3 (encL0 x)
      let B3 : Fin 16 → Bool := fun x => T3 (encL1 x)
      have hA3fn : A3 = fun x => A2 ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩ := by
        funext x; dsimp only [A3, T3, A2, encL0]; rw [decBit_encZ2, decElem_encZ2]; rfl
      have hB3fn : B3 = fun x => B2 ⟨(u * x.val + t) % 16, Nat.mod_lt _ (by decide)⟩ := by
        funext x; dsimp only [B3, T3, B2, encL1]; rw [decBit_encZ2, decElem_encZ2]; rfl
      have hEO3 : 7 ≤ cardEven16 A3 + cardEven16 B3 ∧ 7 ≤ cardOdd16 A3 + cardOdd16 B3 := by
        have ha := cardEvenOdd16_affine u t hu_odd hu_lt A2
        have hb := cardEvenOdd16_affine u t hu_odd hu_lt B2
        rw [hA3fn, hB3fn]
        by_cases hp : t % 2 = 0
        · rw [(ha.1 hp).1, (hb.1 hp).1, (ha.1 hp).2, (hb.1 hp).2]; exact hEO2
        · have hp1 : t % 2 = 1 := by omega
          rw [(ha.2 hp1).1, (hb.2 hp1).1, (ha.2 hp1).2, (hb.2 hp1).2]; exact ⟨hEO2.2, hEO2.1⟩
      have hA3card : subsetCard A3 = subsetCard A2 := by
        have h1 := card16_eq_even_add_odd A3
        have h2 := card16_eq_even_add_odd A2
        have ha := cardEvenOdd16_affine u t hu_odd hu_lt A2
        by_cases hp : t % 2 = 0
        · have hev : cardEven16 A3 = cardEven16 A2 := by rw [hA3fn]; exact (ha.1 hp).1
          have hod : cardOdd16 A3 = cardOdd16 A2 := by rw [hA3fn]; exact (ha.1 hp).2
          omega
        · have hp1 : t % 2 = 1 := by omega
          have hev : cardEven16 A3 = cardOdd16 A2 := by rw [hA3fn]; exact (ha.2 hp1).1
          have hod : cardOdd16 A3 = cardEven16 A2 := by rw [hA3fn]; exact (ha.2 hp1).2
          omega
      have hA3mask : maskN A3 = Order64VerifyZ64.applyPerm 16 (fun k => (u * k + t) % 16) (maskN A2) := by
        rw [hA3fn, applyPerm_Z64_eq_maskN (fun k => (u * k + t) % 16) (fun k _ => Nat.mod_lt _ (by decide)) A2]
      have hin16 : (subsetCard A3, maskN A3) ∈ orbits16 := by
        rw [hA3card, hA3mask]; exact List.contains_iff_mem.mp hmem16
      have hadj := List.all_eq_true.mp adj16Z2xZ16_all_valid (subsetCard A3, maskN A3) hin16
      have href := List.all_eq_true.mp z2x16_no_7_7_all_refuted (subsetCard A3, maskN A3) hin16
      dsimp only at href
      have hevA3 : countBits16 (maskN A3 &&& 0x5555) = cardEven16 A3 := (cardEven16_eq_countBits A3).symm
      have hodA3 : countBits16 (maskN A3 &&& 0xAAAA) = cardOdd16 A3 := (cardOdd16_eq_countBits A3).symm
      rw [hevA3, hodA3] at href
      exact dfsNoO16Parity_sound byMax16 (adj16Z2xZ16 (maskN A3)) (7 - cardEven16 A3) (7 - cardOdd16 A3) B3
        (byMax16_legal_of_ap4Free Z16 byMax16 byMax16_valid B3 (z216_layer_ap4Free T3 hfree3 true))
        (checkAdj16In32_sound Z2xZ16 encL0 encL1 A3 B3 T3 (fun _ => rfl) (fun _ => rfl) hfree3 _ hadj)
        (show 7 - cardEven16 A3 ≤ cardEven16 B3 by omega)
        (show 7 - cardOdd16 A3 ≤ cardOdd16 B3 by omega) href

/-! ### `Z_4 × Z_16` Coset Embeddings, Closed-Form Automorphisms, and Final Refutation -/

private theorem z416_mul_val (a b : Fin 64) :
    (Z4xZ16.mul a b).val = ((a.val / 16 + b.val / 16) % 4) * 16 + (a.val % 16 + b.val % 16) % 16 := rfl

private theorem card_z416_split (S : Fin 64 → Bool) :
    subsetCard S = subsetCard (fun i => S (encE416 i)) + subsetCard (fun i => S (encO416 i)) :=
  card_split_two encE416 encO416
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encE416] at this; omega))
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp [encO416] at this; omega))
    (fun x y h => by have := congrArg Fin.val h; dsimp [encE416, encO416] at this; omega)
    (fun z => by
      by_cases hp : (z.val % 16) % 2 = 0
      · exact Or.inl ⟨⟨(z.val / 16) * 8 + (z.val % 16) / 2, by omega⟩, Fin.ext (by dsimp [encE416]; omega)⟩
      · exact Or.inr ⟨⟨(z.val / 16) * 8 + (z.val % 16) / 2, by omega⟩, Fin.ext (by dsimp [encO416]; omega)⟩) S

private theorem z416_h1_ap4Free (S : Fin 64 → Bool) (hfree : Z4xZ16.AP4Free S) (r : Nat) (hr : r < 2) :
    Z4xZ8.AP4Free (fun i : Fin 32 => S ⟨(i.val / 8) * 16 + (2 * (i.val % 8) + r), by omega⟩) :=
  ap4Free_of_emb Z4xZ8 Z4xZ16 (fun i => ⟨(i.val / 8) * 16 + (2 * (i.val % 8) + r), by omega⟩)
    (fun x y h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun a g => by
      let g' : Fin 64 := ⟨(g.val / 8) * 16 + 2 * (g.val % 8), by omega⟩
      have hstep : ∀ x : Fin 32,
          (⟨((Z4xZ8.mul x g).val / 8) * 16 + (2 * ((Z4xZ8.mul x g).val % 8) + r), by omega⟩ : Fin 64) =
          Z4xZ16.mul ⟨(x.val / 8) * 16 + (2 * (x.val % 8) + r), by omega⟩ g' := by
        intro x; apply Fin.ext; dsimp only; rw [z48_mul_val, z416_mul_val]; dsimp only [g']
        have := x.isLt; have := g.isLt; omega
      exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩) hfree

private def embZ216 (slope shift : Nat) (z : Fin 32) : Fin 64 :=
  ⟨((2 * (z.val / 16) + slope * (z.val % 16) + shift) % 4) * 16 + z.val % 16, by omega⟩

private theorem z416_embZ216_ap4Free (S : Fin 64 → Bool) (hfree : Z4xZ16.AP4Free S)
    (slope shift : Nat) (hs : slope < 2) (_hsh : shift < 2) :
    Z2xZ16.AP4Free (fun z : Fin 32 => S (embZ216 slope shift z)) :=
  ap4Free_of_emb Z2xZ16 Z4xZ16 (embZ216 slope shift)
    (fun x y h => Fin.ext (by
      have hv := congrArg Fin.val h; dsimp [embZ216] at hv
      have hm : x.val % 16 = y.val % 16 := by omega
      have hd : (2 * (x.val / 16) + slope * (x.val % 16) + shift) % 4 =
                (2 * (y.val / 16) + slope * (y.val % 16) + shift) % 4 := by omega
      rw [hm] at hd; have hx := x.isLt; have hy := y.isLt; omega))
    (fun a g => by
      let g' : Fin 64 := ⟨((2 * (g.val / 16) + slope * (g.val % 16)) % 4) * 16 + g.val % 16, by omega⟩
      have hstep : ∀ x : Fin 32, embZ216 slope shift (Z2xZ16.mul x g) = Z4xZ16.mul (embZ216 slope shift x) g' := by
        intro x; apply Fin.ext; dsimp only [embZ216, g']; rw [z216_mul_val, z416_mul_val]
        have hx := x.isLt; have hg := g.isLt
        have h1 : (2 * ((x.val / 16 + g.val / 16) % 2) + slope * ((x.val % 16 + g.val % 16) % 16) + shift) % 4 =
            ((2 * (x.val / 16) + slope * (x.val % 16) + shift) % 4 + (2 * (g.val / 16) + slope * (g.val % 16)) % 4) % 4 := by
          have hsl : slope = 0 ∨ slope = 1 := by omega
          rcases hsl with rfl | rfl <;> omega
        have hdiv1 : (((2 * (x.val / 16) + slope * (x.val % 16) + shift) % 4) * 16 + x.val % 16) / 16 =
            (2 * (x.val / 16) + slope * (x.val % 16) + shift) % 4 := by omega
        have hmod1 : (((2 * (x.val / 16) + slope * (x.val % 16) + shift) % 4) * 16 + x.val % 16) % 16 = x.val % 16 := by omega
        have hdiv2 : (((2 * (g.val / 16) + slope * (g.val % 16)) % 4) * 16 + g.val % 16) / 16 =
            (2 * (g.val / 16) + slope * (g.val % 16)) % 4 := by omega
        have hmod2 : (((2 * (g.val / 16) + slope * (g.val % 16)) % 4) * 16 + g.val % 16) % 16 = g.val % 16 := by omega
        have hdivL : (((x.val / 16 + g.val / 16) % 2) * 16 + (x.val % 16 + g.val % 16) % 16) / 16 =
            (x.val / 16 + g.val / 16) % 2 := by omega
        have hmodL : (((x.val / 16 + g.val / 16) % 2) * 16 + (x.val % 16 + g.val % 16) % 16) % 16 =
            (x.val % 16 + g.val % 16) % 16 := by omega
        rw [hdivL, hmodL, hdiv1, hmod1, hdiv2, hmod2, h1]
      exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩) hfree

private theorem cardEven_embZ216 (S : Fin 64 → Bool) (slope shift : Nat) (hs : slope < 2) (hsh : shift < 2) :
    cardEven16 (fun x => S (embZ216 slope shift (encL0 x))) +
    cardEven16 (fun x => S (embZ216 slope shift (encL1 x))) =
    subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + shift) * 16 + 2 * (y.val % 8), by omega⟩) := by
  have hevBit : ∀ i : Fin 16, (0x5555 : Nat).testBit i.val = decide (i.val % 2 = 0) := by decide
  have hpart : ∀ (r : Nat) (hr : r < 2),
      cardEven16 (fun x => S (embZ216 slope shift (encZ2 (decide (r = 1)) x))) =
      ((List.finRange 8).filter (fun c =>
        S ⟨((2 * r + slope * (2 * c.val) + shift) % 4) * 16 + 2 * c.val, by omega⟩)).length := by
    intro r hr
    unfold cardEven16
    let f : Fin 8 → Fin 16 := fun c => ⟨2 * c.val, by omega⟩
    let L1 := ((List.finRange 8).filter (fun c =>
      S ⟨((2 * r + slope * (2 * c.val) + shift) % 4) * 16 + 2 * c.val, by omega⟩)).map f
    let L2 := (List.finRange 16).filter (fun i => (0x5555 : Nat).testBit i.val && S (embZ216 slope shift (encZ2 (decide (r = 1)) i)))
    have hinj : ∀ c1 c2 : Fin 8, f c1 = f c2 → c1 = c2 := fun c1 c2 h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hnod1 : L1.Nodup := nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange 8))
    have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange 16)
    have heqElem : ∀ c : Fin 8,
        embZ216 slope shift (encZ2 (decide (r = 1)) (f c)) =
        ⟨((2 * r + slope * (2 * c.val) + shift) % 4) * 16 + 2 * c.val, by omega⟩ := by
      intro c; apply Fin.ext; dsimp only [embZ216, f]
      have hc := c.isLt
      have hr2 : r = 0 ∨ r = 1 := by omega
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hr2 with rfl | rfl <;> rcases hsl with rfl | rfl <;> simp [encZ2] <;> omega
    have hsub1 : ∀ x ∈ L1, x ∈ L2 := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      rw [hevBit, heqElem c]; simp [f, (List.mem_filter.mp hc).2]
    have hsub2 : ∀ x ∈ L2, x ∈ L1 := by
      intro x hx
      have hp := (List.mem_filter.mp hx).2
      rw [Bool.and_eq_true, hevBit, decide_eq_true_eq] at hp
      let c : Fin 8 := ⟨x.val / 2, by omega⟩
      have hfc : f c = x := Fin.ext (by dsimp [f, c]; omega)
      refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ?_⟩, hfc⟩
      rw [← heqElem c, hfc]; exact hp.2
    have hlen : L1.length = L2.length :=
      Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
    simpa [L1, L2, List.length_map] using hlen.symm
  let T : Fin 16 → Bool := fun y =>
    S ⟨((2 * (y.val / 8) + slope * (2 * (y.val % 8)) + shift) % 4) * 16 + 2 * (y.val % 8), by omega⟩
  have hT_split : subsetCard T =
      cardEven16 (fun x => S (embZ216 slope shift (encL0 x))) +
      cardEven16 (fun x => S (embZ216 slope shift (encL1 x))) := by
    have h := card_z2_split (n := 8) T
    unfold subsetCard at h
    have h0 := hpart 0 (by decide)
    have h1 := hpart 1 (by decide)
    have hL : (fun c : Fin 8 => T (encZ2 false c)) =
        fun c : Fin 8 => S ⟨((2 * 0 + slope * (2 * c.val) + shift) % 4) * 16 + 2 * c.val, by omega⟩ := by
      funext c; dsimp only [T]; congr 1; apply Fin.ext; simp [encZ2]; have := c.isLt
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hsl with rfl | rfl <;> omega
    have hR : (fun c : Fin 8 => T (encZ2 true c)) =
        fun c : Fin 8 => S ⟨((2 * 1 + slope * (2 * c.val) + shift) % 4) * 16 + 2 * c.val, by omega⟩ := by
      funext c; dsimp only [T]; congr 1; apply Fin.ext; simp [encZ2]; have := c.isLt
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hsl with rfl | rfl <;> omega
    rw [hL, hR] at h
    simp only [show decide (0 = 1) = false by decide, decide_true] at h0 h1
    dsimp only [encL0, encL1]; rw [h0, h1]; exact h
  rw [← hT_split]
  let flipFn : Fin 16 → Fin 16 := fun y =>
    ⟨((y.val / 8 + slope * (y.val % 8)) % 2) * 8 + y.val % 8, by omega⟩
  have hinv : ∀ y : Fin 16, flipFn (flipFn y) = y := by
    intro y; apply Fin.ext; dsimp only [flipFn]; have := y.isLt
    have hsl : slope = 0 ∨ slope = 1 := by omega
    rcases hsl with rfl | rfl <;> omega
  have hTfn : T = fun y : Fin 16 =>
      (fun w : Fin 16 => S ⟨(2 * (w.val / 8) + shift) * 16 + 2 * (w.val % 8), by omega⟩) (flipFn y) := by
    funext y; dsimp only [T, flipFn]; congr 1; apply Fin.ext; dsimp only
    have hy := y.isLt
    have hsl : slope = 0 ∨ slope = 1 := by omega
    have hsh2 : shift = 0 ∨ shift = 1 := by omega
    have hd : (((y.val / 8 + slope * (y.val % 8)) % 2) * 8 + y.val % 8) / 8 =
        (y.val / 8 + slope * (y.val % 8)) % 2 := by omega
    have hm : (((y.val / 8 + slope * (y.val % 8)) % 2) * 8 + y.val % 8) % 8 = y.val % 8 := by omega
    rw [hd, hm]
    rcases hsl with rfl | rfl <;> rcases hsh2 with rfl | rfl <;> omega
  rw [hTfn]
  exact subsetCard_comp_bij flipFn flipFn hinv hinv
    (fun w : Fin 16 => S ⟨(2 * (w.val / 8) + shift) * 16 + 2 * (w.val % 8), by omega⟩)

private theorem cardOdd_embZ216 (S : Fin 64 → Bool) (slope shift : Nat) (hs : slope < 2) (hsh : shift < 2) :
    cardOdd16 (fun x => S (embZ216 slope shift (encL0 x))) +
    cardOdd16 (fun x => S (embZ216 slope shift (encL1 x))) =
    subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + (slope + shift) % 2) * 16 + (2 * (y.val % 8) + 1), by omega⟩) := by
  have hodBit : ∀ i : Fin 16, (0xAAAA : Nat).testBit i.val = decide (i.val % 2 = 1) := by decide
  have hpart : ∀ (r : Nat) (hr : r < 2),
      cardOdd16 (fun x => S (embZ216 slope shift (encZ2 (decide (r = 1)) x))) =
      ((List.finRange 8).filter (fun c =>
        S ⟨((2 * r + slope * (2 * c.val + 1) + shift) % 4) * 16 + (2 * c.val + 1), by omega⟩)).length := by
    intro r hr
    unfold cardOdd16
    let f : Fin 8 → Fin 16 := fun c => ⟨2 * c.val + 1, by omega⟩
    let L1 := ((List.finRange 8).filter (fun c =>
      S ⟨((2 * r + slope * (2 * c.val + 1) + shift) % 4) * 16 + (2 * c.val + 1), by omega⟩)).map f
    let L2 := (List.finRange 16).filter (fun i => (0xAAAA : Nat).testBit i.val && S (embZ216 slope shift (encZ2 (decide (r = 1)) i)))
    have hinj : ∀ c1 c2 : Fin 8, f c1 = f c2 → c1 = c2 := fun c1 c2 h =>
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hnod1 : L1.Nodup := nodup_map_inj hinj _ (nodup_filter _ _ (List.nodup_finRange 8))
    have hnod2 : L2.Nodup := nodup_filter _ _ (List.nodup_finRange 16)
    have heqElem : ∀ c : Fin 8,
        embZ216 slope shift (encZ2 (decide (r = 1)) (f c)) =
        ⟨((2 * r + slope * (2 * c.val + 1) + shift) % 4) * 16 + (2 * c.val + 1), by omega⟩ := by
      intro c; apply Fin.ext; dsimp only [embZ216, f]
      have hc := c.isLt
      have hr2 : r = 0 ∨ r = 1 := by omega
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hr2 with rfl | rfl <;> rcases hsl with rfl | rfl <;> simp [encZ2] <;> omega
    have hsub1 : ∀ x ∈ L1, x ∈ L2 := by
      intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      rw [hodBit, heqElem c]; simp [f, (List.mem_filter.mp hc).2]
    have hsub2 : ∀ x ∈ L2, x ∈ L1 := by
      intro x hx
      have hp := (List.mem_filter.mp hx).2
      rw [Bool.and_eq_true, hodBit, decide_eq_true_eq] at hp
      let c : Fin 8 := ⟨x.val / 2, by omega⟩
      have hfc : f c = x := Fin.ext (by dsimp [f, c]; omega)
      refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ?_⟩, hfc⟩
      rw [← heqElem c, hfc]; exact hp.2
    have hlen : L1.length = L2.length :=
      Nat.le_antisymm (hnod1.length_le_of_subset hsub1) (hnod2.length_le_of_subset hsub2)
    simpa [L1, L2, List.length_map] using hlen.symm
  let T : Fin 16 → Bool := fun y =>
    S ⟨((2 * (y.val / 8) + slope * (2 * (y.val % 8) + 1) + shift) % 4) * 16 + (2 * (y.val % 8) + 1), by omega⟩
  have hT_split : subsetCard T =
      cardOdd16 (fun x => S (embZ216 slope shift (encL0 x))) +
      cardOdd16 (fun x => S (embZ216 slope shift (encL1 x))) := by
    have h := card_z2_split (n := 8) T
    unfold subsetCard at h
    have h0 := hpart 0 (by decide)
    have h1 := hpart 1 (by decide)
    have hL : (fun c : Fin 8 => T (encZ2 false c)) =
        fun c : Fin 8 => S ⟨((2 * 0 + slope * (2 * c.val + 1) + shift) % 4) * 16 + (2 * c.val + 1), by omega⟩ := by
      funext c; dsimp only [T]; congr 1; apply Fin.ext; simp [encZ2]; have := c.isLt
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hsl with rfl | rfl <;> omega
    have hR : (fun c : Fin 8 => T (encZ2 true c)) =
        fun c : Fin 8 => S ⟨((2 * 1 + slope * (2 * c.val + 1) + shift) % 4) * 16 + (2 * c.val + 1), by omega⟩ := by
      funext c; dsimp only [T]; congr 1; apply Fin.ext; simp [encZ2]; have := c.isLt
      have hsl : slope = 0 ∨ slope = 1 := by omega
      rcases hsl with rfl | rfl <;> omega
    rw [hL, hR] at h
    simp only [show decide (0 = 1) = false by decide, decide_true] at h0 h1
    dsimp only [encL0, encL1]; rw [h0, h1]; exact h
  rw [← hT_split]
  let flipFn : Fin 16 → Fin 16 := fun y =>
    ⟨((y.val / 8 + (slope * (2 * (y.val % 8) + 1) + shift) / 2) % 2) * 8 + y.val % 8, by omega⟩
  have hinv : ∀ y : Fin 16, flipFn (flipFn y) = y := by
    intro y; apply Fin.ext; dsimp only [flipFn]; have := y.isLt
    have hsl : slope = 0 ∨ slope = 1 := by omega
    rcases hsl with rfl | rfl <;> omega
  have hTfn : T = fun y : Fin 16 =>
      (fun w : Fin 16 => S ⟨(2 * (w.val / 8) + (slope + shift) % 2) * 16 + (2 * (w.val % 8) + 1), by omega⟩) (flipFn y) := by
    funext y; dsimp only [T, flipFn]; congr 1; apply Fin.ext; dsimp only
    have hy := y.isLt
    have hsl : slope = 0 ∨ slope = 1 := by omega
    have hsh2 : shift = 0 ∨ shift = 1 := by omega
    have hd : (((y.val / 8 + (slope * (2 * (y.val % 8) + 1) + shift) / 2) % 2) * 8 + y.val % 8) / 8 =
        (y.val / 8 + (slope * (2 * (y.val % 8) + 1) + shift) / 2) % 2 := by omega
    have hm : (((y.val / 8 + (slope * (2 * (y.val % 8) + 1) + shift) / 2) % 2) * 8 + y.val % 8) % 8 =
        y.val % 8 := by omega
    rw [hd, hm]
    rcases hsl with rfl | rfl <;> rcases hsh2 with rfl | rfl <;> omega
  rw [hTfn]
  exact subsetCard_comp_bij flipFn flipFn hinv hinv
    (fun w : Fin 16 => S ⟨(2 * (w.val / 8) + (slope + shift) % 2) * 16 + (2 * (w.val % 8) + 1), by omega⟩)

/-- Closed-form affine automorphism of `Z_4 × Z_16` preserving `H_1 = Z_4 × 2Z_16`
(and preserving `{C_01, C_11}` up to swap!). -/
private theorem z416_affine_equiv (p q r s ta sb : Nat)
    (hp_odd : p % 2 = 1) (hs_odd : s % 2 = 1) (hp_lt : p < 4) (hs_lt : s < 16)
    (S : Fin 64 → Bool) (hfree : Z4xZ16.AP4Free S) :
    Z4xZ16.AP4Free (fun z : Fin 64 =>
      S ⟨((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
          (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16, by omega⟩) ∧
    subsetCard (fun z : Fin 64 =>
      S ⟨((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
          (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16, by omega⟩) = subsetCard S := by
  let k := (s + 16 - (4 * r * p * q) % 16) % 16
  have hk_odd : k % 2 = 1 := by
    dsimp only [k]
    have h4 : (4 * r * p * q) % 2 = 0 := by
      have : 4 * r * p * q = 2 * (2 * r * p * q) := by ac_rfl
      omega
    omega
  let kInv := k ^ 3 % 16
  have hkk : (k * kInv) % 16 = 1 := odd_inv_mod16 k hk_odd (Nat.mod_lt _ (by decide))
  have hkk' : (kInv * k) % 16 = 1 := by rw [Nat.mul_comm]; exact hkk
  have hpp : (p * p) % 4 = 1 := by
    have : p = 1 ∨ p = 3 := by omega
    rcases this with rfl | rfl <;> decide
  let f : Fin 64 → Fin 64 := fun z =>
    ⟨((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
      (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16, by omega⟩
  let fInv : Fin 64 → Fin 64 := fun w =>
    let ua := (w.val / 16 + 4 - ta % 4) % 4
    let ub := (w.val % 16 + 16 - sb % 16) % 16
    let nb := (kInv * (ub + 16 - (4 * r * p * ua) % 16)) % 16
    let na := (p * (ua + 4 - (q * nb) % 4)) % 4
    ⟨na * 16 + nb, by omega⟩
  have hlin_b : ∀ a b : Nat, a < 4 → b < 16 →
      (kInv * ((4 * r * a + s * b) % 16 + 16 - (4 * r * p * ((p * a + q * b) % 4)) % 16)) % 16 = b := by
    intro a b ha hb
    have h4mod : ∀ x : Nat, (4 * (x % 4)) % 16 = (4 * x) % 16 := fun x => by omega
    have h4rp : (4 * r * p * ((p * a + q * b) % 4)) % 16 = (4 * r * a + 4 * r * p * q * b) % 16 := by
      have h1 : 4 * r * p * ((p * a + q * b) % 4) = r * p * (4 * ((p * a + q * b) % 4)) := by ac_rfl
      rw [h1, Nat.mul_mod, h4mod, ← Nat.mul_mod]
      have h2 : r * p * (4 * (p * a + q * b)) = 4 * r * (p * p) * a + 4 * r * p * q * b := by
        rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      rw [h2, Nat.add_mod]
      have h3 : (4 * r * (p * p) * a) % 16 = (4 * r * a) % 16 := by
        have hp1 : p = 1 ∨ p = 3 := by omega
        rcases hp1 with rfl | rfl
        · simp
        · have h36 : 4 * r * (3 * 3) * a = 36 * (r * a) := by ac_rfl
          have h4a : 4 * r * a = 4 * (r * a) := by ac_rfl
          rw [h36, h4a]; omega
      rw [h3, ← Nat.add_mod]
    have hsub : ((4 * r * a + s * b) % 16 + 16 - (4 * r * p * ((p * a + q * b) % 4)) % 16) % 16 =
        (k * b) % 16 := by
      rw [h4rp]
      have hkb : (k * b + (4 * r * a + 4 * r * p * q * b)) % 16 = (4 * r * a + s * b) % 16 := by
        dsimp only [k]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : (s + 16 - (4 * r * p * q) % 16) * b + (4 * r * p * q) % 16 * b = (s + 16) * b := by
          have hlt16 : (4 * r * p * q) % 16 < 16 := Nat.mod_lt _ (by decide)
          have hadd : s + 16 - (4 * r * p * q) % 16 + (4 * r * p * q) % 16 = s + 16 := by omega
          rw [← Nat.add_mul, hadd]
        have h2 : (4 * r * p * q * b) % 16 = ((4 * r * p * q) % 16 * b) % 16 := by
          symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hsum : ((s + 16 - (4 * r * p * q) % 16) * b % 16 + (4 * r * a + 4 * r * p * q * b) % 16) % 16 =
            ((s + 16 - (4 * r * p * q) % 16) * b + (4 * r * a + (4 * r * p * q) % 16 * b)) % 16 := by
          rw [Nat.add_mod (4 * r * a), h2, ← Nat.add_mod (4 * r * a), ← Nat.add_mod]
        have h3 : (s + 16 - (4 * r * p * q) % 16) * b + (4 * r * a + (4 * r * p * q) % 16 * b) =
            4 * r * a + ((s + 16 - (4 * r * p * q) % 16) * b + (4 * r * p * q) % 16 * b) := by omega
        have h16b : (s + 16) * b = s * b + 16 * b := Nat.add_mul s 16 b
        rw [hsum, h3, h1, h16b]; omega
      omega
    rw [Nat.mul_mod, hsub, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hkk']
    simp [Nat.mod_eq_of_lt hb]
  have hleft : ∀ z : Fin 64, fInv (f z) = z := by
    intro z; apply Fin.ext; dsimp only [f, fInv]
    have hz := z.isLt
    have hdiv : (((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
        (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16) / 16 =
        (p * (z.val / 16) + q * (z.val % 16) + ta) % 4 := by omega
    have hmod : (((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
        (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16) % 16 =
        (4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16 := by omega
    rw [hdiv, hmod]
    have hua : ((p * (z.val / 16) + q * (z.val % 16) + ta) % 4 + 4 - ta % 4) % 4 =
        (p * (z.val / 16) + q * (z.val % 16)) % 4 := by omega
    have hub : ((4 * r * (z.val / 16) + s * (z.val % 16) + sb) % 16 + 16 - sb % 16) % 16 =
        (4 * r * (z.val / 16) + s * (z.val % 16)) % 16 := by omega
    rw [hua, hub, hlin_b (z.val / 16) (z.val % 16) (by omega) (by omega)]
    have hna : (p * ((p * (z.val / 16) + q * (z.val % 16)) % 4 + 4 - (q * (z.val % 16)) % 4)) % 4 = z.val / 16 := by
      have hs1 : ((p * (z.val / 16) + q * (z.val % 16)) % 4 + 4 - (q * (z.val % 16)) % 4) % 4 =
          (p * (z.val / 16)) % 4 := by omega
      rw [Nat.mul_mod, hs1, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hpp]
      have : z.val / 16 < 4 := by omega
      simp [Nat.mod_eq_of_lt this]
    rw [hna]; omega
  have hright : ∀ w : Fin 64, f (fInv w) = w := by
    intro w; apply Fin.ext; dsimp only [f, fInv]
    have hw := w.isLt
    let ua := (w.val / 16 + 4 - ta % 4) % 4
    let ub := (w.val % 16 + 16 - sb % 16) % 16
    let nb := (kInv * (ub + 16 - (4 * r * p * ua) % 16)) % 16
    let na := (p * (ua + 4 - (q * nb) % 4)) % 4
    have hdiv : (na * 16 + nb) / 16 = na := by dsimp [na, nb]; omega
    have hmod : (na * 16 + nb) % 16 = nb := by dsimp [na, nb]; omega
    rw [hdiv, hmod]
    have hpa : (p * na + q * nb) % 4 = ua := by
      dsimp only [na]
      have h1 : (p * ((p * (ua + 4 - (q * nb) % 4)) % 4)) % 4 = (ua + 4 - (q * nb) % 4) % 4 := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hpp]; simp
      rw [Nat.add_mod, h1]; dsimp only [ua]; omega
    have h4a : (4 * r * na + s * nb) % 16 = ub := by
      have h1 : (4 * r * na) % 16 = (4 * r * p * ua + 16 - (4 * r * p * q * nb) % 16) % 16 := by
        dsimp only [na]
        have h4m : ∀ x : Nat, (4 * (x % 4)) % 16 = (4 * x) % 16 := fun x => by omega
        have ha1 : 4 * r * ((p * (ua + 4 - (q * nb) % 4)) % 4) = r * (4 * ((p * (ua + 4 - (q * nb) % 4)) % 4)) := by ac_rfl
        rw [ha1, Nat.mul_mod, h4m, ← Nat.mul_mod]
        have h2 : r * (4 * (p * (ua + 4 - (q * nb) % 4))) = 4 * r * p * ua + 4 * r * p * (4 - (q * nb) % 4) := by
          have : ua + 4 - (q * nb) % 4 = ua + (4 - (q * nb) % 4) := by have : (q * nb) % 4 < 4 := Nat.mod_lt _ (by decide); omega
          rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_add]; ac_rfl
        rw [h2]
        have h3 : (4 * r * p * (4 - (q * nb) % 4) + 4 * r * p * ((q * nb) % 4)) % 16 = 0 := by
          rw [← Nat.mul_add]; have : (q * nb) % 4 < 4 := Nat.mod_lt _ (by decide)
          have hsum : 4 - (q * nb) % 4 + (q * nb) % 4 = 4 := by omega
          have h16 : 4 * r * p * 4 = 16 * (r * p) := by ac_rfl
          rw [hsum, h16, Nat.mul_mod_right]
        have h4 : (4 * r * p * ((q * nb) % 4)) % 16 = (4 * r * p * q * nb) % 16 := by
          have hx : 4 * r * p * ((q * nb) % 4) = r * p * (4 * ((q * nb) % 4)) := by ac_rfl
          rw [hx, Nat.mul_mod, h4m, ← Nat.mul_mod]; congr 1; ac_rfl
        omega
      have h2 : (4 * r * na + s * nb) % 16 = (4 * r * p * ua + k * nb) % 16 := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
        have hkb : (k * nb) % 16 = (s * nb + 16 - (4 * r * p * q * nb) % 16) % 16 := by
          dsimp only [k]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h1' : (s + 16 - (4 * r * p * q) % 16) * nb + (4 * r * p * q) % 16 * nb = (s + 16) * nb := by
            have hlt16 : (4 * r * p * q) % 16 < 16 := Nat.mod_lt _ (by decide)
            have hadd : s + 16 - (4 * r * p * q) % 16 + (4 * r * p * q) % 16 = s + 16 := by omega
            rw [← Nat.add_mul, hadd]
          have h2' : ((4 * r * p * q) % 16 * nb) % 16 = (4 * r * p * q * nb) % 16 := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h3' : (s + 16) * nb = s * nb + 16 * nb := Nat.add_mul s 16 nb
          omega
        have hR : (4 * r * p * ua + k * nb) % 16 = (4 * r * p * ua + (s * nb + 16 - (4 * r * p * q * nb) % 16)) % 16 := by
          rw [Nat.add_mod, hkb, ← Nat.add_mod]
        rw [hR]; omega
      rw [h2]
      have hkn : (k * nb) % 16 = (ub + 16 - (4 * r * p * ua) % 16) % 16 := by
        have hmulR : ∀ a b : Nat, (a * (b % 16)) % 16 = (a * b) % 16 := fun a b => by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have h1' : (k * nb) % 16 = (k * (kInv * (ub + 16 - (4 * r * p * ua) % 16))) % 16 :=
          hmulR k (kInv * (ub + 16 - (4 * r * p * ua) % 16))
        rw [h1', ← Nat.mul_assoc, Nat.mul_mod, hkk]; simp
      rw [Nat.add_mod, hkn]; dsimp only [ub]; omega
    have hfa : (p * na + q * nb + ta) % 4 = w.val / 16 := by
      rw [Nat.add_mod, hpa]; dsimp only [ua]; omega
    have hfb : (4 * r * na + s * nb + sb) % 16 = w.val % 16 := by
      rw [Nat.add_mod, h4a]; dsimp only [ub]; omega
    rw [hfa, hfb]; omega
  have hpres : ∀ a g : Fin 64, ∃ g' : Fin 64,
      f (Z4xZ16.mul a g) = Z4xZ16.mul (f a) g' ∧
      f (Z4xZ16.mul (Z4xZ16.mul a g) g) = Z4xZ16.mul (Z4xZ16.mul (f a) g') g' ∧
      f (Z4xZ16.mul (Z4xZ16.mul (Z4xZ16.mul a g) g) g) = Z4xZ16.mul (Z4xZ16.mul (Z4xZ16.mul (f a) g') g') g' := by
    intro a g
    let g' : Fin 64 := ⟨((p * (g.val / 16) + q * (g.val % 16)) % 4) * 16 +
                        (4 * r * (g.val / 16) + s * (g.val % 16)) % 16, by omega⟩
    have hstep : ∀ x : Fin 64, f (Z4xZ16.mul x g) = Z4xZ16.mul (f x) g' := by
      intro x; apply Fin.ext
      rw [z416_mul_val]; dsimp only [f, g']; rw [z416_mul_val]
      have hdivL : (((x.val / 16 + g.val / 16) % 4) * 16 + (x.val % 16 + g.val % 16) % 16) / 16 =
          (x.val / 16 + g.val / 16) % 4 := by omega
      have hmodL : (((x.val / 16 + g.val / 16) % 4) * 16 + (x.val % 16 + g.val % 16) % 16) % 16 =
          (x.val % 16 + g.val % 16) % 16 := by omega
      have hdivR1 : (((p * (x.val / 16) + q * (x.val % 16) + ta) % 4) * 16 +
          (4 * r * (x.val / 16) + s * (x.val % 16) + sb) % 16) / 16 =
          (p * (x.val / 16) + q * (x.val % 16) + ta) % 4 := by omega
      have hmodR1 : (((p * (x.val / 16) + q * (x.val % 16) + ta) % 4) * 16 +
          (4 * r * (x.val / 16) + s * (x.val % 16) + sb) % 16) % 16 =
          (4 * r * (x.val / 16) + s * (x.val % 16) + sb) % 16 := by omega
      have hdivR2 : (((p * (g.val / 16) + q * (g.val % 16)) % 4) * 16 +
          (4 * r * (g.val / 16) + s * (g.val % 16)) % 16) / 16 =
          (p * (g.val / 16) + q * (g.val % 16)) % 4 := by omega
      have hmodR2 : (((p * (g.val / 16) + q * (g.val % 16)) % 4) * 16 +
          (4 * r * (g.val / 16) + s * (g.val % 16)) % 16) % 16 =
          (4 * r * (g.val / 16) + s * (g.val % 16)) % 16 := by omega
      rw [hdivL, hmodL, hdivR1, hmodR1, hdivR2, hmodR2]
      have hm4 : ∀ c u v : Nat, (c * ((u + v) % 4)) % 4 = (c * u + c * v) % 4 := fun c u v => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      have hm16 : ∀ c u v : Nat, (c * ((u + v) % 16)) % 16 = (c * u + c * v) % 16 := fun c u v => by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      have hq4 : (q * ((x.val % 16 + g.val % 16) % 16)) % 4 = (q * (x.val % 16) + q * (g.val % 16)) % 4 := by
        have : ((x.val % 16 + g.val % 16) % 16) % 4 = (x.val % 16 + g.val % 16) % 4 := by omega
        rw [Nat.mul_mod, this, ← Nat.mul_mod, Nat.mul_add]
      have h4r : (4 * r * ((x.val / 16 + g.val / 16) % 4)) % 16 = (4 * r * (x.val / 16) + 4 * r * (g.val / 16)) % 16 := by
        have h1 : 4 * r * ((x.val / 16 + g.val / 16) % 4) = r * (4 * ((x.val / 16 + g.val / 16) % 4)) := by ac_rfl
        have h2 : (4 * ((x.val / 16 + g.val / 16) % 4)) % 16 = (4 * (x.val / 16 + g.val / 16)) % 16 := by omega
        rw [h1, Nat.mul_mod, h2, ← Nat.mul_mod]; congr 1; rw [Nat.mul_add, Nat.mul_add]; ac_rfl
      have hA : (p * ((x.val / 16 + g.val / 16) % 4) + q * ((x.val % 16 + g.val % 16) % 16) + ta) % 4 =
          ((p * (x.val / 16) + q * (x.val % 16) + ta) % 4 + (p * (g.val / 16) + q * (g.val % 16)) % 4) % 4 := by
        rw [Nat.add_mod (p * _ + _), Nat.add_mod (p * _), hm4 p, hq4]; omega
      have hB : (4 * r * ((x.val / 16 + g.val / 16) % 4) + s * ((x.val % 16 + g.val % 16) % 16) + sb) % 16 =
          ((4 * r * (x.val / 16) + s * (x.val % 16) + sb) % 16 + (4 * r * (g.val / 16) + s * (g.val % 16)) % 16) % 16 := by
        rw [Nat.add_mod (4 * r * _ + _), Nat.add_mod (4 * r * _), h4r, hm16 s]; omega
      rw [hA, hB]
    exact ⟨g', hstep a, by rw [hstep, hstep], by rw [hstep, hstep, hstep]⟩
  exact ap4Free_comp_equiv Z4xZ16 f fInv hleft hright hpres hfree

private theorem z416_o1_caps_preserved (p q r s ta tc : Nat)
    (hp_odd : p % 2 = 1) (hs_odd : s % 2 = 1) (hp_lt : p < 4) (hs_lt : s < 8)
    (S : Fin 64 → Bool)
    (hc0 : cardMask32 (fun i => S (encO416 i)) 0x00FF00FF ≤ 6)
    (hc1 : cardMask32 (fun i => S (encO416 i)) 0xFF00FF00 ≤ 6) :
    let S' : Fin 64 → Bool := fun z =>
      S ⟨((p * (z.val / 16) + q * (z.val % 16) + ta) % 4) * 16 +
          (4 * r * (z.val / 16) + s * (z.val % 16) + 2 * tc) % 16, by omega⟩
    cardMask32 (fun i => S' (encO416 i)) 0x00FF00FF ≤ 6 ∧
    cardMask32 (fun i => S' (encO416 i)) 0xFF00FF00 ≤ 6 := by
  intro S'
  let O : Fin 32 → Bool := fun i => S (encO416 i)
  let O' : Fin 32 → Bool := fun i => S' (encO416 i)
  have hO'fn : O' = fun i : Fin 32 =>
      O ⟨permZ48_64 p q r s (ta + q) (tc + s / 2) i.val, by dsimp [permZ48_64]; omega⟩ := by
    funext i; dsimp only [O', O, S', encO416, permZ48_64]; congr 1; apply Fin.ext; dsimp only
    have hdiv : ((i.val / 8) * 16 + (2 * (i.val % 8) + 1)) / 16 = i.val / 8 := by omega
    have hmod : ((i.val / 8) * 16 + (2 * (i.val % 8) + 1)) % 16 = 2 * (i.val % 8) + 1 := by omega
    rw [hdiv, hmod]
    have hA : (p * (i.val / 8) + q * (2 * (i.val % 8) + 1) + ta) % 4 =
        (p * (i.val / 8) + 2 * q * (i.val % 8) + (ta + q)) % 4 := by
      have : q * (2 * (i.val % 8) + 1) = 2 * q * (i.val % 8) + q := by rw [Nat.mul_add]; ac_rfl
      omega
    have hB : (4 * r * (i.val / 8) + s * (2 * (i.val % 8) + 1) + 2 * tc) % 16 =
        2 * ((2 * r * (i.val / 8) + s * (i.val % 8) + (tc + s / 2)) % 8) + 1 := by
      have hs1 : s = 2 * (s / 2) + 1 := by omega
      have h1 : s * (2 * (i.val % 8) + 1) = 2 * (s * (i.val % 8)) + (2 * (s / 2) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have hs2 : s * (2 * (i.val % 8)) = 2 * (s * (i.val % 8)) := by ac_rfl
        omega
      have h4r0 : 4 * r = 2 * (2 * r) := by omega
      have h4r : 4 * r * (i.val / 8) = 2 * (2 * r * (i.val / 8)) := by rw [h4r0, Nat.mul_assoc]
      rw [h1, h4r]; omega
    rw [hA, hB]; omega
  let O0 : Fin 32 → Bool := fun i => (0x00FF00FF : Nat).testBit i.val && O i
  let O1 : Fin 32 → Bool := fun i => (0xFF00FF00 : Nat).testBit i.val && O i
  have hbit0 : ∀ i : Fin 32, (0x00FF00FF : Nat).testBit i.val = decide ((i.val / 8) % 2 = 0) := by decide
  have hbit1 : ∀ i : Fin 32, (0xFF00FF00 : Nat).testBit i.val = decide ((i.val / 8) % 2 = 1) := by decide
  have hbit0' : ∀ n < 32, (0x00FF00FF : Nat).testBit n = decide ((n / 8) % 2 = 0) := fun n hn => hbit0 ⟨n, hn⟩
  have hbit1' : ∀ n < 32, (0xFF00FF00 : Nat).testBit n = decide ((n / 8) % 2 = 1) := fun n hn => hbit1 ⟨n, hn⟩
  have hpar : ∀ i : Fin 32,
      (permZ48_64 p q r s (ta + q) (tc + s / 2) i.val / 8) % 2 = (i.val / 8 + ta + q) % 2 := by
    intro i; dsimp only [permZ48_64]
    have hd : (((p * (i.val / 8) + 2 * q * (i.val % 8) + (ta + q)) % 4) * 8 +
        (2 * r * (i.val / 8) + s * (i.val % 8) + (tc + s / 2)) % 8) / 8 =
        (p * (i.val / 8) + 2 * q * (i.val % 8) + (ta + q)) % 4 := by omega
    rw [hd]
    have h2q : 2 * q * (i.val % 8) = 2 * (q * (i.val % 8)) := by ac_rfl
    have hp1 : p = 1 ∨ p = 3 := by omega
    rcases hp1 with rfl | rfl <;> (rw [h2q]; omega)
  have hcard0 := z48_perm64_bij p q r s (ta + q) (tc + s / 2) hp_odd hs_odd (by omega) hs_lt O0
  have hcard1 := z48_perm64_bij p q r s (ta + q) (tc + s / 2) hp_odd hs_odd (by omega) hs_lt O1
  by_cases hswap : (ta + q) % 2 = 0
  · have hEq0 : (fun i : Fin 32 => (0x00FF00FF : Nat).testBit i.val && O' i) =
        fun i : Fin 32 => O0 ⟨permZ48_64 p q r s (ta + q) (tc + s / 2) i.val, by dsimp [permZ48_64]; omega⟩ := by
      funext i; rw [hO'fn]; dsimp only [O0]
      rw [hbit0, hbit0' _ (by dsimp [permZ48_64]; omega), hpar]
      have : decide ((i.val / 8) % 2 = 0) = decide ((i.val / 8 + ta + q) % 2 = 0) := by
        congr 1; apply propext; omega
      rw [this]
    have hEq1 : (fun i : Fin 32 => (0xFF00FF00 : Nat).testBit i.val && O' i) =
        fun i : Fin 32 => O1 ⟨permZ48_64 p q r s (ta + q) (tc + s / 2) i.val, by dsimp [permZ48_64]; omega⟩ := by
      funext i; rw [hO'fn]; dsimp only [O1]
      rw [hbit1, hbit1' _ (by dsimp [permZ48_64]; omega), hpar]
      have : decide ((i.val / 8) % 2 = 1) = decide ((i.val / 8 + ta + q) % 2 = 1) := by
        congr 1; apply propext; omega
      rw [this]
    have hc0' : cardMask32 O' 0x00FF00FF = cardMask32 O 0x00FF00FF := by
      change subsetCard (fun i => (0x00FF00FF : Nat).testBit i.val && O' i) = subsetCard O0
      rw [hEq0, hcard0]
    have hc1' : cardMask32 O' 0xFF00FF00 = cardMask32 O 0xFF00FF00 := by
      change subsetCard (fun i => (0xFF00FF00 : Nat).testBit i.val && O' i) = subsetCard O1
      rw [hEq1, hcard1]
    exact ⟨by dsimp only [O', O] at hc0'; omega, by dsimp only [O', O] at hc1'; omega⟩
  · have hswap1 : (ta + q) % 2 = 1 := by omega
    have hEq0 : (fun i : Fin 32 => (0x00FF00FF : Nat).testBit i.val && O' i) =
        fun i : Fin 32 => O1 ⟨permZ48_64 p q r s (ta + q) (tc + s / 2) i.val, by dsimp [permZ48_64]; omega⟩ := by
      funext i; rw [hO'fn]; dsimp only [O1]
      rw [hbit0, hbit1' _ (by dsimp [permZ48_64]; omega), hpar]
      have : decide ((i.val / 8) % 2 = 0) = decide ((i.val / 8 + ta + q) % 2 = 1) := by
        congr 1; apply propext; omega
      rw [this]
    have hEq1 : (fun i : Fin 32 => (0xFF00FF00 : Nat).testBit i.val && O' i) =
        fun i : Fin 32 => O0 ⟨permZ48_64 p q r s (ta + q) (tc + s / 2) i.val, by dsimp [permZ48_64]; omega⟩ := by
      funext i; rw [hO'fn]; dsimp only [O0]
      rw [hbit1, hbit0' _ (by dsimp [permZ48_64]; omega), hpar]
      have : decide ((i.val / 8) % 2 = 1) = decide ((i.val / 8 + ta + q) % 2 = 0) := by
        congr 1; apply propext; omega
      rw [this]
    have hc0' : cardMask32 O' 0x00FF00FF = cardMask32 O 0xFF00FF00 := by
      change subsetCard (fun i => (0x00FF00FF : Nat).testBit i.val && O' i) = subsetCard O1
      rw [hEq0, hcard1]
    have hc1' : cardMask32 O' 0xFF00FF00 = cardMask32 O 0x00FF00FF := by
      change subsetCard (fun i => (0xFF00FF00 : Nat).testBit i.val && O' i) = subsetCard O0
      rw [hEq1, hcard0]
    exact ⟨by dsimp only [O', O] at hc0'; omega, by dsimp only [O', O] at hc1'; omega⟩

private theorem checkZ4x16ItemB_eq : Order64VerifyZ4xZ16B.checkZ4x16ItemB = checkZ4x16Item := by
  funext ⟨sz, eMask, wits, tree⟩; rfl

private theorem z4x16_all_refuted : z4x16OrbitsData.all checkZ4x16Item = true := by
  have hB : (z4x16OrbitsData.drop 88).all checkZ4x16Item = true := by
    rw [← checkZ4x16ItemB_eq]; exact Order64VerifyZ4xZ16B.z4x16_partB_refuted
  exact all_of_split checkZ4x16Item z4x16OrbitsData 88 Order64VerifyZ4xZ16A.z4x16_partA_refuted hB

/-- **Unconditional Kernel Upper Bound**: `alpha4(Z_4 × Z_16) ≤ 26`. -/
theorem upper_Z4xZ16_26 : Z4xZ16.UpperBound 26 := by
  intro S hfree
  by_cases hle : subsetCard S ≤ 26
  · exact hle
  · exfalso
    have hcardS : 27 ≤ subsetCard S := by omega
    let c00 := subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + 2 * (y.val % 8), by omega⟩)
    let c10 := subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + 2 * (y.val % 8), by omega⟩)
    let c01 := subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + (2 * (y.val % 8) + 1), by omega⟩)
    let c11 := subsetCard (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + (2 * (y.val % 8) + 1), by omega⟩)
    have hH2 := z2x16_no_7_7 _ (z416_embZ216_ap4Free S hfree 0 0 (by decide) (by decide))
    have hO2 := z2x16_no_7_7 _ (z416_embZ216_ap4Free S hfree 0 1 (by decide) (by decide))
    have hH3 := z2x16_no_7_7 _ (z416_embZ216_ap4Free S hfree 1 0 (by decide) (by decide))
    have hO3 := z2x16_no_7_7 _ (z416_embZ216_ap4Free S hfree 1 1 (by decide) (by decide))
    rw [cardEven_embZ216 S 0 0 (by decide) (by decide), cardOdd_embZ216 S 0 0 (by decide) (by decide)] at hH2
    rw [cardEven_embZ216 S 0 1 (by decide) (by decide), cardOdd_embZ216 S 0 1 (by decide) (by decide)] at hO2
    rw [cardEven_embZ216 S 1 0 (by decide) (by decide), cardOdd_embZ216 S 1 0 (by decide) (by decide)] at hH3
    rw [cardEven_embZ216 S 1 1 (by decide) (by decide), cardOdd_embZ216 S 1 1 (by decide) (by decide)] at hO3
    have hH1eq : subsetCard (fun i => S (encE416 i)) = c00 + c10 := by
      have h := card_z48_split (fun i => S (encE416 i))
      have h0 : (fun x : Fin 16 => S (encE416 (encE48 x))) =
          fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + 2 * (y.val % 8), by omega⟩ := by
        funext x; congr 1; apply Fin.ext; dsimp [encE416, encE48]; have := x.isLt; omega
      have h1 : (fun x : Fin 16 => S (encE416 (encO48 x))) =
          fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + 2 * (y.val % 8), by omega⟩ := by
        funext x; congr 1; apply Fin.ext; dsimp [encE416, encO48]; have := x.isLt; omega
      rw [h0, h1] at h; exact h
    have hO1eq : subsetCard (fun i => S (encO416 i)) = c01 + c11 := by
      have h := card_z48_split (fun i => S (encO416 i))
      have h0 : (fun x : Fin 16 => S (encO416 (encE48 x))) =
          fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + (2 * (y.val % 8) + 1), by omega⟩ := by
        funext x; congr 1; apply Fin.ext; dsimp [encO416, encE48]; have := x.isLt; omega
      have h1 : (fun x : Fin 16 => S (encO416 (encO48 x))) =
          fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + (2 * (y.val % 8) + 1), by omega⟩ := by
        funext x; congr 1; apply Fin.ext; dsimp [encO416, encO48]; have := x.isLt; omega
      rw [h0, h1] at h; exact h
    have hsum : c00 + c10 + c01 + c11 = subsetCard S := by
      have h := card_z416_split S; omega
    have hcollapse : (15 ≤ c00 + c10 ∧ c01 ≤ 6 ∧ c11 ≤ 6) ∨ (15 ≤ c01 + c11 ∧ c00 ≤ 6 ∧ c10 ≤ 6) := by
      have e00 : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + (0 + 0) % 2) * 16 + (2 * (y.val % 8) + 1), by omega⟩) =
          (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + (2 * (y.val % 8) + 1), by omega⟩) :=
        funext fun y => by congr 1
      have e01 : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + (0 + 1) % 2) * 16 + (2 * (y.val % 8) + 1), by omega⟩) =
          (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + (2 * (y.val % 8) + 1), by omega⟩) :=
        funext fun y => by congr 1
      have e10 : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + (1 + 0) % 2) * 16 + (2 * (y.val % 8) + 1), by omega⟩) =
          (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + (2 * (y.val % 8) + 1), by omega⟩) :=
        funext fun y => by congr 1
      have e11 : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + (1 + 1) % 2) * 16 + (2 * (y.val % 8) + 1), by omega⟩) =
          (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + (2 * (y.val % 8) + 1), by omega⟩) :=
        funext fun y => by congr 1
      rw [e00] at hH2; rw [e01] at hO2; rw [e10] at hH3; rw [e11] at hO3
      have hH2' : c00 ≤ 6 ∨ c01 ≤ 6 := hH2
      have hO2' : c10 ≤ 6 ∨ c11 ≤ 6 := hO2
      have hH3' : c00 ≤ 6 ∨ c11 ≤ 6 := hH3
      have hO3' : c10 ≤ 6 ∨ c01 ≤ 6 := hO3
      omega
    have hex1 : ∃ S1 : Fin 64 → Bool, Z4xZ16.AP4Free S1 ∧ 27 ≤ subsetCard S1 ∧
        15 ≤ subsetCard (fun i : Fin 32 => S1 (encE416 i)) ∧
        cardMask32 (fun i : Fin 32 => S1 (encO416 i)) 0x00FF00FF ≤ 6 ∧
        cardMask32 (fun i : Fin 32 => S1 (encO416 i)) 0xFF00FF00 ≤ 6 := by
      rcases hcollapse with ⟨h15, hc01, hc11⟩ | ⟨h15, hc00, hc10⟩
      · refine ⟨S, hfree, hcardS, by omega, ?_, ?_⟩
        · rw [cardMask32_evenA]
          have h0 : (fun x : Fin 16 => S (encO416 (encE48 x))) =
              fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + (2 * (y.val % 8) + 1), by omega⟩ := by
            funext x; congr 1; apply Fin.ext; dsimp [encO416, encE48]; have := x.isLt; omega
          rw [h0]; exact hc01
        · rw [cardMask32_oddA]
          have h1 : (fun x : Fin 16 => S (encO416 (encO48 x))) =
              fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + (2 * (y.val % 8) + 1), by omega⟩ := by
            funext x; congr 1; apply Fin.ext; dsimp [encO416, encO48]; have := x.isLt; omega
          rw [h1]; exact hc11
      · have haff := z416_affine_equiv 1 0 0 1 0 1 (by decide) (by decide) (by decide) (by decide) S hfree
        let S1 : Fin 64 → Bool := fun z =>
          S ⟨((1 * (z.val / 16) + 0 * (z.val % 16) + 0) % 4) * 16 +
              (4 * 0 * (z.val / 16) + 1 * (z.val % 16) + 1) % 16, by omega⟩
        have hE1 : (fun i : Fin 32 => S1 (encE416 i)) = fun i : Fin 32 => S (encO416 i) := by
          funext i; dsimp only [S1]; congr 1; apply Fin.ext; dsimp [encE416, encO416]; have := i.isLt; omega
        have hO1_0 : (fun y : Fin 16 => S1 (encO416 (encE48 y))) =
            fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + 2 * ((y.val % 8 + 1) % 8), by omega⟩ := by
          funext y; dsimp only [S1]; congr 1; apply Fin.ext; dsimp [encO416, encE48]; have := y.isLt
          have h1 : (2 * (y.val / 8) * 8 + y.val % 8) / 8 = 2 * (y.val / 8) := by omega
          have h2 : (2 * (y.val / 8) * 8 + y.val % 8) % 8 = y.val % 8 := by omega
          rw [h1, h2]; omega
        have hO1_1 : (fun y : Fin 16 => S1 (encO416 (encO48 y))) =
            fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + 2 * ((y.val % 8 + 1) % 8), by omega⟩ := by
          funext y; dsimp only [S1]; congr 1; apply Fin.ext; dsimp [encO416, encO48]; have := y.isLt
          have h1 : ((2 * (y.val / 8) + 1) * 8 + y.val % 8) / 8 = 2 * (y.val / 8) + 1 := by omega
          have h2 : ((2 * (y.val / 8) + 1) * 8 + y.val % 8) % 8 = y.val % 8 := by omega
          rw [h1, h2]; omega
        have hsh8 : ∀ F : Fin 16 → Bool,
            subsetCard (fun y : Fin 16 => F ⟨(y.val / 8) * 8 + (y.val % 8 + 1) % 8, by omega⟩) = subsetCard F := by
          intro F
          have h := z28_perm_bij 1 0 0 1 (by decide) (by decide) F
          have hfn : (fun x : Fin 16 => F ⟨permZ28 1 0 0 1 x.val, by dsimp [permZ28]; omega⟩) =
              fun y : Fin 16 => F ⟨(y.val / 8) * 8 + (y.val % 8 + 1) % 8, by omega⟩ := by
            funext y; congr 1; apply Fin.ext; dsimp [permZ28]; have := y.isLt; omega
          rw [hfn] at h; exact h
        refine ⟨S1, haff.1, by rw [haff.2]; exact hcardS, by rw [hE1]; omega, ?_, ?_⟩
        · rw [cardMask32_evenA, hO1_0]
          let F0 : Fin 16 → Bool := fun w => S ⟨(2 * (w.val / 8) + 0) * 16 + 2 * (w.val % 8), by omega⟩
          have hfn : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 0) * 16 + 2 * ((y.val % 8 + 1) % 8), by omega⟩) =
              fun y : Fin 16 => F0 ⟨(y.val / 8) * 8 + (y.val % 8 + 1) % 8, by omega⟩ := by
            funext y; dsimp only [F0]; congr 1; apply Fin.ext; dsimp only; have := y.isLt
            have hd : ((y.val / 8) * 8 + (y.val % 8 + 1) % 8) / 8 = y.val / 8 := by omega
            have hm : ((y.val / 8) * 8 + (y.val % 8 + 1) % 8) % 8 = (y.val % 8 + 1) % 8 := by omega
            rw [hd, hm]
          rw [hfn, hsh8 F0]; exact hc00
        · rw [cardMask32_oddA, hO1_1]
          let F1 : Fin 16 → Bool := fun w => S ⟨(2 * (w.val / 8) + 1) * 16 + 2 * (w.val % 8), by omega⟩
          have hfn : (fun y : Fin 16 => S ⟨(2 * (y.val / 8) + 1) * 16 + 2 * ((y.val % 8 + 1) % 8), by omega⟩) =
              fun y : Fin 16 => F1 ⟨(y.val / 8) * 8 + (y.val % 8 + 1) % 8, by omega⟩ := by
            funext y; dsimp only [F1]; congr 1; apply Fin.ext; dsimp only; have := y.isLt
            have hd : ((y.val / 8) * 8 + (y.val % 8 + 1) % 8) / 8 = y.val / 8 := by omega
            have hm : ((y.val / 8) * 8 + (y.val % 8 + 1) % 8) % 8 = (y.val % 8 + 1) % 8 := by omega
            rw [hd, hm]
          rw [hfn, hsh8 F1]; exact hc10
    obtain ⟨S1, hfree1, hcard1, hE1card, hcap1_0, hcap1_1⟩ := hex1
    have hex2 : ∃ S2 : Fin 64 → Bool, Z4xZ16.AP4Free S2 ∧ 27 ≤ subsetCard S2 ∧
        15 ≤ subsetCard (fun i : Fin 32 => S2 (encE416 i)) ∧
        8 ≤ subsetCard (fun x : Fin 16 => S2 (encE416 (encE48 x))) ∧
        cardMask32 (fun i : Fin 32 => S2 (encO416 i)) 0x00FF00FF ≤ 6 ∧
        cardMask32 (fun i : Fin 32 => S2 (encO416 i)) 0xFF00FF00 ≤ 6 := by
      let E1 : Fin 32 → Bool := fun i => S1 (encE416 i)
      have hsp := card_z48_split E1
      have hE1c : 15 ≤ subsetCard E1 := hE1card
      by_cases h8 : 8 ≤ subsetCard (fun x : Fin 16 => E1 (encE48 x))
      · exact ⟨S1, hfree1, hcard1, hE1card, h8, hcap1_0, hcap1_1⟩
      · have h8o : 8 ≤ subsetCard (fun x : Fin 16 => E1 (encO48 x)) := by omega
        have haff := z416_affine_equiv 1 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide) S1 hfree1
        have hcaps := z416_o1_caps_preserved 1 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide) S1 hcap1_0 hcap1_1
        let S2 : Fin 64 → Bool := fun z =>
          S1 ⟨((1 * (z.val / 16) + 0 * (z.val % 16) + 1) % 4) * 16 +
              (4 * 0 * (z.val / 16) + 1 * (z.val % 16) + 2 * 0) % 16, by omega⟩
        have hE2fn : (fun i : Fin 32 => S2 (encE416 i)) =
            fun i : Fin 32 => E1 ⟨permZ48_64 1 0 0 1 1 0 i.val, by dsimp [permZ48_64]; omega⟩ := by
          funext i; dsimp only [S2, E1, permZ48_64]; apply congrArg S1; apply Fin.ext; dsimp [encE416]; have := i.isLt
          have hd : ((i.val / 8) * 16 + 2 * (i.val % 8)) / 16 = i.val / 8 := by omega
          have hm : ((i.val / 8) * 16 + 2 * (i.val % 8)) % 16 = 2 * (i.val % 8) := by omega
          rw [hd, hm]; omega
        have hE2c : 15 ≤ subsetCard (fun i : Fin 32 => S2 (encE416 i)) := by
          rw [hE2fn, z48_perm64_bij 1 0 0 1 1 0 (by decide) (by decide) (by decide) (by decide) E1]
          exact hE1card
        have hE20 : (fun x : Fin 16 => S2 (encE416 (encE48 x))) = fun x : Fin 16 => E1 (encO48 x) := by
          funext x; dsimp only [S2, E1]; apply congrArg S1; apply Fin.ext; dsimp [encE416, encE48, encO48]; have := x.isLt
          have h1 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
          have h2 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
          have h3 : ((2 * (x.val / 8) + 1) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) + 1 := by omega
          have h4 : ((2 * (x.val / 8) + 1) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
          rw [h1, h2, h3, h4]; omega
        exact ⟨S2, haff.1, by rw [haff.2]; exact hcard1, hE2c, by rw [hE20]; exact h8o, hcaps.1, hcaps.2⟩
    obtain ⟨S2, hfree2, hcard2, hE2card, hE20card, hcap2_0, hcap2_1⟩ := hex2
    obtain ⟨x0, hx0⟩ := exists_true_of_card_pos (show 0 < subsetCard (fun x : Fin 16 => S2 (encE416 (encE48 x))) by omega)
    let p0 := x0.val / 8
    let c0 := x0.val % 8
    have haff3 := z416_affine_equiv 1 0 0 1 (2 * p0) (2 * c0) (by decide) (by decide) (by decide) (by decide) S2 hfree2
    have hcaps3 := z416_o1_caps_preserved 1 0 0 1 (2 * p0) c0 (by decide) (by decide) (by decide) (by decide) S2 hcap2_0 hcap2_1
    let S3 : Fin 64 → Bool := fun z =>
      S2 ⟨((1 * (z.val / 16) + 0 * (z.val % 16) + 2 * p0) % 4) * 16 +
          (4 * 0 * (z.val / 16) + 1 * (z.val % 16) + 2 * c0) % 16, by omega⟩
    have hfree3 : Z4xZ16.AP4Free S3 := haff3.1
    have hcard3 : 27 ≤ subsetCard S3 := by rw [haff3.2]; exact hcard2
    let E3 : Fin 32 → Bool := fun i => S3 (encE416 i)
    let E30 : Fin 16 → Bool := fun x => E3 (encE48 x)
    have hE3card : 15 ≤ subsetCard E3 := by
      have hfn : E3 = fun i : Fin 32 => S2 (encE416 ⟨permZ48_64 1 0 0 1 (2 * p0) c0 i.val, by dsimp [permZ48_64]; omega⟩) := by
        funext i; dsimp only [E3, S3, permZ48_64]; congr 1; apply Fin.ext; dsimp [encE416, p0, c0]; have := i.isLt
        have hd : ((i.val / 8) * 16 + 2 * (i.val % 8)) / 16 = i.val / 8 := by omega
        have hm : ((i.val / 8) * 16 + 2 * (i.val % 8)) % 16 = 2 * (i.val % 8) := by omega
        rw [hd, hm]; omega
      rw [hfn, z48_perm64_bij 1 0 0 1 (2 * p0) c0 (by decide) (by decide) (by decide) (by decide) (fun i => S2 (encE416 i))]
      exact hE2card
    have hE30card : 8 ≤ subsetCard E30 := by
      have hfn : E30 = fun x : Fin 16 => S2 (encE416 (encE48 ⟨permZ28 1 0 p0 c0 x.val, by dsimp [permZ28]; omega⟩)) := by
        funext x; dsimp only [E30, E3, S3, permZ28]; congr 1; apply Fin.ext; dsimp [encE416, encE48, p0, c0]; have := x.isLt
        have h1 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
        have h2 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
        rw [h1, h2]; omega
      rw [hfn, z28_perm_bij 1 0 p0 c0 (by decide) (by decide) (fun x => S2 (encE416 (encE48 x)))]
      exact hE20card
    have hE30_0 : E30 ⟨0, by decide⟩ = true := by
      dsimp only [E30, E3, S3]
      have : (⟨((1 * ((encE416 (encE48 ⟨0, by decide⟩)).val / 16) + 0 * ((encE416 (encE48 ⟨0, by decide⟩)).val % 16) + 2 * p0) % 4) * 16 +
          (4 * 0 * ((encE416 (encE48 ⟨0, by decide⟩)).val / 16) + 1 * ((encE416 (encE48 ⟨0, by decide⟩)).val % 16) + 2 * c0) % 16, by omega⟩ : Fin 64) =
          encE416 (encE48 x0) := Fin.ext (by dsimp [encE416, encE48, p0, c0]; have := x0.isLt; omega)
      rw [this]; exact hx0
    have hE3free : Z4xZ8.AP4Free E3 := z416_h1_ap4Free S3 hfree3 0 (by decide)
    have hE30free : Z2xZ8.AP4Free E30 := z48_coset_ap4Free E3 hE3free 0 (by decide)
    have hchk28 : checkOrb28_8 (subsetCard E30) (maskN E30) = true :=
      dfsAll16From1_sound byMax28 8 checkOrb28_8 E30 hE30_0
        (byMax16_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid E30 hE30free)
        hE30card dfsAll_Z2xZ8_8
    unfold checkOrb28_8 at hchk28
    cases hlu28 : witLookup witTree28_8 (maskN E30) with
    | none => rw [hlu28] at hchk28; cases hchk28
    | some code28 =>
      rw [hlu28] at hchk28
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk28
      obtain ⟨⟨hs28_odd, hs28_lt⟩, hmem28⟩ := hchk28
      let tc28 := code28 % 8
      let ta28 := (code28 / 8) % 2
      let q28 := (code28 / 16) % 2
      let s28 := code28 / 32
      have haff4 := z416_affine_equiv 1 q28 0 s28 (2 * ta28) (2 * tc28) (by decide) hs28_odd (by decide) (by omega) S3 hfree3
      have hcaps4 := z416_o1_caps_preserved 1 q28 0 s28 (2 * ta28) tc28 (by decide) hs28_odd (by decide) hs28_lt S3 hcaps3.1 hcaps3.2
      let S4 : Fin 64 → Bool := fun z =>
        S3 ⟨((1 * (z.val / 16) + q28 * (z.val % 16) + 2 * ta28) % 4) * 16 +
            (4 * 0 * (z.val / 16) + s28 * (z.val % 16) + 2 * tc28) % 16, by omega⟩
      have hfree4 : Z4xZ16.AP4Free S4 := haff4.1
      have hcard4 : 27 ≤ subsetCard S4 := by rw [haff4.2]; exact hcard3
      let E4 : Fin 32 → Bool := fun i => S4 (encE416 i)
      let E40 : Fin 16 → Bool := fun x => E4 (encE48 x)
      let E41 : Fin 16 → Bool := fun x => E4 (encO48 x)
      have hE4free : Z4xZ8.AP4Free E4 := z416_h1_ap4Free S4 hfree4 0 (by decide)
      have hE41free : Z2xZ8.AP4Free E41 := z48_coset_ap4Free E4 hE4free 1 (by decide)
      have hE4card : 15 ≤ subsetCard E4 := by
        have hfn : E4 = fun i : Fin 32 => E3 ⟨permZ48_64 1 q28 0 s28 (2 * ta28) tc28 i.val, by dsimp [permZ48_64]; omega⟩ := by
          funext i; dsimp only [E4, S4, E3, permZ48_64]; congr 1; apply Fin.ext; dsimp [encE416]; have := i.isLt
          have hd : ((i.val / 8) * 16 + 2 * (i.val % 8)) / 16 = i.val / 8 := by omega
          have hm : ((i.val / 8) * 16 + 2 * (i.val % 8)) % 16 = 2 * (i.val % 8) := by omega
          have hq : q28 * (2 * (i.val % 8)) = 2 * q28 * (i.val % 8) := by ac_rfl
          have hs : s28 * (2 * (i.val % 8)) = 2 * (s28 * (i.val % 8)) := by ac_rfl
          rw [hd, hm, hq, hs]; omega
        rw [hfn, z48_perm64_bij 1 q28 0 s28 (2 * ta28) tc28 (by decide) hs28_odd (by decide) hs28_lt E3]
        exact hE3card
      have hE40fn : E40 = fun x : Fin 16 => E30 ⟨permZ28 s28 q28 ta28 tc28 x.val, by dsimp [permZ28]; omega⟩ := by
        funext x; dsimp only [E40, E4, S4, E30, E3, permZ28]; congr 1; apply Fin.ext; dsimp [encE416, encE48]; have := x.isLt
        have h1 : (2 * (x.val / 8) * 8 + x.val % 8) / 8 = 2 * (x.val / 8) := by omega
        have h2 : (2 * (x.val / 8) * 8 + x.val % 8) % 8 = x.val % 8 := by omega
        rw [h1, h2]
        have hd : (2 * (x.val / 8) * 16 + 2 * (x.val % 8)) / 16 = 2 * (x.val / 8) := by omega
        have hm : (2 * (x.val / 8) * 16 + 2 * (x.val % 8)) % 16 = 2 * (x.val % 8) := by omega
        have hq : q28 * (2 * (x.val % 8)) = 2 * (q28 * (x.val % 8)) := by ac_rfl
        have hs : s28 * (2 * (x.val % 8)) = 2 * (s28 * (x.val % 8)) := by ac_rfl
        rw [hd, hm, hq, hs]; omega
      have hE40mask : maskN E40 = Order64VerifyZ8xZ8.applyPerm 16 (permZ28 s28 q28 ta28 tc28) (maskN E30) := by
        rw [hE40fn, applyPerm_Z8xZ8_eq_maskN (permZ28 s28 q28 ta28 tc28) (fun k _ => by dsimp [permZ28]; omega) E30]
      have hE40card : subsetCard E40 = subsetCard E30 := by
        rw [hE40fn]; exact z28_perm_bij s28 q28 ta28 tc28 hs28_odd hs28_lt E30
      have hin28 : (subsetCard E40, maskN E40) ∈ orbits28_8 := by
        rw [hE40card, hE40mask]; exact List.contains_iff_mem.mp hmem28
      have hadj16 : Order64VerifyZ64.checkAdj16In32 Z4xZ8 encE48 encO48 (maskN E40) (adj16Z4xZ8 (maskN E40)) = true :=
        List.all_eq_true.mp adj16Z4xZ8_all_valid (subsetCard E40, maskN E40) hin28
      have hdfs64 : dfsAll16Adj byMax28 (adj16Z4xZ8 (maskN E40)) (15 - subsetCard E40)
          (checkLeafZ48_64 (subsetCard E40) (maskN E40)) 16 0 0 0 0 = true :=
        List.all_eq_true.mp dfsAll_Z4xZ8_64_orbits (subsetCard E40, maskN E40) hin28
      have hE41card : 15 - subsetCard E40 ≤ subsetCard E41 := by
        have hsp := card_z48_split E4; dsimp only [E40, E41]; omega
      have hchk64 : checkLeafZ48_64 (subsetCard E40) (maskN E40) (subsetCard E41) (maskN E41) = true :=
        dfsAll16Adj_sound byMax28 (adj16Z4xZ8 (maskN E40)) (15 - subsetCard E40)
          (checkLeafZ48_64 (subsetCard E40) (maskN E40)) E41
          (byMax16_legal_of_ap4Free Z2xZ8 byMax28 byMax28_valid E41 hE41free)
          (checkAdj16In32_sound Z4xZ8 encE48 encO48 E40 E41 E4 (fun _ => rfl) (fun _ => rfl) hE4free _ hadj16)
          hE41card hdfs64
      unfold checkLeafZ48_64 at hchk64
      dsimp only at hchk64
      have hinter : interleaveZ48 (maskN E40) (maskN E41) = maskN E4 := interleaveZ48_eq_maskN E4
      rw [hinter] at hchk64
      cases hlu64 : witLookup witTreeZ4xZ8_64 (maskN E4) with
      | none => rw [hlu64] at hchk64; cases hchk64
      | some code64 =>
        rw [hlu64] at hchk64
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk64
        obtain ⟨hp64_lt, hmem176⟩ := hchk64
        let tc64 := code64 % 8
        let ta64 := (code64 / 8) % 4
        let s64 := 2 * ((code64 / 32) % 4) + 1
        let r64 := (code64 / 128) % 4
        let q64 := (code64 / 512) % 2
        let p64 := 2 * (code64 / 1024) + 1
        have haff5 := z416_affine_equiv p64 q64 r64 s64 ta64 (2 * tc64)
          (by dsimp [p64]; omega) (by dsimp [s64]; omega) (by dsimp [p64]; omega) (by dsimp [s64]; omega) S4 hfree4
        have hcaps5 := z416_o1_caps_preserved p64 q64 r64 s64 ta64 tc64
          (by dsimp [p64]; omega) (by dsimp [s64]; omega) (by dsimp [p64]; omega) (by dsimp [s64]; omega) S4 hcaps4.1 hcaps4.2
        let S5 : Fin 64 → Bool := fun z =>
          S4 ⟨((p64 * (z.val / 16) + q64 * (z.val % 16) + ta64) % 4) * 16 +
              (4 * r64 * (z.val / 16) + s64 * (z.val % 16) + 2 * tc64) % 16, by omega⟩
        have hfree5 : Z4xZ16.AP4Free S5 := haff5.1
        have hcard5 : 27 ≤ subsetCard S5 := by rw [haff5.2]; exact hcard4
        let E5 : Fin 32 → Bool := fun i => S5 (encE416 i)
        let O5 : Fin 32 → Bool := fun i => S5 (encO416 i)
        have hE5fn : E5 = fun i : Fin 32 => E4 ⟨permZ48_64 p64 q64 r64 s64 ta64 tc64 i.val, by dsimp [permZ48_64]; omega⟩ := by
          funext i; dsimp only [E5, S5, E4, permZ48_64]; congr 1; apply Fin.ext; dsimp [encE416]; have := i.isLt
          have hd : ((i.val / 8) * 16 + 2 * (i.val % 8)) / 16 = i.val / 8 := by omega
          have hm : ((i.val / 8) * 16 + 2 * (i.val % 8)) % 16 = 2 * (i.val % 8) := by omega
          have hq : q64 * (2 * (i.val % 8)) = 2 * q64 * (i.val % 8) := by ac_rfl
          have hs : s64 * (2 * (i.val % 8)) = 2 * (s64 * (i.val % 8)) := by ac_rfl
          have hr0 : 4 * r64 = 2 * (2 * r64) := by omega
          have hr : 4 * r64 * (i.val / 8) = 2 * (2 * r64 * (i.val / 8)) := by rw [hr0, Nat.mul_assoc]
          rw [hd, hm, hq, hs, hr]; omega
        have hE5mask : maskN E5 = Order64VerifyZ8xZ8.applyPerm 32 (permZ48_64 p64 q64 r64 s64 ta64 tc64) (maskN E4) := by
          rw [hE5fn, applyPerm_Z8xZ8_eq_maskN (permZ48_64 p64 q64 r64 s64 ta64 tc64) (fun k _ => by dsimp [permZ48_64]; omega) E4]
        have hE5card : subsetCard E5 = subsetCard E40 + subsetCard E41 := by
          rw [hE5fn, z48_perm64_bij p64 q64 r64 s64 ta64 tc64 (by dsimp [p64]; omega) (by dsimp [s64]; omega)
            (by dsimp [p64]; omega) (by dsimp [s64]; omega) E4]
          exact card_z48_split E4
        have hin176 : (subsetCard E5, maskN E5) ∈ orbitsZ4xZ8_64 := by
          rw [hE5card, hE5mask]; exact List.contains_iff_mem.mp hmem176
        have hany := List.all_eq_true.mp z4x16_orbits_match (subsetCard E5, maskN E5) hin176
        obtain ⟨⟨sz', m', wits, tree⟩, hmemData, hmeq⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hmeq
        obtain ⟨hszEq, hmEq⟩ := hmeq
        have hitem := List.all_eq_true.mp z4x16_all_refuted (sz', m', wits, tree) hmemData
        unfold checkZ4x16Item at hitem
        rw [Bool.and_eq_true, ← hszEq, ← hmEq] at hitem
        have hadjS5 : AdjSound32 O5 (buildAdjFromWits32 wits) :=
          buildAdjFromWits32_sound Z4xZ16 encE416 encO416 E5 O5 S5 (fun _ => rfl) (fun _ => rfl) hfree5 wits hitem.1
        have hO5free : Z4xZ8.AP4Free O5 := z416_h1_ap4Free S5 hfree5 1 (by decide)
        have hO5lt : subsetCard O5 < 27 - subsetCard E5 :=
          checkRefute32_sound Z4xZ8 0x00FF00FF 0xFF00FF00 6 6 (27 - subsetCard E5) O5 hO5free z48_part_mask
            hcaps5.1 hcaps5.2 tree 0 0 (buildAdjFromWits32 wits)
            ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩ hadjS5 hitem.2
        have hsp5 := card_z416_split S5
        dsimp only [E5, O5] at hO5lt
        omega

/-- **Exact maximum (Order-64 Group #11/11)**: `alpha4(Z_4 × Z_16) = 26`. -/
theorem exact_Z4xZ16 : Z4xZ16.ExactMax 26 := ⟨lower_Z4xZ16_26, upper_Z4xZ16_26⟩

/-! ## Section 5. Complete 11 / 11 Order-64 Abelian Closure & Negative Controls -/

/-- **GRAND CLOSURE THEOREM (P1 Proposition 5.21 — 11 / 11 = 100% Complete)**:
Every single one of the 11 finite abelian groups of order 64 (all 11 partitions of 6)
has an unconditional two-sided kernel-checked exact 4-AP-free maximum in zero-Mathlib Lean 4.35.0. -/
theorem all_eleven_order64_abelian_exact :
    Z2_6.ExactMax 64 ∧
    Z2_4xZ4.ExactMax 48 ∧
    Z2_3xZ8.ExactMax 40 ∧
    Z2_2xZ4_2.ExactMax 40 ∧
    Z2_2xZ16.ExactMax 32 ∧
    Z2xZ32.ExactMax 26 ∧
    Z2xZ4xZ8.ExactMax 32 ∧
    Z4xZ4xZ4.ExactMax 36 ∧
    Z64.ExactMax 24 ∧
    Z8xZ8.ExactMax 28 ∧
    Z4xZ16.ExactMax 26 :=
  ⟨exact_Z2_6, exact_Z2_4xZ4, exact_Z2_3xZ8, exact_Z2_2xZ4_2, exact_Z2_2xZ16,
   exact_Z2xZ32, exact_Z2xZ4xZ8, exact_Z4xZ4xZ4, exact_Z64, exact_Z8xZ8, exact_Z4xZ16⟩

/-! ### Explicit Kernel-Checked Negative Controls -/

theorem neg_control_Z64_not_23 : ¬ Z64.UpperBound 23 := by
  intro hU; obtain ⟨S, hf, hc⟩ := lower_Z64_24; have := hU S hf; omega

theorem neg_control_Z8xZ8_not_27 : ¬ Z8xZ8.UpperBound 27 := by
  intro hU; obtain ⟨S, hf, hc⟩ := lower_Z8xZ8_28; have := hU S hf; omega

theorem neg_control_Z4xZ16_not_25 : ¬ Z4xZ16.UpperBound 25 := by
  intro hU; obtain ⟨S, hf, hc⟩ := lower_Z4xZ16_26; have := hU S hf; omega

theorem neg_control_tampered_clique_rejected :
    checkRefute32 Z32 0x55555555 0xAAAAAAAA 8 8 12 0 0 (List.replicate 32 0) (.cover [3]) = false := by
  decide

end Order64AbelianComplete
