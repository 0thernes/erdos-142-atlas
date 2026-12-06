import Challenge

-- SPDX-License-Identifier: Apache-2.0
/-!
# Semantic Negative Controls (`palomar_obstruction_chain`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Verifies that relaxing or violating any hypothesis in the three Palomar challenges is strictly
refuted by explicit counterexamples:
1. Track 3: At `k = 3` on `Z_4`, `(x0, x1) ↦ x0 + 2(x1 - x0)` collides on `(0,1)` and `(0,3)`.
2. Track 8: `[0, 1, 2]` in `Z/7Z` violates `Complete3APFreeMod 7` (contains 3-AP), and `[0, 1]`
   violates `Complete3APFreeMod 7` (incomplete at `3`).
3. Track 6: Symmetric group `S_3` (order 6) strictly violates `IsClass2Nilpotent`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarObstructionChain.Falsify

private def z4Group : FinAbelianGroup 4 where
  posN := by decide
  z := ⟨0, by decide⟩
  op a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  op_assoc := by decide
  op_comm := by decide
  z_op := by decide
  inv_op := by decide

/-- Negative control 1 (Track 3): `k = 3` lacks 2-step injectivity on `Z_4`. -/
theorem tamper_k3_collision_Z4 :
    z4Group.op ⟨0, by decide⟩ (z4Group.smul 2 ⟨1, by decide⟩) =
    z4Group.op ⟨0, by decide⟩ (z4Group.smul 2 ⟨3, by decide⟩) ∧
    (⟨1, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩ := by
  decide

/-- Negative control 2a (Track 8): `[0, 1, 2]` is rejected as a complete 3-AP-free set in `Z/7Z`. -/
theorem tamper_3ap_present_rejected : ¬ Complete3APFreeMod 7 [0, 1, 2] := by
  intro hc
  have h := hc.ap3_free 0 (by decide) 1 (by decide) 2 (by decide)
  exact h ⟨by decide, by decide⟩

/-- Negative control 2b (Track 8): `[0, 1]` is rejected as incomplete in `Z/7Z` (`3` is uncovered). -/
theorem tamper_incomplete_set_rejected : ¬ Complete3APFreeMod 7 [0, 1] := by
  intro hc
  obtain ⟨x, hx, y, hy, hor⟩ := hc.complete 3 (by decide) (by decide)
  have hx' : x = 0 ∨ x = 1 := by simp at hx; exact hx
  have hy' : y = 0 ∨ y = 1 := by simp at hy; exact hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
    rcases hor with ⟨_, hm⟩ | ⟨_, hm⟩ | ⟨_, hm⟩ <;> revert hm <;> decide

private def S3Group : FinGroup 6 where
  mul a b :=
    let sa := a.val / 3; let ra := a.val % 3
    let sb := b.val / 3; let rb := b.val % 3
    let s := (sa + sb) % 2
    let r := (ra + (if sa = 0 then rb else (3 - rb) % 3)) % 3
    ⟨s * 3 + r, by omega⟩
  one := ⟨0, by decide⟩
  inv a :=
    let sa := a.val / 3; let ra := a.val % 3
    if sa = 0 then ⟨(3 - ra) % 3, by omega⟩ else a
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul := by decide
  mul_inv := by decide

/-- Negative control 3 (Track 6): `S_3` (order 6) strictly fails `IsClass2Nilpotent`. -/
theorem tamper_S3_not_class2 : ¬ IsClass2Nilpotent S3Group := by
  intro hc2
  have h := hc2 ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
  cases h

end PalomarObstructionChain.Falsify
