import Solution

-- SPDX-License-Identifier: Apache-2.0
/-!
# Concrete Non-Vacuity Witnesses (`palomar_obstruction_chain`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Exhibits explicit, concrete, kernel-checked instantiations of all three tracks so no challenge
statement can be vacuously true:
1. Track 3 (Karingula–Lovett): explicit 4-AP indicator tensor on `Z_5` over `𝔽_2` has slice rank `≥ 5`.
2. Track 8 (Csajbók–Nagy): explicit complete 3-AP-free set in `Z/1000Z` satisfies `|A|^2 < 4000`.
3. Track 6 (Sabatini): non-abelian order-27 Heisenberg group `H_3` admits an abelian Baer group
   on `Fin 27` with identical `k`-APs for all `k`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarObstructionChain

@[instance_reducible]
private def gf2Field : FieldLike Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  left_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

private def z5Group : FinAbelianGroup 5 where
  posN := by decide
  z := ⟨0, by decide⟩
  op a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  op_assoc := by decide
  op_comm := by decide
  z_op := by decide
  inv_op := by decide

private def z5_4ap_ind (x : Fin 4 → Fin 5) : Bool :=
  (List.finRange 5).any fun a =>
    (List.finRange 5).any fun d =>
      (List.finRange 4).all fun i =>
        x i == z5Group.op a (z5Group.smul i.val d)

private def H3Group : FinGroup 27 where
  mul := SabatiniEvenBaerTransfer.H3.mul
  one := SabatiniEvenBaerTransfer.H3.one
  inv := SabatiniEvenBaerTransfer.H3.inv
  mul_assoc := SabatiniEvenBaerTransfer.H3.mul_assoc
  one_mul := SabatiniEvenBaerTransfer.H3.one_mul
  mul_one := SabatiniEvenBaerTransfer.H3.mul_one
  inv_mul := SabatiniEvenBaerTransfer.H3.inv_mul
  mul_inv := SabatiniEvenBaerTransfer.H3.mul_inv

/-- Concrete non-vacuity across all three Palomar tracks simultaneously. -/
theorem nonvacuity_all_three_tracks :
    (∀ R : Nat, @SliceDecomp Bool gf2Field 5 4 R z5_4ap_ind → 5 ≤ R) ∧
    (∃ A : List Nat, Complete3APFreeMod 1000 A ∧ A.length * A.length < 4000) ∧
    (¬ IsAbelian H3Group ∧ ∃ A : FinGroup 27, IsAbelian A ∧
      ∀ (k : Nat) (S : Fin 27 → Bool), HasKAP H3Group k S ↔ HasKAP A k S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R D
    letI : FieldLike Bool := gf2Field
    apply solve_karingula_lovett_maximal_slice_rank Bool 5 4 R (by decide) z5Group z5_4ap_ind _ _ D
    · intro x hnz
      have ht : z5_4ap_ind x = true := by
        cases h : z5_4ap_ind x
        · exact False.elim (hnz h)
        · rfl
      simp only [z5_4ap_ind, List.any_eq_true, List.all_eq_true, List.mem_finRange,
        true_and, true_implies, beq_iff_eq] at ht
      exact ht
    · intro a d hfalse
      have ht : z5_4ap_ind (fun i => z5Group.op a (z5Group.smul i.val d)) = true := by
        simp only [z5_4ap_ind, List.any_eq_true, List.all_eq_true, List.mem_finRange,
          true_and, true_implies, beq_iff_eq]
        exact ⟨a, d, fun _ => rfl⟩
      rw [ht] at hfalse; cases hfalse
  · exact solve_csajbok_nagy_all_m_cyclic_3ap_sat 1000 (by decide)
  · exact SabatiniEvenBaerTransfer.H3_nonAbelian
  · exact solve_sabatini_odd_class2_exact_max 27 H3Group
      SabatiniEvenBaerTransfer.H3_isClass2Nilpotent SabatiniEvenBaerTransfer.H3_has_sqrt

end PalomarObstructionChain
