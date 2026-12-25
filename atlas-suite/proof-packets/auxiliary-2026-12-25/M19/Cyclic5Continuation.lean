import Wave8Apex.AllKSA2LasserreAnd5APExtremals

/-! Exact finite cyclic 5-AP extents at selected new moduli. Predicate and
finite-mask/cardinality soundness are imported unchanged from Wave8Apex
commit 6cce9ab00295e10af274169f1ddad9408330c025. This is not a theorem on
integer intervals, nor an asymptotic claim. -/
namespace DotM19
open Wave8Apex
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem witness_sound (N : Nat) (xs : List Nat)
       (h : ∀ x : Fin N, ∀ d : Fin N, 1 ≤ d.val →
         (2 * d.val) % N ≠ 0 → (3 * d.val) % N ≠ 0 → (4 * d.val) % N ≠ 0 →
         ¬ (listToBool N xs x = true ∧
            listToBool N xs ⟨(x.val + d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ = true ∧
            listToBool N xs ⟨(x.val + 2 * d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ = true ∧
            listToBool N xs ⟨(x.val + 3 * d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ = true ∧
            listToBool N xs ⟨(x.val + 4 * d.val) % N, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩ = true)) : Cyclic5APFree N (listToBool N xs) := by
     intro x d hx hd1 hdN hd2 hd3 hd4
     have hmod : x % N = x := Nat.mod_eq_of_lt hx
     have h' := h ⟨x, hx⟩ ⟨d, hdN⟩ hd1 hd2 hd3 hd4
     simpa only [hmod] using h'

theorem cyclic5_14_upper : ∀ A : Fin 14 → Bool, 9 ≤ cardBool 14 A → ¬ Cyclic5APFree 14 A :=
  noCyclic5APFree_of_checker 14 9 (by decide)
theorem cyclic5_14_lower : ∃ A : Fin 14 → Bool, cardBool 14 A = 8 ∧ Cyclic5APFree 14 A :=
  ⟨listToBool 14 [0, 1, 2, 3, 5, 6, 7, 8], by decide, witness_sound 14 [0, 1, 2, 3, 5, 6, 7, 8] (by decide)⟩
theorem cyclic5_14_exact : (∃ A : Fin 14 → Bool, cardBool 14 A = 8 ∧ Cyclic5APFree 14 A) ∧ (∀ A : Fin 14 → Bool, Cyclic5APFree 14 A → cardBool 14 A ≤ 8) := by
  refine ⟨cyclic5_14_lower, ?_⟩
  intro A hfree
  by_cases h : cardBool 14 A ≤ 8
  · exact h
  · exfalso
    have hc : 9 ≤ cardBool 14 A := by omega
    exact cyclic5_14_upper A hc hfree
#print axioms cyclic5_14_upper
#print axioms cyclic5_14_lower
#print axioms cyclic5_14_exact

theorem cyclic5_15_upper : ∀ A : Fin 15 → Bool, 13 ≤ cardBool 15 A → ¬ Cyclic5APFree 15 A :=
  noCyclic5APFree_of_checker 15 13 (by decide)
theorem cyclic5_15_lower : ∃ A : Fin 15 → Bool, cardBool 15 A = 12 ∧ Cyclic5APFree 15 A :=
  ⟨listToBool 15 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13], by decide, witness_sound 15 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13] (by decide)⟩
theorem cyclic5_15_exact : (∃ A : Fin 15 → Bool, cardBool 15 A = 12 ∧ Cyclic5APFree 15 A) ∧ (∀ A : Fin 15 → Bool, Cyclic5APFree 15 A → cardBool 15 A ≤ 12) := by
  refine ⟨cyclic5_15_lower, ?_⟩
  intro A hfree
  by_cases h : cardBool 15 A ≤ 12
  · exact h
  · exfalso
    have hc : 13 ≤ cardBool 15 A := by omega
    exact cyclic5_15_upper A hc hfree
#print axioms cyclic5_15_upper
#print axioms cyclic5_15_lower
#print axioms cyclic5_15_exact

theorem cyclic5_16_upper : ∀ A : Fin 16 → Bool, 11 ≤ cardBool 16 A → ¬ Cyclic5APFree 16 A :=
  noCyclic5APFree_of_checker 16 11 (by decide)
theorem cyclic5_16_lower : ∃ A : Fin 16 → Bool, cardBool 16 A = 10 ∧ Cyclic5APFree 16 A :=
  ⟨listToBool 16 [0, 1, 2, 3, 5, 6, 7, 8, 10, 14], by decide, witness_sound 16 [0, 1, 2, 3, 5, 6, 7, 8, 10, 14] (by decide)⟩
theorem cyclic5_16_exact : (∃ A : Fin 16 → Bool, cardBool 16 A = 10 ∧ Cyclic5APFree 16 A) ∧ (∀ A : Fin 16 → Bool, Cyclic5APFree 16 A → cardBool 16 A ≤ 10) := by
  refine ⟨cyclic5_16_lower, ?_⟩
  intro A hfree
  by_cases h : cardBool 16 A ≤ 10
  · exact h
  · exfalso
    have hc : 11 ≤ cardBool 16 A := by omega
    exact cyclic5_16_upper A hc hfree
#print axioms cyclic5_16_upper
#print axioms cyclic5_16_lower
#print axioms cyclic5_16_exact

theorem cyclic5_20_upper : ∀ A : Fin 20 → Bool, 17 ≤ cardBool 20 A → ¬ Cyclic5APFree 20 A :=
  noCyclic5APFree_of_checker 20 17 (by decide)
theorem cyclic5_20_lower : ∃ A : Fin 20 → Bool, cardBool 20 A = 16 ∧ Cyclic5APFree 20 A :=
  ⟨listToBool 20 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18], by decide, witness_sound 20 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18] (by decide)⟩
theorem cyclic5_20_exact : (∃ A : Fin 20 → Bool, cardBool 20 A = 16 ∧ Cyclic5APFree 20 A) ∧ (∀ A : Fin 20 → Bool, Cyclic5APFree 20 A → cardBool 20 A ≤ 16) := by
  refine ⟨cyclic5_20_lower, ?_⟩
  intro A hfree
  by_cases h : cardBool 20 A ≤ 16
  · exact h
  · exfalso
    have hc : 17 ≤ cardBool 20 A := by omega
    exact cyclic5_20_upper A hc hfree
#print axioms cyclic5_20_upper
#print axioms cyclic5_20_lower
#print axioms cyclic5_20_exact

end DotM19
