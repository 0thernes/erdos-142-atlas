import Gap29
import Transfer
import NeonSpectralSos.Lasserre2Certs29

/-!
Exact integral capacity and strict fractional excess under both level-two
conventions. The upper bound for lists comes from the existing spectral lab.
-/

open NeonSpectralSos Angle16.Transfer Lasserre3CyclicSOS
set_option autoImplicit false
namespace Kernel29

theorem proper : nondegenerate 29 = true := by decide +kernel

theorem mask_upper {D : Int} {μ : Nat → Int} (hm : CyclicLasserrePos 29 2 D μ) :
    10069376639083481111 * sumList (List.range 29) (fun i => μ (1 <<< i)) ≤
      85434934275313406456 * D := by
  have h := lasserre2_cyclic_ub_p29 (transfer (by decide) proper hm)
  rw [objective, Int.toNat_of_nonneg (Int.le_of_lt hm.D_pos)] at h
  exact h

theorem list_lower :
    ∃ ν, FeasibleL2Cyclic 29 10000000 ν ∧ sumObj 29 ν = 84286180 := by
  obtain ⟨μ,hm,he⟩ := lower_bound
  exact ⟨liftMom 29 μ, transfer (by decide) proper hm, (objective _ _).trans he⟩

/-- Each witness beats the exact integral maximum. Both upper bounds are
strictly below the next integer after division by the positive scale. -/
theorem rounding :
    ((∃ A : Fin 29 → Bool, Cyclic3APFree 29 A ∧ cyclicCard 29 A = 8) ∧
     (∀ A : Fin 29 → Bool, Cyclic3APFree 29 A → cyclicCard 29 A ≤ 8)) ∧
    (∃ μ, CyclicLasserrePos 29 2 10000000 μ ∧
      8 * 10000000 < sumList (List.range 29) (fun i => μ (1 <<< i))) ∧
    (∀ D μ, CyclicLasserrePos 29 2 D μ →
      sumList (List.range 29) (fun i => μ (1 <<< i)) < 9 * D) ∧
    (∃ ν, FeasibleL2Cyclic 29 10000000 ν ∧ 8 * 10000000 < sumObj 29 ν) ∧
    (∀ D ν, FeasibleL2Cyclic 29 D ν → sumObj 29 ν < 9 * (D : Int)) := by
  refine ⟨cap3_cyclic_exact_p29, ?_, ?_, ?_, ?_⟩
  · obtain ⟨μ,hm,he⟩ := lower_bound
    exact ⟨μ,hm,by rw [he]; decide⟩
  · intro D μ hm
    have := mask_upper hm
    have := hm.D_pos
    omega
  · obtain ⟨ν,hm,he⟩ := list_lower
    exact ⟨ν,hm,by rw [he]; decide⟩
  · intro D ν hm
    have := lasserre2_cyclic_ub_p29 hm
    have := hm.D_pos
    omega

end Kernel29

#print axioms Kernel29.list_lower
#print axioms Kernel29.mask_upper
#print axioms Kernel29.rounding
