import Gap23
import Transfer
import NeonSpectralSos.Lasserre2Certs23

/-!
Exact integral capacity and strict fractional excess under both level-two
conventions. The upper bound for lists comes from the existing spectral lab.
-/

open NeonSpectralSos Angle16.Transfer Lasserre3CyclicSOS
set_option autoImplicit false
namespace Kernel23

theorem proper : nondegenerate 23 = true := by decide +kernel

theorem mask_upper {D : Int} {μ : Nat → Int} (hm : CyclicLasserrePos 23 2 D μ) :
    71876108455047545920 * sumList (List.range 23) (fun i => μ (1 <<< i)) ≤
      498175377345428762389 * D := by
  have h := lasserre2_cyclic_ub_p23 (transfer (by decide) proper hm)
  rw [objective, Int.toNat_of_nonneg (Int.le_of_lt hm.D_pos)] at h
  exact h

theorem list_lower :
    ∃ ν, FeasibleL2Cyclic 23 10000000 ν ∧ sumObj 23 ν = 69208495 := by
  obtain ⟨μ,hm,he⟩ := lower_bound
  exact ⟨liftMom 23 μ, transfer (by decide) proper hm, (objective _ _).trans he⟩

/-- Each witness beats the exact integral maximum. Both upper bounds are
strictly below the next integer after division by the positive scale. -/
theorem rounding :
    ((∃ A : Fin 23 → Bool, Cyclic3APFree 23 A ∧ cyclicCard 23 A = 6) ∧
     (∀ A : Fin 23 → Bool, Cyclic3APFree 23 A → cyclicCard 23 A ≤ 6)) ∧
    (∃ μ, CyclicLasserrePos 23 2 10000000 μ ∧
      6 * 10000000 < sumList (List.range 23) (fun i => μ (1 <<< i))) ∧
    (∀ D μ, CyclicLasserrePos 23 2 D μ →
      sumList (List.range 23) (fun i => μ (1 <<< i)) < 7 * D) ∧
    (∃ ν, FeasibleL2Cyclic 23 10000000 ν ∧ 6 * 10000000 < sumObj 23 ν) ∧
    (∀ D ν, FeasibleL2Cyclic 23 D ν → sumObj 23 ν < 7 * (D : Int)) := by
  refine ⟨cap3_cyclic_exact_p23, ?_, ?_, ?_, ?_⟩
  · obtain ⟨μ,hm,he⟩ := lower_bound
    exact ⟨μ,hm,by rw [he]; decide⟩
  · intro D μ hm
    have := mask_upper hm
    have := hm.D_pos
    omega
  · obtain ⟨ν,hm,he⟩ := list_lower
    exact ⟨ν,hm,by rw [he]; decide⟩
  · intro D ν hm
    have := lasserre2_cyclic_ub_p23 hm
    have := hm.D_pos
    omega

end Kernel23

#print axioms Kernel23.list_lower
#print axioms Kernel23.mask_upper
#print axioms Kernel23.rounding
