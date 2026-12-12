import Obstruction
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

/-- Interpolate prescribed values on the whole truncated Boolean lattice. -/
theorem extend (V : Site) (f : Fn) (b : ℕ) :
    ∃ g : Fn, Deg b g ∧ ∀ S : Site, S ⊆ V → S.card ≤ b → g S = f S := by
  induction b with
  | zero =>
    refine ⟨_, Deg.const 0 (f ∅), ?_⟩
    intro S _ h
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  | succ b ih =>
    obtain ⟨g, d, e⟩ := ih
    let I := V.powersetCard (b+1)
    let F : Site → Fn := fun T S => gate T S * (f T - g T)
    have df : ∀ T ∈ I, Deg (b+1) (F T) := by
      intro T h
      have t := (Finset.mem_powersetCard.mp h).2
      simpa only [t, Nat.add_zero] using (gate_deg T).mul (Deg.const 0 (f T - g T))
    refine ⟨_, (d.mono (Nat.le_succ b)).add (deg_sum I F df), ?_⟩
    intro S hv hb
    have off (T : Site) (ht : T ∈ I) (ne : T ≠ S) : F T S = 0 := by
      have miss : ¬ T ⊆ S := fun x => ne (Finset.eq_of_subset_of_card_le x
        (by rw [(Finset.mem_powersetCard.mp ht).2]; exact hb))
      simp [F, gate, miss]
    by_cases top : S.card = b+1
    · have j : S ∈ I := Finset.mem_powersetCard.mpr ⟨hv, top⟩
      have eq := Finset.sum_eq_single_of_mem S j off
      rw [eq]
      simp [F, gate]
    · have miss : S ∉ I := fun h => top (Finset.mem_powersetCard.mp h).2
      have eq : ∑ T ∈ I, F T S = 0 := Finset.sum_eq_zero
        (fun T ht => off T ht (fun q => miss (q ▸ ht)))
      rw [eq, add_zero, e S hv (by omega)]

/-- At the extremal cardinality, every nonnegative objective is a square. -/
theorem rank_bound {V : Site} {b : ℕ} {ok : Site → Prop} {f : Fn}
    (size : ∀ S, ok S → S ⊆ V ∧ S.card ≤ b) (pos : ∀ S, ok S → 0 ≤ f S) :
    SOS ok b f := by
  obtain ⟨g, d, e⟩ := extend V (fun S => Real.sqrt (f S)) b
  refine ⟨1, fun _ => g, fun _ _ => d, ?_⟩
  intro S h
  simp [e S (size S h).1 (size S h).2, Real.sq_sqrt (pos S h)]

end
end EdgeTransfer

#print axioms EdgeTransfer.rank_bound
