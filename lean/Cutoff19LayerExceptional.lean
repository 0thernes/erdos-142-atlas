import Cutoff19LayerSpecBase

/-! How forbidden steps select the stretched gaps that can survive. -/
namespace Cutoff19Layer

/-- The union of the step spectra before the central exception is removed. -/
def AllSteps (q d : Nat) : Prop :=
  (∃ t : Nat, 0 < t ∧ 2*t ≤ q ∧
    (d+4 = 27*t ∨ d+1 = 27*t ∨ d = 27*t ∨ d = 27*t+1 ∨ d = 27*t+2 ∨ d = 27*t+5)) ∨
  (∃ t : Nat, 0 < t ∧ 2*t+1 ≤ q ∧ d = 27*t+14)

def Clear (S : Nat → Prop) (q : Nat) : Prop := ∀ d, S d → ¬ AllSteps q d

def OnlyCenter (S : Nat → Prop) (q : Nat) : Prop :=
  ∃ t, 0 < t ∧ q = 2*t+1 ∧ S (27*t+14) ∧
    ∀ d, S d → AllSteps q d → d = 27*t+14

theorem only_not_clear {S : Nat → Prop} {q : Nat} (h : OnlyCenter S q) : ¬ Clear S q := by
  obtain ⟨t, ht, rfl, hs, _⟩ := h
  exact fun clear => clear _ hs (.inr ⟨t, ht, Nat.le_refl _, rfl⟩)

private theorem included {q i d : Nat} (h : Spec q i d) : AllSteps q d := by
  rcases h with shared | ⟨t, ht, fits, _, step⟩
  · exact .inl shared
  · exact .inr ⟨t, ht, fits, step⟩

private theorem missing {q i d : Nat} (h : AllSteps q d) (absent : 0 < d → ¬ Spec q i d) :
    0 < i ∧ q = 2*i+1 ∧ d = 27*i+14 := by
  rcases h with ⟨t, ht, fits, step⟩ | ⟨t, ht, fits, step⟩
  · exact (absent (by omega) (.inl ⟨t, ht, fits, step⟩)).elim
  · have no : ¬ (q ≠ 2*t+1 ∨ i ≠ t) :=
      fun neq => absent (by omega) (.inr ⟨t, ht, fits, neq, step⟩)
    omega

/-- A forbidden step in the union of spectra can spare just one gap.
This happens exactly for the middle gap at odd q and the unique step 27i+14. -/
theorem exceptional (S : Nat → Prop) (q i : Nat) :
    (∀ d, 0 < d → S d → ¬ Spec q i d) ↔ Clear S q ∨ (OnlyCenter S q ∧ q = 2*i+1) := by
  constructor
  · intro legal
    by_cases clear : Clear S q
    · exact .inl clear
    have hit : ∃ d, S d ∧ AllSteps q d := by
      apply Classical.byContradiction
      exact fun no => clear (fun d hs h => no ⟨d, hs, h⟩)
    obtain ⟨d, hs, h⟩ := hit
    have gap : ∀ e, S e → AllSteps q e → 0 < i ∧ q = 2*i+1 ∧ e = 27*i+14 :=
      fun e se he => missing he (fun pos => legal e pos se)
    obtain ⟨hi, eq, rfl⟩ := gap d hs h
    exact .inr ⟨⟨i, hi, eq, hs, fun e se he => (gap e se he).2.2⟩, eq⟩
  · rintro (clear | ⟨⟨t, _, qt, _, unique⟩, qi⟩) d _ hs h
    · exact clear d hs (included h)
    · have eq := unique d hs (included h)
      rcases h with ⟨u, _, _, step⟩ | ⟨u, _, _, gap, step⟩ <;> omega

#print axioms exceptional
#print axioms only_not_clear
end Cutoff19Layer
