import Std

/-! The free-and-blocked test used by the four-term saturation census.
An edge can be any forbidden pattern. For the census its sites are
a, a+d, a+2d and a+3d inside the chosen interval, with positive d. -/
namespace SaturationCensus

variable {α : Type} (edge : (α → Prop) → Prop)

def Free (s : α → Prop) : Prop :=
  ∀ e, edge e → ¬ (∀ y, e y → s y)

def MaximalFree (s : α → Prop) : Prop :=
  Free edge s ∧ ∀ t, (∀ y, s y → t y) → Free edge t → ∀ y, t y → s y

def Blocked (s : α → Prop) (x : α) : Prop :=
  ∃ e, edge e ∧ e x ∧ ∀ y, e y → y ≠ x → s y

/-- A free set is inclusion-maximal exactly when each unselected site would
complete a forbidden edge. This is a criterion for maximality by inclusion,
regardless of the optimum cardinality. -/
theorem maximal_iff_free_and_blocked (s : α → Prop) :
    MaximalFree edge s ↔ Free edge s ∧ ∀ x, s x ∨ Blocked edge s x := by
  classical
  constructor
  · rintro ⟨hs, maximal⟩
    refine ⟨hs, fun x => ?_⟩
    by_cases picked : s x
    · exact Or.inl picked
    · right
      apply Classical.byContradiction
      intro unblocked
      have safe : Free edge (fun y => s y ∨ y = x) := by
        intro e he covered
        have inside : e x := by
          apply Classical.byContradiction
          intro outside
          apply hs e he
          intro y hy
          exact (covered y hy).resolve_right (fun eq => outside (eq ▸ hy))
        exact unblocked ⟨e, he, inside, fun y hy hne => (covered y hy).resolve_right hne⟩
      exact picked (maximal _ (fun _ hy => Or.inl hy) safe x (Or.inr rfl))
  · rintro ⟨hs, covered⟩
    refine ⟨hs, ?_⟩
    intro t inclusion tfree x hx
    rcases covered x with picked | ⟨e, he, _, other⟩
    · exact picked
    · apply False.elim
      apply tfree e he
      intro y hy
      by_cases same : y = x
      · simpa [same] using hx
      · exact inclusion y (other y hy same)

#print axioms maximal_iff_free_and_blocked
end SaturationCensus
