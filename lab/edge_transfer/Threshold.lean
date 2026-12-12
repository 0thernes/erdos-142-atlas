import Context
import Interp
import TwoSquares
import Compose
import RankBound

/-!
The sharp SOS degree for all edge localizers of a fixed test degree.
The slack takes consecutive integer values. The upper bound uses the
equispaced interpolation of Fawzi, Saunderson and Parrilo. The converse
uses an isolated edge with a free context.
-/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

def Transfer (ok : Site → Prop) (E : Site) (t r : ℕ) : Prop :=
  ∀ f : Fn, Deg t f → SOS ok r (fun S => slack E S * (f S)^2)

theorem slack_range {E S : Site} (h : ¬ E ⊆ S) :
    ∃ i : ℕ, i < E.card ∧ slack E S = (i : ℝ) := by
  let A := E.filter (fun x => x ∈ S)
  have sub : A ⊂ E := by
    refine ⟨Finset.filter_subset _ _, fun q => h ?_⟩
    intro x hx
    exact (Finset.mem_filter.mp (q hx)).2
  have lt := Finset.card_lt_card sub
  have count : ∑ i ∈ E, bit i S = (A.card : ℝ) := by
    unfold bit A
    rw [← Finset.sum_filter]
    simp
  refine ⟨E.card - 1 - A.card, by omega, ?_⟩
  rw [slack, count, Nat.cast_sub (show A.card ≤ E.card - 1 by omega),
    Nat.cast_sub (show 1 ≤ E.card by omega), Nat.cast_one]

theorem transfer_upper {ok : Site → Prop} {E : Site} (t : ℕ)
    (hk : 3 ≤ E.card) (avoid : ∀ S, ok S → ¬ E ⊆ S) :
    Transfer ok E t (t + (E.card+1)/2) := by
  obtain ⟨p, pd, pos, val⟩ := interpolate _ hk
  obtain ⟨a, b, da, db, pab⟩ := two_squares p pos _ pd
  intro f hf
  let u : Fn := fun S => f S * a.eval (slack E S)
  let v : Fn := fun S => f S * b.eval (slack E S)
  refine ⟨2, fun j => if j = 0 then u else v, ?_, ?_⟩
  · intro j _
    dsimp only
    split
    · exact hf.mul (eval_deg da (slack_deg E))
    · exact hf.mul (eval_deg db (slack_deg E))
  · intro S hs
    obtain ⟨i, hi, eq⟩ := slack_range (avoid S hs)
    have hv : a.eval (slack E S)^2 + b.eval (slack E S)^2 = slack E S := by
      rw [eq, ← Polynomial.eval_pow, ← Polynomial.eval_pow, ← Polynomial.eval_add,
        ← pab, val i hi]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ite_true,
      Nat.succ_ne_zero, ite_false, u, v]
    calc
      _ = (a.eval (slack E S)^2 + b.eval (slack E S)^2) * f S ^ 2 := by ring
      _ = _ := by rw [hv]

theorem transfer_rank {V E : Site} {b : ℕ} {ok : Site → Prop} (t : ℕ)
    (size : ∀ S, ok S → S ⊆ V ∧ S.card ≤ b)
    (avoid : ∀ S, ok S → ¬ E ⊆ S) : Transfer ok E t b := by
  intro f _
  apply rank_bound size
  intro S hs
  obtain ⟨i, _, eq⟩ := slack_range (avoid S hs)
  exact mul_nonneg (eq.symm ▸ Nat.cast_nonneg i) (sq_nonneg _)

theorem Transfer.mono {ok : Site → Prop} {E : Site} {t r s : ℕ}
    (h : Transfer ok E t r) (le : r ≤ s) : Transfer ok E t s := by
  intro f hf
  obtain ⟨m, g, d, e⟩ := h f hf
  exact ⟨m, g, fun j hj => (d j hj).mono le, e⟩

theorem isolated_iff {ok : Site → Prop} {E Y : Site}
    (hk : 3 ≤ E.card) (avoid : ∀ S, ok S → ¬ E ⊆ S)
    (dis : Disjoint E Y)
    (iso : ∀ S : Site, S ⊂ E → ∀ T : Site, T ⊆ Y → ok (S ∪ T)) (t r : ℕ)
    (ht : t ≤ Y.card) :
    Transfer ok E t r ↔ t + (E.card+1)/2 ≤ r := by
  constructor
  · intro h
    by_contra! small
    obtain ⟨Z, sub, card⟩ := Finset.exists_subset_card_eq ht
    have h' := h.mono (show r ≤ t + (E.card+1)/2 - 1 by omega)
    have d := gate_deg Z
    rw [card] at d
    exact obstruction (Disjoint.mono_right sub dis)
      (fun S u T v => iso S u T (v.trans sub))
      (r := t + (E.card+1)/2 - 1) (by omega) (by omega) (h' _ d)
  · exact (transfer_upper t hk avoid).mono

def Allowed (k n : ℕ) (S : Site) : Prop := S ⊆ Finset.range n ∧ Free k S

theorem restricted {k n : ℕ} {E Y : Site}
    (inside : E ∪ Y ⊆ Finset.range n) (dis : Disjoint E Y)
    (exactly : ∀ S : Site, S ⊆ E ∪ Y → (Free k S ↔ ¬ E ⊆ S)) :
    ∀ S : Site, S ⊂ E → ∀ T : Site, T ⊆ Y → Allowed k n (S ∪ T) := by
  intro S hs T ht
  have inc := Finset.union_subset_union hs.1 ht
  refine ⟨inc.trans inside, (exactly _ inc).mpr ?_⟩
  intro bad
  apply hs.2
  intro x hx
  exact (Finset.mem_union.mp (bad hx)).resolve_right
    (fun h => Finset.disjoint_left.mp dis hx (ht h))

theorem interval_iff (k t h n r : ℕ) (hk : 3 ≤ k) (ht : t ≤ 2^h)
    (hn : contextLength k h ≤ n) :
    Transfer (Allowed k n) (Finset.range k) t r ↔ t + (k+1)/2 ≤ r := by
  obtain ⟨Y, card, dis, sub, iso⟩ := context_bounded k t h hk ht
  have avoid (S : Site) (hs : Allowed k n S) (inc : Finset.range k ⊆ S) : False := by
    apply hs.2 0 1 (by decide)
    intro i hi
    simpa using inc (Finset.mem_range.mpr hi)
  have inside := sub.trans (Finset.range_mono hn)
  simpa using isolated_iff (by simpa using hk) avoid dis
    (restricted inside dis iso) t r card.ge

end
end EdgeTransfer

#print axioms EdgeTransfer.transfer_upper
#print axioms EdgeTransfer.transfer_rank
#print axioms EdgeTransfer.obstruction
#print axioms EdgeTransfer.isolated_iff
#print axioms EdgeTransfer.interval_iff
