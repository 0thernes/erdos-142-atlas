import Separation

/-! Exact order of positivity for a single fixed normalized functional. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section

/-- A functional respecting all admissible identities cannot separate a localizer
if it is positive on every square in a certificate. -/
theorem Separator.rejects {ok : Site → Prop} {E Y : Site} {d r : ℕ} {L : Fn → ℝ}
    (hs : Separator ok E Y d L)
    (cert : SOS ok r (fun S => slack E S * (gate Y S)^2)) :
    ¬ ∀ g : Fn, Deg r g → 0 ≤ L (fun S => (g S)^2) := by
  intro pos
  obtain ⟨m, g, deg, eq⟩ := cert
  let q : ℕ → Fn := fun j S => (g j S)^2
  have claim (n : ℕ) (hn : n ≤ m) : 0 ≤ L (fun S => ∑ j ∈ Finset.range n, q j S) := by
    induction n with
    | zero =>
      apply le_of_eq
      exact (hs.null _ (by simp)).symm
    | succ n ih =>
      simp_rw [Finset.sum_range_succ]
      have step := hs.linear 1 (fun S => ∑ j ∈ Finset.range n, q j S) (q n)
      simp only [one_mul] at step
      rw [step]
      exact add_nonneg (ih (by omega)) (pos _ (deg n (Finset.mem_range.mpr hn)))
  let loc : Fn := fun S => slack E S * (gate Y S)^2
  let sumQ : Fn := fun S => ∑ j ∈ Finset.range m, q j S
  have hz : L (fun S => (-1)*sumQ S + loc S) = 0 := by
    apply hs.null
    intro S hS
    change -1 * (∑ j ∈ Finset.range m, (g j S)^2) + slack E S * (gate Y S)^2 = 0
    rw [eq S hS]
    ring
  rw [hs.linear] at hz
  have h₁ : 0 ≤ L sumQ := claim m le_rfl
  have h₂ : L loc < 0 := hs.fails
  linarith only [hz,h₁,h₂]

/-- The same weights work at every lower order and fail at every higher order. -/
theorem interval_exact_order (k t h n : ℕ) (hk : 3 ≤ k) (ht : t ≤ 2^h)
    (hn : contextLength k h ≤ n) :
    ∃ Y : Site, Y.card = t ∧ Disjoint (Finset.range k) Y ∧ Y ⊆ Finset.range n ∧
      Separator (Allowed k n) (Finset.range k) Y (t + (k+1)/2 - 1)
        (normalized (Finset.range k) Y) ∧
      ∀ r : ℕ, (∀ g : Fn, Deg r g →
        0 ≤ normalized (Finset.range k) Y (fun S => (g S)^2)) ↔ r < t + (k+1)/2 := by
  obtain ⟨Y, card, dis, sub, hs⟩ := interval_separator k t h n hk ht hn
  refine ⟨Y, card, dis, sub, hs, fun r => ⟨?_, ?_⟩⟩
  · intro pos
    by_contra! ge
    have tr := (interval_iff k t h n r hk ht hn).mpr ge
    have gd : Deg t (gate Y) := by rw [← card]; exact gate_deg _
    exact hs.rejects (tr _ gd) pos
  · intro lt g dg
    exact hs.psd _ (dg.mono (by omega))

end
end EdgeTransfer

#print axioms EdgeTransfer.Separator.rejects
#print axioms EdgeTransfer.interval_exact_order
