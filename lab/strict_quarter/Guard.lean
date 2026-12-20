import Std

set_option autoImplicit false
namespace Strict

/-- A sparse prefix starting at a cut, long enough to absorb a gap error. -/
def BadStart (f : Nat → Nat) (N C E a : Nat) : Prop :=
  ∃ b, a < b ∧ b ≤ N ∧ 2 * (f b - f a) ≤ C * (b - a) ∧ 10 * E ≤ C * (b - a)

private theorem least_witness {P : Nat → Prop} (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  obtain ⟨x, hx⟩ := h
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases hy : ∃ y, y < x ∧ P y
    · obtain ⟨y, hlt, hp⟩ := hy
      exact ih y hlt hp
    · refine ⟨x, hx, fun y hp => ?_⟩
      exact Nat.le_of_not_gt (fun hlt => hy ⟨y, hlt, hp⟩)

/-- Start at the first bad cut in the suffix, cover its witnessing interval,
and resume at the right endpoint. The deficit pays the error of the preceding
gap and two fifths of the interval's nominal mass. Only the last gap is unpaid. -/
theorem suffix_cover {f : Nat → Nat} {N C E : Nat}
    (hu : ∀ a b, a ≤ b → b ≤ N → f b ≤ f a + C * (b - a) + E)
    (a : Nat) (ha : a ≤ N) :
    ∃ xs : List Nat, 5 * f N + 2 * (C * xs.length) ≤ 5 * (f a + C * (N - a) + E) ∧
      ∀ x, a ≤ x → BadStart f N C E x → x ∈ xs := by
  generalize hd : N - a = d
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih =>
    rw [← hd]
    by_cases h : ∃ x, a ≤ x ∧ BadStart f N C E x
    · obtain ⟨c, ⟨hac, b, hcb, hbn, hs, hl⟩, hmin⟩ := least_witness h
      obtain ⟨ys, hys, hcover⟩ := ih (N - b) (by omega) b hbn rfl
      refine ⟨List.range' c (b - c) ++ ys, ?_, ?_⟩
      · have gap := hu a c hac (by omega)
        have total : C * (N - a) = C * (N - b) + C * (b - c) + C * (c - a) := by
          rw [← Nat.mul_add, ← Nat.mul_add, show N - b + (b - c) + (c - a) = N - a by omega]
        rw [List.length_append, List.length_range', Nat.mul_add]
        omega
      · intro x hax hx
        apply List.mem_append.mpr
        by_cases hbx : b ≤ x
        · exact .inr (hcover x hbx hx)
        · have hcx := hmin x ⟨hax, hx⟩
          exact .inl (List.mem_range'.mpr ⟨x - c, by omega, by omega⟩)
    · refine ⟨[], ?_, fun x hax hx => (h ⟨x, hax, hx⟩).elim⟩
      simpa using Nat.mul_le_mul_left 5 (hu a N ha (Nat.le_refl N))

/-- A small global deficit and a uniform upper bound on all increments
leave few cuts with a sparse prefix at any admissible length. -/
theorem cover_bad {f : Nat → Nat} {N C E m : Nat}
    (hC : 0 < C) (h0 : f 0 = 0)
    (hu : ∀ a b, a ≤ b → b ≤ N → f b ≤ f a + C * (b - a) + E)
    (hE : 1000 * E ≤ C * m) (hN : 1000 * (C * N) ≤ 1000 * f N + C * m) :
    ∃ xs : List Nat, xs.length ≤ m / 10 ∧ ∀ a, BadStart f N C E a → a ∈ xs := by
  obtain ⟨xs, hxs, hcover⟩ := suffix_cover hu 0 (Nat.zero_le N)
  refine ⟨xs, ?_, fun a => hcover a (Nat.zero_le a)⟩
  rw [h0, Nat.sub_zero] at hxs
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
  apply Nat.le_of_mul_le_mul_left _ hC
  rw [← Nat.mul_assoc]
  omega

/-- One residue class of cuts simultaneously avoids sparse forward prefixes
and sparse backward prefixes, measured from the opposite endpoint. -/
theorem clean_shift {f g : Nat → Nat} {N C E m : Nat}
    (hm : 0 < m) (hC : 0 < C) (hE : 1000 * E ≤ C * m)
    (hf0 : f 0 = 0)
    (hfu : ∀ a b, a ≤ b → b ≤ N → f b ≤ f a + C * (b - a) + E)
    (hfN : 1000 * (C * N) ≤ 1000 * f N + C * m)
    (hg0 : g 0 = 0)
    (hgu : ∀ a b, a ≤ b → b ≤ N → g b ≤ g a + C * (b - a) + E)
    (hgN : 1000 * (C * N) ≤ 1000 * g N + C * m) :
    ∃ v, v < m ∧ (∀ a, a % m = v → ¬ BadStart f N C E a) ∧
      (∀ a, (N - a) % m = v → ¬ BadStart g N C E a) := by
  obtain ⟨xs, hxs, hxf⟩ := cover_bad hC hf0 hfu hE hfN
  obtain ⟨ys, hys, hyg⟩ := cover_bad hC hg0 hgu hE hgN
  let excluded := xs.map (fun a => a % m) ++ ys.map (fun a => (N - a) % m)
  have short : excluded.length < m := by
    simp only [excluded, List.length_append, List.length_map]
    omega
  have gap : ∃ v, v < m ∧ v ∉ excluded := by
    apply Classical.byContradiction
    intro h
    have sub : List.range m ⊆ excluded := by
      intro v hv
      exact Classical.byContradiction (fun he => h ⟨v, List.mem_range.mp hv, he⟩)
    have := List.nodup_range.length_le_of_subset sub
    rw [List.length_range] at this
    omega
  obtain ⟨v, hv, he⟩ := gap
  refine ⟨v, hv, ?_, ?_⟩
  · intro a ha bad
    exact he (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a, hxf a bad, ha⟩)))
  · intro a ha bad
    exact he (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a, hyg a bad, ha⟩)))

end Strict
