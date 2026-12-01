import CutoffDensity

/-! Semantics of the four-term bounded-step check used by the gap-compressed
prefix verifier. Ages increase from the latest site towards the beginning. -/
namespace GapHistory

/-- Age zero is the last site of the finite word. An out-of-range age is empty. -/
def history (w : List Bool) (age : Nat) : Prop :=
  ∃ i, i + age + 1 = w.length ∧ w[i]? = some true

def avoidsFour (D : Nat) (H : Nat → Prop) : Prop :=
  ∀ a d, 0 < d → d ≤ D → ¬ (H a ∧ H (a+d) ∧ H (a+2*d) ∧ H (a+3*d))

/-- Reading a finite word backwards preserves its bounded four-term progressions. -/
theorem history_iff {D : Nat} {w : List Bool} :
    avoidsFour D (history w) ↔ CutoffDensity.Admissible 4 D w := by
  constructor
  · intro avoid x d pos bound all
    have t0 := all (0 : Fin 4)
    have t1 := all (1 : Fin 4)
    have t2 := all (2 : Fin 4)
    have t3 := all (3 : Fin 4)
    change w[x+0*d]? = some true at t0
    change w[x+1*d]? = some true at t1
    change w[x+2*d]? = some true at t2
    change w[x+3*d]? = some true at t3
    have hx := (List.getElem?_eq_some_iff.mp t3).1
    exact avoid (w.length - (x+3*d+1)) d pos bound
      ⟨⟨_, by omega, t3⟩, ⟨_, by omega, t2⟩, ⟨_, by omega, t1⟩, ⟨_, by omega, t0⟩⟩
  · rintro legal a d pos bound ⟨⟨i, hi, ti⟩, ⟨j, hj, tj⟩, ⟨k, hk, tk⟩, ⟨l, hl, tl⟩⟩
    apply legal l d pos bound
    intro m
    have hm := m.isLt
    rcases (show m.val = 0 ∨ m.val = 1 ∨ m.val = 2 ∨ m.val = 3 by omega) with h|h|h|h
    · simpa [h] using tl
    · rwa [h, show l+1*d = k by omega]
    · rwa [h, show l+2*d = j by omega]
    · rwa [h, show l+3*d = i by omega]

/-- Append an occupied site at distance g. The g-1 intervening sites are empty. -/
def advance (g : Nat) (H : Nat → Prop) (a : Nat) : Prop :=
  a = 0 ∨ (g ≤ a ∧ H (a-g))

/-- All predecessors of a new four-term progression must lie in the old history. -/
def permits (D g : Nat) (H : Nat → Prop) : Prop :=
  ∀ d, g ≤ d → d ≤ D → ¬ (H (d-g) ∧ H (2*d-g) ∧ H (3*d-g))

/-- Reindexing by the youngest predecessor a=d-g gives the three offsets
used by the native set-bit scan. Empty candidates include all gaps greater than D. -/
theorem permits_candidates {D g : Nat} {H : Nat → Prop} :
    permits D g H ↔ ∀ a, a+g ≤ D → ¬ (H a ∧ H (2*a+g) ∧ H (3*a+2*g)) := by
  constructor
  · intro ok a bound
    have h := ok (a+g) (by omega) bound
    simpa only [Nat.add_sub_cancel, show 2*(a+g)-g = 2*a+g by omega,
      show 3*(a+g)-g = 3*a+2*g by omega] using h
  · intro ok d lower upper
    have h := ok (d-g) (by omega)
    simpa only [show 2*(d-g)+g = 2*d-g by omega,
      show 3*(d-g)+2*g = 3*d-g by omega] using h

theorem advance_iff {D g : Nat} {H : Nat → Prop} (positive : 0 < g) :
    avoidsFour D (advance g H) ↔ avoidsFour D H ∧ permits D g H := by
  constructor
  · intro avoid
    constructor
    · rintro a d pos bound ⟨ha, hb, hc, he⟩
      apply avoid (a+g) d pos bound
      refine ⟨Or.inr ⟨by omega, ?_⟩, Or.inr ⟨by omega, ?_⟩,
        Or.inr ⟨by omega, ?_⟩, Or.inr ⟨by omega, ?_⟩⟩
      · rwa [Nat.add_sub_cancel]
      · rwa [show a+g+d-g = a+d by omega]
      · rwa [show a+g+2*d-g = a+2*d by omega]
      · rwa [show a+g+3*d-g = a+3*d by omega]
    · rintro d first bound ⟨hb,hc,he⟩
      apply avoid 0 d (by omega) bound
      simp only [Nat.zero_add]
      exact ⟨Or.inl rfl, Or.inr ⟨first, hb⟩, Or.inr ⟨by omega,hc⟩, Or.inr ⟨by omega,he⟩⟩
  · rintro ⟨avoid,ok⟩ a d pos bound ⟨ha,hb,hc,he⟩
    obtain ⟨gb,hb⟩ := hb.resolve_left (by omega)
    obtain ⟨gc,hc⟩ := hc.resolve_left (by omega)
    obtain ⟨ge,he⟩ := he.resolve_left (by omega)
    rcases ha with rfl | ⟨ga, ha⟩
    · simp only [Nat.zero_add] at gb hb hc he
      exact ok d gb bound ⟨hb,hc,he⟩
    · apply avoid (a-g) d pos bound
      refine ⟨ha, ?_, ?_, ?_⟩
      · rwa [show a-g+d = a+d-g by omega]
      · rwa [show a-g+2*d = a+2*d-g by omega]
      · rwa [show a-g+3*d = a+3*d-g by omega]

/-- Append g-1 empty sites followed by one occupied site, for a positive gap. -/
def appendGap (w : List Bool) (g : Nat) : List Bool :=
  w ++ (List.replicate (g-1) false ++ [true])

private theorem occupied_appendGap {w : List Bool} {g i : Nat} (hg : 0 < g) :
    (appendGap w g)[i]? = some true ↔ w[i]? = some true ∨ i + 1 = w.length + g := by
  unfold appendGap
  by_cases before : i < w.length
  · rw [List.getElem?_append_left before]
    have ne : i + 1 ≠ w.length + g := by omega
    simp [ne]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : w.length ≤ i)]
    by_cases interior : i-w.length < (List.replicate (g-1) false).length
    · rw [List.getElem?_append_left interior, List.getElem?_replicate_of_lt (by simpa using interior)]
      simp only [List.length_replicate] at interior
      simp [show i+1 ≠ w.length+g by omega]
    · rw [List.getElem?_append_right (by omega)]
      simp only [List.length_replicate] at *
      by_cases last : i+1 = w.length+g
      · simp [last, show i-w.length-(g-1) = 0 by omega]
      · rw [List.getElem?_eq_none (by simp; omega)]
        simp [last]

/-- The semantic update agrees at every age with the history of the extended word. -/
theorem history_appendGap {w : List Bool} {g a : Nat} (hg : 0 < g) :
    history (appendGap w g) a ↔ advance g (history w) a := by
  have len : (appendGap w g).length = w.length + g := by
    simp [appendGap]; omega
  constructor
  · rintro ⟨i,coord,occupied⟩
    rw [len] at coord
    rcases (occupied_appendGap hg).mp occupied with old | last
    · have hi := (List.getElem?_eq_some_iff.mp old).1
      exact Or.inr ⟨by omega, i, by omega, old⟩
    · exact Or.inl (by omega)
  · rintro (rfl | ⟨past,i,coord,occupied⟩)
    · exact ⟨w.length+g-1, by omega, (occupied_appendGap hg).mpr (Or.inr (by omega))⟩
    · exact ⟨i, by omega, (occupied_appendGap hg).mpr (Or.inl occupied)⟩

/-- Complete extension criterion for the atlas's existing finite-word definition. -/
theorem admissible_appendGap {D g : Nat} {w : List Bool} (hg : 0 < g) :
    CutoffDensity.Admissible 4 D (appendGap w g) ↔
      CutoffDensity.Admissible 4 D w ∧ permits D g (history w) := by
  have eq : history (appendGap w g) = advance g (history w) :=
    funext fun _ => propext (history_appendGap hg)
  rw [← history_iff, eq, advance_iff hg, history_iff]

/-- For positive gaps every queried old age is strictly below 3D. -/
theorem permits_congr {D g : Nat} {H J : Nat → Prop} (positive : 0 < g)
    (agree : ∀ a, a < 3*D → (H a ↔ J a)) : permits D g H ↔ permits D g J := by
  unfold permits
  constructor <;> intro ok d first bound
  · rw [← agree _ (by omega), ← agree _ (by omega), ← agree _ (by omega)]
    exact ok d first bound
  · rw [agree _ (by omega), agree _ (by omega), agree _ (by omega)]
    exact ok d first bound

/-- Restrict a history to depth many ages starting at zero. -/
def trim (depth : Nat) (H : Nat → Prop) (a : Nat) : Prop := a < depth ∧ H a

/-- Shifting a retained history and inserting the new one rebuilds the full
successor on every retained age, including when the gap exceeds the depth. -/
theorem successor_trim (depth g : Nat) (H : Nat → Prop) :
    trim depth (advance g (trim depth H)) = trim depth (advance g H) := by
  funext a
  apply propext
  unfold trim advance
  constructor
  · rintro ⟨small, latest | ⟨past,_,old⟩⟩
    · exact ⟨small,Or.inl latest⟩
    · exact ⟨small,Or.inr ⟨past,old⟩⟩
  · rintro ⟨small, latest | ⟨past,old⟩⟩
    · exact ⟨small,Or.inl latest⟩
    · exact ⟨small,Or.inr ⟨past,by omega,old⟩⟩

private theorem realize (n : Nat) (H : Nat → Prop) (bounded : ∀ a, H a → a < n) :
    ∃ w : List Bool, w.length = n ∧ history w = H := by
  classical
  let w := (List.range n).map fun i => decide (H (n-1-i))
  have len : w.length = n := by simp [w]
  refine ⟨w,len,funext fun a => propext ?_⟩
  constructor
  · rintro ⟨i,coord,occupied⟩
    rw [len] at coord
    have hi : i < n := by omega
    simpa [w, hi, show n-1-i = a by omega] using occupied
  · intro ha
    have small := bounded a ha
    refine ⟨n-1-a,by omega,?_⟩
    simp [w, show n-1-a < n by omega, show n-1-(n-1-a) = a by omega, ha]

/-- Sharpness for every positive D. Two legal histories ending in an occupied site
agree at ages below 3D-1, yet require opposite decisions for gap one. -/
theorem one_less_age_insufficient {D : Nat} (large : 0 < D) :
    ∃ u v : List Bool, u.length = 3*D ∧ v.length = 3*D ∧ history u 0 ∧ history v 0 ∧
      CutoffDensity.Admissible 4 D u ∧ CutoffDensity.Admissible 4 D v ∧
      (∀ a, a < 3*D-1 → (history u a ↔ history v a)) ∧
      ¬ CutoffDensity.Admissible 4 D (appendGap u 1) ∧
      CutoffDensity.Admissible 4 D (appendGap v 1) := by
  let J := fun a : Nat => a = 0 ∨ a+1 = D ∨ a+1 = 2*D
  let H := fun a : Nat => J a ∨ a+1 = 3*D
  have legal : avoidsFour D H := by
    rintro a d pos bound ⟨ha,hb,hc,he⟩
    dsimp [H,J] at ha hb hc he
    omega
  have legalJ : avoidsFour D J := by
    rintro a d pos bound ⟨ha,hb,hc,he⟩
    exact legal a d pos bound ⟨Or.inl ha, Or.inl hb, Or.inl hc, Or.inl he⟩
  obtain ⟨u,ulen,hu⟩ := realize (3*D) H (by intro a ha; dsimp [H,J] at ha; omega)
  obtain ⟨v,vlen,hv⟩ := realize (3*D) J (by intro a ha; dsimp [J] at ha; omega)
  refine ⟨u,v,ulen,vlen,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hu]; exact Or.inl (Or.inl rfl)
  · rw [hv]; exact Or.inl rfl
  · rwa [← history_iff, hu]
  · rwa [← history_iff,hv]
  · intro a small
    rw [hu,hv]
    dsimp [H,J]
    omega
  · rw [admissible_appendGap (by decide),hu]
    rintro ⟨_,ok⟩
    apply ok D (by omega) (by omega)
    exact ⟨Or.inl (Or.inr (Or.inl (by omega))), Or.inl (Or.inr (Or.inr (by omega))),
      Or.inr (by omega)⟩
  · rw [admissible_appendGap (by decide), ← history_iff,hv]
    refine ⟨legalJ, ?_⟩
    rintro d first bound ⟨hb,hc,he⟩
    dsimp [J] at hb hc he
    omega

#print axioms permits_candidates
#print axioms successor_trim
#print axioms one_less_age_insufficient
#print axioms history_iff
#print axioms advance_iff
#print axioms admissible_appendGap
#print axioms history_appendGap
#print axioms permits_congr
end GapHistory
