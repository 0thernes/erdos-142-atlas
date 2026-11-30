import Std

namespace Cutoff28

/-- Every nonempty prefix, including the word itself, has positive integer score. -/
def Strict {α : Type} (score : List α → Int) (word : List α) : Prop :=
  ∀ (p q : List α), word = p ++ q → p ≠ [] → 0 < score p

/-- Delete a prefix of nonpositive score. The proper suffix remains admissible and
has a score at least as large. Strong induction reduces the upper bound to the
strictly-positive-prefix sublanguage. -/
theorem strictBound_to_all {α : Type} (legal : List α → Prop) (score : List α → Int)
    (C : Int) (addScore : ∀ p q, score (p ++ q) = score p + score q)
    (suffixClosed : ∀ p q, legal (p ++ q) → legal q)
    (strictBound : ∀ w, legal w → Strict score w → score w ≤ C) :
    ∀ w, legal w → score w ≤ C := by
  have main : ∀ n (w : List α), w.length = n → legal w → score w ≤ C := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hn hw
      apply Classical.byContradiction
      intro over
      apply over
      apply strictBound w hw
      intro p q split nonempty
      apply Classical.byContradiction
      intro nonpositive
      have plen := List.length_pos_iff.mpr nonempty
      have lengths : p.length + q.length = n := by simpa [split] using hn
      have smaller : q.length < n := by omega
      have hlegal : legal (p ++ q) := split ▸ hw
      have qbound := ih q.length smaller q rfl (suffixClosed p q hlegal)
      have add : score w = score p + score q := split ▸ addScore p q
      omega
  exact fun w hw => main w.length w rfl hw

/-- Positive spacing places a forbidden arithmetic progression in an ordinary
finite word. Out-of-range sites are absent. -/
def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (w[i]? = some true ∧ w[i+d]? = some true ∧ w[i+2*d]? = some true)

theorem legal_suffix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D q := by
  intro i d hd hD hits
  apply h (p.length + i) d hd hD
  have atTail (j : Nat) : (p ++ q)[p.length + j]? = q[j]? := by
    rw [List.getElem?_append_right (by omega)]
    have : p.length + j - p.length = j := by omega
    rw [this]
  simpa only [Nat.add_assoc, atTail] using hits

def score (w : List Bool) : Int := 29 * (w.count true : Int) - 8 * (w.length : Int)

theorem score_append (p q : List Bool) : score (p ++ q) = score p + score q := by
  simp only [score, List.count_append, List.length_append, Int.natCast_add]
  omega

/-- Conditional on the finite enumeration, every cutoff-28 word satisfies the
uniform interval inequality, including translates and contiguous subwords. -/
theorem cutoff28_interval
    (enumeration : ∀ w, Legal 28 w → Strict score w → score w ≤ 136)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136 := by
  have bound := strictBound_to_all (Legal 28) score 136 score_append
    (legal_suffix 28) enumeration w admissible
  unfold score at bound
  omega

#print axioms strictBound_to_all
#print axioms legal_suffix
#print axioms score_append
#print axioms cutoff28_interval

theorem strict_prefix {α : Type} {f : List α → Int} {p q : List α}
    (hs : Strict f (p ++ q)) : Strict f p := by
  intro a b split ne
  apply hs a (b ++ q) _ ne
  rw [split, List.append_assoc]

theorem legal_prefix (D : Nat) (p q : List Bool) (h : Legal D (p ++ q)) : Legal D p := by
  intro i d hd hD hits
  apply h i d hd hD
  have transport (j : Nat) (hj : p[j]? = some true) :
      (p ++ q)[j]? = some true := by
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hj
    simpa only [List.getElem?_append_left hlt] using hj
  exact ⟨transport _ hits.1, transport _ hits.2.1, transport _ hits.2.2⟩

/-- The two finite obligations held by the certificate suffice even for words
of arbitrarily large length. A longer strict word would have a strict legal
69-prefix. -/
theorem cutoff28_interval_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 w) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) + 136 := by
  apply cutoff28_interval _ w admissible
  intro u hu hs
  by_cases short : u.length < 69
  · exact upTo68 u short hu hs
  · have split := List.take_append_drop 69 u
    have st : Strict score (u.take 69 ++ u.drop 69) := split.symm ▸ hs
    have lg : Legal 28 (u.take 69 ++ u.drop 69) := split.symm ▸ hu
    have len : (u.take 69).length = 69 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    exact False.elim (empty69 _ len (legal_prefix 28 _ _ lg) (strict_prefix st))

#print axioms cutoff28_interval_from_finite

def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => w ++ copies w n

theorem score_copies (w : List Bool) (n : Nat) :
    score (copies w n) = (n : Int) * score w := by
  induction n with
  | zero => simp [copies, score]
  | succ n ih =>
    rw [copies, score_append, ih, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

/-- For every single period word, 137 legal repetitions already force its mean
density to be at most 2/7, provided the finite certificate obligations hold. -/
theorem periodic_upper_from_finite
    (upTo68 : ∀ w, w.length < 69 → Legal 28 w → Strict score w → score w ≤ 136)
    (empty69 : ∀ w, w.length = 69 → Legal 28 w → ¬ Strict score w)
    (w : List Bool) (admissible : Legal 28 (copies w 137)) :
    29 * (w.count true : Int) ≤ 8 * (w.length : Int) := by
  have bound := cutoff28_interval_from_finite upTo68 empty69 (copies w 137) admissible
  have scoreBound : score (copies w 137) ≤ 136 := by unfold score; omega
  rw [score_copies] at scoreBound
  unfold score at scoreBound
  omega

#print axioms periodic_upper_from_finite
end Cutoff28
