import StrictPrefix28

/-! Five-term bounded-difference inequalities. The upper theorems assume precisely
identified finite certificate obligations. The period words are checked in Lean. -/
namespace FiveTermCutoffs

/-- Five sites in an ordinary word. An index beyond the right endpoint is absent. -/
def Legal (D : Nat) (w : List Bool) : Prop :=
  ∀ i d : Nat, 0 < d → d ≤ D →
    ¬ (∀ t : Fin 5, w[i + t.val * d]? = some true)

theorem legal_suffix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D q := by
  intro i d hd hD hits
  apply hw (p.length + i) d hd hD
  intro t
  rw [Nat.add_assoc, List.getElem?_append_right (by omega)]
  simpa using hits t

theorem legal_prefix (D : Nat) (p q : List Bool) (hw : Legal D (p ++ q)) : Legal D p := by
  intro i d hd hD hits
  apply hw i d hd hD
  intro t
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp (hits t)
  rw [List.getElem?_append_left hlt]
  exact hits t

def surplus (q p : Nat) (w : List Bool) : Int :=
  (q : Int) * (w.count true : Int) - (p : Int) * (w.length : Int)

theorem surplus_append (q p : Nat) (a b : List Bool) :
    surplus q p (a ++ b) = surplus q p a + surplus q p b := by
  simp only [surplus, List.count_append, List.length_append, Int.natCast_add, Int.mul_add]
  omega

/-- Unpadded last 28 sites; padding these on the left with zeros recovers the
Python bit history. The finite table can use the same label on equivalent histories. -/
def history (w : List Bool) : List Bool := w.drop (w.length - 28)

theorem history_length (w : List Bool) : (history w).length ≤ 28 := by
  simp [history]; omega

theorem history_snoc (w : List Bool) (b : Bool) :
    history (history w ++ [b]) = history (w ++ [b]) := by
  unfold history
  simp only [List.length_append, List.length_singleton, List.length_drop]
  rw [List.drop_append_of_le_length (by simp only [List.length_drop]; omega),
      List.drop_append_of_le_length (by omega), List.drop_drop]
  congr 2 <;> omega

/-- A finite table is represented by labels on histories of length at most 28.
Zero and negative scores need no continuation. An unvisited history may carry
a sufficiently negative label. -/
structure Potential (label : List Bool → Int) : Prop where
  initial : 0 ≤ label []
  bounded : ∀ h : List Bool, h.length ≤ 28 → label h ≤ 96
  step : ∀ (h : List Bool) (b : Bool), h.length ≤ 28 → Legal 7 (h ++ [b]) →
    0 < label h + surplus 25 16 [b] →
    label h + surplus 25 16 [b] ≤ label (history (h ++ [b]))

private theorem strict_le_label (label : List Bool → Int) (cert : Potential label) :
    ∀ w, Legal 7 w → Cutoff28.Strict (surplus 25 16) w →
      surplus 25 16 w ≤ label (history w) := by
  have aux : ∀ r : List Bool, Legal 7 r.reverse → Cutoff28.Strict (surplus 25 16) r.reverse →
      surplus 25 16 r.reverse ≤ label (history r.reverse) := by
    intro r
    induction r with
    | nil => simpa [surplus, history] using fun (_ : Legal 7 [])
          (_ : Cutoff28.Strict (surplus 25 16) []) => cert.initial
    | cons b r ih =>
      rw [List.reverse_cons]
      intro hw hs
      have old := ih (legal_prefix 7 _ _ hw) (Cutoff28.strict_prefix hs)
      have split : r.reverse.take (r.reverse.length - 28) ++ (history r.reverse ++ [b]) =
          r.reverse ++ [b] := by rw [← List.append_assoc]; simp [history]
      have allowed := legal_suffix 7 _ _ (split.symm ▸ hw)
      have pos := hs (r.reverse ++ [b]) [] (by simp) (by simp)
      rw [surplus_append] at pos ⊢
      have step := cert.step _ b (history_length _) allowed (by omega)
      rw [history_snoc] at step
      omega
  intro w
  simpa using aux w.reverse

theorem cutoff7_interval (label : List Bool → Int) (cert : Potential label)
    (D : Nat) (hD : 7 ≤ D) (w : List Bool) (hw : Legal D w) :
    25 * (w.count true : Int) ≤ 16 * (w.length : Int) + 96 := by
  have h7 : Legal 7 w := fun i d hd h => hw i d hd (Nat.le_trans h hD)
  have bound := Cutoff28.strictBound_to_all (Legal 7) (surplus 25 16) 96
    (surplus_append 25 16) (legal_suffix 7)
    (fun u hu hs => Int.le_trans (strict_le_label label cert u hu hs)
      (cert.bounded _ (history_length u))) w h7
  unfold surplus at bound
  omega

theorem cutoff25_interval
    (upTo102 : ∀ u, u.length < 103 → Legal 25 u →
      Cutoff28.Strict (surplus 8 5) u → surplus 8 5 u ≤ 42)
    (empty103 : ∀ u, u.length = 103 → Legal 25 u → ¬ Cutoff28.Strict (surplus 8 5) u)
    (D : Nat) (hD : 25 ≤ D) (w : List Bool) (hw : Legal D w) :
    8 * (w.count true : Int) ≤ 5 * (w.length : Int) + 42 := by
  have h25 : Legal 25 w := fun i d hd h => hw i d hd (Nat.le_trans h hD)
  have strictBound : ∀ u, Legal 25 u → Cutoff28.Strict (surplus 8 5) u → surplus 8 5 u ≤ 42 := by
    intro u hu hs
    by_cases short : u.length < 103
    · exact upTo102 u short hu hs
    · have split := List.take_append_drop 103 u
      have st : Cutoff28.Strict (surplus 8 5) (u.take 103 ++ u.drop 103) := split.symm ▸ hs
      have lg : Legal 25 (u.take 103 ++ u.drop 103) := split.symm ▸ hu
      have len : (u.take 103).length = 103 := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      exact False.elim (empty103 _ len (legal_prefix 25 _ _ lg) (Cutoff28.strict_prefix st))
  have bound := Cutoff28.strictBound_to_all (Legal 25) (surplus 8 5) 42
    (surplus_append 8 5) (legal_suffix 25) strictBound w h25
  unfold surplus at bound
  omega

def word25 : List Bool := "1110110101111011110001001".toList.map (· == '1')
def word27 : List Bool := "011001010111001101100110110".toList.map (· == '1')

def cyclicFree (word : List Bool) (D : Nat) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin D,
    ¬ (∀ t : Fin 5, word[(a.val + t.val * (j.val+1)) % word.length]? = some true)

set_option maxRecDepth 20000 in
theorem word25_certificate :
    word25.length = 25 ∧ word25.count true = 16 ∧ cyclicFree word25 24 := by
  unfold cyclicFree
  decide

set_option maxRecDepth 20000 in
theorem word27_certificate :
    word27.length = 27 ∧ word27.count true = 15 ∧ cyclicFree word27 26 := by
  unfold cyclicFree
  decide

/-- Modular checks exclude a progression anywhere in the infinite repetition. -/
theorem repetition_free (word : List Bool) (nonempty : 0 < word.length) (D : Nat)
    (cert : cyclicFree word D) (i d : Nat) (hd : 0 < d) (leD : d ≤ D) :
    ¬ (∀ t : Fin 5, word[(i + t.val * d) % word.length]? = some true) := by
  intro hits
  apply cert ⟨i % word.length, Nat.mod_lt _ nonempty⟩ ⟨d-1, by omega⟩
  intro t
  have step : d - 1 + 1 = d := by omega
  simpa only [step, Nat.mod_add_mod] using hits t

/-- Any five-term progression that fits in a finite word has origin below its
length and step at most (length - 1)/4. This bounds the kernel's search. -/
def finiteFree (word : List Bool) : Prop :=
  ∀ a : Fin word.length, ∀ j : Fin ((word.length - 1)/4),
    ¬ (∀ t : Fin 5, word[a.val + t.val * (j.val+1)]? = some true)

theorem finiteFree_legal (word : List Bool) (cert : finiteFree word) (D : Nat) :
    Legal D word := by
  intro i d hd _ hits
  have atLast := hits (4 : Fin 5)
  change word[i + 4*d]? = some true at atLast
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp atLast
  apply cert ⟨i, by omega⟩ ⟨d-1, by omega⟩
  intro t
  have step : d - 1 + 1 = d := by omega
  simpa only [step] using hits t

def sharp19 : List Bool := "1111011110111101111".toList.map (· == '1')
def sharp94 : List Bool :=
  ("111101111011110111100000011110111101111011110000001111011110111101111" ++
   "0000001111011110111101111").toList.map (· == '1')

set_option maxRecDepth 20000 in
theorem sharp19_certificate : sharp19.length = 19 ∧ surplus 25 16 sharp19 = 96 ∧
    ∀ D, Legal D sharp19 := by
  refine ⟨by decide, by decide, finiteFree_legal _ ?_⟩
  unfold finiteFree
  decide

set_option maxRecDepth 20000 in
theorem sharp94_certificate : sharp94.length = 94 ∧ surplus 8 5 sharp94 = 42 ∧
    ∀ D, Legal D sharp94 := by
  refine ⟨by decide, by decide, finiteFree_legal _ ?_⟩
  unfold finiteFree
  decide

#print axioms sharp19_certificate
#print axioms sharp94_certificate
#print axioms cutoff7_interval
#print axioms cutoff25_interval
#print axioms word25_certificate
#print axioms word27_certificate
#print axioms repetition_free
end FiveTermCutoffs
