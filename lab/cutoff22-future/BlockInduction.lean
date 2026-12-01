import Cutoff22Induction

/-! Soundness of checkpoint blocks for four-term progressions with arbitrary finite step cutoff. History coordinates and admissibility are those of Cutoff22Induction. -/
namespace Cutoff22Block

open Cutoff22Induction

/-- A block checks its current score at *every* depth. At a leaf it requires
a dominating checkpoint label for the same history. At an interior vertex it
covers every legal positive-prefix jump, with t omitted zeros before the one. -/
def BlocksAt (D : Nat) (row : History → Nat → Prop) (p q M : Nat) : Nat → History → Nat → Prop
  | 0, h, s => s ≤ M ∧ ∃ u, row h u ∧ s ≤ u
  | n+1, h, s => s ≤ M ∧ ∀ t, p*t < s → Legal h (t+1) D →
      BlocksAt D row p q M n (advanceAt D h (t+1)) (s+q-p*(t+1))

/-- Original cutoff-22 block predicate. -/
abbrev Block := BlocksAt 22

/-- The first block may have depth zero. Repeating blocks each take at least
one jump. Leaf labels can exceed their incoming scores. -/
theorem all_words_of_blocks {row : History → Nat → Prop} {D p q M first stride : Nat}
    (root : BlocksAt D row p q M first initial (q-p))
    (repeatBlock : ∀ h s, row h s → BlocksAt D row p q M (stride+1) h s)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 D word) :
    q * word.count true ≤ p * word.length + M := by
  let label := fun (h : History) (s : Nat) => ∃ n, BlocksAt D row p q M n h s
  apply all_words (label := label) _ word ok
  constructor
  · exact ⟨q-p, ⟨first, root⟩, by omega⟩
  · rintro h s ⟨n, check⟩
    cases n <;> exact check.1
  · rintro h s t ⟨n, check⟩ small legalGap
    have step (k v : Nat) (dominates : s ≤ v) (node : BlocksAt D row p q M (k+1) h v) :
        ∃ u, label (advanceAt D h (t+1)) u ∧ s+q ≤ u+p*(t+1) := by
      refine ⟨v+q-p*(t+1), ⟨k, node.2 t (Nat.lt_of_lt_of_le small dominates) legalGap⟩, ?_⟩
      omega
    cases n with
    | zero =>
      obtain ⟨u, hr, hs⟩ := check.2
      exact step stride u hs (repeatBlock h u hr)
    | succ k => exact step k s (Nat.le_refl s) check

/-- The concrete all-length implication leaves the finite checker and the
correspondence between its compressed rows and full histories explicit. -/
theorem cutoff22_affine_of_blocks {row : History → Nat → Prop} {first stride : Nat}
    (root : Block row 16 39 236 first initial 23)
    (repeatBlock : ∀ h s, row h s → Block row 16 39 236 (stride+1) h s)
    (word : List Bool) (ok : CutoffDensity.Admissible 4 22 word) :
    39 * word.count true ≤ 16 * word.length + 236 :=
  all_words_of_blocks root repeatBlock word ok

#print axioms all_words_of_blocks
#print axioms cutoff22_affine_of_blocks

end Cutoff22Block
