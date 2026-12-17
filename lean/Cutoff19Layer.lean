import Cutoff19LayerReduction
import Cutoff19LayerCount
import Cutoff19LayerClass

/-! Exact second score and all maximizers at lengths 27q + 15. -/
namespace Cutoff19Layer
open CutoffDensity StrictPrefixReduction StrictPrefixCertEngine

/-- Away from the top residue class, the intercept drops from 104 to 96. -/
theorem envelope {D : Nat} (lo : 19 ≤ D) {w : List Bool} (ha : Admissible 3 D w)
    (hn : w.length % 27 ≠ 14) : 27 * w.count true ≤ 8 * w.length + 96 := by
  by_cases h : 96 < score 8 27 w
  · have eq := high_gap _ w (Nat.le_refl _) (admissible_smaller_cutoff ha lo) h
    unfold score at eq
    omega
  · unfold score at h
    omega

theorem optimal {D : Nat} (lo : 19 ≤ D) (q : Nat) (w : List Bool)
    (len : w.length = 27*q+15) (ha : Admissible 3 D w) : w.count true ≤ 8*(q+1) := by
  have h := envelope lo ha (by omega)
  omega

/-- A maximizer is a legal word of the specified length beating or tying every
legal competitor of that length. No target weight is assumed. -/
def Maximizer (D q : Nat) (w : List Bool) : Prop :=
  w.length = 27*q+15 ∧ Admissible 3 D w ∧
    ∀ u : List Bool, u.length = 27*q+15 → Admissible 3 D u → u.count true ≤ w.count true

theorem sharp {D : Nat} (hi : D ≤ 26) (q : Nat) :
    ∃ w : List Bool, w.length = 27*q+15 ∧ Admissible 3 D w ∧ score 8 27 w = 96 := by
  have ok : Family D q (leftWord q) := .inl rfl
  obtain ⟨ll,cc⟩ := dimensions ok
  exact ⟨_, ll, class_legal hi ok, by unfold score; omega⟩

theorem maximizer_iff {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) (q : Nat) (w : List Bool) :
    Maximizer D q w ↔ w ∈ candidates D q := by
  rw [mem_candidates]
  constructor
  · rintro ⟨len, ha, best⟩
    have ok : Family D q (leftWord q) := .inl rfl
    obtain ⟨ll,cc⟩ := dimensions ok
    have hb := best _ ll (class_legal hi ok)
    have hu := optimal lo q w len ha
    exact classify lo hi (start lo) (peel lo) q w ha len (by omega)
  · intro h
    obtain ⟨len, cnt⟩ := dimensions h
    refine ⟨len, class_legal hi h, ?_⟩
    intro u lu au
    rw [cnt]
    exact optimal lo q u lu au

/-- Exact enumeration, counting a reflection separately when it is distinct. -/
theorem multiplicity {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) (q : Nat) :
    ∃ xs : List (List Bool), xs.Nodup ∧ (∀ w, w ∈ xs ↔ Maximizer D q w) ∧
      xs.length = (if q ≤ 1 then 4 else if D ≤ 22 then q+3 else 3) ∧
      ∀ w ∈ xs, w.count true = 8*(q+1) := by
  refine ⟨candidates D q, candidates_nodup D q, fun w => (maximizer_iff lo hi q w).symm,
    candidates_length D q, ?_⟩
  exact fun _ h => (dimensions (mem_candidates.mp h)).2

#print axioms envelope
#print axioms sharp
#print axioms maximizer_iff
#print axioms multiplicity

end Cutoff19Layer
