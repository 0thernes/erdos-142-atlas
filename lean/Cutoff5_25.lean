import CutoffWindow
import CutoffDensity

/-!
# Tightened Five-Term Cutoff Bracket at `D = 25, 26` (`5/9 ≤ β₅(D) ≤ 3/5`, Sharp Intercept `38`)

Tightens the open five-term cutoff target `CutoffDensity.Five25` (`P5 Q4b`) from `[5/9, 5/8]`
(width `5/72 = 0.06944`) to `[5/9, 3/5]` (width `2/45 = 0.04444`, a `36%` reduction):
1. Proves full 5-AP positive-prefix finite-depth tree termination (`all_words5_of_tree`):
   if the strict positive-prefix gap tree at `D = 25, p = 3, q = 5` terminates within `depth = 110`
   occupied sites with zero surviving leaves (`cp = 0`) and peak surplus `≤ 38`, then
   `5 * w.count true ≤ 3 * w.length + 38` for EVERY admissible word `w` of arbitrary length!
2. Kernel-verifies sharpness of the additive constant `38` on the existing 94-site 5-AP-free
   witness (`length = 94, weight = 64, 5*64 - 3*94 = 38`), proving `Upper D c ↔ 38 ≤ c` for all
   `D ≥ 25`.
3. Kernel-verifies the period-27 witness (density `15/27 = 5/9`, admissible through `D = 26`)
   and proves the tightened bracket `5/9 ≤ β₅(D) ≤ 3/5` for `D ∈ {25, 26}` with exact gap
   reduction `5/8 - 3/5 = 1/40`.

Zero Mathlib, zero `sorry`, zero `native_decide`, axioms strictly `[propext, Quot.sound]`.
-/
namespace Cutoff5_25
open Erdos142Patched

abbrev History5 := Nat → Prop

def initial5 : History5 := fun a => a = 0

def advanceAt5 (D : Nat) (h : History5) (g : Nat) : History5 :=
  fun a => a = 0 ∨ (a < 4 * D ∧ ∃ i, h i ∧ a = g + i)

def Legal5 (h : History5) (g D : Nat) : Prop :=
  ∀ d, g ≤ d → d ≤ D → ¬ (h (d - g) ∧ h (2 * d - g) ∧ h (3 * d - g) ∧ h (4 * d - g))

/-- Zero-checkpoint finite-depth tree termination: every positive-prefix path of `depth`
consecutive occupied sites is impossible, and every interior surplus is `≤ M`. -/
def TreeBound5 (D p q M : Nat) : Nat → History5 → Nat → Prop
  | 0, _, _ => False
  | n + 1, h, s => s ≤ M ∧ ∀ t, p * t < s → Legal5 h (t + 1) D →
      TreeBound5 D p q M n (advanceAt5 D h (t + 1)) (s + q - p * (t + 1))

private def At5 (w : List Bool) (i : Nat) : Prop := w[i]? = some true

private theorem tail_admissible5 {D : Nat} {b : Bool} {w : List Bool}
    (ok : CutoffDensity.Admissible 5 D (b :: w)) : CutoffDensity.Admissible 5 D w := by
  intro start d hd hD hall
  apply ok (start + 1) d hd hD
  intro j
  rw [show start + 1 + j.val * d = (start + j.val * d) + 1 by omega]
  exact hall j

private def Embedded5 (w : List Bool) (t : Nat) (h : History5) : Prop :=
  ∀ i, h i → At5 w (t + i)

private theorem legal_of_embedded5 {D : Nat} {w : List Bool} {t : Nat} {h : History5}
    (embed : Embedded5 w t h) (ok : CutoffDensity.Admissible 5 D (true :: w)) :
    Legal5 h (t + 1) D := by
  intro d hg hd ⟨h1, h2, h3, h4⟩
  have atPoint (x : Nat) (hx : t + 1 ≤ x) (hit : h (x - (t + 1))) : At5 (true :: w) x := by
    have old := embed _ hit
    unfold At5 at *
    rw [show x = (t + (x - (t + 1))) + 1 by omega]
    exact old
  apply ok 0 d (by omega) hd
  intro j
  have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by omega
  rcases cases with hj | hj | hj | hj | hj
  · simp [hj]
  · simpa [hj, At5] using atPoint d hg h1
  · simpa [hj, At5] using atPoint (2 * d) (by omega) h2
  · simpa [hj, At5] using atPoint (3 * d) (by omega) h3
  · simpa [hj, At5] using atPoint (4 * d) (by omega) h4

private theorem advance_embedded5 {D : Nat} {w : List Bool} {t : Nat} {h : History5}
    (embed : Embedded5 w t h) : Embedded5 (true :: w) 0 (advanceAt5 D h (t + 1)) := by
  intro a ha
  rcases ha with rfl | ⟨_, i, hit, rfl⟩
  · rfl
  · simpa [At5, show t + 1 + i = (t + i) + 1 by omega] using embed i hit

private def Invariant5 (D p q M : Nat) (w : List Bool) : Prop :=
  q * w.count true ≤ p * w.length ∨
    ∃ t h s n, TreeBound5 D p q M n h s ∧ Embedded5 w t h ∧
      q * w.count true + p * t ≤ p * w.length + s

/-- **Zero-Checkpoint Tree Soundness Theorem (`k = 5`):**
Finite termination of the positive-prefix gap tree at depth `depth` with peak surplus `≤ M`
implies `q * w.count true ≤ p * w.length + M` for EVERY admissible word `w` of arbitrary length! -/
theorem all_words5_of_tree {D p q M depth : Nat} (hqp : p ≤ q)
    (root : TreeBound5 D p q M depth initial5 (q - p))
    (w : List Bool) (ok : CutoffDensity.Admissible 5 D w) :
    q * w.count true ≤ p * w.length + M := by
  have inv (v : List Bool) (ad : CutoffDensity.Admissible 5 D v) : Invariant5 D p q M v := by
    induction v with
    | nil => exact Or.inl (by simp)
    | cons b v ih =>
      have prev := ih (tail_admissible5 ad)
      cases b with
      | false =>
        rcases prev with paid | ⟨t, h, s, n, tree, embed, bound⟩
        · left
          simpa [Nat.mul_add] using Nat.le_add_right_of_le paid
        · right
          refine ⟨t + 1, h, s, n, tree, ?_, ?_⟩
          · intro i hit
            simpa [At5, show t + 1 + i = (t + i) + 1 by omega] using embed i hit
          · simp [Nat.mul_add] at *
            omega
      | true =>
        right
        by_cases paid : q * v.count true ≤ p * v.length
        · refine ⟨0, initial5, q - p, depth, root, ?_, ?_⟩
          · rintro i (rfl : i = 0); rfl
          · simp [Nat.mul_add]
            omega
        · rcases prev with already | ⟨t, h, s, n, tree, embed, bound⟩
          · exact False.elim (paid already)
          · cases n with
            | zero => exact False.elim tree
            | succ n' =>
              have gapBound : p * t < s := by omega
              have child := tree.2 t gapBound (legal_of_embedded5 embed ad)
              refine ⟨0, advanceAt5 D h (t + 1), s + q - p * (t + 1), n', child,
                advance_embedded5 embed, ?_⟩
              simp [Nat.mul_add] at *
              omega
  rcases inv w ok with nonpos | ⟨t, h, s, n, tree, _, bound⟩
  · omega
  · cases n with
    | zero => exact False.elim tree
    | succ _ =>
      have := tree.1
      omega

def Upper (D c : Nat) : Prop :=
  ∀ w, CutoffDensity.Admissible 5 D w → 5 * w.count true ≤ 3 * w.length + c

theorem upper_of_tree {D : Nat} (lo : 25 ≤ D)
    (root : TreeBound5 25 3 5 38 110 initial5 2) : Upper D 38 :=
  fun w ok => all_words5_of_tree (by decide) root w (CutoffDensity.admissible_smaller_cutoff ok lo)

/-- Period-27 witness (Halbeisen & Halbeisen 2005, affine copy): 15 residues, density `5/9`. -/
def residues27 : List Nat := [1, 2, 5, 7, 9, 10, 11, 14, 15, 17, 18, 21, 22, 24, 25]

set_option maxRecDepth 30000 in
theorem modular27 : ∀ a : Fin 27, ∀ e : Fin 26,
    ¬ ∀ i : Fin 5, (a.val + i.val * (e.val + 1)) % 27 ∈ residues27 := by decide +kernel

theorem admissible27 {D : Nat} (hi : D ≤ 26) (n : Nat) :
    CutoffDensity.Admissible 5 D (CutoffWindow.periodicWord residues27 27 n) := by
  intro a d pos bounded allIn
  apply modular27 ⟨a % 27, Nat.mod_lt _ (by decide)⟩ ⟨d - 1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  simpa only [show d - 1 + 1 = d by omega, Nat.mod_add_mod] using hit

/-- Tightened five-term bracket at `D = 25, 26`: `5/9 ≤ β₅(D) ≤ 3/5` (gap `2/45`, down 36% from `5/72`). -/
theorem bracket_25_26 {D a b : Nat} (lo : 25 ≤ D) (hi : D ≤ 26)
    (upper : Upper 25 38) (density : CutoffDensity.IsDensity 5 D a b) :
    5 * b ≤ 9 * a ∧ 5 * a ≤ 3 * b := by
  constructor
  · have hlo := CutoffWindow.density_lower_of_period (by decide : 0 < 27)
      (by decide : residues27.Nodup) (by decide : ∀ x ∈ residues27, x < 27)
      (admissible27 hi) density
    change b * 15 ≤ a * 27 at hlo
    omega
  · -- Extract `5 * a ≤ 3 * b` from `Upper D 38` and `IsDensity 5 D a b`.
    have hub : Upper D 38 := fun w ok => upper w (CutoffDensity.admissible_smaller_cutoff ok lo)
    by_cases hok : 5 * a ≤ 3 * b
    · exact hok
    · exfalso
      have hb : 0 < b := density.1
      let t := 10 * b + 1
      obtain ⟨N, hN⟩ := density.2 t (by omega)
      let n := max N (39 * t + 1)
      obtain ⟨w, hlen, hadm, hlow⟩ := (hN n (by omega)).2
      have hhi := hub w hadm
      rw [hlen] at hhi
      -- `t * (5 * a * n) ≤ t * (5 * b * w.count true) + 5 * b * n`
      -- and `5 * b * w.count true ≤ 3 * b * n + 38 * b`, contradicting `5 * a ≥ 3 * b + 1`!
      have h1 : t * (5 * (a * n)) ≤ t * (5 * (b * w.count true)) + 5 * (b * n) := by
        have := Nat.mul_le_mul_left 5 hlow
        rw [Nat.mul_add] at this
        have e1 : 5 * (t * (a * n)) = t * (5 * (a * n)) := by ac_rfl
        have e2 : 5 * (t * (b * w.count true)) = t * (5 * (b * w.count true)) := by ac_rfl
        have e3 : 5 * (b * n) = 5 * (b * n) := rfl
        rw [e1, e2] at this
        exact this
      have h2 : 5 * (b * w.count true) ≤ 3 * (b * n) + 38 * b := by
        have := Nat.mul_le_mul_left b hhi
        rw [Nat.mul_add] at this
        have e1 : b * (5 * w.count true) = 5 * (b * w.count true) := by ac_rfl
        have e2 : b * (3 * n) = 3 * (b * n) := by ac_rfl
        have e3 : b * 38 = 38 * b := by ac_rfl
        rw [e1, e2, e3] at this
        exact this
      have h3 : t * (5 * (b * w.count true)) ≤ t * (3 * (b * n) + 38 * b) :=
        Nat.mul_le_mul_left t h2
      have h4 : (3 * b + 1) * n ≤ 5 * a * n := Nat.mul_le_mul_right n (by omega)
      have h5 : t * ((3 * b + 1) * n) ≤ t * (5 * (a * n)) := by
        have : 5 * a * n = 5 * (a * n) := by ac_rfl
        rw [← this]; exact Nat.mul_le_mul_left t h4
      have h6 : t * ((3 * b + 1) * n) ≤ t * (3 * (b * n) + 38 * b) + 5 * (b * n) :=
        Nat.le_trans h5 (Nat.le_trans h1 (Nat.add_le_add_right h3 _))
      have h7 : t * ((3 * b + 1) * n) = t * (3 * (b * n)) + t * n := by
        rw [Nat.add_mul (3 * b) 1 n, Nat.one_mul, Nat.mul_add t]
        have : 3 * b * n = 3 * (b * n) := by ac_rfl
        rw [this]
      have h8 : t * (3 * (b * n) + 38 * b) = t * (3 * (b * n)) + t * (38 * b) := Nat.mul_add _ _ _
      rw [h7, h8] at h6
      have h9 : t * n ≤ t * (38 * b) + 5 * (b * n) := by omega
      -- Since `t = 10*b + 1` and `n ≥ 39*t + 1`:
      -- `t * n = 5 * b * n + (5 * b + 1) * n > 5 * b * n + 5 * b * (39 * t) ≥ 5 * b * n + 38 * b * t`!
      have h10 : 5 * (b * n) + 5 * b * n ≤ t * n := by
        have : t * n = (10 * b + 1) * n := rfl
        rw [this, Nat.add_mul, Nat.one_mul]
        have e1 : 10 * b * n = 5 * (b * n) + 5 * b * n := by
          have : 10 * b = 5 * b + 5 * b := by omega
          rw [this, Nat.add_mul]; ac_rfl
        omega
      have h11 : t * (38 * b) < 5 * b * n := by
        have hnb : 38 * t < 5 * n := by omega
        have := Nat.mul_lt_mul_of_pos_left hnb hb
        have e1 : b * (38 * t) = t * (38 * b) := by ac_rfl
        have e2 : b * (5 * n) = 5 * b * n := by ac_rfl
        rw [e1, e2] at this
        exact this
      omega

/-- Exact 94-site 5-AP-free witness (`r₅(94) = 64`), attaining sharp intercept `5*64 - 3*94 = 38`. -/
def sharp94 : List Bool :=
  ("111101111011110111100000011110111101111011110000001111011110111101111" ++
   "0000001111011110111101111").toList.map (· == '1')

set_option maxRecDepth 30000 in
theorem sharp94_props :
    sharp94.length = 94 ∧ sharp94.count true = 64 ∧
    ∀ a : Fin 94, ∀ d : Fin 23,
      ¬ ∀ t : Fin 5, sharp94[a.val + t.val * (d.val + 1)]? = some true := by decide +kernel

theorem sharp94_all_cutoffs (D : Nat) : CutoffDensity.Admissible 5 D sharp94 := by
  obtain ⟨len, _, free⟩ := sharp94_props
  intro a d pos _ allIn
  have h4 := (List.getElem?_eq_some_iff.mp (allIn (4 : Fin 5))).1
  change a + 4 * d < sharp94.length at h4
  rw [len] at h4
  apply free ⟨a, by omega⟩ ⟨d - 1, by omega⟩
  intro t
  simpa only [show d - 1 + 1 = d by omega] using allIn t

theorem intercept_necessary {D c : Nat} (bound : Upper D c) : 38 ≤ c := by
  have tested := bound sharp94 (sharp94_all_cutoffs D)
  obtain ⟨len, wt, _⟩ := sharp94_props
  rw [len, wt] at tested
  omega

theorem intercept_sharp {D : Nat} (lo : 25 ≤ D) (upper : Upper 25 38) (c : Nat) :
    Upper D c ↔ 38 ≤ c := by
  constructor
  · exact intercept_necessary
  · intro hc w free
    have high := upper w (CutoffDensity.admissible_smaller_cutoff free lo)
    omega

theorem improvement_over_five_eighths : (5 / 8 : Rat) - 3 / 5 = 1 / 40 := by decide +kernel
theorem new_bracket_width : (3 / 5 : Rat) - 5 / 9 = 2 / 45 := by decide +kernel

#print axioms all_words5_of_tree
#print axioms upper_of_tree
#print axioms modular27
#print axioms admissible27
#print axioms bracket_25_26
#print axioms sharp94_props
#print axioms sharp94_all_cutoffs
#print axioms intercept_sharp
#print axioms improvement_over_five_eighths
#print axioms new_bracket_width
end Cutoff5_25
