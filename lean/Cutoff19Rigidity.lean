import Cutoff19Tree
import Cutoff19Plateau

/-! Equality and uniqueness for every interval on the three-term 8/27 plateau. -/

namespace Cutoff19Rigidity

open StrictPrefixReduction StrictPrefixCertEngine CutoffDensity Cutoff19Plateau
open Cutoff19Tree

abbrev tip := word 14

private theorem tip_length : tip.length = 14 := by decide
private theorem tip_weight : tip.count true = 8 := by decide

/-- A saturated strict prefix ends with the only state of potential 104. -/
private theorem terminal {w : List Bool} (ha : Admissible 3 19 w)
    (hs : StrictPrefix 8 27 w) (ht : score 8 27 w = 104) :
    ∃ u : List Bool, w = u ++ tip := by
  have ne : w ≠ [] := by intro h; subst w; simp [score] at ht
  have bound := (strict_prefix_lookup_of_bst (D := 19) (p := 8) (q := 27) (M := 104)
    (by decide) (by decide) (by decide) allowed potential allowed_of_gen
    (by decide) closed w ne ha hs).1
  have top := peak (maskOf 19 w) (by omega)
  have same : maskOf 19 w = maskOf 19 tip := top.trans (by decide)
  have len : 14 ≤ w.length := by
    have hi := maskOf_bit 19 w 13 (by decide)
    rw [top] at hi
    apply Nat.le_of_not_gt
    intro h
    rw [dite_eq_right (by omega)] at hi
    revert hi
    decide
  have suffix : w.drop (w.length - 14) = tip := by
    apply List.ext_getElem
    · rw [List.length_drop, tip_length]; omega
    intro i hw hi
    have rng : i < 14 := by rw [tip_length] at hi; exact hi
    have a := maskOf_bit 19 w (13-i) (by omega)
    have b := maskOf_bit 19 tip (13-i) (by omega)
    rw [same, b, dite_eq_left (by rw [tip_length]; omega), dite_eq_left (by omega)] at a
    rw [List.getElem_drop]
    have e : tip.length - 1 - (13 - i) = i := by rw [tip_length]; omega
    have e' : w.length - 1 - (13 - i) = w.length - 14 + i := by omega
    simp only [e, e'] at a
    have inj : ∀ x y : Bool, x.toNat = y.toNat → x = y := by decide
    exact inj _ _ a.symm
  exact ⟨w.take (w.length - 14), by rw [← suffix, List.take_append_drop]⟩

/-- Discarding a nonpositive prefix preserves equality, since no suffix can exceed 104. -/
private theorem last_block (n : Nat) (w : List Bool) (le : w.length ≤ n)
    (ha : Admissible 3 19 w) (ht : score 8 27 w = 104) :
    ∃ u : List Bool, w = u ++ tip := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    simp [score] at ht
  | succ n ih =>
    rcases split_prefix_case 8 27 w with hs | ⟨u, v, rfl, ne, hu⟩
    · exact terminal ha hs ht
    · have vs : Admissible 3 19 v := admissible_suffix ha
      have hv := upper v vs
      have nu : 0 < u.length := by cases u <;> simp_all
      rw [List.length_append] at le
      rw [score_append] at ht
      have eq : score 8 27 v = 104 := by
        unfold score at ht hu ⊢
        omega
      obtain ⟨t, rfl⟩ := ih v (by omega) vs eq
      exact ⟨u ++ t, by simp [List.append_assoc]⟩

/-- Every one of the preceding thirteen sites would start a forbidden triple. -/
private theorem collisions : ∀ i : Fin 13, ∃ d : Fin 14, 0 < d.val ∧
    13 ≤ i.val + d.val ∧ tip[i.val + d.val - 13]? = some true ∧
    tip[i.val + 2 * d.val - 13]? = some true := by decide +kernel

private theorem forced_gap {v : List Bool} (len : v.length = 13)
    (ha : Admissible 3 19 (v ++ tip)) : v = List.replicate 13 false := by
  apply List.ext_getElem
  · simp [len]
  intro i hi hj
  rw [List.getElem_replicate]
  cases he : v[i] with
  | false => rfl
  | true =>
    obtain ⟨d, hd, hlow, h1, h2⟩ := collisions ⟨i, by omega⟩
    change 13 ≤ i + d.val at hlow
    change tip[i + d.val - 13]? = some true at h1
    change tip[i + 2 * d.val - 13]? = some true at h2
    exfalso
    apply ha i d.val hd (by omega)
    intro j
    match j with
    | ⟨0, _⟩ => simp only [Nat.zero_mul, Nat.add_zero]; rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi, he]
    | ⟨1, _⟩ => simp only [Nat.one_mul]; rw [List.getElem?_append_right (by omega), len]; exact h1
    | ⟨2, _⟩ =>
      change (v ++ tip)[i + 2 * d.val]? = some true
      rw [List.getElem?_append_right (by omega), len]
      exact h2

abbrev tailBlock := List.replicate 13 false ++ tip

private theorem strip {w : List Bool} (q : Nat) (ha : Admissible 3 19 w)
    (len : w.length = 27 * (q+1) + 14) (cnt : w.count true = 8 * (q+2)) :
    ∃ u, w = u ++ tailBlock ∧ Admissible 3 19 u ∧
      u.length = 27*q + 14 ∧ u.count true = 8*(q+1) := by
  have ht : score 8 27 w = 104 := by unfold score; omega
  obtain ⟨a, rfl⟩ := last_block _ w (Nat.le_refl _) ha ht
  rw [List.length_append, tip_length] at len
  let k := 27*q + 14
  have eq := List.take_append_drop k a
  have tail : (a.drop k).length = 13 := by rw [List.length_drop]; unfold k; omega
  rw [← eq, List.append_assoc] at ha
  have gap := forced_gap tail (admissible_suffix ha)
  rw [gap] at ha
  refine ⟨a.take k, ?_, admissible_prefix ha, ?_, ?_⟩
  · rw [← List.append_assoc, ← gap, List.take_append_drop]
  · rw [List.length_take]; unfold k; omega
  · rw [List.count_append, tip_weight] at cnt
    have count := congrArg (List.count true) eq
    rw [List.count_append, gap] at count
    have zero : (List.replicate 13 false).count true = 0 := by decide
    rw [zero] at count
    omega

/-- Any two legal maximizers at the specified lengths coincide site by site. -/
theorem unique_at_19 (q : Nat) (w v : List Bool)
    (hw : Admissible 3 19 w) (hv : Admissible 3 19 v)
    (lw : w.length = 27*q+14) (lv : v.length = 27*q+14)
    (cw : w.count true = 8*(q+1)) (cv : v.count true = 8*(q+1)) : w = v := by
  induction q generalizing w v with
  | zero =>
    have base : ∀ z : List Bool, Admissible 3 19 z → z.length = 14 →
        z.count true = 8 → z = tip := by
      intro z h l c
      obtain ⟨u, rfl⟩ := last_block _ z (Nat.le_refl _) h (by unfold score; omega)
      rw [List.length_append, tip_length] at l
      rw [List.eq_nil_of_length_eq_zero (by omega : u.length = 0), List.nil_append]
    exact (base w hw lw cw).trans (base v hv lv cv).symm
  | succ q ih =>
    obtain ⟨x, rfl, hx, lx, cx⟩ := strip q hw lw cw
    obtain ⟨y, rfl, hy, ly, cy⟩ := strip q hv lv cv
    rw [ih x y hx hy lx ly cx cy]

/-- The exact finite maximum and the unique labelled maximizer on all eight cutoffs. -/
theorem extremal {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) (q : Nat) :
    let n := 27*q + 14
    Admissible 3 D (word n) ∧ (word n).length = n ∧
      (word n).count true = 8*(q+1) ∧
      ∀ w : List Bool, w.length = n → Admissible 3 D w →
        w.count true ≤ 8*(q+1) ∧ (w.count true = 8*(q+1) ↔ w = word n) := by
  intro n
  have lw : (word n).length = n := by simp [word, Erdos142Patched.CutoffWindow.periodicWord]
  refine ⟨admissible hi n, lw, prefix_count q, ?_⟩
  intro v lv hv
  have h := admissible_smaller_cutoff hv lo
  have cap := upper v h
  dsimp [n] at lv
  refine ⟨by omega, fun eq => unique_at_19 q v (word n) h
    (admissible (by decide) n) lv lw eq (prefix_count q), ?_⟩
  rintro rfl
  exact prefix_count q

theorem sharp_intercept {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) :
    Upper D 104 ∧ ∀ c, Upper D c → 104 ≤ c :=
  ⟨fun w h => upper w (admissible_smaller_cutoff h lo),
    fun _ h => intercept_necessary hi h⟩

/-- Equality in the affine bound determines both the length and every bit. -/
theorem equality_iff {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26)
    {w : List Bool} (ha : Admissible 3 D w) :
    27 * w.count true = 8 * w.length + 104 ↔
    ∃ q : Nat, w = word (27*q + 14) := by
  constructor
  · intro eq
    let q := w.length / 27
    have len : w.length = 27*q + 14 := by unfold q; omega
    exact ⟨q, ((extremal lo hi q).2.2.2 w len ha).2.mp (by omega)⟩
  · rintro ⟨q, rfl⟩
    rw [prefix_count, (extremal lo hi q).2.1]
    omega

theorem threshold_iff {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) (q t : Nat) :
    (∃ w : List Bool, w.length = 27*q + 14 ∧ Admissible 3 D w ∧
      t ≤ w.count true) ↔ t ≤ 8*(q+1) :=
  threshold_iff_of_upper lo hi upper q t

set_option maxRecDepth 30000 in
private theorem cyclic : checkCyclicFree (word 27) = true := by decide

theorem density {D : Nat} (lo : 19 ≤ D) (hi : D ≤ 26) : IsDensity 3 D 8 27 :=
  isDensity_of_periodic_and_upper (pat := word 27) (by decide) (by decide) (by decide)
    (periodic_of_cyclic cyclic (by show D < 27; omega))
    (fun w hw => upper w (admissible_smaller_cutoff hw lo))

end Cutoff19Rigidity

#print axioms Cutoff19Tree.upper
#print axioms Cutoff19Rigidity.extremal
#print axioms Cutoff19Rigidity.sharp_intercept
#print axioms Cutoff19Rigidity.equality_iff
#print axioms Cutoff19Rigidity.threshold_iff
#print axioms Cutoff19Rigidity.density
