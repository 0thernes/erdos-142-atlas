-- SPDX-License-Identifier: Apache-2.0
import RationalPotentialDiscretization

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ThinnedTowerPotential

open TiltedReducibleTower (Torus InTorus Cong3AP Cong3AP1 normSq HasPotential InUnit halfMod F1Set
  EBlock IsBlock IsReducible)
open RationalPotentialDiscretization
open Erdos142Patched BehrendDigitTransfer GreenWolfFiniteTransfer PotentialWindowTransfer ProductPotentialTransfer

/-- Thinned base block `E_th ⊆ E(2/5)`: low zone `s < 1/4` keeps `⟨u⟩ ≤ 1/5`,
    high zone keeps `s ≥ 3/10` (thinning `g = η = 1/20`). -/
def EThin : Torus 2 → Prop := fun p =>
  EBlock (2 / 5) p ∧ (if p 1 < 1 / 4 then halfMod (p 0) ≤ 1 / 5 else 3 / 10 ≤ p 1)

/-- Piecewise rational potential on `E_th`. -/
def ethinPot : Torus 2 → Rat := fun p =>
  if p 1 < 1 / 4 then
    2 * (halfMod (p 0) * halfMod (p 0)) + 2 * (p 1 * p 1) - 1 / 3 * halfMod (p 0) - 287 / 20 * p 1 + 321 / 80
  else
    2 * (p 0 * p 0) + 2 * (p 1 * p 1) - p 0 - 101 / 60 * p 1 + 127 / 240

theorem normSq_two (x z : Torus 2) :
    normSq x z = (x 0 - z 0) * (x 0 - z 0) + (x 1 - z 1) * (x 1 - z 1) := by
  rw [normSq_eq_sum]
  simp [List.finRange_succ, List.finRange_zero]
  grind

theorem cong_param (a b c : Rat) (h : Cong3AP1 a b c) :
    ∃ w : Rat, (w = 0 ∨ w = 1 ∨ w = -1) ∧ b = (a + c - w) / 2 := by
  unfold Cong3AP1 at h
  rcases h with e | e | e
  · exact ⟨0, Or.inl rfl, by grind⟩
  · exact ⟨1, Or.inr (Or.inl rfl), by grind⟩
  · exact ⟨-1, Or.inr (Or.inr rfl), by grind⟩

theorem rat_lt_min {a b c : Rat} (h : a < min b c) : a < b ∧ a < c := by
  unfold min at h
  simp only [Rat.instMin, minOfLe] at h
  split at h <;> grind

theorem rat_max_le {a b c : Rat} (h : max b c ≤ a) : b ≤ a ∧ c ≤ a := by
  unfold max at h
  simp only [Rat.instMax, maxOfLe] at h
  split at h <;> grind

/-- The three pieces of `E_th`, with the potential written out on each. -/
theorem ethin_cases (p : Torus 2) (hp : EThin p) :
    (0 ≤ p 1 ∧ p 1 < 1 / 4 ∧ 0 ≤ p 0 ∧ p 0 ≤ 1 / 5 ∧ p 0 < p 1 + 1 / 10 ∧
      ethinPot p = 2 * (p 0 * p 0) + 2 * (p 1 * p 1) - 1 / 3 * p 0 - 287 / 20 * p 1 + 321 / 80) ∨
    (0 ≤ p 1 ∧ p 1 < 1 / 4 ∧ 1 / 2 ≤ p 0 ∧ p 0 ≤ 1 / 2 + 1 / 5 ∧ p 0 < p 1 + 1 / 10 + 1 / 2 ∧
      ethinPot p = 2 * ((p 0 - 1 / 2) * (p 0 - 1 / 2)) + 2 * (p 1 * p 1) - 1 / 3 * (p 0 - 1 / 2)
        - 287 / 20 * p 1 + 321 / 80) ∨
    (3 / 10 ≤ p 1 ∧ p 1 < 3 / 4 ∧ p 1 - 2 / 5 ≤ p 0 ∧ 0 ≤ p 0 ∧ p 0 < 1 / 2 ∧
      ethinPot p = 2 * (p 0 * p 0) + 2 * (p 1 * p 1) - p 0 - 101 / 60 * p 1 + 127 / 240) := by
  obtain ⟨⟨⟨u0, u1⟩, ⟨s0, s1⟩, s2, hz⟩, ht⟩ := hp
  unfold ethinPot
  by_cases hs : p 1 < 1 / 4
  · simp only [hs, ite_true] at hz ht ⊢
    have hm := rat_lt_min hz
    unfold halfMod at hm ht ⊢
    by_cases hu : p 0 < 1 / 2
    · simp only [hu, ite_true] at hm ht ⊢
      left; exact ⟨s0, by grind, u0, ht, by grind, by grind⟩
    · simp only [hu, ite_false] at hm ht ⊢
      right; left; exact ⟨s0, by grind, by grind, by grind, by grind, by grind⟩
  · simp only [hs, ite_false] at hz ht ⊢
    obtain ⟨hm, hu⟩ := hz
    have hm' := rat_max_le hm
    right; right; exact ⟨ht, s2, hm'.2, hm'.1, hu, by grind⟩

theorem ethin_pot_ineq : ∀ x y z : Torus 2, EThin x → EThin y → EThin z → Cong3AP x y z →
    2 * ethinPot y + normSq x z ≤ ethinPot x + ethinPot z := by
  intro x y z hx hy hz hc
  have k0 := hc 0
  have k1 := hc 1
  rw [normSq_two]
  have cx := ethin_cases x hx
  have cy := ethin_cases y hy
  have cz := ethin_cases z hz
  rcases cx with ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ | ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ |
      ⟨ax1, ax2, ax3, ax4, ax5, ex⟩ <;>
    rcases cy with ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ | ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ |
      ⟨ay1, ay2, ay3, ay4, ay5, ey⟩ <;>
    rcases cz with ⟨az1, az2, az3, az4, az5, ez⟩ | ⟨az1, az2, az3, az4, az5, ez⟩ |
      ⟨az1, az2, az3, az4, az5, ez⟩ <;>
    rw [ex, ey, ez] <;>
    generalize x 0 = a0 at * <;> generalize x 1 = a1 at * <;>
    generalize z 0 = c0 at * <;> generalize z 1 = c1 at * <;>
    generalize y 0 = b0 at * <;> generalize y 1 = b1 at * <;>
    obtain ⟨w0, hw0, rfl⟩ := cong_param a0 b0 c0 k0 <;>
    obtain ⟨w1, hw1, rfl⟩ := cong_param a1 b1 c1 k1 <;>
    rcases hw0 with rfl | rfl | rfl <;> rcases hw1 with rfl | rfl | rfl <;> grind

theorem sq_nonneg' (t : Rat) : 0 ≤ t * t := by
  by_cases h : 0 ≤ t
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -t := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- **THEOREM (`ethin_potential`, H-base for the thinned `E(2/5)` floor, unconditional).**
    The explicit piecewise rational `ethinPot` is a bounded potential on `E_th` with `M = 5`. -/
theorem ethin_potential : HasPotential 2 EThin 5 ethinPot := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, ethin_pot_ineq⟩
  · rcases ethin_cases p hp with ⟨a1, a2, a3, a4, a5, e⟩ | ⟨a1, a2, a3, a4, a5, e⟩ |
        ⟨a1, a2, a3, a4, a5, e⟩ <;> rw [e]
    · have := Rat.mul_nonneg a3 a3; have := Rat.mul_nonneg a1 a1; grind
    · have := sq_nonneg' (p 0 - 1 / 2); have := Rat.mul_nonneg a1 a1; grind
    · have := sq_nonneg' (p 0 - 1 / 4); have := sq_nonneg' (p 1 - 101 / 240); grind
  · rcases ethin_cases p hp with ⟨a1, a2, a3, a4, a5, e⟩ | ⟨a1, a2, a3, a4, a5, e⟩ |
        ⟨a1, a2, a3, a4, a5, e⟩ <;> rw [e]
    · have := Rat.mul_nonneg a3 (show 0 ≤ 1 / 5 - p 0 by grind)
      have := Rat.mul_nonneg a1 (show 0 ≤ 1 / 4 - p 1 by grind); grind
    · have := Rat.mul_nonneg (show 0 ≤ p 0 - 1 / 2 by grind) (show 0 ≤ 7 / 10 - p 0 by grind)
      have := Rat.mul_nonneg a1 (show 0 ≤ 1 / 4 - p 1 by grind); grind
    · have := Rat.mul_nonneg a4 (show 0 ≤ 1 / 2 - p 0 by grind)
      have := Rat.mul_nonneg (show 0 ≤ p 1 - 3 / 10 by grind) (show 0 ≤ 3 / 4 - p 1 by grind); grind

/-- `E_th ⊆ E(2/5)` is a block (sub-block of `EBlock_isBlock`). -/
theorem ethin_isBlock : IsBlock 1 EThin := by
  have hB := TiltedReducibleTower.EBlock_isBlock (γ := 2 / 5) (by grind) (by grind)
  exact ⟨fun x hx => hB.in_torus x hx.1, fun x hx => hB.propL x hx.1,
    TiltedReducibleTower.reducible_subset hB.propR (fun x hx => hx.1),
    fun x y z hx hy hz => hB.propB x y z hx.1 hy.1 hz.1⟩

/-! ## Explicit lattice lists for `E_th` at every prime `q > 40` -/

theorem lt_min_of {a b c : Rat} (hb : a < b) (hc : a < c) : a < min b c := by
  unfold min; simp only [Rat.instMin, minOfLe]; split <;> assumption

theorem max_le_of {a b c : Rat} (hb : b ≤ a) (hc : c ≤ a) : max b c ≤ a := by
  unfold max; simp only [Rat.instMax, maxOfLe]; split <;> assumption

theorem ethin_low (p : Torus 2) (h0 : 0 ≤ p 0) (h1 : p 0 < 1 / 10) (s0 : 0 ≤ p 1)
    (s1 : p 1 < 1 / 4) : EThin p := by
  have hh : halfMod (p 0) = p 0 := by unfold halfMod; simp only [show p 0 < 1 / 2 by grind, ite_true]
  refine ⟨⟨⟨h0, by grind⟩, ⟨s0, by grind⟩, by grind, ?_⟩, ?_⟩
  · show (if p 1 < 1 / 4 then halfMod (p 0) < min (1 / 4) (p 1 + 1 / 2 - 2 / 5)
      else max 0 (p 1 - 2 / 5) ≤ p 0 ∧ p 0 < 1 / 2)
    simp only [s1, ite_true]; rw [hh]; exact lt_min_of (by grind) (by grind)
  · simp only [s1, ite_true]; rw [hh]; grind

theorem ethin_low1 (p : Torus 2) (h0 : 1 / 2 ≤ p 0) (h1 : p 0 < 11 / 20) (s0 : 0 ≤ p 1)
    (s1 : p 1 < 1 / 4) : EThin p := by
  have hh : halfMod (p 0) = p 0 - 1 / 2 := by unfold halfMod; simp only [show ¬ p 0 < 1 / 2 by grind, ite_false]
  refine ⟨⟨⟨by grind, by grind⟩, ⟨s0, by grind⟩, by grind, ?_⟩, ?_⟩
  · show (if p 1 < 1 / 4 then halfMod (p 0) < min (1 / 4) (p 1 + 1 / 2 - 2 / 5)
      else max 0 (p 1 - 2 / 5) ≤ p 0 ∧ p 0 < 1 / 2)
    simp only [s1, ite_true]; rw [hh]; exact lt_min_of (by grind) (by grind)
  · simp only [s1, ite_true]; rw [hh]; grind

theorem ethin_high (p : Torus 2) (h0 : 7 / 20 ≤ p 0) (h1 : p 0 < 1 / 2) (s0 : 3 / 10 ≤ p 1)
    (s1 : p 1 < 3 / 4) : EThin p := by
  have hs : ¬ p 1 < 1 / 4 := by grind
  refine ⟨⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩, s1, ?_⟩, ?_⟩
  · show (if p 1 < 1 / 4 then halfMod (p 0) < min (1 / 4) (p 1 + 1 / 2 - 2 / 5)
      else max 0 (p 1 - 2 / 5) ≤ p 0 ∧ p 0 < 1 / 2)
    simp only [hs, ite_false]; exact ⟨max_le_of (by grind) (by grind), h1⟩
  · simp only [hs, ite_false]; exact s0

/-- `a / q < m / n` from `n a < m q` (literal `m, n`). -/
theorem div_lt_lit {a q : Nat} {c : Rat} (hq : 0 < q) (h : (a : Rat) < c * q) :
    (a : Rat) / q < c := (Rat.div_lt_iff (Rat.natCast_pos.2 hq)).2 h

theorem le_div_lit {a q : Nat} {c : Rat} (hq : 0 < q) (h : c * q ≤ (a : Rat)) :
    c ≤ (a : Rat) / q :=
  Rat.not_lt.1 fun h' => by
    have := (Rat.div_lt_iff (Rat.natCast_pos.2 hq)).1 h'
    grind

theorem castLt {a b : Nat} (h : a < b) : (a : Rat) < b := Rat.natCast_lt_natCast.2 h
theorem castLe {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ b := Rat.natCast_le_natCast.2 h

/-- Rectangle `[a0, a0+na) × [b0, b0+nb)` of grid vectors. -/
def rect (a0 na b0 nb : Nat) : List (List Nat) :=
  (List.range (na * nb)).map fun i => [a0 + i / nb, b0 + i % nb]

theorem rect_length (a0 na b0 nb : Nat) : (rect a0 na b0 nb).length = na * nb := by
  simp [rect]

theorem rect_mem {a0 na b0 nb : Nat} {v : List Nat} (hv : v ∈ rect a0 na b0 nb) :
    ∃ i j, v = [a0 + i, b0 + j] ∧ i < na ∧ j < nb := by
  simp only [rect, List.mem_map, List.mem_range] at hv
  obtain ⟨i, hi, rfl⟩ := hv
  have hnb : 0 < nb := by
    rcases Nat.eq_zero_or_pos nb with h | h
    · subst h; simp at hi
    · exact h
  refine ⟨i / nb, i % nb, rfl, ?_, Nat.mod_lt i hnb⟩
  exact (Nat.div_lt_iff_lt_mul hnb).2 hi

theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β} (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd.2 (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
    exact hnd.1 (hinj b (by simp [hb]) a (by simp) hfb ▸ hb)

theorem rect_nodup (a0 na b0 nb : Nat) : (rect a0 na b0 nb).Nodup := by
  refine nodup_map_inj List.nodup_range (fun i _ j _ h => ?_)
  simp only [List.cons.injEq, and_true] at h
  have h1 : i / nb = j / nb := by omega
  have h2 : i % nb = j % nb := by omega
  rw [← Nat.div_add_mod i nb, ← Nat.div_add_mod j nb, h1, h2]

/-- The explicit list: three rectangles inside the three pieces of `E_th`. -/
def thinGrid (q : Nat) : List (List Nat) :=
  if 40 < q then
    rect 0 (q / 10) 0 (q / 4) ++ rect ((q + 1) / 2) (q / 20) 0 (q / 4) ++
      rect ((7 * q + 19) / 20) (q / 8) ((3 * q + 9) / 10) (q / 3)
  else []

def thinL (q : Nat) : Nat :=
  if 40 < q then (q / 10) * (q / 4) + (q / 20) * (q / 4) + (q / 8) * (q / 3) else 0

theorem thinGrid_length (q : Nat) : (thinGrid q).length = thinL q := by
  unfold thinGrid thinL
  split
  · simp only [List.length_append, rect_length]
  · rfl

theorem thinGrid_mem {q : Nat} {v : List Nat} (hv : v ∈ thinGrid q) :
    40 < q ∧ ∃ a b, v = [a, b] ∧
      ((10 * a < q ∧ 4 * b < q) ∨ (q ≤ 2 * a ∧ 20 * a < 11 * q ∧ 4 * b < q) ∨
        (7 * q ≤ 20 * a ∧ 2 * a < q ∧ 3 * q ≤ 10 * b ∧ 4 * b < 3 * q)) := by
  unfold thinGrid at hv
  split at hv
  · refine ⟨by assumption, ?_⟩
    simp only [List.mem_append] at hv
    rcases hv with (hv | hv) | hv <;> obtain ⟨i, j, rfl, hi, hj⟩ := rect_mem hv
    · exact ⟨_, _, rfl, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨_, _, rfl, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · exact ⟨_, _, rfl, Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩)⟩
  · simp at hv

theorem thinGrid_nodup (q : Nat) : (thinGrid q).Nodup := by
  unfold thinGrid
  split
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨rect_nodup _ _ _ _, rect_nodup _ _ _ _, ?_⟩, rect_nodup _ _ _ _, ?_⟩
    · intro u hu w hw he
      obtain ⟨i, j, rfl, hi, hj⟩ := rect_mem hu
      obtain ⟨i', j', rfl, hi', hj'⟩ := rect_mem hw
      simp only [List.cons.injEq] at he; omega
    · intro u hu w hw he
      obtain ⟨i', j', rfl, hi', hj'⟩ := rect_mem hw
      rw [List.mem_append] at hu
      rcases hu with hu | hu <;> obtain ⟨i, j, rfl, hi, hj⟩ := rect_mem hu <;>
        simp only [List.cons.injEq] at he <;> omega
  · exact List.nodup_nil

theorem thinGrid_grid {q : Nat} : ∀ v ∈ thinGrid q, GreenWolfFiniteTransfer.InGrid q 2 v := by
  intro v hv
  obtain ⟨hq, a, b, rfl, h⟩ := thinGrid_mem hv
  refine ⟨rfl, fun c hc => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> omega

theorem thinGrid_in {q : Nat} : ∀ v ∈ thinGrid q, EThin (gridPt q 2 v) := by
  intro v hv
  obtain ⟨hq, a, b, rfl, h⟩ := thinGrid_mem hv
  have hq0 : 0 < q := by omega
  have e0 : gridPt q 2 [a, b] 0 = (a : Rat) / q := by simp [gridPt]
  have e1 : gridPt q 2 [a, b] 1 = (b : Rat) / q := by simp [gridPt]
  have ha0 : (0 : Rat) ≤ (a : Rat) / q := le_div_lit hq0 (by have := castLe (Nat.zero_le a); grind)
  have hb0 : (0 : Rat) ≤ (b : Rat) / q := le_div_lit hq0 (by have := castLe (Nat.zero_le b); grind)
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · have c1 := castLt h1; have c2 := castLt h2
    simp only [Rat.natCast_mul] at c1 c2
    apply ethin_low <;> (try simp only [e0, e1])
    all_goals first | assumption | exact div_lt_lit hq0 (by grind)
  · have c1 := castLe h1; have c2 := castLt h2; have c3 := castLt h3
    simp only [Rat.natCast_mul] at c1 c2 c3
    apply ethin_low1 <;> (try simp only [e0, e1])
    all_goals first | assumption | exact div_lt_lit hq0 (by grind) | exact le_div_lit hq0 (by grind)
  · have c1 := castLe h1; have c2 := castLt h2; have c3 := castLe h3; have c4 := castLt h4
    simp only [Rat.natCast_mul] at c1 c2 c3 c4
    apply ethin_high <;> (try simp only [e0, e1])
    all_goals first | assumption | exact div_lt_lit hq0 (by grind) | exact le_div_lit hq0 (by grind)

/-- **THEOREM (`ethin_block_family`, H-count + H-disc + H-base on `E_th`, unconditional).** -/
theorem ethin_block_family :
    BlockPotentialFamily 2 thinL (fun q => discBound q 5) 1 :=
  rational_potential_block_family ethin_potential thinL (fun q _ =>
    ⟨thinGrid q, thinGrid_nodup q, thinGrid_grid, thinGrid_in,
      Nat.le_of_eq (thinGrid_length q).symm⟩)

theorem discBound_five (q : Nat) : discBound q 5 = q * q * 5 := by
  unfold discBound
  have e1 : (((q * q * 5 : Nat) : Int) : Rat) ≤ (q : Rat) * q * 5 := by
    rw [Rat.intCast_natCast]; simp only [Rat.natCast_mul]; grind
  have e2 : (q : Rat) * q * 5 < (((q * q * 5 + 1 : Nat) : Int) : Rat) := by
    rw [Rat.intCast_natCast]; simp only [Rat.natCast_add, Rat.natCast_mul]; grind
  have f1 := Rat.le_floor_iff.2 e1
  have f2 := Rat.floor_lt_iff.2 e2
  omega

/-- **THEOREM (`ethin_floor_transfer`, unconditional finite inequality on the thinned `d = 2`
    floor).** For prime `q > N`, `1 ≤ D`, `1 ≤ W`, `2W + k ≤ D²`, `N (2D-1)^{2k} < q^{2k}`:
    `N · (thinL q)^k ≤ (5 k q² / W + 1) · (q^{2k} · r 3 N)`. -/
theorem ethin_floor_transfer {q k N D W : Nat} (hq : IsPrimeNat q) (hNq : N < q) (hD : 1 ≤ D)
    (hW : 1 ≤ W) (hWD : 2 * W + k ≤ D * D) (hbox : N * (2 * D - 1) ^ (k * 2) < q ^ (k * 2)) :
    N * (thinL q) ^ k ≤ (k * (q * q * 5) / W + 1) * (q ^ (k * 2) * r 3 N) := by
  have h := rational_potential_transfer ethin_potential thinL (fun q _ =>
    ⟨thinGrid q, thinGrid_nodup q, thinGrid_grid, thinGrid_in,
      Nat.le_of_eq (thinGrid_length q).symm⟩) hq hNq hD hW hWD hbox
  rw [discBound_five] at h
  exact h

/-! ## A concrete instance: `20 ≤ r 3 (10^10)` -/

/-- Binary-split trial division: `true` only if no `m ∈ [lo, lo+len)` divides `q`. -/
def chk (q : Nat) : Nat → Nat → Nat → Bool
  | 0, lo, len => (List.range' lo len).all (fun m => q % m != 0)
  | f + 1, lo, len =>
    if len ≤ 32 then (List.range' lo len).all (fun m => q % m != 0)
    else chk q f lo (len / 2) && chk q f (lo + len / 2) (len - len / 2)

theorem chk_leaf {q lo len : Nat} (h : (List.range' lo len).all (fun m => q % m != 0) = true) :
    ∀ m, lo ≤ m → m < lo + len → q % m ≠ 0 := by
  intro m h1 h2
  have := List.all_eq_true.1 h m (by rw [List.mem_range'_1]; omega)
  simpa using this

theorem chk_sound (q : Nat) : ∀ f lo len, chk q f lo len = true →
    ∀ m, lo ≤ m → m < lo + len → q % m ≠ 0 := by
  intro f
  induction f with
  | zero => intro lo len h; exact chk_leaf h
  | succ f ih =>
    intro lo len h m h1 h2
    unfold chk at h
    split at h
    · exact chk_leaf h m h1 h2
    · rw [Bool.and_eq_true] at h
      by_cases hm : m < lo + len / 2
      · exact ih lo (len / 2) h.1 m h1 hm
      · exact ih (lo + len / 2) (len - len / 2) h.2 m (by omega) (by omega)

theorem isPrime_of_chk {q s f : Nat} (h2 : 2 ≤ q) (hs : q < (s + 1) * (s + 1))
    (hc : chk q f 2 (s - 1) = true) : IsPrimeNat q := by
  refine ⟨h2, fun d hd => Classical.byContradiction fun hne => ?_⟩
  obtain ⟨e, he⟩ := hd
  have hd0 : d ≠ 0 := by intro h0; subst h0; omega
  have he0 : e ≠ 0 := by intro h0; subst h0; omega
  have hd1 : d ≠ 1 := fun h => hne (Or.inl h)
  have he1 : e ≠ 1 := fun h => hne (Or.inr (by subst h; omega))
  have key : ∃ m, 2 ≤ m ∧ m ≤ s ∧ q % m = 0 := by
    by_cases hds : d ≤ s
    · exact ⟨d, by omega, hds, by rw [he]; exact Nat.mul_mod_right d e⟩
    · by_cases hes : e ≤ s
      · exact ⟨e, by omega, hes, by rw [he]; exact Nat.mul_mod_left d e⟩
      · have := Nat.mul_le_mul (show s + 1 ≤ d by omega) (show s + 1 ≤ e by omega)
        omega
  obtain ⟨m, hm2, hms, hm0⟩ := key
  exact chk_sound q f 2 (s - 1) hc m hm2 (by omega) hm0

set_option maxRecDepth 100000 in
theorem prime_10000000019 : IsPrimeNat 10000000019 :=
  isPrime_of_chk (s := 100000) (f := 20) (by decide) (by decide) (by decide)

theorem thinL_value : thinL 10000000019 = 7916666688916666682 := by decide

/-- **THEOREM (`r3_ten_pow_ten_ge_20`, unconditional, kernel-checked).** The thinned `d = 2`
    floor chain at `q = 10000000019`, `k = 3`, `N = 10^10`, `D = 107721735`,
    `W = 5801986095705111` gives `20 ≤ r 3 (10^10)`. Far weaker than elementary constructions
    (base-3 digit sets alone give about `2·10^6`); it is a non-vacuity instance of the
    unconditional H-base + H-count + H-disc chain for one thinned floor, and says nothing about
    Behrend's `2.355` or the target `C' < 2.15549`. -/
theorem r3_ten_pow_ten_ge_20 : 20 ≤ r 3 10000000000 := by
  have h := ethin_floor_transfer (q := 10000000019) (k := 3) (N := 10000000000) (D := 107721735)
    (W := 5801986095705111) prime_10000000019 (by decide) (by decide) (by decide) (by decide)
    (by decide)
  rw [thinL_value] at h
  have h' : 10000000000 * 7916666688916666682 ^ 3 ≤
      (3 * (10000000019 * 10000000019 * 5) / 5801986095705111 + 1) * 10000000019 ^ (3 * 2) *
        r 3 10000000000 := by
    rw [Nat.mul_assoc]; exact h
  simp only [Nat.reduceMul, Nat.reduceDiv, Nat.reducePow, Nat.reduceAdd] at h'
  omega

/-- Non-vacuity: at `q = 41` the explicit list is non-empty (125 grid points), its first point
    lies in `E_th`, and the potential inequality is instantiated on a genuine triple. -/
theorem ethin_nonvacuous :
    (thinGrid 41).length = 125 ∧ EThin (gridPt 41 2 [0, 0]) ∧
      2 * ethinPot (gridPt 41 2 [0, 0]) + normSq (gridPt 41 2 [0, 0]) (gridPt 41 2 [0, 0]) ≤
        ethinPot (gridPt 41 2 [0, 0]) + ethinPot (gridPt 41 2 [0, 0]) := by
  have hm : [0, 0] ∈ thinGrid 41 := by decide
  have he := thinGrid_in [0, 0] hm
  refine ⟨by rw [thinGrid_length]; decide, he, ethin_potential.pot_ineq _ _ _ he he he ?_⟩
  intro i; unfold Cong3AP1; left; grind

end ThinnedTowerPotential
#print axioms ThinnedTowerPotential.ethin_pot_ineq
#print axioms ThinnedTowerPotential.ethin_potential
#print axioms ThinnedTowerPotential.ethin_isBlock
#print axioms ThinnedTowerPotential.thinGrid_in
#print axioms ThinnedTowerPotential.ethin_block_family
#print axioms ThinnedTowerPotential.discBound_five
#print axioms ThinnedTowerPotential.ethin_floor_transfer
#print axioms ThinnedTowerPotential.prime_10000000019
#print axioms ThinnedTowerPotential.r3_ten_pow_ten_ge_20
#print axioms ThinnedTowerPotential.ethin_nonvacuous
