-- SPDX-License-Identifier: Apache-2.0
import HigherOrderLasserreBarrier
import Lasserre2LinearBarrier

/-!
# Universal Critical-Boundary (`k = r + 1`) Lasserre Linear Blindness & Complete Half-Plane Closure (`k ≥ r + 1`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) formalization sealing the exact critical
boundary `k = r + 1` where pure Bernoulli moments fail due to `Θ(N)` `(1, r)` row degree
(`HigherOrderLasserreBarrier.pure_bernoulli_unbounded_degree_at_k_eq_r_plus_1`), and uniting
with `HigherOrderLasserreBarrier` (`k ≥ r + 2`) and `Lasserre2LinearBarrier` (`r = 2, k = 3`)
to close the **entire closed half-plane `k ≥ max(3, r + 1)`** of the Lasserre/SoS hierarchy on
`k`-AP hypergraphs `H_k(N)`.

## Main Machine-Checked Theorems
1. `critical_boundary_lasserre_linear_barrier`: For EVERY `r ≥ 3`, EVERY `(r + 1)`-uniform
   hypergraph with pair-codegree `≤ Δ₂` and twin-completion bound `≤ Δ_twin`, and EVERY `N : Nat`,
   `L_r(H) ≥ L_r^+(H) ≥ N / q_crit(r, Δ₂, Δ_twin)`.
2. `lasserre_critical_diagonal_all_r_ge_3`: For EVERY `r ≥ 3` and EVERY `N : Nat`,
   `L_r(H_{r+1}(N)) ≥ L_r^+(H_{r+1}(N)) ≥ N / q_diag(r)`.
3. Concrete frontier specializations:
   - `lasserre3_H4_linear_barrier_all_N`: **Degree-6 SoS on 4-APs** `L_3^+(H_4(N)) ≥ c_3 · N` (`∀ N`),
   - `lasserre4_H5_linear_barrier_all_N`: **Degree-8 SoS on 5-APs** `L_4^+(H_5(N)) ≥ c_4 · N` (`∀ N`),
   - `lasserre5_H6_linear_barrier_all_N`: **Degree-10 SoS on 6-APs** `L_5^+(H_6(N)) ≥ c_5 · N` (`∀ N`).
4. `lasserre_halfplane_linear_blindness`: **Complete Half-Plane Closure (`∀ r ≥ 1, k ≥ max 3 (r + 1), N`)**
   directly on `HigherOrderLasserreBarrier.FeasibleLasserre (HasKAP k) N r`.
5. `subdiagonal_pair_unbounded_degree`: Sharp obstruction at `k = r` (`L_3(H_3)` and below),
   exhibiting `Θ(N)` degree even at `|A| = 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CriticalLasserreLinearBarrier

open HigherOrderLasserreBarrier

/-! ## Section 1. Elementary List, Erase, Set-Difference, and Pairwise Helpers -/

theorem pairwise_erase {L : List Nat} (hp : L.Pairwise (· < ·)) (x : Nat) :
    (L.erase x).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    simp only [List.erase_cons]
    by_cases hax : a == x
    · simp only [hax, ↓reduceIte]; exact hp.2
    · simp only [hax, Bool.false_eq_true, ↓reduceIte]
      refine List.pairwise_cons.mpr ⟨?_, ih hp.2⟩
      intro y hy
      exact hp.1 y (List.mem_of_mem_erase hy)

theorem not_mem_erase_of_nodup {L : List Nat} (hnd : L.Nodup) (x : Nat) :
    x ∉ L.erase x := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.erase_cons]
    by_cases hax : a == x
    · have hEq : a = x := beq_iff_eq.mp hax
      subst hEq
      simp only [hax, ↓reduceIte]
      exact hnd.1
    · simp only [hax, Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨fun h => hax (beq_iff_eq.mpr h.symm), ih hnd.2⟩

theorem mem_erase_iff_of_nodup {L : List Nat} (hnd : L.Nodup) {x y : Nat} :
    y ∈ L.erase x ↔ y ∈ L ∧ y ≠ x := by
  constructor
  · intro hy
    refine ⟨List.mem_of_mem_erase hy, ?_⟩
    intro hEq; subst hEq
    exact not_mem_erase_of_nodup hnd y hy
  · rintro ⟨hy, hne⟩
    exact (List.mem_erase_of_ne hne).mpr hy

theorem length_erase_of_mem_lt {L : List Nat} {x : Nat} (hx : x ∈ L) :
    (L.erase x).length + 1 = L.length := by
  have h1 := List.length_erase_of_mem hx
  have hpos : 1 ≤ L.length := by
    cases L with
    | nil => nomatch hx
    | cons _ _ => simp
  omega

theorem pairwise_eq_of_mem_iff {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (heq : ∀ x, x ∈ A ↔ x ∈ B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b _ => exact nomatch ((heq b).mpr (List.mem_cons_self ..))
  | cons a as ih =>
    rw [List.pairwise_cons] at hA
    cases B with
    | nil => exact nomatch ((heq a).mp (List.mem_cons_self ..))
    | cons b bs =>
      rw [List.pairwise_cons] at hB
      have hab : a = b := by
        have haB : a ∈ b :: bs := (heq a).mp (List.mem_cons_self ..)
        have hbA : b ∈ a :: as := (heq b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp haB with rfl | habs
        · rfl
        · rcases List.mem_cons.mp hbA with rfl | hbas
          · rfl
          · have h1 := hB.1 a habs
            have h2 := hA.1 b hbas
            omega
      subst hab
      congr 1
      apply ih hA.2 hB.2
      intro x
      constructor
      · intro hx
        have hlt : a < x := hA.1 x hx
        have hmem : x ∈ a :: bs := (heq x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hmem with rfl | h
        · omega
        · exact h
      · intro hx
        have hlt : a < x := hB.1 x hx
        have hmem : x ∈ a :: as := (heq x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hmem with rfl | h
        · omega
        · exact h

theorem insertSorted_pairwise {L : List Nat} (hp : L.Pairwise (· < ·)) (y : Nat) :
    (insertSorted y L).Pairwise (· < ·) := by
  induction L with
  | nil => exact List.pairwise_singleton _ _
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    unfold insertSorted
    by_cases h1 : y < a
    · rw [ite_eq_left h1]
      exact List.pairwise_cons.mpr ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hzas
        · exact h1
        · exact Nat.lt_trans h1 (hp.1 z hzas), List.pairwise_cons.mpr hp⟩
    · rw [ite_eq_right h1]
      by_cases h2 : y = a
      · rw [ite_eq_left h2]; exact List.pairwise_cons.mpr hp
      · rw [ite_eq_right h2]
        refine List.pairwise_cons.mpr ⟨?_, ih hp.2⟩
        intro z hz
        rcases (mem_insertSorted y z as).mp hz with rfl | hzas
        · omega
        · exact hp.1 z hzas

theorem insertSorted_length_of_not_mem {L : List Nat} {y : Nat} (hnot : y ∉ L) :
    (insertSorted y L).length = L.length + 1 := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    unfold insertSorted
    have hne : y ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : y ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
    by_cases h1 : y < a
    · rw [ite_eq_left h1]; simp
    · rw [ite_eq_right h1, ite_eq_right hne]; simp [ih hnot']

theorem erase_insertSorted_eq {L : List Nat} (hp : L.Pairwise (· < ·)) {y : Nat} (hnot : y ∉ L) :
    (insertSorted y L).erase y = L := by
  apply pairwise_eq_of_mem_iff (pairwise_erase (insertSorted_pairwise hp y) y) hp
  intro z
  rw [mem_erase_iff_of_nodup (pairwise_lt_nodup (insertSorted_pairwise hp y)), mem_insertSorted]
  constructor
  · rintro ⟨rfl | hz, hne⟩
    · exact absurd rfl hne
    · exact hz
  · intro hz
    exact ⟨Or.inr hz, fun h => hnot (h ▸ hz)⟩

theorem length_unionSorted_disjoint {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hdisj : ∀ x, x ∈ A → x ∉ B) :
    (unionSorted A B).length = A.length + B.length := by
  have hint : (interSorted A B).length = 0 := by
    cases h : interSorted A B with
    | nil => rfl
    | cons x _ =>
      have hx : x ∈ interSorted A B := h ▸ List.mem_cons_self ..
      have ⟨hxA, hxB⟩ := mem_interSorted.mp hx
      exact absurd hxB (hdisj x hxA)
  have hu := length_union_add_inter hA hB
  omega

theorem diffSorted_unionSorted_left {A B : List Nat}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hdisj : ∀ x, x ∈ A → x ∉ B) :
    diffSorted (unionSorted A B) A = B := by
  apply pairwise_eq_of_mem_iff (diffSorted_pairwise (unionSorted_pairwise hA hB)) hB
  intro x
  rw [mem_diffSorted, mem_unionSorted]
  constructor
  · rintro ⟨hxA | hxB, hnotA⟩
    · exact absurd hxA hnotA
    · exact hxB
  · intro hxB
    exact ⟨Or.inr hxB, fun hxA => hdisj x hxA hxB⟩

def pairsOf : List Nat → List (Nat × Nat)
  | [] => []
  | a :: as => as.map (fun b => (a, b)) ++ pairsOf as

theorem mem_pairsOf {L : List Nat} (hp : L.Pairwise (· < ·)) {u v : Nat} :
    (u, v) ∈ pairsOf L ↔ u ∈ L ∧ v ∈ L ∧ u < v := by
  induction L with
  | nil => simp [pairsOf]
  | cons a as ih =>
    rw [List.pairwise_cons] at hp
    simp only [pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq, ih hp.2]
    constructor
    · rintro (⟨b, hb, rfl, rfl⟩ | ⟨hu, hv, huv⟩)
      · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem a hb, hp.1 b hb⟩
      · exact ⟨List.mem_cons_of_mem a hu, List.mem_cons_of_mem a hv, huv⟩
    · rintro ⟨hu, hv, huv⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · omega
        · exact Or.inl ⟨v, hv', rfl, rfl⟩
      · rcases List.mem_cons.mp hv with rfl | hv'
        · have := hp.1 u hu'; omega
        · exact Or.inr ⟨hu', hv', huv⟩

theorem pairsOf_length_le (L : List Nat) : (pairsOf L).length ≤ L.length * L.length := by
  induction L with
  | nil => simp [pairsOf]
  | cons a as ih =>
    simp only [pairsOf, List.length_append, List.length_map, List.length_cons]
    have : as.length + as.length * as.length ≤ (as.length + 1) * (as.length + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    omega

theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ L, (f x).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem filter_length_le_of_subset {α : Type} [DecidableEq α]
    {L M : List α} (hL : L.Nodup) (P : α → Bool)
    (hsub : ∀ x ∈ L, P x = true → x ∈ M) :
    (L.filter P).length ≤ M.length := by
  have hnd : (L.filter P).Nodup := hL.filter P
  exact nodup_length_le_of_subset (L.filter P) M hnd (fun x hx => by
    have ⟨hxL, hPx⟩ := List.mem_filter.mp hx
    exact hsub x hxL hPx)

theorem two_distinct_mem_of_length_ge_two {L : List Nat} (hp : L.Pairwise (· < ·)) (h2 : 2 ≤ L.length) :
    ∃ u v : Nat, u ∈ L ∧ v ∈ L ∧ u < v := by
  cases L with
  | nil => simp at h2
  | cons a as =>
    cases as with
    | nil => simp at h2
    | cons b bs =>
      rw [List.pairwise_cons] at hp
      exact ⟨a, b, List.mem_cons_self .., List.mem_cons_of_mem a (List.mem_cons_self ..),
        hp.1 b (List.mem_cons_self ..)⟩

theorem exists_other_mem {L : List Nat} (hp : L.Pairwise (· < ·)) (h2 : 2 ≤ L.length) (a : Nat) :
    ∃ b : Nat, b ∈ L ∧ b ≠ a := by
  obtain ⟨u, v, hu, hv, huv⟩ := two_distinct_mem_of_length_ge_two hp h2
  by_cases hua : u = a
  · exact ⟨v, hv, by omega⟩
  · exact ⟨u, hu, hua⟩

theorem one_pow_int (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Int.pow_succ, ih]; decide

/-! ## Section 2. Critical-Boundary Hypergraph Structure & Twin-Completion Rigidity for `H_{r+1}(N)` -/

structure CriticalBoundaryHypergraph (r Δ₂ Δ_twin : Nat) (badB : List Nat → Bool)
    extends BoundedCodegreeHypergraph (r + 1) Δ₂ badB where
  twinCompletions : Nat → Nat → List (List Nat)
  twinCompletions_len : ∀ u v, u < v → (twinCompletions u v).length ≤ Δ_twin
  twinCompletions_complete :
    ∀ u v : Nat, ∀ B : List Nat,
      u < v → B.Pairwise (· < ·) → B.length = r → u ∉ B → v ∉ B →
      (∃ E₁, isEdge E₁ ∧ ∀ x, x ∈ E₁ ↔ x = u ∨ x ∈ B) →
      (∃ E₂, isEdge E₂ ∧ ∀ x, x ∈ E₂ ↔ x = v ∨ x ∈ B) →
      B ∈ twinCompletions u v

def kapTwinCompletions (r u v : Nat) : List (List Nat) :=
  if u < v ∧ (v - u) % (r + 1) = 0 then
    let d := (v - u) / (r + 1)
    [(List.range r).map (fun t => u + (t + 1) * d)]
  else []

theorem kapTwinCompletions_len (r u v : Nat) : (kapTwinCompletions r u v).length ≤ 1 := by
  unfold kapTwinCompletions; split <;> simp

private theorem ap_twin_endpoints {r a₁ d₁ a₂ d₂ u v : Nat} {B : List Nat}
    (hr : 3 ≤ r) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (huv : u < v)
    (huB : u ∉ B) (hvB : v ∉ B)
    (hE₁ : ∀ x, x ∈ (List.range (r + 1)).map (fun t => a₁ + t * d₁) ↔ x = u ∨ x ∈ B)
    (hE₂ : ∀ x, x ∈ (List.range (r + 1)).map (fun t => a₂ + t * d₂) ↔ x = v ∨ x ∈ B) :
    d₁ = d₂ ∧ u = a₁ ∧ v = a₁ + (r + 1) * d₁ ∧
    (∀ x, x ∈ B ↔ x ∈ (List.range r).map (fun t => u + (t + 1) * d₁)) := by
  have memAP : ∀ a d x, x ∈ (List.range (r + 1)).map (fun t => a + t * d) ↔
      ∃ t, t < r + 1 ∧ a + t * d = x := by
    intro a d x; simp only [List.mem_map, List.mem_range]
  obtain ⟨iu, hiu, hiu_eq⟩ := (memAP a₁ d₁ u).mp ((hE₁ u).mpr (Or.inl rfl))
  obtain ⟨iv, hiv, hiv_eq⟩ := (memAP a₂ d₂ v).mp ((hE₂ v).mpr (Or.inl rfl))
  have hB_in_E₂ : ∀ t, t < r + 1 → t ≠ iu → ∃ s, s < r + 1 ∧ s ≠ iv ∧ a₂ + s * d₂ = a₁ + t * d₁ := by
    intro t ht hne
    have hmem1 : a₁ + t * d₁ ∈ (List.range (r + 1)).map (fun j => a₁ + j * d₁) :=
      (memAP a₁ d₁ _).mpr ⟨t, ht, rfl⟩
    have hmemB : a₁ + t * d₁ ∈ B := by
      rcases (hE₁ _).mp hmem1 with heq | hB
      · exact absurd (Nat.eq_of_mul_eq_mul_right hd₁ (by omega)) hne
      · exact hB
    obtain ⟨s, hs, hs_eq⟩ := (memAP a₂ d₂ _).mp ((hE₂ _).mpr (Or.inr hmemB))
    refine ⟨s, hs, ?_, hs_eq⟩
    intro hse; subst hse; rw [hiv_eq] at hs_eq; exact hvB (hs_eq ▸ hmemB)
  have hB_in_E₁ : ∀ s, s < r + 1 → s ≠ iv → ∃ t, t < r + 1 ∧ t ≠ iu ∧ a₁ + t * d₁ = a₂ + s * d₂ := by
    intro s hs hne
    have hmem2 : a₂ + s * d₂ ∈ (List.range (r + 1)).map (fun j => a₂ + j * d₂) :=
      (memAP a₂ d₂ _).mpr ⟨s, hs, rfl⟩
    have hmemB : a₂ + s * d₂ ∈ B := by
      rcases (hE₂ _).mp hmem2 with heq | hB
      · exact absurd (Nat.eq_of_mul_eq_mul_right hd₂ (by omega)) hne
      · exact hB
    obtain ⟨t, ht, ht_eq⟩ := (memAP a₁ d₁ _).mp ((hE₁ _).mpr (Or.inr hmemB))
    refine ⟨t, ht, ?_, ht_eq⟩
    intro hte; subst hte; rw [hiu_eq] at ht_eq; exact huB (ht_eq ▸ hmemB)
  have hex_consec1 : ∃ t, t + 1 < r + 1 ∧ t ≠ iu ∧ t + 1 ≠ iu := by
    by_cases h0 : iu = 0
    · exact ⟨1, by omega, by omega, by omega⟩
    · by_cases h1 : iu = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega⟩
  have hd₂_le_d₁ : d₂ ≤ d₁ := by
    obtain ⟨t, ht, hne0, hne1⟩ := hex_consec1
    obtain ⟨s0, _, _, hs0⟩ := hB_in_E₂ t (by omega) hne0
    obtain ⟨s1, _, _, hs1⟩ := hB_in_E₂ (t + 1) ht hne1
    have hlt : a₂ + s0 * d₂ < a₂ + s1 * d₂ := by rw [hs0, hs1, Nat.add_mul, Nat.one_mul]; omega
    have hs_lt : s0 < s1 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul_right d₂ (show s1 ≤ s0 by omega); omega
    have hdiff : (s1 - s0) * d₂ = d₁ := by
      have h1 : s0 * d₂ + (s1 - s0) * d₂ = s1 * d₂ := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (t + 1) * d₁ = t * d₁ + d₁ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have := Nat.mul_le_mul_right d₂ (show 1 ≤ s1 - s0 by omega)
    rw [Nat.one_mul, hdiff] at this; exact this
  have hex_consec2 : ∃ s, s + 1 < r + 1 ∧ s ≠ iv ∧ s + 1 ≠ iv := by
    by_cases h0 : iv = 0
    · exact ⟨1, by omega, by omega, by omega⟩
    · by_cases h1 : iv = 1
      · exact ⟨2, by omega, by omega, by omega⟩
      · exact ⟨0, by omega, by omega, by omega⟩
  have hd₁_le_d₂ : d₁ ≤ d₂ := by
    obtain ⟨s, hs, hne0, hne1⟩ := hex_consec2
    obtain ⟨t0, _, _, ht0⟩ := hB_in_E₁ s (by omega) hne0
    obtain ⟨t1, _, _, ht1⟩ := hB_in_E₁ (s + 1) hs hne1
    have hlt : a₁ + t0 * d₁ < a₁ + t1 * d₁ := by rw [ht0, ht1, Nat.add_mul, Nat.one_mul]; omega
    have ht_lt : t0 < t1 := Classical.byContradiction fun hge => by
      have := Nat.mul_le_mul_right d₁ (show t1 ≤ t0 by omega); omega
    have hdiff : (t1 - t0) * d₁ = d₂ := by
      have h1 : t0 * d₁ + (t1 - t0) * d₁ = t1 * d₁ := by rw [← Nat.add_mul]; congr 1; omega
      have h2 : (s + 1) * d₂ = s * d₂ + d₂ := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have := Nat.mul_le_mul_right d₁ (show 1 ≤ t1 - t0 by omega)
    rw [Nat.one_mul, hdiff] at this; exact this
  have hd_eq : d₁ = d₂ := Nat.le_antisymm hd₁_le_d₂ hd₂_le_d₁
  subst hd_eq
  have ha_ne : a₁ ≠ a₂ := by
    intro hEq; subst hEq
    rcases (hE₁ v).mp ((hE₂ v).mpr (Or.inl rfl)) with hvu | hvB'
    · omega
    · exact hvB hvB'
  have ha_step : a₂ = a₁ + d₁ := by
    obtain ⟨t0, ht0, hne0, _⟩ := hex_consec1
    obtain ⟨s0, hs0, _, hEq0⟩ := hB_in_E₂ t0 (by omega) hne0
    by_cases hlt : a₁ < a₂
    · have hiu0 : iu = 0 := Classical.byContradiction fun hne => by
        obtain ⟨s, _, _, hs_eq⟩ := hB_in_E₂ 0 (by omega) (fun h => hne h.symm)
        simp only [Nat.zero_mul, Nat.add_zero] at hs_eq; omega
      obtain ⟨s1, _, _, hs1_eq⟩ := hB_in_E₂ 1 (by omega) (by omega)
      simp only [Nat.one_mul] at hs1_eq
      have hs0_lt_t0 : s0 < t0 := Classical.byContradiction fun hge => by
        have := Nat.mul_le_mul_right d₁ (show t0 ≤ s0 by omega); omega
      have ha2_ge : a₁ + d₁ ≤ a₂ := by
        have h1 : s0 * d₁ + (t0 - s0) * d₁ = t0 * d₁ := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : 1 * d₁ ≤ (t0 - s0) * d₁ := Nat.mul_le_mul_right d₁ (by omega)
        rw [Nat.one_mul] at h2; omega
      omega
    · have hiv0 : iv = 0 := Classical.byContradiction fun hne => by
        obtain ⟨t, _, _, ht_eq⟩ := hB_in_E₁ 0 (by omega) (fun h => hne h.symm)
        simp only [Nat.zero_mul, Nat.add_zero] at ht_eq; omega
      have hv_eq_a2 : v = a₂ := by rw [← hiv_eq, hiv0, Nat.zero_mul, Nat.add_zero]
      omega
  have hiu0 : iu = 0 := Classical.byContradiction fun hne => by
    obtain ⟨s, _, _, hs_eq⟩ := hB_in_E₂ 0 (by omega) (fun h => hne h.symm)
    simp only [Nat.zero_mul, Nat.add_zero] at hs_eq; omega
  have hu_eq : u = a₁ := by rw [← hiu_eq, hiu0, Nat.zero_mul, Nat.add_zero]
  have hiv_r : iv = r := Classical.byContradiction fun hne => by
    obtain ⟨t, ht, _, ht_eq⟩ := hB_in_E₁ r (by omega) (fun h => hne h.symm)
    have h1 : a₁ + d₁ + r * d₁ = a₁ + (r + 1) * d₁ := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : t * d₁ ≤ r * d₁ := Nat.mul_le_mul_right d₁ (by omega)
    have h3 : (r + 1) * d₁ = r * d₁ + d₁ := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hv_eq : v = a₁ + (r + 1) * d₁ := by
    rw [← hiv_eq, hiv_r, ha_step, Nat.add_mul, Nat.one_mul]; omega
  refine ⟨rfl, hu_eq, hv_eq, ?_⟩
  intro x
  rw [List.mem_map]
  constructor
  · intro hxB
    obtain ⟨t, ht, ht_eq⟩ := (memAP a₁ d₁ x).mp ((hE₁ x).mpr (Or.inr hxB))
    have ht_pos : 1 ≤ t := Classical.byContradiction fun h0 => by
      have ht0 : t = 0 := by omega
      subst ht0; simp only [Nat.zero_mul, Nat.add_zero] at ht_eq
      rw [← hu_eq] at ht_eq; exact huB (ht_eq ▸ hxB)
    refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
    have : t - 1 + 1 = t := by omega
    rw [this, hu_eq]; exact ht_eq
  · rintro ⟨t, ht, rfl⟩
    have ht' := List.mem_range.mp ht
    have hm1 : u + (t + 1) * d₁ ∈ (List.range (r + 1)).map (fun j => a₁ + j * d₁) :=
      (memAP a₁ d₁ _).mpr ⟨t + 1, by omega, by rw [hu_eq]⟩
    rcases (hE₁ _).mp hm1 with hEq | hB
    · have hpos : 0 < (t + 1) * d₁ := Nat.mul_pos (by omega) hd₁; omega
    · exact hB

def kapCriticalHypergraph (r : Nat) (hr : 3 ≤ r) :
    CriticalBoundaryHypergraph r ((r + 1) * r / 2) 1 (hasKAPBool (r + 1)) :=
  let base := kapHypergraph (r + 1) (by omega)
  { isEdge := base.isEdge
    edge_len := base.edge_len
    edge_nodup := base.edge_nodup
    bad_iff_exists_edge := base.bad_iff_exists_edge
    edgesThrough := base.edgesThrough
    edgesThrough_len := base.edgesThrough_len
    edgesThrough_elem_len := base.edgesThrough_elem_len
    edgesThrough_complete := base.edgesThrough_complete
    twinCompletions := kapTwinCompletions r
    twinCompletions_len := fun u v _ => kapTwinCompletions_len r u v
    twinCompletions_complete := by
      intro u v B huv hBp hBlen huB hvB h1 h2
      obtain ⟨E₁, hE1is, hE₁⟩ := h1
      obtain ⟨E₂, hE2is, hE₂⟩ := h2
      obtain ⟨a₁, d₁, hd₁, rfl⟩ := hE1is
      obtain ⟨a₂, d₂, hd₂, rfl⟩ := hE2is
      obtain ⟨_, hu_eq, hv_eq, hB_iff⟩ := ap_twin_endpoints hr hd₁ hd₂ huv huB hvB hE₁ hE₂
      have hvu : v - u = (r + 1) * d₁ := by omega
      have hmod : (v - u) % (r + 1) = 0 := by rw [hvu, Nat.mul_mod_right]
      have hdiv : (v - u) / (r + 1) = d₁ := by rw [hvu, Nat.mul_div_right _ (by omega)]
      unfold kapTwinCompletions
      rw [ite_eq_left ⟨huv, hmod⟩]
      simp only [List.mem_singleton, hdiv]
      have hcand_p : ((List.range r).map (fun t => u + (t + 1) * d₁)).Pairwise (· < ·) := by
        have hmap : ∀ L : List Nat, L.Pairwise (· < ·) →
            (L.map (fun t => u + (t + 1) * d₁)).Pairwise (· < ·) := by
          intro L hL
          induction L with
          | nil => exact List.Pairwise.nil
          | cons x xs ih =>
            rw [List.pairwise_cons] at hL
            rw [List.map_cons, List.pairwise_cons]
            refine ⟨?_, ih hL.2⟩
            intro y hy
            rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
            have hmul : (x + 1) * d₁ < (z + 1) * d₁ := Nat.mul_lt_mul_of_pos_right (by have := hL.1 z hz; omega) hd₁
            omega
        exact hmap _ (rangeList_pairwise r)
      exact pairwise_eq_of_mem_iff hBp hcand_p hB_iff }

/-! ## Section 3. Exact `(1, r)` Perturbation Identity & Low-Degree Vanishing -/

theorem deltaInt_eq_zero_of_sum_lt {r : Nat} {q : Int} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hlt : A.length + B.length < r + 1) :
    deltaInt 1 q badB A B = 0 := by
  unfold deltaInt
  apply sumList_eq_zero; intro I hI
  apply sumList_eq_zero; intro J hJ
  obtain ⟨hIp, hIsub⟩ := (mem_powerList_iff hA).mp hI
  obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hB).mp hJ
  have hIlen := nodup_length_le_of_subset I A (pairwise_lt_nodup hIp) hIsub
  have hJlen := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub
  have hu := length_union_add_inter hIp hJp
  cases hb : badB (unionSorted I J) with
  | false => rfl
  | true => have hge := hmin _ (unionSorted_pairwise hIp hJp) hb; omega

theorem deltaInt_one_r_of_mem {r : Nat} {q : Int} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    {z : Nat} {B : List Nat} (hB : B.Pairwise (· < ·)) (hBlen : B.length ≤ r) (hzB : z ∈ B) :
    deltaInt 1 q badB [z] B = 0 := by
  unfold deltaInt
  apply sumList_eq_zero; intro I hI
  apply sumList_eq_zero; intro J hJ
  obtain ⟨hIp, hIsub⟩ := (mem_powerList_iff (List.pairwise_singleton _ z)).mp hI
  obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hB).mp hJ
  have hsubB : ∀ x, x ∈ unionSorted I J → x ∈ B := by
    intro x hx
    rcases (mem_unionSorted I J x).mp hx with hxI | hxJ
    · have hx1 := hIsub x hxI
      simp only [List.mem_singleton] at hx1; subst hx1; exact hzB
    · exact hJsub x hxJ
  have hulen := nodup_length_le_of_subset _ B (pairwise_lt_nodup (unionSorted_pairwise hIp hJp)) hsubB
  cases hb : badB (unionSorted I J) with
  | false => rfl
  | true => have hge := hmin _ (unionSorted_pairwise hIp hJp) hb; omega

theorem deltaInt_one_r_eq {r : Nat} {q : Int} {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    {z : Nat} {B : List Nat} (hB : B.Pairwise (· < ·)) (hBlen : B.length = r) (hzB : z ∉ B) :
    deltaInt 1 q badB [z] B = if badB (insertSorted z B) then 1 else 0 := by
  unfold deltaInt
  have hpz : powerList [z] = [[], [z]] := rfl
  rw [hpz, sumList_cons, sumList_cons, sumList_nil, Int.add_zero]
  have hsum0 : sumList (powerList B) (fun J =>
      if badB (unionSorted [] J) = true then
        (-1 : Int) ^ ([z].length - ([] : List Nat).length + (B.length - J.length)) *
        (1 : Int) ^ ([z].length + B.length - (interSorted [] J).length) *
        q ^ (interSorted [] J).length
      else 0) = 0 := by
    apply sumList_eq_zero; intro J hJ
    obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hB).mp hJ
    have hJlen : J.length ≤ r := by
      have := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub; omega
    have hu : unionSorted [] J = J :=
      pairwise_eq_of_mem_iff (unionSorted_pairwise List.Pairwise.nil hJp) hJp (fun x => by rw [mem_unionSorted]; simp)
    rw [hu]
    cases hb : badB J with
    | false => rfl
    | true => have := hmin J hJp hb; omega
  rw [hsum0, Int.zero_add]
  have hB_mem : B ∈ powerList B := (mem_powerList_iff hB).mpr ⟨hB, fun _ hx => hx⟩
  have hcongr : ∀ J ∈ powerList B,
      (if badB (unionSorted [z] J) = true then
        (-1 : Int) ^ ([z].length - [z].length + (B.length - J.length)) *
        (1 : Int) ^ ([z].length + B.length - (interSorted [z] J).length) *
        q ^ (interSorted [z] J).length
      else 0) =
      if J = B then (if badB (insertSorted z B) = true then 1 else 0) else 0 := by
    intro J hJ
    obtain ⟨hJp, hJsub⟩ := (mem_powerList_iff hB).mp hJ
    have hzJ : z ∉ J := fun h => hzB (hJsub z h)
    have hu_eq : unionSorted [z] J = insertSorted z J := by
      apply pairwise_eq_of_mem_iff
        (unionSorted_pairwise (List.pairwise_singleton _ _) hJp)
        (insertSorted_pairwise hJp z)
      intro x; rw [mem_unionSorted, mem_insertSorted]; simp
    have hint0 : interSorted [z] J = [] := by
      cases h : interSorted [z] J with
      | nil => rfl
      | cons x _ =>
        have ⟨hx1, hx2⟩ := mem_interSorted.mp (h ▸ List.mem_cons_self ..)
        simp only [List.mem_singleton] at hx1; subst hx1; exact absurd hx2 hzJ
    by_cases hJB : J = B
    · subst hJB
      rw [ite_eq_left rfl, hu_eq, hint0]
      simp only [Nat.sub_self, Nat.add_zero, List.length_nil, Int.pow_zero, one_pow_int, Int.mul_one]
    · rw [ite_eq_right hJB, hu_eq]
      have hJlen : J.length < r := by
        have hle := nodup_length_le_of_subset J B (pairwise_lt_nodup hJp) hJsub
        exact Classical.byContradiction fun hge => by
          have hmem_iff : ∀ x, x ∈ J ↔ x ∈ B := by
            intro x
            refine ⟨hJsub x, fun hxB => Classical.byContradiction fun hxJ => ?_⟩
            have hsub' : ∀ y, y ∈ insertSorted x J → y ∈ B := fun y hy => by
              rcases (mem_insertSorted x y J).mp hy with rfl | hyJ
              · exact hxB
              · exact hJsub y hyJ
            have hle' := nodup_length_le_of_subset (insertSorted x J) B
              (pairwise_lt_nodup (insertSorted_pairwise hJp x)) hsub'
            rw [insertSorted_length_of_not_mem hxJ] at hle'; omega
          exact hJB (pairwise_eq_of_mem_iff hJp hB hmem_iff)
      cases hb : badB (insertSorted z J) with
      | false => rfl
      | true =>
        have hge := hmin (insertSorted z J) (insertSorted_pairwise hJp z) hb
        rw [insertSorted_length_of_not_mem hzJ] at hge; omega
  rw [sumList_congr hcongr, sumList_single (powerList_nodup hB) hB_mem]

/-! ## Section 4. Completion-Square Boosted Moment Vector & Exact Integer Quadratic Identity -/

def isComp (N r : Nat) (badB : List Nat → Bool) (z : Nat) (B : List Nat) : Bool :=
  decide (z < N) && decide (B.length = r) && decide (!(z ∈ B)) && badB (insertSorted z B)

def halfPartitions (r : Nat) : List Nat → List (List Nat)
  | [] => []
  | a :: rest => ((powerList rest).filter (fun K => decide (K.length = r - 1))).map (a :: ·)

theorem halfPartitions_nodup {r : Nat} {S : List Nat} (hS : S.Pairwise (· < ·)) :
    (halfPartitions r S).Nodup := by
  cases S with
  | nil => exact List.nodup_nil
  | cons a rest =>
    rw [List.pairwise_cons] at hS
    unfold halfPartitions
    have hnd := (powerList_nodup hS.2).filter (fun K => decide (K.length = r - 1))
    have hmap : ∀ L : List (List Nat), L.Nodup → (L.map (a :: ·)).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        injection heq with _ hxy; subst hxy; exact hL.1 hy
    exact hmap _ hnd

theorem mem_halfPartitions_iff {r : Nat} (hr : 1 ≤ r) {S B₁ : List Nat}
    (hS : S.Pairwise (· < ·)) :
    B₁ ∈ halfPartitions r S ↔
      B₁.Pairwise (· < ·) ∧ B₁.length = r ∧ (∀ x ∈ B₁, x ∈ S) ∧
      ∃ a rest, S = a :: rest ∧ a ∈ B₁ := by
  cases S with
  | nil => simp [halfPartitions]
  | cons a rest =>
    rw [List.pairwise_cons] at hS
    simp only [halfPartitions, List.mem_map, List.mem_filter, mem_powerList_iff hS.2,
      decide_eq_true_eq, List.cons.injEq]
    constructor
    · rintro ⟨K, ⟨⟨hKp, hKsub⟩, hKlen⟩, rfl⟩
      refine ⟨List.pairwise_cons.mpr ⟨fun y hy => hS.1 y (hKsub y hy), hKp⟩,
        by simp; omega, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hxK
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem a (hKsub x hxK), a, rest, ⟨rfl, rfl⟩, List.mem_cons_self ..⟩
    · rintro ⟨hBp, hBlen, hBsub, a', rest', ⟨rfl, rfl⟩, haB⟩
      cases B₁ with
      | nil => simp at haB
      | cons b bs =>
        rw [List.pairwise_cons] at hBp
        have hba : b = a := by
          rcases List.mem_cons.mp (hBsub b (List.mem_cons_self ..)) with rfl | hbrest
          · rfl
          · rcases List.mem_cons.mp haB with rfl | habs
            · rfl
            · have h1 := hS.1 b hbrest; have h2 := hBp.1 a habs; omega
        subst hba
        refine ⟨bs, ⟨⟨hBp.2, fun x hx => ?_⟩, by simp at hBlen; omega⟩, rfl⟩
        rcases List.mem_cons.mp (hBsub x (List.mem_cons_of_mem b hx)) with rfl | hxrest
        · have := hBp.1 x hx; omega
        · exact hxrest

theorem halfPartitions_length_le (r : Nat) (S : List Nat) :
    (halfPartitions r S).length ≤ 2 ^ S.length := by
  cases S with
  | nil => simp [halfPartitions]
  | cons a rest =>
    unfold halfPartitions; rw [List.length_map]
    have h1 := List.length_filter_le (fun K => decide (K.length = r - 1)) (powerList rest)
    rw [powerList_length] at h1
    simp only [List.length_cons, Nat.pow_succ]; omega

def sharedCompPair (N r : Nat) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  sumList (rangeList N) (fun z => if isComp N r badB z A && isComp N r badB z B then 1 else 0)

theorem sharedCompPair_nonneg (N r : Nat) (badB : List Nat → Bool) (A B : List Nat) :
    0 ≤ sharedCompPair N r badB A B :=
  sumList_nonneg (fun _ _ => by split <;> decide)

theorem sharedCompPair_comm (N r : Nat) (badB : List Nat → Bool) (A B : List Nat) :
    sharedCompPair N r badB A B = sharedCompPair N r badB B A := by
  unfold sharedCompPair
  apply sumList_congr; intro z _
  rw [Bool.and_comm]

def boostCount (N r : Nat) (badB : List Nat → Bool) (S : List Nat) : Int :=
  if S.length = 2 * r ∧ badB S = false then
    sumList (halfPartitions r S) (fun B₁ => sharedCompPair N r badB B₁ (diffSorted S B₁))
  else 0

theorem boostCount_nonneg (N r : Nat) (badB : List Nat → Bool) (S : List Nat) :
    0 ≤ boostCount N r badB S := by
  unfold boostCount
  split
  · exact sumList_nonneg (fun B₁ _ => sharedCompPair_nonneg N r badB B₁ _)
  · exact Int.le_refl 0

def critMoment (N r : Nat) (q : Int) (badB : List Nat → Bool) (S : List Nat) : Int :=
  2 * (q - 1) * bernoulliMoment r 1 q badB S + 4 * boostCount N r badB S

theorem critMoment_nonneg (N r : Nat) {q : Int} (hq : 1 ≤ q) (badB : List Nat → Bool) (S : List Nat) :
    0 ≤ critMoment N r q badB S := by
  unfold critMoment
  have h1 : 0 ≤ 2 * (q - 1) * bernoulliMoment r 1 q badB S :=
    Int.mul_nonneg (by omega : 0 ≤ 2 * (q - 1))
      (bernoulliMoment_nonneg (r := r) (p := 1) (q := q) (by decide) (by omega) badB S)
  have h2 : 0 ≤ 4 * boostCount N r badB S :=
    Int.mul_nonneg (by decide : (0 : Int) ≤ 4) (boostCount_nonneg N r badB S)
  omega

theorem mobiusU_of_length_eq_r {N r : Nat} {q : Int} (v : List Nat → Int)
    {A : List Nat} (hA : A ∈ allSubsetsUpTo N r) (hAlen : A.length = r) :
    mobiusU N r 1 q v A = v A := by
  unfold mobiusU
  obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
  have hcongr : ∀ I ∈ allSubsetsUpTo N r,
      (if A.all (fun x => decide (x ∈ I)) = true then
        (1 : Int) ^ (I.length - A.length) * q ^ (r - I.length) * v I
      else 0) = if I = A then v I else 0 := by
    intro I hI
    obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
    by_cases hIA : I = A
    · subst hIA
      have hall : I.all (fun x => decide (x ∈ I)) = true :=
        List.all_eq_true.mpr (fun x hx => decide_eq_true hx)
      rw [ite_eq_left hall, ite_eq_left rfl, hAlen, Nat.sub_self, one_pow_int, Int.pow_zero]; omega
    · rw [ite_eq_right hIA]
      cases hall : A.all (fun x => decide (x ∈ I)) with
      | false => rfl
      | true =>
        have hsub : ∀ x, x ∈ A → x ∈ I := fun x hx =>
          of_decide_eq_true (List.all_eq_true.mp hall x hx)
        have hmem_iff : ∀ x, x ∈ A ↔ x ∈ I := by
          intro x
          refine ⟨hsub x, fun hxI => Classical.byContradiction fun hxA => ?_⟩
          have hsub' : ∀ y, y ∈ insertSorted x A → y ∈ I := fun y hy => by
            rcases (mem_insertSorted x y A).mp hy with rfl | hyA
            · exact hxI
            · exact hsub y hyA
          have hle := nodup_length_le_of_subset _ I
            (pairwise_lt_nodup (insertSorted_pairwise hAc.1 x)) hsub'
          rw [insertSorted_length_of_not_mem hxA] at hle; omega
        exact absurd (pairwise_eq_of_mem_iff hIc.1 hAc.1 (fun x => (hmem_iff x).symm)) hIA
  rw [sumList_congr hcongr, sumList_single (allSubsetsUpTo_nodup N r) hA]

theorem quad_boost_eq_U (N r : Nat) (q : Int) (badB : List Nat → Bool) (v : List Nat → Int) :
    quadLasserre N r (boostCount N r badB) v =
    sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        if A.length = r ∧ B.length = r then
          mobiusU N r 1 q v A * mobiusU N r 1 q v B * boostCount N r badB (unionSorted A B)
        else 0)) := by
  unfold quadLasserre
  apply sumList_congr; intro A hA
  apply sumList_congr; intro B hB
  obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
  obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
  by_cases hrr : A.length = r ∧ B.length = r
  · rw [ite_eq_left hrr, mobiusU_of_length_eq_r v hA hrr.1, mobiusU_of_length_eq_r v hB hrr.2]
  · rw [ite_eq_right hrr]
    have hulen : (unionSorted A B).length < 2 * r := by
      have hu := length_union_add_inter hAc.1 hBc.1; omega
    have hzero : boostCount N r badB (unionSorted A B) = 0 := by
      unfold boostCount; rw [ite_eq_right (by omega)]
    rw [hzero, Int.mul_zero]

def quadComp (N r : Nat) (q : Int) (badB : List Nat → Bool) (v : List Nat → Int) : Int :=
  let U := mobiusU N r 1 q v
  sumList (rangeList N) (fun z =>
    let s := (q - 1) * U [z] -
      2 * sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U B else 0)
    s * s)

theorem quadComp_nonneg (N r : Nat) (q : Int) (badB : List Nat → Bool) (v : List Nat → Int) :
    0 ≤ quadComp N r q badB v :=
  sumList_nonneg (fun _ _ => sq_nonneg _)

theorem quadComp_expand (N r : Nat) (q : Int) (badB : List Nat → Bool) (v : List Nat → Int) :
    let U := mobiusU N r 1 q v
    quadComp N r q badB v =
      (q - 1) * (q - 1) * sumList (rangeList N) (fun z => U [z] * U [z])
      - 4 * (q - 1) * sumList (rangeList N) (fun z =>
          sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0))
      + 4 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B => U A * U B * sharedCompPair N r badB A B)) := by
  intro U; unfold quadComp
  have hterm : ∀ z ∈ rangeList N,
      let S := sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U B else 0)
      ((q - 1) * U [z] - 2 * S) * ((q - 1) * U [z] - 2 * S) =
      (q - 1) * (q - 1) * (U [z] * U [z])
      - 4 * (q - 1) * sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)
      + 4 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            U A * U B * (if isComp N r badB z A && isComp N r badB z B then 1 else 0))) := by
    intro z _; dsimp only
    let S := sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U B else 0)
    have hmid : U [z] * S =
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0) := by
      dsimp only [S]; rw [← sumList_mul_left]
      apply sumList_congr; intro B _; cases isComp N r badB z B <;> simp
    have hsq : S * S =
        sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            U A * U B * (if isComp N r badB z A && isComp N r badB z B then 1 else 0))) := by
      dsimp only [S]; rw [← sumList_mul_right]
      apply sumList_congr; intro A _; rw [← sumList_mul_left]
      apply sumList_congr; intro B _
      cases isComp N r badB z A <;> cases isComp N r badB z B <;> simp
    rw [← hmid, ← hsq]
    have hexp : ∀ a b c : Int, (a * b - 2 * c) * (a * b - 2 * c) =
        a * a * (b * b) - 4 * a * (b * c) + 4 * (c * c) := by
      intro a b c
      have h1 : (a * b - 2 * c) * (a * b - 2 * c) =
          (a * b) * (a * b) - (a * b) * (2 * c) - (2 * c) * (a * b) + (2 * c) * (2 * c) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : (a * b) * (a * b) = a * a * (b * b) := by ac_rfl
      have h3 : (a * b) * (2 * c) = 2 * (a * (b * c)) := by ac_rfl
      have h4 : (2 * c) * (a * b) = 2 * (a * (b * c)) := by ac_rfl
      have h5 : (2 * c) * (2 * c) = 4 * (c * c) := by ac_rfl
      have h6 : 4 * a * (b * c) = 4 * (a * (b * c)) := by ac_rfl
      omega
    exact hexp (q - 1) (U [z]) S
  rw [sumList_congr hterm, sumList_add, sumList_sub]
  have hp1 : sumList (rangeList N) (fun z => (q - 1) * (q - 1) * (U [z] * U [z])) =
      (q - 1) * (q - 1) * sumList (rangeList N) (fun z => U [z] * U [z]) :=
    sumList_mul_left _ _ _
  have hp2 : sumList (rangeList N) (fun z => 4 * (q - 1) *
      sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)) =
      4 * (q - 1) * sumList (rangeList N) (fun z =>
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)) :=
    sumList_mul_left _ _ _
  have hp3 : sumList (rangeList N) (fun z => 4 * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        U A * U B * (if isComp N r badB z A && isComp N r badB z B then 1 else 0)))) =
      4 * sumList (rangeList N) (fun z => sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          U A * U B * (if isComp N r badB z A && isComp N r badB z B then 1 else 0)))) :=
    sumList_mul_left _ _ _
  have hswap : sumList (rangeList N) (fun z =>
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          U A * U B * (if isComp N r badB z A && isComp N r badB z B then 1 else 0)))) =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * sharedCompPair N r badB A B)) := by
    rw [sumList_swap]
    apply sumList_congr; intro A _
    rw [sumList_swap]
    apply sumList_congr; intro B _
    unfold sharedCompPair; rw [← sumList_mul_left]
  rw [hp1, hp2, hp3, hswap]

theorem sum_len1_eq_sum_range (N r : Nat) (hr : 1 ≤ r) (f : List Nat → Int) :
    sumList (allSubsetsUpTo N r) (fun A => if A.length = 1 then f A else 0) =
    sumList (rangeList N) (fun z => f [z]) := by
  have hsub1 : ∀ z ∈ rangeList N, [z] ∈ allSubsetsUpTo N r := fun z hz =>
    mem_allSubsetsUpTo.mpr ⟨⟨List.pairwise_singleton _ z, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact List.mem_range.mp hz⟩, by simp; omega⟩
  have hfilt : ∀ A ∈ allSubsetsUpTo N r,
      (if A.length = 1 then f A else 0) =
      sumList (rangeList N) (fun z => if A = [z] then f A else 0) := by
    intro A hA
    obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
    cases A with
    | nil =>
      simp only [List.length_nil, show ¬ (0 = 1) by decide, ↓reduceIte]
      symm; exact sumList_eq_zero (fun z _ => by simp)
    | cons a as =>
      cases as with
      | nil =>
        have haN : a ∈ rangeList N := List.mem_range.mpr (hAc.2 a (List.mem_cons_self ..))
        simp only [List.length_singleton, ↓reduceIte]
        have hcon : ∀ z ∈ rangeList N, (if [a] = [z] then f [a] else 0) =
            (if z = a then f [a] else 0) := fun z _ => by
          by_cases hza : z = a
          · subst hza; simp
          · simp [hza, show [a] ≠ [z] by intro h; injection h with h'; exact hza h'.symm]
        rw [sumList_congr hcon, sumList_single (pairwise_lt_nodup (rangeList_pairwise N)) haN]
      | cons b bs =>
        simp only [List.length_cons, show ¬ (bs.length + 1 + 1 = 1) by omega, ↓reduceIte]
        symm; exact sumList_eq_zero (fun z _ => by simp)
  rw [sumList_congr hfilt, sumList_swap]
  apply sumList_congr; intro z hz
  have hcon : ∀ A ∈ allSubsetsUpTo N r, (if A = [z] then f A else 0) =
      (if A = [z] then f [z] else 0) := fun A _ => by
    by_cases h : A = [z]
    · subst h; simp
    · simp [h]
  rw [sumList_congr hcon, sumList_single (allSubsetsUpTo_nodup N r) (hsub1 z hz)]

def boostResidual (N r : Nat) (badB : List Nat → Bool) (A B : List Nat) : Int :=
  boostCount N r badB (unionSorted A B) - sharedCompPair N r badB A B

theorem boostResidual_symm (N r : Nat) (badB : List Nat → Bool)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·)) :
    boostResidual N r badB A B = boostResidual N r badB B A := by
  unfold boostResidual
  rw [unionSorted_comm hA hB, sharedCompPair_comm]

theorem quad_crit_decomp (N r : Nat) (hr : 3 ≤ r) {q : Int} (hq : 2 ≤ q)
    {badB : List Nat → Bool}
    (hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length)
    (v : List Nat → Int) :
    let U := mobiusU N r 1 q v
    quadLasserre N r (critMoment N r q badB) v =
      quadComp N r q badB v
      + sumList (allSubsetsUpTo N r) (fun A =>
          if A.length = 0 then 2 * (q - 1) * (U A * U A)
          else if A.length = 1 then (q - 1) * (q - 1) * (U A * U A)
          else if A.length < r then (q - 1) * (q - 1) ^ A.length * (U A * U A)
          else 0)
      + (q - 1) * (
          sumList (allSubsetsUpTo N r) (fun A =>
            if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
          - 2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)))
      + (sumList (allSubsetsUpTo N r) (fun A =>
            if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0)
          + 4 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0))) := by
  intro U
  have hlin : quadLasserre N r (critMoment N r q badB) v =
      2 * (q - 1) * quadLasserre N r (bernoulliMoment r 1 q badB) v +
      4 * quadLasserre N r (boostCount N r badB) v := by
    unfold quadLasserre critMoment
    rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro I _
    rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
    apply sumList_congr; intro J _
    rw [Int.mul_add]
    have e1 : v I * v J * (2 * (q - 1) * bernoulliMoment r 1 q badB (unionSorted I J)) =
        2 * (q - 1) * (v I * v J * bernoulliMoment r 1 q badB (unionSorted I J)) := by ac_rfl
    have e2 : v I * v J * (4 * boostCount N r badB (unionSorted I J)) =
        4 * (v I * v J * boostCount N r badB (unionSorted I J)) := by ac_rfl
    omega
  rw [hlin, quad_bernoulli_mobius_decomp N r (by omega) badB v, quad_boost_eq_U N r q badB v, quadComp_expand]
  have hdel_split :
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) =
      2 * sumList (rangeList N) (fun z =>
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)) +
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) := by
    have hpt : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
        U A * U B * deltaInt 1 q badB A B =
        (if A.length = 1 ∧ B.length = r then U A * U B * deltaInt 1 q badB A B else 0) +
        (if A.length = r ∧ B.length = 1 then U A * U B * deltaInt 1 q badB A B else 0) +
        (if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0) := by
      intro A hA B hB
      obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      by_cases h1r : A.length = 1 ∧ B.length = r
      · have h2 : ¬ (A.length = r ∧ B.length = 1) := by omega
        have h3 : ¬ (2 ≤ A.length ∧ 2 ≤ B.length) := by omega
        rw [ite_eq_left h1r, ite_eq_right h2, ite_eq_right h3]; omega
      · by_cases hr1 : A.length = r ∧ B.length = 1
        · have h3 : ¬ (2 ≤ A.length ∧ 2 ≤ B.length) := by omega
          rw [ite_eq_right h1r, ite_eq_left hr1, ite_eq_right h3]; omega
        · by_cases h22 : 2 ≤ A.length ∧ 2 ≤ B.length
          · rw [ite_eq_right h1r, ite_eq_right hr1, ite_eq_left h22]; omega
          · rw [ite_eq_right h1r, ite_eq_right hr1, ite_eq_right h22]
            have hlt : A.length + B.length < r + 1 := by omega
            rw [deltaInt_eq_zero_of_sum_lt hmin hAc.1 hBc.1 hlt, Int.mul_zero]; rfl
    have hsum3 : sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B => U A * U B * deltaInt 1 q badB A B)) =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = 1 ∧ B.length = r then U A * U B * deltaInt 1 q badB A B else 0)) +
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = 1 then U A * U B * deltaInt 1 q badB A B else 0)) +
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) := by
      rw [← sumList_add, ← sumList_add]
      apply sumList_congr; intro A hA
      rw [← sumList_add, ← sumList_add]
      apply sumList_congr; intro B hB; exact hpt A hA B hB
    rw [hsum3]
    have hsym : sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = 1 then U A * U B * deltaInt 1 q badB A B else 0)) =
      sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = 1 ∧ B.length = r then U A * U B * deltaInt 1 q badB A B else 0)) := by
      rw [sumList_swap]
      apply sumList_congr; intro B hB
      apply sumList_congr; intro A hA
      obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
      obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
      by_cases h1 : B.length = 1 ∧ A.length = r
      · have h2 : A.length = r ∧ B.length = 1 := ⟨h1.2, h1.1⟩
        rw [ite_eq_left h2, ite_eq_left h1, deltaInt_symm 1 q badB hAc.1 hBc.1, Int.mul_comm (U A) (U B)]
      · have h2 : ¬ (A.length = r ∧ B.length = 1) := fun h => h1 ⟨h.2, h.1⟩
        rw [ite_eq_right h2, ite_eq_right h1]
    have h1r_eq : sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = 1 ∧ B.length = r then U A * U B * deltaInt 1 q badB A B else 0)) =
      sumList (rangeList N) (fun z =>
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)) := by
      have hpull : ∀ A ∈ allSubsetsUpTo N r,
          sumList (allSubsetsUpTo N r) (fun B =>
            if A.length = 1 ∧ B.length = r then U A * U B * deltaInt 1 q badB A B else 0) =
          if A.length = 1 then
            sumList (allSubsetsUpTo N r) (fun B =>
              if B.length = r then U A * U B * deltaInt 1 q badB A B else 0)
          else 0 := by
        intro A _
        by_cases h1 : A.length = 1
        · rw [ite_eq_left h1]; apply sumList_congr; intro B _; simp [h1]
        · rw [ite_eq_right h1]; exact sumList_eq_zero (fun B _ => by simp [h1])
      rw [sumList_congr hpull, sum_len1_eq_sum_range N r (by omega)]
      apply sumList_congr; intro z hz
      have hzN : z < N := List.mem_range.mp hz
      apply sumList_congr; intro B hB
      obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
      unfold isComp
      by_cases hBr : B.length = r
      · rw [ite_eq_left hBr]
        by_cases hzB : z ∈ B
        · rw [deltaInt_one_r_of_mem hmin hBc.1 hBlen hzB, Int.mul_zero]; simp [hzN, hBr, hzB]
        · rw [deltaInt_one_r_eq hmin hBc.1 hBr hzB]
          simp only [hzN, hBr, hzB, decide_true, Bool.true_and]
          cases badB (insertSorted z B) <;> simp
      · rw [ite_eq_right hBr]; simp [hzN, hBr]
    rw [hsym, h1r_eq]; omega
  have hsc_rr : sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B => U A * U B * sharedCompPair N r badB A B)) =
    sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        if A.length = r ∧ B.length = r then U A * U B * sharedCompPair N r badB A B else 0)) := by
    apply sumList_congr; intro A _
    apply sumList_congr; intro B _
    by_cases hrr : A.length = r ∧ B.length = r
    · rw [ite_eq_left hrr]
    · rw [ite_eq_right hrr]
      have h0 : sharedCompPair N r badB A B = 0 := by
        unfold sharedCompPair
        apply sumList_eq_zero; intro z _
        unfold isComp
        by_cases hAr : A.length = r
        · have hBr : B.length ≠ r := fun h => hrr ⟨hAr, h⟩; simp [hBr]
        · simp [hAr]
      rw [h0, Int.mul_zero]
  have hdiag : 2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
      (1 : Int) ^ A.length * (q - 1) ^ A.length * (U A * U A)) =
    (q - 1) * (q - 1) * sumList (rangeList N) (fun z => U [z] * U [z]) +
    sumList (allSubsetsUpTo N r) (fun A =>
      if A.length = 0 then 2 * (q - 1) * (U A * U A)
      else if A.length = 1 then (q - 1) * (q - 1) * (U A * U A)
      else if A.length < r then (q - 1) * (q - 1) ^ A.length * (U A * U A)
      else 0) +
    (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
      if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) +
    sumList (allSubsetsUpTo N r) (fun A =>
      if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0) := by
    rw [← sum_len1_eq_sum_range N r (by omega) (fun A => U A * U A)]
    rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_mul_left]
    rw [← sumList_add, ← sumList_add, ← sumList_add]
    apply sumList_congr; intro A hA
    obtain ⟨_, hAlen⟩ := mem_allSubsetsUpTo.mp hA
    rw [one_pow_int, Int.one_mul]
    by_cases h0 : A.length = 0
    · simp only [h0, Int.pow_zero, Int.one_mul, ↓reduceIte,
        show ¬ (0 = 1) by decide, show ¬ (2 ≤ 0) by decide, show ¬ (0 = r) by omega,
        Int.mul_zero, Int.zero_add, Int.add_zero]
    · by_cases h1 : A.length = 1
      · simp only [h1, Int.pow_one, ↓reduceIte,
          show ¬ (1 = 0) by decide, show ¬ (2 ≤ 1) by decide, show ¬ (1 = r) by omega,
          Int.mul_zero, Int.add_zero]
        have : (q - 1) * (q - 1) * (U A * U A) = (q - 1) * ((q - 1) * (U A * U A)) := by ac_rfl
        rw [this, Int.mul_assoc]; omega
      · have hge2 : 2 ≤ A.length := by omega
        by_cases hlt : A.length < r
        · have hne : A.length ≠ r := by omega
          simp only [h0, h1, hge2, hlt, hne, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.zero_add]
          have : (q - 1) * (q - 1) ^ A.length * (U A * U A) =
              (q - 1) * ((q - 1) ^ A.length * (U A * U A)) := by ac_rfl
          rw [this, Int.mul_assoc]; omega
        · have heqr : A.length = r := by omega
          rw [ite_eq_right h1, ite_eq_right h0, ite_eq_right h1, ite_eq_right hlt, ite_eq_left hge2, ite_eq_left heqr]
          rw [heqr, Int.mul_zero, Int.zero_add, Int.zero_add]
          have : (q - 1) * (q - 1) ^ r * (U A * U A) =
              (q - 1) * ((q - 1) ^ r * (U A * U A)) := by ac_rfl
          rw [this, Int.mul_assoc]; omega
  have hbres :
      4 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * boostCount N r badB (unionSorted A B) else 0)) -
      4 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * sharedCompPair N r badB A B else 0)) =
      4 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0)) := by
    rw [← Int.mul_sub, ← sumList_sub]; congr 1
    apply sumList_congr; intro A _; rw [← sumList_sub]
    apply sumList_congr; intro B _
    by_cases hrr : A.length = r ∧ B.length = r
    · rw [ite_eq_left hrr, ite_eq_left hrr, ite_eq_left hrr]; unfold boostResidual; rw [Int.mul_sub]
    · simp [hrr]
  rw [Int.mul_sub, hdiag, hdel_split, Int.mul_add, hsc_rr]
  have h1 : 2 * (q - 1) * (2 * sumList (rangeList N) (fun z =>
      sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0))) =
      4 * (q - 1) * sumList (rangeList N) (fun z =>
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0)) := by
    have ha : 2 * (q - 1) * (2 * sumList (rangeList N) (fun z =>
        sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0))) =
        (2 * 2) * ((q - 1) * sumList (rangeList N) (fun z =>
          sumList (allSubsetsUpTo N r) (fun B => if isComp N r badB z B then U [z] * U B else 0))) := by ac_rfl
    rw [ha, show (2 : Int) * 2 = 4 by rfl, Int.mul_assoc]
  have h2 : 2 * (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
      sumList (allSubsetsUpTo N r) (fun B =>
        if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) =
      (q - 1) * (2 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) := by ac_rfl
  rw [h1, h2, ← hbres]
  have hsub : (q - 1) * (
      sumList (allSubsetsUpTo N r) (fun A =>
        if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
      - 2 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) =
      (q - 1) * sumList (allSubsetsUpTo N r) (fun A =>
        if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) -
      (q - 1) * (2 * sumList (allSubsetsUpTo N r) (fun A =>
        sumList (allSubsetsUpTo N r) (fun B =>
          if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) :=
    Int.mul_sub _ _ _
  rw [hsub]
  dsimp only [U] at *
  omega

/-! ## Section 5. `O_r(1)` Neighbor Pools & The `⌈r/2⌉ ≥ 2` Cross-Partition Rigidity Lemma -/

/-- Vertices reachable from `A` via hyperedges containing at least 2 points of `A`. -/
def pairEdgeVerts {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (A : List Nat) : List Nat :=
  sortDedup (A ++ (pairsOf A).flatMap (fun p => (H.edgesThrough p.1 p.2).flatMap id))

theorem pairEdgeVerts_length_le {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {A : List Nat} (hA : A.Pairwise (· < ·)) (hAlen : A.length ≤ r) :
    (pairEdgeVerts H A).length ≤ r + r * r * Δ₂ * (r + 1) := by
  unfold pairEdgeVerts
  have h1 := sortDedup_length_le (A ++ (pairsOf A).flatMap (fun p => (H.edgesThrough p.1 p.2).flatMap id))
  rw [List.length_append] at h1
  have h2 : ((pairsOf A).flatMap (fun p => (H.edgesThrough p.1 p.2).flatMap id)).length ≤
      (pairsOf A).length * (Δ₂ * (r + 1)) := by
    apply length_flatMap_le
    intro p hp
    have hlt : p.1 < p.2 := ((mem_pairsOf hA).mp hp).2.2
    have h3 : ((H.edgesThrough p.1 p.2).flatMap id).length ≤ (H.edgesThrough p.1 p.2).length * (r + 1) :=
      length_flatMap_le (H.edgesThrough p.1 p.2) id (r + 1) (fun E hE =>
        H.edgesThrough_elem_len p.1 p.2 hlt E hE)
    have h4 := H.edgesThrough_len p.1 p.2 hlt
    exact Nat.le_trans h3 (Nat.mul_le_mul_right (r + 1) h4)
  have h5 : (pairsOf A).length ≤ r * r :=
    Nat.le_trans (pairsOf_length_le A) (Nat.mul_le_mul hAlen hAlen)
  have h6 : (pairsOf A).length * (Δ₂ * (r + 1)) ≤ r * r * Δ₂ * (r + 1) := by
    have : r * r * (Δ₂ * (r + 1)) = r * r * Δ₂ * (r + 1) := by ac_rfl
    rw [← this]; exact Nat.mul_le_mul_right _ h5
  omega

def edgesThroughPair {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (u v : Nat) : List (List Nat) :=
  if u < v then H.edgesThrough u v else if v < u then H.edgesThrough v u else []

theorem edgesThroughPair_len {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (u v : Nat) :
    (edgesThroughPair H u v).length ≤ Δ₂ := by
  unfold edgesThroughPair
  split
  · next h => exact H.edgesThrough_len u v h
  · split
    · next h => exact H.edgesThrough_len v u h
    · simp

theorem edgesThroughPair_complete {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {u v : Nat} {E : List Nat} (hne : u ≠ v) (hE : H.isEdge E) (hu : u ∈ E) (hv : v ∈ E) :
    E ∈ edgesThroughPair H u v := by
  unfold edgesThroughPair
  by_cases h1 : u < v
  · rw [ite_eq_left h1]; exact H.edgesThrough_complete u v E h1 hE hu hv
  · have h2 : v < u := by omega
    rw [ite_eq_right h1, ite_eq_left h2]; exact H.edgesThrough_complete v u E h2 hE hv hu

def twinCompletionsPair {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (u v : Nat) : List (List Nat) :=
  if u < v then H.twinCompletions u v else if v < u then H.twinCompletions v u else []

theorem twinCompletionsPair_len {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (u v : Nat) :
    (twinCompletionsPair H u v).length ≤ Δ_twin := by
  unfold twinCompletionsPair
  split
  · next h => exact H.twinCompletions_len u v h
  · split
    · next h => exact H.twinCompletions_len v u h
    · simp

theorem twinCompletionsPair_complete {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {u v : Nat} {B : List Nat} (hne : u ≠ v) (hBp : B.Pairwise (· < ·)) (hBlen : B.length = r)
    (huB : u ∉ B) (hvB : v ∉ B)
    (h1 : ∃ E₁, H.isEdge E₁ ∧ ∀ x, x ∈ E₁ ↔ x = u ∨ x ∈ B)
    (h2 : ∃ E₂, H.isEdge E₂ ∧ ∀ x, x ∈ E₂ ↔ x = v ∨ x ∈ B) :
    B ∈ twinCompletionsPair H u v := by
  unfold twinCompletionsPair
  by_cases hlt : u < v
  · rw [ite_eq_left hlt]; exact H.twinCompletions_complete u v B hlt hBp hBlen huB hvB h1 h2
  · have hgt : v < u := by omega
    rw [ite_eq_right hlt, ite_eq_left hgt]
    exact H.twinCompletions_complete v u B hgt hBp hBlen hvB huB h2 h1

theorem erase_sortDedup_edge_eq {E B : List Nat} {a : Nat}
    (hBp : B.Pairwise (· < ·)) (haB : a ∉ B)
    (hiff : ∀ x, x ∈ E ↔ x = a ∨ x ∈ B) :
    (sortDedup E).erase a = B := by
  apply pairwise_eq_of_mem_iff (pairwise_erase (sortDedup_pairwise E) a) hBp
  intro x
  rw [mem_erase_iff_of_nodup (pairwise_lt_nodup (sortDedup_pairwise E)), mem_sortDedup, hiff]
  constructor
  · rintro ⟨rfl | hxB, hne⟩
    · exact absurd rfl hne
    · exact hxB
  · intro hxB
    exact ⟨Or.inr hxB, fun h => haB (h ▸ hxB)⟩

/-- Helper: if `z` completes a canonical `r`-set `A` (`r ≥ 2`), then `insertSorted z A` is a
    hyperedge containing at least 2 points of `A`, so `z ∈ pairEdgeVerts H A` AND there are at
    most `r * r * Δ₂ * (r + 1)` completions `z` of `A` (actually `≤ Δ₂`, proved cleanly below!). -/
theorem comp_mem_pairEdgeVerts {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) {N : Nat}
    {z : Nat} {A : List Nat} (hA : A.Pairwise (· < ·)) (hA2 : 2 ≤ A.length)
    (hcomp : isComp N r badB z A = true) :
    z ∈ pairEdgeVerts H A ∧
    ∃ E, H.isEdge E ∧ (∀ x, x ∈ E ↔ x = z ∨ x ∈ A) := by
  unfold isComp at hcomp
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcomp
  obtain ⟨⟨⟨_, hAr⟩, hzA⟩, hbad⟩ := hcomp
  have hpzA := insertSorted_pairwise hA z
  obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hpzA).mp hbad
  have hlen1 : (insertSorted z A).length = r + 1 := by
    rw [insertSorted_length_of_not_mem hzA, hAr]
  have hlenE := H.edge_len E hEdge
  have hE_iff : ∀ x, x ∈ E ↔ x = z ∨ x ∈ A := by
    intro x
    constructor
    · intro hxE
      exact (mem_insertSorted z x A).mp (hEsub x hxE)
    · intro hx
      have hxin : x ∈ insertSorted z A := (mem_insertSorted z x A).mpr hx
      apply Classical.byContradiction; intro hnxE
      have hsub' : ∀ y ∈ insertSorted x (sortDedup E), y ∈ insertSorted z A := fun y hy => by
        rcases (mem_insertSorted x y _).mp hy with rfl | hy'
        · exact hxin
        · exact hEsub y ((mem_sortDedup E y).mp hy')
      have hnot_sd : x ∉ sortDedup E := fun h => hnxE ((mem_sortDedup E x).mp h)
      have hlen_sd : (sortDedup E).length = r + 1 := by
        have h1 := nodup_length_le_of_subset (sortDedup E) E
          (pairwise_lt_nodup (sortDedup_pairwise E)) (fun y hy => (mem_sortDedup E y).mp hy)
        have h2 := nodup_length_le_of_subset E (sortDedup E)
          (H.edge_nodup E hEdge) (fun y hy => (mem_sortDedup E y).mpr hy)
        omega
      have hle' := nodup_length_le_of_subset _ (insertSorted z A)
        (pairwise_lt_nodup (insertSorted_pairwise (sortDedup_pairwise E) x)) hsub'
      rw [insertSorted_length_of_not_mem hnot_sd, hlen_sd, hlen1] at hle'
      omega
  obtain ⟨u, v, huA, hvA, huv⟩ := two_distinct_mem_of_length_ge_two hA hA2
  have huE : u ∈ E := (hE_iff u).mpr (Or.inr huA)
  have hvE : v ∈ E := (hE_iff v).mpr (Or.inr hvA)
  have hzE : z ∈ E := (hE_iff z).mpr (Or.inl rfl)
  refine ⟨?_, E, hEdge, hE_iff⟩
  unfold pairEdgeVerts
  rw [mem_sortDedup, List.mem_append]; right
  exact List.mem_flatMap.mpr ⟨(u, v), (mem_pairsOf hA).mpr ⟨huA, hvA, huv⟩,
    List.mem_flatMap.mpr ⟨E, H.edgesThrough_complete u v E huv hEdge huE hvE, hzE⟩⟩

/-- **Universal Upper Bound on `sharedCompPair`**: for ANY canonical `r`-set `A` (`r ≥ 2`),
    every `z < N` completing `A` lies in `pairEdgeVerts H A`, so `sharedCompPair ≤ r + r² Δ₂ (r+1)`! -/
theorem sharedCompPair_le_pool {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) {N : Nat}
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hA2 : 2 ≤ A.length) (hAlen : A.length ≤ r) :
    sharedCompPair N r badB A B ≤ ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) := by
  unfold sharedCompPair
  let P := fun z => isComp N r badB z A && isComp N r badB z B
  have h1 : sumList (rangeList N) (fun z => if P z then (1 : Int) else 0) ≤
      (((rangeList N).filter P).length : Int) * 1 :=
    sumList_indicator_le_count P (by decide)
      (fun z _ hF => by simp [hF]) (fun z _ hT => by simp [hT])
  have hsub : ∀ z ∈ rangeList N, P z = true → z ∈ pairEdgeVerts H A := by
    intro z _ hPz
    have hcA : isComp N r badB z A = true := (Bool.and_eq_true _ _).mp hPz |>.1
    exact (comp_mem_pairEdgeVerts H hA hA2 hcA).1
  have hlen := filter_length_le_of_subset (pairwise_lt_nodup (rangeList_pairwise N)) P hsub
  have hp := pairEdgeVerts_length_le H hA hAlen
  have hle : (((rangeList N).filter P).length : Int) ≤ ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) :=
    Int.ofNat_le.mpr (Nat.le_trans hlen hp)
  rw [Int.mul_one] at h1
  exact Int.le_trans h1 hle

/-- **Neighbor List 1 (`deltaCritList`)**: covers EVERY canonical `B` with `2 ≤ |B| ≤ r` and
    `deltaInt 1 q badB A B ≠ 0` for a fixed canonical `A` (`2 ≤ |A| ≤ r`). -/
def deltaCritList {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (A : List Nat) : List (List Nat) :=
  let pool := pairEdgeVerts H A
  subsetsUpToFrom r pool
  ++ (pairsOf A).flatMap (fun p => H.twinCompletions p.1 p.2)
  ++ A.flatMap (fun a₁ => pool.flatMap (fun b₁ =>
      (edgesThroughPair H a₁ b₁).map (fun E => (sortDedup E).erase a₁)))

def maxDeltaCritDegree (r Δ₂ Δ_twin : Nat) : Nat :=
  let P := r + r * r * Δ₂ * (r + 1)
  (P + 1) ^ r + r * r * Δ_twin + r * P * Δ₂

theorem deltaCritList_length_le {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {A : List Nat} (hA : A.Pairwise (· < ·)) (hAlen : A.length ≤ r) :
    (deltaCritList H A).length ≤ maxDeltaCritDegree r Δ₂ Δ_twin := by
  unfold deltaCritList maxDeltaCritDegree
  let pool := pairEdgeVerts H A
  let P := r + r * r * Δ₂ * (r + 1)
  have hP : pool.length ≤ P := pairEdgeVerts_length_le H hA hAlen
  simp only [List.length_append]
  have h1 : (subsetsUpToFrom r pool).length ≤ (P + 1) ^ r :=
    Nat.le_trans (subsetsUpToFrom_length_le r pool) (Nat.pow_le_pow_left (by omega) r)
  have h2 : ((pairsOf A).flatMap (fun p => H.twinCompletions p.1 p.2)).length ≤ r * r * Δ_twin := by
    have h2a := length_flatMap_le (pairsOf A) (fun p => H.twinCompletions p.1 p.2) Δ_twin
      (fun p hp => H.twinCompletions_len p.1 p.2 ((mem_pairsOf hA).mp hp).2.2)
    have h2b : (pairsOf A).length ≤ r * r :=
      Nat.le_trans (pairsOf_length_le A) (Nat.mul_le_mul hAlen hAlen)
    exact Nat.le_trans h2a (Nat.mul_le_mul_right Δ_twin h2b)
  have h3 : (A.flatMap (fun a₁ => pool.flatMap (fun b₁ =>
      (edgesThroughPair H a₁ b₁).map (fun E => (sortDedup E).erase a₁)))).length ≤ r * P * Δ₂ := by
    have h3a : (A.flatMap (fun a₁ => pool.flatMap (fun b₁ =>
        (edgesThroughPair H a₁ b₁).map (fun E => (sortDedup E).erase a₁)))).length ≤ A.length * (P * Δ₂) :=
      length_flatMap_le A _ (P * Δ₂) (fun a₁ _ => by
        have h3b : (pool.flatMap (fun b₁ =>
            (edgesThroughPair H a₁ b₁).map (fun E => (sortDedup E).erase a₁))).length ≤ pool.length * Δ₂ :=
          length_flatMap_le pool _ Δ₂ (fun b₁ _ => by
            rw [List.length_map]; exact edgesThroughPair_len H a₁ b₁)
        exact Nat.le_trans h3b (Nat.mul_le_mul_right Δ₂ hP))
    have h3c : A.length * (P * Δ₂) ≤ r * (P * Δ₂) := Nat.mul_le_mul_right _ hAlen
    have h3d : r * (P * Δ₂) = r * P * Δ₂ := by ac_rfl
    exact Nat.le_trans h3a (h3d ▸ h3c)
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- Helper: if `E ⊆ A ∪ B` is an edge of size `r + 1` with `|B| ≤ r` and `E` contains at most
    one point of `A`, then `|B| = r`, `A ∩ B = ∅`, and `E = {a₁} ∪ B` for that unique `a₁ ∈ A`. -/
private theorem edge_hit_one_A_eq {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {A B E : List Nat} (hBlen : B.length ≤ r) (hE : H.isEdge E)
    (hEsub : ∀ x ∈ E, x ∈ unionSorted A B)
    (hAtMost1 : ∀ u v, u ∈ A → v ∈ A → u ∈ E → v ∈ E → u = v) :
    ∃ a₁ ∈ A, a₁ ∉ B ∧ B.length = r ∧ (∀ x, x ∈ E ↔ x = a₁ ∨ x ∈ B) := by
  have hex_a1 : ∃ a₁, a₁ ∈ E ∧ a₁ ∉ B := by
    apply Classical.byContradiction; intro hno
    have hsubB : ∀ x ∈ E, x ∈ B := fun x hx => by
      apply Classical.byContradiction; intro hnb; exact hno ⟨x, hx, hnb⟩
    have hle := nodup_length_le_of_subset E B (H.edge_nodup E hE) hsubB
    have hlen := H.edge_len E hE; omega
  obtain ⟨a₁, ha1E, ha1nB⟩ := hex_a1
  have ha1A : a₁ ∈ A := by
    rcases (mem_unionSorted A B a₁).mp (hEsub a₁ ha1E) with h | h
    · exact h
    · exact absurd h ha1nB
  have hE_other_B : ∀ x ∈ E, x ≠ a₁ → x ∈ B := by
    intro x hxE hne'
    rcases (mem_unionSorted A B x).mp (hEsub x hxE) with hxA | hxB
    · exact absurd (hAtMost1 x a₁ hxA ha1A hxE ha1E) hne'
    · exact hxB
  have hnd := H.edge_nodup E hE
  have hlen_er : (E.erase a₁).length = r := by
    have := length_erase_of_mem_lt ha1E; have := H.edge_len E hE; omega
  have hsub_er : ∀ x ∈ E.erase a₁, x ∈ B := fun x hx => by
    have ⟨hxE, hne'⟩ := (mem_erase_iff_of_nodup hnd).mp hx
    exact hE_other_B x hxE hne'
  have hBr : B.length = r := by
    have hle := nodup_length_le_of_subset (E.erase a₁) B (hnd.erase a₁) hsub_er; omega
  have hB_in_E : ∀ x ∈ B, x ∈ E := by
    intro x hxB; apply Classical.byContradiction; intro hnx
    have hsub' : ∀ z ∈ insertSorted x (sortDedup (E.erase a₁)), z ∈ B := fun z hz => by
      rcases (mem_insertSorted x z _).mp hz with rfl | hz'
      · exact hxB
      · exact hsub_er z ((mem_sortDedup _ z).mp hz')
    have hnot_sd : x ∉ sortDedup (E.erase a₁) := fun h =>
      hnx (List.mem_of_mem_erase ((mem_sortDedup _ x).mp h))
    have hlen_sd : (sortDedup (E.erase a₁)).length = r := by
      have h1 := nodup_length_le_of_subset (sortDedup (E.erase a₁)) (E.erase a₁)
        (pairwise_lt_nodup (sortDedup_pairwise _)) (fun z hz => (mem_sortDedup _ z).mp hz)
      have h2 := nodup_length_le_of_subset (E.erase a₁) (sortDedup (E.erase a₁))
        (hnd.erase a₁) (fun z hz => (mem_sortDedup _ z).mpr hz)
      omega
    have hle' := nodup_length_le_of_subset _ B
      (pairwise_lt_nodup (insertSorted_pairwise (sortDedup_pairwise _) x)) hsub'
    rw [insertSorted_length_of_not_mem hnot_sd, hlen_sd] at hle'; omega
  refine ⟨a₁, ha1A, ha1nB, hBr, fun x => ⟨fun hxE => ?_, ?_⟩⟩
  · by_cases hxa : x = a₁
    · exact Or.inl hxa
    · exact Or.inr (hE_other_B x hxE hxa)
  · rintro (rfl | hxB)
    · exact ha1E
    · exact hB_in_E x hxB

/-- **Completeness of `deltaCritList` (`2 ≤ |A| ≤ r, 2 ≤ |B| ≤ r`)**:
    Every canonical `B` with `deltaInt 1 q badB A B ≠ 0` lies in `deltaCritList H A`! -/
theorem mem_deltaCritList_of_deltaInt_ne_zero {r Δ₂ Δ_twin : Nat} {q : Int}
    {badB : List Nat → Bool} (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hA2 : 2 ≤ A.length) (hAlen : A.length ≤ r) (hBlen : B.length ≤ r)
    (hne : deltaInt 1 q badB A B ≠ 0) :
    B ∈ deltaCritList H A := by
  have hcover_sym : ∀ (X Y : List Nat), X.Pairwise (· < ·) → Y.Pairwise (· < ·) →
      deltaInt 1 q badB X Y ≠ 0 →
      ∀ y ∈ Y, y ∉ X → ∃ E, H.isEdge E ∧ y ∈ E ∧ ∀ x ∈ E, x ∈ unionSorted X Y := by
    intro X Y hXp hYp hXYne y hyY hyX
    apply Classical.byContradiction; intro hno
    apply hXYne
    have hunhit : ∀ S : List Nat, S.Pairwise (· < ·) → (∀ x ∈ S, x ∈ unionSorted X Y) →
        badB (insertSorted y S) = badB S := by
      intro S hSp hSsub
      cases hb : badB S with
      | true =>
        obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hb
        exact (H.bad_iff_exists_edge _ (insertSorted_pairwise hSp y)).mpr
          ⟨E, hEdge, fun x hx => (mem_insertSorted y x S).mpr (Or.inr (hEsub x hx))⟩
      | false =>
        cases hb' : badB (insertSorted y S) with
        | false => rfl
        | true =>
          obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ (insertSorted_pairwise hSp y)).mp hb'
          by_cases hyE : y ∈ E
          · exfalso; apply hno
            refine ⟨E, hEdge, hyE, fun x hx => ?_⟩
            rcases (mem_insertSorted y x S).mp (hEsub x hx) with rfl | hxS
            · exact (mem_unionSorted X Y x).mpr (Or.inr hyY)
            · exact hSsub x hxS
          · have hEsubS : ∀ x ∈ E, x ∈ S := fun x hx => by
              rcases (mem_insertSorted y x S).mp (hEsub x hx) with rfl | hxS
              · exact absurd hx hyE
              · exact hxS
            have htrue := (H.bad_iff_exists_edge S hSp).mpr ⟨E, hEdge, hEsubS⟩
            rw [hb] at htrue; cases htrue
    exact deltaInt_eq_zero_of_unhit 1 q badB hXp hYp hyY hyX (fun I hI J' hJ' => by
      obtain ⟨hIp, hIsub⟩ := (mem_powerList_iff hXp).mp hI
      obtain ⟨hJ'p, hJ'sub⟩ := (mem_powerList_iff (pairwise_erase hYp y)).mp hJ'
      have hIJp := unionSorted_pairwise hIp hJ'p
      have hu_eq : unionSorted I (insertSorted y J') = insertSorted y (unionSorted I J') := by
        apply pairwise_eq_of_mem_iff
          (unionSorted_pairwise hIp (insertSorted_pairwise hJ'p y))
          (insertSorted_pairwise hIJp y)
        intro w; rw [mem_unionSorted, mem_insertSorted, mem_insertSorted, mem_unionSorted]
        constructor
        · rintro (hwI | rfl | hwJ)
          · exact Or.inr (Or.inl hwI)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hwJ)
        · rintro (rfl | hwI | hwJ)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hwI
          · exact Or.inr (Or.inr hwJ)
      rw [hu_eq]
      exact hunhit (unionSorted I J') hIJp (fun w hw => by
        rcases (mem_unionSorted I J' w).mp hw with hwI | hwJ
        · exact (mem_unionSorted X Y w).mpr (Or.inl (hIsub w hwI))
        · exact (mem_unionSorted X Y w).mpr (Or.inr (List.mem_of_mem_erase (hJ'sub w hwJ)))))
  have hedge_in_pool : ∀ E, H.isEdge E → (∃ u v, u ∈ A ∧ v ∈ A ∧ u < v ∧ u ∈ E ∧ v ∈ E) →
      ∀ x ∈ E, x ∈ pairEdgeVerts H A := by
    intro E hEdge ⟨u, v, huA, hvA, huv, huE, hvE⟩ x hxE
    unfold pairEdgeVerts
    rw [mem_sortDedup, List.mem_append]; right
    exact List.mem_flatMap.mpr ⟨(u, v), (mem_pairsOf hA).mpr ⟨huA, hvA, huv⟩,
      List.mem_flatMap.mpr ⟨E, H.edgesThrough_complete u v E huv hEdge huE hvE, hxE⟩⟩
  unfold deltaCritList
  by_cases hall2 : ∀ y ∈ B, y ∈ pairEdgeVerts H A
  · rw [List.mem_append, List.mem_append]; left; left
    exact (mem_subsetsUpToFrom (sortDedup_pairwise _)).mpr ⟨hB, hBlen, hall2⟩
  · have hex_y : ∃ y, y ∈ B ∧ y ∉ pairEdgeVerts H A := by
      apply Classical.byContradiction; intro h; apply hall2; intro y hy; apply Classical.byContradiction; intro hny; exact h ⟨y, hy, hny⟩
    obtain ⟨y, hyB, hynp⟩ := hex_y
    have hyA : y ∉ A := fun h => hynp (by
      unfold pairEdgeVerts; rw [mem_sortDedup, List.mem_append]; exact Or.inl h)
    obtain ⟨E₁, hE₁, hyE₁, hE₁sub⟩ := hcover_sym A B hA hB hne y hyB hyA
    have hE₁_le1A : ∀ u v, u ∈ A → v ∈ A → u ∈ E₁ → v ∈ E₁ → u = v := by
      intro u v huA hvA huE hvE; apply Classical.byContradiction; intro hne'
      by_cases hlt : u < v
      · exact hynp (hedge_in_pool E₁ hE₁ ⟨u, v, huA, hvA, hlt, huE, hvE⟩ y hyE₁)
      · exact hynp (hedge_in_pool E₁ hE₁ ⟨v, u, hvA, huA, by omega, hvE, huE⟩ y hyE₁)
    obtain ⟨a₁, ha1A, ha1nB, hBr, hE₁_iff⟩ := edge_hit_one_A_eq H hBlen hE₁ hE₁sub hE₁_le1A
    have hdisjAB : ∀ x ∈ A, x ∉ B := by
      intro x hxA hxB
      have := hE₁_le1A x a₁ hxA ha1A ((hE₁_iff x).mpr (Or.inr hxB)) ((hE₁_iff a₁).mpr (Or.inl rfl))
      subst this; exact ha1nB hxB
    obtain ⟨a₂, ha2A, ha2ne⟩ := exists_other_mem hA hA2 a₁
    have ha2nB : a₂ ∉ B := hdisjAB a₂ ha2A
    have hneBA : deltaInt 1 q badB B A ≠ 0 := by rwa [deltaInt_symm 1 q badB hB hA]
    obtain ⟨E₂, hE₂, ha2E₂, hE₂sub'⟩ := hcover_sym B A hB hA hneBA a₂ ha2A ha2nB
    have hE₂sub : ∀ x ∈ E₂, x ∈ unionSorted A B := fun x hx => by
      rw [unionSorted_comm hB hA] at hE₂sub'; exact hE₂sub' x hx
    by_cases hE₂_twoA : ∃ u v, u ∈ A ∧ v ∈ A ∧ u < v ∧ u ∈ E₂ ∧ v ∈ E₂
    · -- **Type IIb**: `E₂ ⊆ pairEdgeVerts H A`, and since `|E₂| = r + 1 > |A|`, `∃ b₁ ∈ E₂ ∩ B`!
      have hex_b1 : ∃ b₁, b₁ ∈ E₂ ∧ b₁ ∈ B := by
        apply Classical.byContradiction; intro hno
        have hsubA : ∀ x ∈ E₂, x ∈ A := fun x hx => by
          rcases (mem_unionSorted A B x).mp (hE₂sub x hx) with hxA | hxB
          · exact hxA
          · exact absurd ⟨x, hx, hxB⟩ hno
        have hle := nodup_length_le_of_subset E₂ A (H.edge_nodup E₂ hE₂) hsubA
        have hlen2 := H.edge_len E₂ hE₂; omega
      obtain ⟨b₁, hb1E₂, hb1B⟩ := hex_b1
      have hb1_pool : b₁ ∈ pairEdgeVerts H A := hedge_in_pool E₂ hE₂ hE₂_twoA b₁ hb1E₂
      have hab_ne : a₁ ≠ b₁ := fun h => ha1nB (h ▸ hb1B)
      have hE₁_mem : E₁ ∈ edgesThroughPair H a₁ b₁ :=
        edgesThroughPair_complete H hab_ne hE₁ ((hE₁_iff a₁).mpr (Or.inl rfl)) ((hE₁_iff b₁).mpr (Or.inr hb1B))
      rw [List.mem_append]; right
      refine List.mem_flatMap.mpr ⟨a₁, ha1A, List.mem_flatMap.mpr ⟨b₁, hb1_pool, ?_⟩⟩
      exact List.mem_map.mpr ⟨E₁, hE₁_mem, erase_sortDedup_edge_eq hB ha1nB hE₁_iff⟩
    · -- **Type IIa**: `E₂` contains ONLY `a₂` from `A`, so `E₂ = {a₂} ∪ B` — `B` is a twin completion!
      have hE₂_le1A : ∀ u v, u ∈ A → v ∈ A → u ∈ E₂ → v ∈ E₂ → u = v := by
        intro u v huA hvA huE hvE; apply Classical.byContradiction; intro hne'
        by_cases hlt : u < v
        · exact hE₂_twoA ⟨u, v, huA, hvA, hlt, huE, hvE⟩
        · exact hE₂_twoA ⟨v, u, hvA, huA, by omega, hvE, huE⟩
      obtain ⟨a₂', ha2'A, _, _, hE₂_iff⟩ := edge_hit_one_A_eq H hBlen hE₂ hE₂sub hE₂_le1A
      have ha2eq : a₂' = a₂ := hE₂_le1A a₂' a₂ ha2'A ha2A ((hE₂_iff a₂').mpr (Or.inl rfl)) ha2E₂
      rw [ha2eq] at hE₂_iff
      rw [List.mem_append, List.mem_append]; left; right
      by_cases hlt : a₁ < a₂
      · exact List.mem_flatMap.mpr ⟨(a₁, a₂), (mem_pairsOf hA).mpr ⟨ha1A, ha2A, hlt⟩,
          H.twinCompletions_complete a₁ a₂ B hlt hB hBr ha1nB ha2nB ⟨E₁, hE₁, hE₁_iff⟩ ⟨E₂, hE₂, hE₂_iff⟩⟩
      · have hgt : a₂ < a₁ := by omega
        exact List.mem_flatMap.mpr ⟨(a₂, a₁), (mem_pairsOf hA).mpr ⟨ha2A, ha1A, hgt⟩,
          H.twinCompletions_complete a₂ a₁ B hgt hB hBr ha2nB ha1nB ⟨E₂, hE₂, hE₂_iff⟩ ⟨E₁, hE₁, hE₁_iff⟩⟩

/-- **Neighbor List 2 (`boostResList`) — THE `⌈r/2⌉ ≥ 2` CROSS-PARTITION RIGIDITY LIST**:
    For a fixed canonical `r`-set `A` (`r ≥ 3`), covers EVERY canonical `r`-set `B` with
    `boostResidual N r badB A B ≠ 0`, with length `≤ maxBoostResDegree r Δ₂ Δ_twin`
    (completely independent of `N`!)! -/
def boostResList {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (A : List Nat) : List (List Nat) :=
  let pool := pairEdgeVerts H A
  -- Case 1 & 2a (Overlap `A ∩ B ≠ ∅` OR Bad-union with `|E ∩ A| ≥ 2`): `B = E'.erase z` for `z, w ∈ pool`
  pool.flatMap (fun z => pool.flatMap (fun w =>
    (edgesThroughPair H z w).map (fun E => (sortDedup E).erase z)))
  -- Case 2b (Bad-union with `|E ∩ A| = 1`, `E = B ∪ {w}`): `B` is twin completion of `{z, w}` for `z ∈ pool, w ∈ A`
  ++ pool.flatMap (fun z => A.flatMap (fun w => twinCompletionsPair H z w))
  -- Case 3 (Cross-partition `{B'₁, B'₂} ≠ {A, B}` with `|B'₁ ∩ A| ≥ 2` and `|B'₂ ∩ A| ≥ 1`, `r ≥ 3`!):
  -- `E'₁ ∈ pairEdges(A)`, `z' ∈ E'₁`, `a ∈ A`, `E'₂ ∈ edgesThroughPair a z'`,
  -- `B = diffSorted (unionSorted ((sortDedup E'₁).erase z') ((sortDedup E'₂).erase z')) A`!
  ++ (pairsOf A).flatMap (fun p =>
      (H.edgesThrough p.1 p.2).flatMap (fun E₁ =>
        E₁.flatMap (fun z =>
          A.flatMap (fun a =>
            (edgesThroughPair H a z).map (fun E₂ =>
              diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A)))))

def maxBoostResDegree (r Δ₂ Δ_twin : Nat) : Nat :=
  let P := r + r * r * Δ₂ * (r + 1)
  P * P * Δ₂ + P * r * Δ_twin + r * r * Δ₂ * (r + 1) * r * Δ₂

theorem boostResList_length_le {r Δ₂ Δ_twin : Nat} {badB : List Nat → Bool}
    (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB)
    {A : List Nat} (hA : A.Pairwise (· < ·)) (hAlen : A.length ≤ r) :
    (boostResList H A).length ≤ maxBoostResDegree r Δ₂ Δ_twin := by
  unfold boostResList maxBoostResDegree
  let pool := pairEdgeVerts H A
  let P := r + r * r * Δ₂ * (r + 1)
  have hP : pool.length ≤ P := pairEdgeVerts_length_le H hA hAlen
  simp only [List.length_append]
  have h1 : (pool.flatMap (fun z => pool.flatMap (fun w =>
      (edgesThroughPair H z w).map (fun E => (sortDedup E).erase z)))).length ≤ P * P * Δ₂ := by
    have ha : (pool.flatMap (fun z => pool.flatMap (fun w =>
        (edgesThroughPair H z w).map (fun E => (sortDedup E).erase z)))).length ≤ pool.length * (P * Δ₂) :=
      length_flatMap_le pool _ (P * Δ₂) (fun z _ => by
        have hb : (pool.flatMap (fun w =>
            (edgesThroughPair H z w).map (fun E => (sortDedup E).erase z))).length ≤ pool.length * Δ₂ :=
          length_flatMap_le pool _ Δ₂ (fun w _ => by
            rw [List.length_map]; exact edgesThroughPair_len H z w)
        exact Nat.le_trans hb (Nat.mul_le_mul_right Δ₂ hP))
    have hc : pool.length * (P * Δ₂) ≤ P * (P * Δ₂) := Nat.mul_le_mul_right _ hP
    have hd : P * (P * Δ₂) = P * P * Δ₂ := by ac_rfl
    exact Nat.le_trans ha (hd ▸ hc)
  have h2 : (pool.flatMap (fun z => A.flatMap (fun w => twinCompletionsPair H z w))).length ≤ P * r * Δ_twin := by
    have ha : (pool.flatMap (fun z => A.flatMap (fun w => twinCompletionsPair H z w))).length ≤
        pool.length * (r * Δ_twin) :=
      length_flatMap_le pool _ (r * Δ_twin) (fun z _ => by
        have hb : (A.flatMap (fun w => twinCompletionsPair H z w)).length ≤ A.length * Δ_twin :=
          length_flatMap_le A _ Δ_twin (fun w _ => twinCompletionsPair_len H z w)
        exact Nat.le_trans hb (Nat.mul_le_mul_right Δ_twin hAlen))
    have hc : pool.length * (r * Δ_twin) ≤ P * (r * Δ_twin) := Nat.mul_le_mul_right _ hP
    have hd : P * (r * Δ_twin) = P * r * Δ_twin := by ac_rfl
    exact Nat.le_trans ha (hd ▸ hc)
  have h3 : ((pairsOf A).flatMap (fun p =>
      (H.edgesThrough p.1 p.2).flatMap (fun E₁ =>
        E₁.flatMap (fun z =>
          A.flatMap (fun a =>
            (edgesThroughPair H a z).map (fun E₂ =>
              diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A)))))).length ≤
      r * r * Δ₂ * (r + 1) * r * Δ₂ := by
    have hstep : ((pairsOf A).flatMap (fun p =>
        (H.edgesThrough p.1 p.2).flatMap (fun E₁ =>
          E₁.flatMap (fun z =>
            A.flatMap (fun a =>
              (edgesThroughPair H a z).map (fun E₂ =>
                diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A)))))).length ≤
        (pairsOf A).length * (Δ₂ * ((r + 1) * (r * Δ₂))) :=
      length_flatMap_le (pairsOf A) _ (Δ₂ * ((r + 1) * (r * Δ₂))) (fun p hp => by
        have hlt : p.1 < p.2 := ((mem_pairsOf hA).mp hp).2.2
        have he : ((H.edgesThrough p.1 p.2).flatMap (fun E₁ =>
            E₁.flatMap (fun z =>
              A.flatMap (fun a =>
                (edgesThroughPair H a z).map (fun E₂ =>
                  diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A))))).length ≤
            (H.edgesThrough p.1 p.2).length * ((r + 1) * (r * Δ₂)) :=
          length_flatMap_le (H.edgesThrough p.1 p.2) _ ((r + 1) * (r * Δ₂)) (fun E₁ hE₁ => by
            have hz : (E₁.flatMap (fun z =>
                A.flatMap (fun a =>
                  (edgesThroughPair H a z).map (fun E₂ =>
                    diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A)))).length ≤
                E₁.length * (r * Δ₂) :=
              length_flatMap_le E₁ _ (r * Δ₂) (fun z _ => by
                have ha : (A.flatMap (fun a =>
                    (edgesThroughPair H a z).map (fun E₂ =>
                      diffSorted (unionSorted ((sortDedup E₁).erase z) ((sortDedup E₂).erase z)) A))).length ≤
                    A.length * Δ₂ :=
                  length_flatMap_le A _ Δ₂ (fun a _ => by
                    rw [List.length_map]; exact edgesThroughPair_len H a z)
                exact Nat.le_trans ha (Nat.mul_le_mul_right Δ₂ hAlen))
            have hlen1 := H.edgesThrough_elem_len p.1 p.2 hlt E₁ hE₁
            exact Nat.le_trans hz (Nat.mul_le_mul_right _ (by omega)))
        exact Nat.le_trans he (Nat.mul_le_mul_right _ (H.edgesThrough_len p.1 p.2 hlt)))
    have hp2 : (pairsOf A).length ≤ r * r :=
      Nat.le_trans (pairsOf_length_le A) (Nat.mul_le_mul hAlen hAlen)
    have hmul := Nat.mul_le_mul_right (Δ₂ * ((r + 1) * (r * Δ₂))) hp2
    have hassoc : r * r * (Δ₂ * ((r + 1) * (r * Δ₂))) = r * r * Δ₂ * (r + 1) * r * Δ₂ := by ac_rfl
    exact Nat.le_trans hstep (hassoc ▸ hmul)
  exact Nat.add_le_add (Nat.add_le_add h1 h2) h3

/-- **Completeness of `boostResList` (The `⌈r/2⌉ ≥ 2` Cross-Partition Rigidity Theorem, `r ≥ 3`)**:
    For every `r ≥ 3` and every pair of canonical `r`-sets `A, B`, if `boostResidual N r badB A B ≠ 0`,
    then `B ∈ boostResList H A`! -/
theorem mem_boostResList_of_ne_zero {r Δ₂ Δ_twin : Nat} (hr : 3 ≤ r)
    {badB : List Nat → Bool} (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) {N : Nat}
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hAr : A.length = r) (hBr : B.length = r)
    (hne : boostResidual N r badB A B ≠ 0) :
    B ∈ boostResList H A := by
  have hU := unionSorted_pairwise hA hB
  -- Case split: is `A ∩ B = ∅ ∧ badB (A ∪ B) = false`?
  by_cases hgood : (∀ x ∈ A, x ∉ B) ∧ badB (unionSorted A B) = false
  · -- **Disjoint forbidden-free case**: the primary partition `{A, B}` cancels `sharedCompPair A B`
    -- identically, so `boostResidual ≠ 0` forces a CROSS-PARTITION `{B'₁, B'₂} ≠ {A, B}` sharing a completion `z'`!
    obtain ⟨hdisj, hnbad⟩ := hgood
    have hUlen : (unionSorted A B).length = 2 * r := by
      rw [length_unionSorted_disjoint hA hB hdisj, hAr, hBr]; omega
    -- Identify the primary half `P0 ∈ halfPartitions r (unionSorted A B)` matching `{A, B}`!
    have hUne : unionSorted A B ≠ [] := by
      intro heq; rw [heq] at hUlen; simp at hUlen; omega
    cases hUeq : unionSorted A B with
    | nil => exact absurd hUeq hUne
    | cons u₀ urest =>
      have hu0_in : u₀ ∈ unionSorted A B := hUeq ▸ List.mem_cons_self ..
      let P0 : List Nat := if u₀ ∈ A then A else B
      have hP0_mem : P0 ∈ halfPartitions r (unionSorted A B) := by
        rw [mem_halfPartitions_iff (by omega) hU]
        by_cases huA : u₀ ∈ A
        · simp only [P0, huA, ↓reduceIte]
          exact ⟨hA, hAr, fun x hx => (mem_unionSorted A B x).mpr (Or.inl hx), u₀, urest, hUeq, huA⟩
        · simp only [P0, huA, ↓reduceIte]
          have huB : u₀ ∈ B := by
            rcases (mem_unionSorted A B u₀).mp hu0_in with h | h
            · exact absurd h huA
            · exact h
          exact ⟨hB, hBr, fun x hx => (mem_unionSorted A B x).mpr (Or.inr hx), u₀, urest, hUeq, huB⟩
      have hP0_comp : sharedCompPair N r badB P0 (diffSorted (unionSorted A B) P0) =
          sharedCompPair N r badB A B := by
        by_cases huA : u₀ ∈ A
        · simp only [P0, huA, ↓reduceIte, diffSorted_unionSorted_left hA hB hdisj]
        · simp only [P0, huA, ↓reduceIte]
          have hdisjBA : ∀ x ∈ B, x ∉ A := fun x hxB hxA => hdisj x hxA hxB
          rw [unionSorted_comm hA hB, diffSorted_unionSorted_left hB hA hdisjBA, sharedCompPair_comm]
      -- Since `boostCount = ∑_{B₁ ∈ halfPartitions} sharedCompPair B₁ (S \ B₁)` and `P0` contributes
      -- `sharedCompPair A B`, `boostResidual ≠ 0` forces SOME `B₁ ∈ halfPartitions` with `B₁ ≠ P0` and `sharedCompPair > 0`!
      have hex_cross : ∃ B₁ ∈ halfPartitions r (unionSorted A B),
          B₁ ≠ P0 ∧ 0 < sharedCompPair N r badB B₁ (diffSorted (unionSorted A B) B₁) := by
        apply Classical.byContradiction; intro hno
        apply hne
        unfold boostResidual boostCount
        rw [ite_eq_left ⟨hUlen, hnbad⟩]
        have hcon : ∀ B₁ ∈ halfPartitions r (unionSorted A B),
            sharedCompPair N r badB B₁ (diffSorted (unionSorted A B) B₁) =
            if B₁ = P0 then sharedCompPair N r badB B₁ (diffSorted (unionSorted A B) B₁) else 0 := by
          intro B₁ hB₁
          by_cases hEq : B₁ = P0
          · rw [ite_eq_left hEq]
          · rw [ite_eq_right hEq]
            have hnn := sharedCompPair_nonneg N r badB B₁ (diffSorted (unionSorted A B) B₁)
            have hle : ¬ (0 < sharedCompPair N r badB B₁ (diffSorted (unionSorted A B) B₁)) :=
              fun hpos => hno ⟨B₁, hB₁, hEq, hpos⟩
            omega
        rw [sumList_congr hcon, sumList_single (halfPartitions_nodup hU) hP0_mem, hP0_comp]; omega
      obtain ⟨B₁, hB₁_hp, hB₁_ne, hpos_sc⟩ := hex_cross
      let B₂ := diffSorted (unionSorted A B) B₁
      obtain ⟨hB₁p, hB₁len, hB₁sub, _, _, _, _⟩ := (mem_halfPartitions_iff (by omega) hU).mp hB₁_hp
      have hB₂p : B₂.Pairwise (· < ·) := diffSorted_pairwise hU
      have hB₁_disj_B₂ : ∀ x ∈ B₁, x ∉ B₂ := fun x hx1 hx2 => (mem_diffSorted.mp hx2).2 hx1
      have hB₂len : B₂.length = r := by
        have h1 := length_inter_add_diff (unionSorted A B) B₁
        have hint : (interSorted (unionSorted A B) B₁).length = r := by
          have heq : interSorted (unionSorted A B) B₁ = B₁ := by
            apply pairwise_eq_of_mem_iff (interSorted_pairwise hU) hB₁p
            intro x; rw [mem_interSorted]
            exact ⟨fun h => h.2, fun h => ⟨hB₁sub x h, h⟩⟩
          rw [heq, hB₁len]
        dsimp only [B₂]; omega
      have hB₁_not_A : B₁ ≠ A := by
        intro hEq
        have huA : u₀ ∈ A := by
          obtain ⟨_, _, _, a', rest', hEq', ha'⟩ := (mem_halfPartitions_iff (by omega) hU).mp hB₁_hp
          rw [hUeq] at hEq'; injection hEq' with ha_eq _; subst ha_eq; exact hEq ▸ ha'
        exact hB₁_ne (by simp [P0, huA, hEq])
      have hB₂_not_A : B₂ ≠ A := by
        intro hEq
        have hB₁_eq_B : B₁ = B := by
          apply pairwise_eq_of_mem_iff hB₁p hB
          intro x
          constructor
          · intro hx1
            rcases (mem_unionSorted A B x).mp (hB₁sub x hx1) with hxA | hxB
            · exact absurd (hEq.symm ▸ hxA) (hB₁_disj_B₂ x hx1)
            · exact hxB
          · intro hxB
            apply Classical.byContradiction; intro hnx1
            have hx2 : x ∈ B₂ := mem_diffSorted.mpr ⟨(mem_unionSorted A B x).mpr (Or.inr hxB), hnx1⟩
            rw [hEq] at hx2; exact hdisj x hx2 hxB
        have huB : u₀ ∈ B := by
          obtain ⟨_, _, _, a', rest', hEq', ha'⟩ := (mem_halfPartitions_iff (by omega) hU).mp hB₁_hp
          rw [hUeq] at hEq'; injection hEq' with ha_eq _; subst ha_eq; exact hB₁_eq_B ▸ ha'
        have huNA : u₀ ∉ A := fun h => hdisj u₀ h huB
        exact hB₁_ne (by simp [P0, huNA, hB₁_eq_B])
      -- Extract a shared completion `z < N` of BOTH `B₁` and `B₂`!
      have hex_z : ∃ z ∈ rangeList N, isComp N r badB z B₁ = true ∧ isComp N r badB z B₂ = true := by
        apply Classical.byContradiction; intro hno
        have h0 : sharedCompPair N r badB B₁ B₂ = 0 := by
          unfold sharedCompPair
          apply sumList_eq_zero; intro z hz
          cases hc1 : isComp N r badB z B₁ <;> cases hc2 : isComp N r badB z B₂ <;> simp
          exact absurd ⟨z, hz, hc1, hc2⟩ hno
        dsimp only [B₂] at h0
        omega
      obtain ⟨z, _, hc1, hc2⟩ := hex_z
      obtain ⟨_, E₁, hE₁, hE₁_iff⟩ := comp_mem_pairEdgeVerts H hB₁p (by omega) hc1
      obtain ⟨_, E₂, hE₂, hE₂_iff⟩ := comp_mem_pairEdgeVerts H hB₂p (by omega) hc2
      -- **PIGEONHOLE `⌈r/2⌉ ≥ 2` (`r ≥ 3`!)**:
      -- Since `A = (A ∩ B₁) ⊔ (A ∩ B₂)`, `|A| = r ≥ 3`, and NEITHER `B₁ = A` nor `B₂ = A`,
      -- BOTH `|A ∩ B₁| ≥ 1` and `|A ∩ B₂| ≥ 1`, AND at least one of them has size `≥ 2`!
      have hlen_split : (interSorted A B₁).length + (interSorted A B₂).length = r := by
        have h1 := length_inter_add_diff A B₁
        have heq : diffSorted A B₁ = interSorted A B₂ := by
          apply pairwise_eq_of_mem_iff (diffSorted_pairwise hA) (interSorted_pairwise hA)
          intro x; rw [mem_diffSorted, mem_interSorted]
          simp only [B₂, mem_diffSorted, mem_unionSorted]
          constructor
          · rintro ⟨hxA, hnx1⟩; exact ⟨hxA, Or.inl hxA, hnx1⟩
          · rintro ⟨hxA, _, hnx1⟩; exact ⟨hxA, hnx1⟩
        rw [← heq]; omega
      have h1_pos : 1 ≤ (interSorted A B₁).length := by
        apply Classical.byContradiction; intro h0
        have heq0 : (interSorted A B₁).length = 0 := by omega
        have h2r : (interSorted A B₂).length = r := by omega
        -- Then `A ⊆ B₂` and `|A| = |B₂| = r`, forcing `B₂ = A`!
        apply hB₂_not_A
        have hsubA : ∀ x ∈ interSorted A B₂, x ∈ B₂ := fun x hx => (mem_interSorted.mp hx).2
        have hA_eq_inter : interSorted A B₂ = A := by
          apply pairwise_eq_of_mem_iff (interSorted_pairwise hA) hA
          intro x
          refine ⟨fun h => (mem_interSorted.mp h).1, fun hxA => ?_⟩
          apply Classical.byContradiction; intro hnx
          have hsub' : ∀ y ∈ insertSorted x (interSorted A B₂), y ∈ A := fun y hy => by
            rcases (mem_insertSorted x y _).mp hy with rfl | hy'
            · exact hxA
            · exact (mem_interSorted.mp hy').1
          have hle := nodup_length_le_of_subset _ A
            (pairwise_lt_nodup (insertSorted_pairwise (interSorted_pairwise hA) x)) hsub'
          rw [insertSorted_length_of_not_mem hnx, h2r, hAr] at hle; omega
        apply pairwise_eq_of_mem_iff hB₂p hA
        intro x
        refine ⟨fun hx2 => ?_, fun hxA => (mem_interSorted.mp (hA_eq_inter.symm ▸ hxA)).2⟩
        apply Classical.byContradiction; intro hnxA
        have hsub' : ∀ y ∈ insertSorted x A, y ∈ B₂ := fun y hy => by
          rcases (mem_insertSorted x y A).mp hy with rfl | hyA
          · exact hx2
          · exact (mem_interSorted.mp (hA_eq_inter.symm ▸ hyA)).2
        have hle := nodup_length_le_of_subset _ B₂
          (pairwise_lt_nodup (insertSorted_pairwise hA x)) hsub'
        rw [insertSorted_length_of_not_mem hnxA, hAr, hB₂len] at hle; omega
      have h2_pos : 1 ≤ (interSorted A B₂).length := by
        apply Classical.byContradiction; intro h0
        have h1r : (interSorted A B₁).length = r := by omega
        apply hB₁_not_A
        have hA_eq_inter : interSorted A B₁ = A := by
          apply pairwise_eq_of_mem_iff (interSorted_pairwise hA) hA
          intro x
          refine ⟨fun h => (mem_interSorted.mp h).1, fun hxA => ?_⟩
          apply Classical.byContradiction; intro hnx
          have hsub' : ∀ y ∈ insertSorted x (interSorted A B₁), y ∈ A := fun y hy => by
            rcases (mem_insertSorted x y _).mp hy with rfl | hy'
            · exact hxA
            · exact (mem_interSorted.mp hy').1
          have hle := nodup_length_le_of_subset _ A
            (pairwise_lt_nodup (insertSorted_pairwise (interSorted_pairwise hA) x)) hsub'
          rw [insertSorted_length_of_not_mem hnx, h1r, hAr] at hle; omega
        apply pairwise_eq_of_mem_iff hB₁p hA
        intro x
        refine ⟨fun hx1 => ?_, fun hxA => (mem_interSorted.mp (hA_eq_inter.symm ▸ hxA)).2⟩
        apply Classical.byContradiction; intro hnxA
        have hsub' : ∀ y ∈ insertSorted x A, y ∈ B₁ := fun y hy => by
          rcases (mem_insertSorted x y A).mp hy with rfl | hyA
          · exact hx1
          · exact (mem_interSorted.mp (hA_eq_inter.symm ▸ hyA)).2
        have hle := nodup_length_le_of_subset _ B₁
          (pairwise_lt_nodup (insertSorted_pairwise hA x)) hsub'
        rw [insertSorted_length_of_not_mem hnxA, hAr, hB₁len] at hle; omega
      -- Helper to conclude Case 3 once we pick which of `(E₁, E₂)` has `≥ 2` points of `A`!
      have hfinish3 : ∀ (X Y EX EY : List Nat),
          X.Pairwise (· < ·) → Y.Pairwise (· < ·) →
          (∀ x, x ∈ unionSorted X Y ↔ x ∈ unionSorted A B) →
          H.isEdge EX → (∀ x, x ∈ EX ↔ x = z ∨ x ∈ X) → z ∉ X →
          H.isEdge EY → (∀ x, x ∈ EY ↔ x = z ∨ x ∈ Y) → z ∉ Y →
          2 ≤ (interSorted A X).length → 1 ≤ (interSorted A Y).length →
          B ∈ boostResList H A := by
        intro X Y EX EY hXp hYp hXY_eq hEX hEX_iff hzX hEY hEY_iff hzY hX2 hY1
        obtain ⟨u, v, hu, hv, huv⟩ := two_distinct_mem_of_length_ge_two (interSorted_pairwise hA) hX2
        have ⟨huA, huX⟩ := mem_interSorted.mp hu
        have ⟨hvA, hvX⟩ := mem_interSorted.mp hv
        have hEX_mem : EX ∈ H.edgesThrough u v :=
          H.edgesThrough_complete u v EX huv hEX ((hEX_iff u).mpr (Or.inr huX)) ((hEX_iff v).mpr (Or.inr hvX))
        have hzEX : z ∈ EX := (hEX_iff z).mpr (Or.inl rfl)
        obtain ⟨a, ha⟩ : ∃ a, a ∈ interSorted A Y := by
          cases hI : interSorted A Y with
          | nil => rw [hI] at hY1; simp at hY1
          | cons a _ => exact ⟨a, List.mem_cons_self⟩
        have ⟨haA, haY⟩ := mem_interSorted.mp ha
        have haz_ne : a ≠ z := fun h => hzY (h ▸ haY)
        have hEY_mem : EY ∈ edgesThroughPair H a z :=
          edgesThroughPair_complete H haz_ne hEY ((hEY_iff a).mpr (Or.inr haY)) ((hEY_iff z).mpr (Or.inl rfl))
        have hrec : diffSorted (unionSorted ((sortDedup EX).erase z) ((sortDedup EY).erase z)) A = B := by
          rw [erase_sortDedup_edge_eq hXp hzX hEX_iff, erase_sortDedup_edge_eq hYp hzY hEY_iff]
          have hU_eq : unionSorted X Y = unionSorted A B :=
            pairwise_eq_of_mem_iff (unionSorted_pairwise hXp hYp) hU hXY_eq
          rw [hU_eq, diffSorted_unionSorted_left hA hB hdisj]
        unfold boostResList
        rw [List.mem_append]; right
        refine List.mem_flatMap.mpr ⟨(u, v), (mem_pairsOf hA).mpr ⟨huA, hvA, huv⟩, ?_⟩
        refine List.mem_flatMap.mpr ⟨EX, hEX_mem, ?_⟩
        refine List.mem_flatMap.mpr ⟨z, hzEX, ?_⟩
        refine List.mem_flatMap.mpr ⟨a, haA, ?_⟩
        exact List.mem_map.mpr ⟨EY, hEY_mem, hrec⟩
      have hz1 : z ∉ B₁ := by
        unfold isComp at hc1
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc1
        exact hc1.1.2
      have hz2 : z ∉ B₂ := by
        unfold isComp at hc2
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc2
        exact hc2.1.2
      have hU_B12 : ∀ x, x ∈ unionSorted B₁ B₂ ↔ x ∈ unionSorted A B := by
        intro x; rw [mem_unionSorted]; simp only [B₂, mem_diffSorted]
        constructor
        · rintro (hx1 | ⟨hxU, _⟩); exact hB₁sub x hx1; exact hxU
        · intro hxU; by_cases hx1 : x ∈ B₁; exact Or.inl hx1; exact Or.inr ⟨hxU, hx1⟩
      by_cases h1ge2 : 2 ≤ (interSorted A B₁).length
      · exact hfinish3 B₁ B₂ E₁ E₂ hB₁p hB₂p hU_B12 hE₁ hE₁_iff hz1 hE₂ hE₂_iff hz2 h1ge2 h2_pos
      · have h2ge2 : 2 ≤ (interSorted A B₂).length := by omega
        exact hfinish3 B₂ B₁ E₂ E₁ hB₂p hB₁p (fun x => by rw [unionSorted_comm hB₂p hB₁p]; exact hU_B12 x)
          hE₂ hE₂_iff hz2 hE₁ hE₁_iff hz1 h2ge2 h1_pos
  · -- **Overlap (`A ∩ B ≠ ∅`) OR Bad-union (`badB (A ∪ B) = true`) case**:
    -- `boostCount (A ∪ B) = 0`, so `boostResidual ≠ 0` forces `sharedCompPair A B > 0`!
    have hbc0 : boostCount N r badB (unionSorted A B) = 0 := by
      unfold boostCount
      split
      · next h =>
        exfalso; apply hgood; refine ⟨?_, h.2⟩
        intro x hxA hxB
        have hint : 1 ≤ (interSorted A B).length := by
          have hx : x ∈ interSorted A B := mem_interSorted.mpr ⟨hxA, hxB⟩
          cases hi : interSorted A B with
          | nil => rw [hi] at hx; nomatch hx
          | cons _ _ => simp
        have hu := length_union_add_inter hA hB
        omega
      · rfl
    have hpos_sc : 0 < sharedCompPair N r badB A B := by
      unfold boostResidual at hne
      have hnn := sharedCompPair_nonneg N r badB A B
      omega
    have hex_z : ∃ z ∈ rangeList N, isComp N r badB z A = true ∧ isComp N r badB z B = true := by
      apply Classical.byContradiction; intro hno
      have h0 : sharedCompPair N r badB A B = 0 := by
        unfold sharedCompPair
        apply sumList_eq_zero; intro z hz
        cases hc1 : isComp N r badB z A <;> cases hc2 : isComp N r badB z B <;> simp
        exact absurd ⟨z, hz, hc1, hc2⟩ hno
      omega
    obtain ⟨z, _, hcA, hcB⟩ := hex_z
    obtain ⟨hz_pool, _, _, _⟩ := comp_mem_pairEdgeVerts H hA (by omega) hcA
    obtain ⟨_, EB, hEB, hEB_iff⟩ := comp_mem_pairEdgeVerts H hB (by omega) hcB
    have hzB : z ∉ B := by
      unfold isComp at hcB
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcB
      exact hcB.1.2
    -- Subcase 1: `A ∩ B ≠ ∅`!
    by_cases hdisj : ∀ x ∈ A, x ∉ B
    · -- Subcase 2: `A ∩ B = ∅` and `badB (A ∪ B) = true`!
      have hbadU : badB (unionSorted A B) = true := by
        cases hb : badB (unionSorted A B) with
        | true => rfl
        | false => exact absurd ⟨hdisj, hb⟩ hgood
      obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge _ hU).mp hbadU
      by_cases hE_twoA : ∃ u v, u ∈ A ∧ v ∈ A ∧ u < v ∧ u ∈ E ∧ v ∈ E
      · -- Subcase 2a: `E` hits `A` in `≥ 2` points (`E ⊆ pairEdgeVerts H A`) and hits `B` at some `w ∈ E ∩ B`!
        have hex_w : ∃ w, w ∈ E ∧ w ∈ B := by
          apply Classical.byContradiction; intro hno
          have hsubA : ∀ x ∈ E, x ∈ A := fun x hx => by
            rcases (mem_unionSorted A B x).mp (hEsub x hx) with hxA | hxB
            · exact hxA
            · exact absurd ⟨x, hx, hxB⟩ hno
          have hle := nodup_length_le_of_subset E A (H.edge_nodup E hEdge) hsubA
          have hlen := H.edge_len E hEdge; omega
        obtain ⟨w, hwE, hwB⟩ := hex_w
        have hw_pool : w ∈ pairEdgeVerts H A := by
          obtain ⟨u, v, huA, hvA, huv, huE, hvE⟩ := hE_twoA
          unfold pairEdgeVerts; rw [mem_sortDedup, List.mem_append]; right
          exact List.mem_flatMap.mpr ⟨(u, v), (mem_pairsOf hA).mpr ⟨huA, hvA, huv⟩,
            List.mem_flatMap.mpr ⟨E, H.edgesThrough_complete u v E huv hEdge huE hvE, hwE⟩⟩
        have hzw_ne : z ≠ w := fun h => hzB (h ▸ hwB)
        have hEB_mem : EB ∈ edgesThroughPair H z w :=
          edgesThroughPair_complete H hzw_ne hEB ((hEB_iff z).mpr (Or.inl rfl)) ((hEB_iff w).mpr (Or.inr hwB))
        unfold boostResList; rw [List.mem_append, List.mem_append]; left; left
        refine List.mem_flatMap.mpr ⟨z, hz_pool, List.mem_flatMap.mpr ⟨w, hw_pool, ?_⟩⟩
        exact List.mem_map.mpr ⟨EB, hEB_mem, erase_sortDedup_edge_eq hB hzB hEB_iff⟩
      · -- Subcase 2b: `E` hits `A` in only `1` point `w ∈ A`, so `E = {w} ∪ B` (`B` is twin completion of `{z, w}`)!
        have hE_le1A : ∀ u v, u ∈ A → v ∈ A → u ∈ E → v ∈ E → u = v := by
          intro u v huA hvA huE hvE; apply Classical.byContradiction; intro hne'
          by_cases hlt : u < v
          · exact hE_twoA ⟨u, v, huA, hvA, hlt, huE, hvE⟩
          · exact hE_twoA ⟨v, u, hvA, huA, by omega, hvE, huE⟩
        obtain ⟨w, hwA, hwnB, _, hE_iff⟩ := edge_hit_one_A_eq H (by omega) hEdge hEsub hE_le1A
        have hzA : z ∉ A := by
          unfold isComp at hcA
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcA
          exact hcA.1.2
        have hzw_ne : z ≠ w := fun h => hzA (h ▸ hwA)
        unfold boostResList; rw [List.mem_append, List.mem_append]; left; right
        refine List.mem_flatMap.mpr ⟨z, hz_pool, List.mem_flatMap.mpr ⟨w, hwA, ?_⟩⟩
        exact twinCompletionsPair_complete H hzw_ne hB hBr hzB hwnB ⟨EB, hEB, hEB_iff⟩ ⟨E, hEdge, hE_iff⟩
    · -- Subcase 1: `∃ w ∈ A ∩ B`! Then `w ∈ A ⊆ pool`, `z ∈ pool`, `{z, w} ⊆ EB`!
      have hex_w : ∃ w, w ∈ A ∧ w ∈ B := by
        apply Classical.byContradiction; intro hno; apply hdisj; intro x hxA hxB; exact hno ⟨x, hxA, hxB⟩
      obtain ⟨w, hwA, hwB⟩ := hex_w
      have hw_pool : w ∈ pairEdgeVerts H A := by
        unfold pairEdgeVerts; rw [mem_sortDedup, List.mem_append]; exact Or.inl hwA
      have hzw_ne : z ≠ w := fun h => hzB (h ▸ hwB)
      have hEB_mem : EB ∈ edgesThroughPair H z w :=
        edgesThroughPair_complete H hzw_ne hEB ((hEB_iff z).mpr (Or.inl rfl)) ((hEB_iff w).mpr (Or.inr hwB))
      unfold boostResList; rw [List.mem_append, List.mem_append]; left; left
      refine List.mem_flatMap.mpr ⟨z, hz_pool, List.mem_flatMap.mpr ⟨w, hw_pool, ?_⟩⟩
      exact List.mem_map.mpr ⟨EB, hEB_mem, erase_sortDedup_edge_eq hB hzB hEB_iff⟩

/-- **Universal Magnitude Bound on `|boostResidual N r badB A B|`**:
    `≤ 2^{2r} * (r + r² Δ₂ (r + 1))` (independent of `N`!). -/
theorem abs_boostResidual_le {r Δ₂ Δ_twin : Nat} (hr : 3 ≤ r)
    {badB : List Nat → Bool} (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) {N : Nat}
    {A B : List Nat} (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hAr : A.length = r) (hBr : B.length = r) :
    (Int.natAbs (boostResidual N r badB A B) : Int) ≤
      (2 : Int) ^ (2 * r) * ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) := by
  let P : Int := ((r + r * r * Δ₂ * (r + 1) : Nat) : Int)
  have hsc_nn : 0 ≤ sharedCompPair N r badB A B := sharedCompPair_nonneg N r badB A B
  have hsc_le : sharedCompPair N r badB A B ≤ P :=
    sharedCompPair_le_pool H hA (by omega) (by omega)
  have hbc_nn : 0 ≤ boostCount N r badB (unionSorted A B) := boostCount_nonneg N r badB _
  have hbc_le : boostCount N r badB (unionSorted A B) ≤ (2 : Int) ^ (2 * r) * P := by
    unfold boostCount
    split
    · next h =>
      have hU := unionSorted_pairwise hA hB
      have hterm : ∀ B₁ ∈ halfPartitions r (unionSorted A B),
          sharedCompPair N r badB B₁ (diffSorted (unionSorted A B) B₁) ≤ P := by
        intro B₁ hB₁
        obtain ⟨hB₁p, hB₁len, _, _, _, _, _⟩ := (mem_halfPartitions_iff (by omega) hU).mp hB₁
        exact sharedCompPair_le_pool H hB₁p (by omega) (by omega)
      have h1 := sumList_le_length_mul_of_le hterm
      have hlen := halfPartitions_length_le r (unionSorted A B)
      rw [h.1] at hlen
      have hlen_i : ((halfPartitions r (unionSorted A B)).length : Int) ≤ (2 : Int) ^ (2 * r) := by
        have : ((2 ^ (2 * r) : Nat) : Int) = (2 : Int) ^ (2 * r) := by simp
        rw [← this]; exact Int.ofNat_le.mpr hlen
      have hP_nn : 0 ≤ P := Int.natCast_nonneg _
      exact Int.le_trans h1 (Int.mul_le_mul_of_nonneg_right hlen_i hP_nn)
    · exact Int.mul_nonneg (pow_nonneg_int (by decide) _) (Int.natCast_nonneg _)
  have h2pow_ge1 : (1 : Int) ≤ (2 : Int) ^ (2 * r) := by
    have := pow_pos_int (by decide : (0 : Int) < 2) (2 * r); omega
  have hP_le : P ≤ (2 : Int) ^ (2 * r) * P := by
    have := Int.mul_le_mul_of_nonneg_right h2pow_ge1 (Int.natCast_nonneg _ : 0 ≤ P)
    rwa [Int.one_mul] at this
  unfold boostResidual
  dsimp only [P] at *
  omega

/-! ## Section 6. Headline Theorem 1 — Abstract Critical-Boundary (`k = r + 1`) Linear Barrier (`r ≥ 3`) -/

/-- Explicit universal integer denominator `criticalDenom r Δ₂ Δ_twin` independent of `N`. -/
def criticalDenom (r Δ₂ Δ_twin : Nat) : Int :=
  let M₁ : Int := (maxDeltaCritDegree r Δ₂ Δ_twin : Int)
  let M₂ : Int := (maxBoostResDegree r Δ₂ Δ_twin : Int)
  let P  : Int := ((r + r * r * Δ₂ * (r + 1) : Nat) : Int)
  2 + 2 * (8 : Int) ^ r * M₁ + 4 * M₂ * (2 : Int) ^ (2 * r) * P

theorem criticalDenom_ge_two (r Δ₂ Δ_twin : Nat) : 2 ≤ criticalDenom r Δ₂ Δ_twin := by
  unfold criticalDenom
  dsimp only
  have h1 : (0 : Int) ≤ 2 * (8 : Int) ^ r * (maxDeltaCritDegree r Δ₂ Δ_twin : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int (by decide) r)) (Int.natCast_nonneg _)
  have h2 : (0 : Int) ≤ 4 * (maxBoostResDegree r Δ₂ Δ_twin : Int) * (2 : Int) ^ (2 * r) *
      ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
      (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _)
  omega

/-- **HEADLINE THEOREM 1 (Abstract Critical-Boundary `k = r + 1` Lasserre Linear Blindness, `r ≥ 3`)**:
    For EVERY `r ≥ 3`, EVERY `(r + 1)`-uniform hypergraph with pair-codegree `≤ Δ₂` and
    twin-completion bound `≤ Δ_twin`, and EVERY `N : Nat`:
    `L_r(H) ≥ L_r^+(H) ≥ N / criticalDenom r Δ₂ Δ_twin`! -/
theorem critical_boundary_lasserre_linear_barrier {r Δ₂ Δ_twin : Nat} (hr : 3 ≤ r)
    {badB : List Nat → Bool} (H : CriticalBoundaryHypergraph r Δ₂ Δ_twin badB) (N : Nat) :
    let q : Int := criticalDenom r Δ₂ Δ_twin
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    let μ := critMoment N r q badB
    FeasibleLasserre (fun S => badB S = true) N r D μ ∧
    (∀ S : List Nat, 0 ≤ μ S) ∧
    q * sumObjLasserre N μ = (N : Int) * D := by
  intro q D μ
  have hq2 : 2 ≤ q := criticalDenom_ge_two r Δ₂ Δ_twin
  have hq_pos : 0 < q := by omega
  have hqm1_pos : 0 < q - 1 := by omega
  have hD_pos : 0 < D := Int.mul_pos (by omega) (pow_pos_int hq_pos (2 * r))
  have hmin : ∀ S : List Nat, S.Pairwise (· < ·) → badB S = true → r + 1 ≤ S.length := by
    intro S hSp hS
    obtain ⟨E, hEdge, hEsub⟩ := (H.bad_iff_exists_edge S hSp).mp hS
    have hle := nodup_length_le_of_subset E S (H.edge_nodup E hEdge) hEsub
    have hEk := H.edge_len E hEdge; omega
  have hsingle : ∀ i, i < N → badB [i] = false := by
    intro i _
    cases hb : badB [i] with
    | false => rfl
    | true => have := hmin [i] (List.pairwise_singleton _ i) hb; simp at this; omega
  have h0 : badB [] = false := by
    cases hb : badB [] with
    | false => rfl
    | true => have := hmin [] List.Pairwise.nil hb; simp at this
  refine ⟨⟨hD_pos, ?_, ?_, ?_⟩, critMoment_nonneg N r (by omega) badB, ?_⟩
  · -- `μ [] = D`
    have hbc0 : boostCount N r badB [] = 0 := by
      unfold boostCount; rw [ite_eq_right (by simp; omega)]
    simp [μ, critMoment, bernoulliMoment, h0, hbc0, D]
  · -- `bad_zero`
    intro S _ _ hbad
    have hbc0 : boostCount N r badB S = 0 := by
      unfold boostCount; rw [ite_eq_right (by rw [hbad]; simp)]
    simp [μ, critMoment, bernoulliMoment, hbad, hbc0]
  · -- `psd`: exact integer completion square + Half-1 (`Δ`) + Half-2 (`R_boost`)!
    intro v
    rw [quad_crit_decomp N r hr hq2 hmin v]
    let U := mobiusU N r 1 q v
    -- Term 0: `quadComp ≥ 0`
    have hT0 : 0 ≤ quadComp N r q badB v := quadComp_nonneg N r q badB v
    -- Term 1: leftover diagonal `≥ 0`
    have hT1 : 0 ≤ sumList (allSubsetsUpTo N r) (fun A =>
        if A.length = 0 then 2 * (q - 1) * (U A * U A)
        else if A.length = 1 then (q - 1) * (q - 1) * (U A * U A)
        else if A.length < r then (q - 1) * (q - 1) ^ A.length * (U A * U A)
        else 0) := by
      apply sumList_nonneg; intro A _
      split
      · exact Int.mul_nonneg (by omega) (sq_nonneg _)
      · split
        · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (sq_nonneg _)
        · split
          · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (pow_nonneg_int (by omega) _)) (sq_nonneg _)
          · exact Int.le_refl 0
    -- Term 2 (Half 1): `∑_{|A|≥2} (q-1)^|A| U_A^2 - 2 ∑_{|A|≥2, |B|≥2} U_A U_B Δ(A, B) ≥ 0`!
    have hT2_inner : 0 ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
        - 2 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) := by
      have hM1_pos : 1 ≤ maxDeltaCritDegree r Δ₂ Δ_twin := by
        unfold maxDeltaCritDegree
        dsimp only
        have := Nat.one_le_pow r (r + r * r * Δ₂ * (r + 1) + 1) (by omega)
        omega
      let M₁ : Int := (maxDeltaCritDegree r Δ₂ Δ_twin : Int)
      have hM1_ge1 : 1 ≤ M₁ := Int.ofNat_le.mpr hM1_pos
      have h2M1_pos : 0 < 2 * M₁ := by omega
      -- Pointwise square bound: `(2 * M₁ * Δ(A, B))^2 ≤ (q - 1)^|A| * (q - 1)^|B|`!
      have hsq1 : ∀ A ∈ allSubsetsUpTo N r, ∀ B ∈ allSubsetsUpTo N r,
          2 ≤ A.length → 2 ≤ B.length →
          (2 * M₁ * deltaInt 1 q badB A B) * (2 * M₁ * deltaInt 1 q badB A B) ≤
          (q - 1) ^ A.length * (q - 1) ^ B.length := by
        intro A hA B hB _ _
        obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
        have habs := abs_deltaInt_le (by decide : (0 : Int) < 1) (by omega : (1 : Int) ≤ q) hmin hAc.1 hBc.1
        by_cases hkAB : r + 1 ≤ A.length + B.length
        · rw [ite_eq_left hkAB, one_pow_int, Int.mul_one] at habs
          let s := A.length + B.length
          have hdel_sq : deltaInt 1 q badB A B * deltaInt 1 q badB A B =
              (Int.natAbs (deltaInt 1 q badB A B) : Int) * (Int.natAbs (deltaInt 1 q badB A B) : Int) := by
            cases deltaInt 1 q badB A B with
            | ofNat n => simp
            | negSucc n => rfl
          have h1 : (2 * M₁ * deltaInt 1 q badB A B) * (2 * M₁ * deltaInt 1 q badB A B) ≤
              (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) *
              (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) := by
            have hl : (2 * M₁ * deltaInt 1 q badB A B) * (2 * M₁ * deltaInt 1 q badB A B) =
                (2 * M₁ * (Int.natAbs (deltaInt 1 q badB A B) : Int)) *
                (2 * M₁ * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by
              calc (2 * M₁ * deltaInt 1 q badB A B) * (2 * M₁ * deltaInt 1 q badB A B)
                  = (2 * M₁ * (2 * M₁)) * (deltaInt 1 q badB A B * deltaInt 1 q badB A B) := by ac_rfl
                _ = (2 * M₁ * (2 * M₁)) * ((Int.natAbs (deltaInt 1 q badB A B) : Int) *
                    (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by rw [hdel_sq]
                _ = (2 * M₁ * (Int.natAbs (deltaInt 1 q badB A B) : Int)) *
                    (2 * M₁ * (Int.natAbs (deltaInt 1 q badB A B) : Int)) := by ac_rfl
            rw [hl]
            have hm1 := Int.mul_le_mul_of_nonneg_left habs (by omega : 0 ≤ 2 * M₁)
            have hm2 : 0 ≤ 2 * M₁ * (Int.natAbs (deltaInt 1 q badB A B) : Int) :=
              Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
            have hb_nn : 0 ≤ 2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1))) :=
              Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nonneg_int (by decide) s) (pow_nonneg_int (by omega) _))
            exact Int.mul_le_mul hm1 hm1 hm2 hb_nn
          -- Multiply by `2^s`: suffices `2^s * (2 M₁ * 2^s * q^{s-(r+1)})^2 ≤ (2(q-1))^s`!
          -- Since `q ≤ 2(q-1)` and `2(r+1) - s ≥ 2`, `(2(q-1))^s ≥ q^s = q^{2(s-(r+1))} * q^{2(r+1)-s} ≥ q^{2(s-(r+1))} * q^2`,
          -- and `q ≥ 2 * 8^r * M₁` => `q^2 ≥ 4 * M₁^2 * 8^{2r} ≥ 4 * M₁^2 * 8^s`!
          have h2s_pos : 0 < (2 : Int) ^ s := pow_pos_int (by decide) s
          suffices hmul :
              (2 : Int) ^ s * ((2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) *
                (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1))))) ≤
              (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) by
            apply Classical.byContradiction; intro hlt
            have hneg : (2 : Int) ^ s * (((q - 1) ^ A.length * (q - 1) ^ B.length) -
                ((2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) *
                 (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))))) < 0 :=
              Int.mul_neg_of_pos_of_neg h2s_pos (by omega)
            rw [Int.mul_sub] at hneg; omega
          have hrhs : (2 : Int) ^ s * ((q - 1) ^ A.length * (q - 1) ^ B.length) = (2 * (q - 1)) ^ s := by
            rw [← Int.pow_add]
            change (2 : Int) ^ s * (q - 1) ^ s = (2 * (q - 1)) ^ s
            rw [← Int.mul_pow]
          have hq_le : q ^ s ≤ (2 * (q - 1)) ^ s := pow_le_pow_left_int (by omega) (by omega) s
          have h8s : (2 : Int) ^ s * ((2 : Int) ^ s * (2 : Int) ^ s) = (8 : Int) ^ s := by
            have h1' : (2 : Int) ^ s * (2 : Int) ^ s = (4 : Int) ^ s := by rw [← Int.mul_pow]; rfl
            rw [h1', ← Int.mul_pow]; rfl
          have h8_le : (8 : Int) ^ s ≤ (8 : Int) ^ (2 * r) := by
            have hs2r : s ≤ 2 * r := by omega
            have : (8 : Int) ^ (2 * r) = (8 : Int) ^ s * (8 : Int) ^ (2 * r - s) := by
              rw [← Int.pow_add]; congr 1; omega
            rw [this]
            have hpos := pow_pos_int (by decide : (0 : Int) < 8) (2 * r - s)
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ (8 : Int) ^ (2 * r - s) by omega)
              (pow_nonneg_int (by decide : (0 : Int) ≤ 8) s)
            rwa [Int.mul_one] at this
          have hq_ge_base : 2 * (8 : Int) ^ r * M₁ ≤ q := by
            dsimp only [q, criticalDenom, M₁]
            have hrest : (0 : Int) ≤ 4 * (maxBoostResDegree r Δ₂ Δ_twin : Int) * (2 : Int) ^ (2 * r) *
                ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _))
                (pow_nonneg_int (by decide) _)) (Int.natCast_nonneg _)
            omega
          have hbase_nn : 0 ≤ 2 * (8 : Int) ^ r * M₁ :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int (by decide) r)) (by omega)
          have hq2_ge : (2 * M₁) * (2 * M₁) * (8 : Int) ^ (2 * r) ≤ q ^ 2 := by
            have hsq_b := Int.mul_le_mul hq_ge_base hq_ge_base hbase_nn (by omega)
            have h8sq : (8 : Int) ^ r * (8 : Int) ^ r = (8 : Int) ^ (2 * r) := by
              rw [← Int.pow_add]; congr 1; omega
            have heq_l : (2 * (8 : Int) ^ r * M₁) * (2 * (8 : Int) ^ r * M₁) =
                (2 * M₁) * (2 * M₁) * ((8 : Int) ^ r * (8 : Int) ^ r) := by ac_rfl
            have heq_r : q * q = q ^ 2 := by simp [Int.pow_succ]
            rw [heq_l, h8sq, heq_r] at hsq_b; exact hsq_b
          have hq_split : q ^ (2 * (s - (r + 1))) * q ^ 2 ≤ q ^ s := by
            have hexp : 2 * (s - (r + 1)) + 2 ≤ s := by omega
            rw [← Int.pow_add]
            have : q ^ s = q ^ (2 * (s - (r + 1)) + 2) * q ^ (s - (2 * (s - (r + 1)) + 2)) := by
              rw [← Int.pow_add]; congr 1; omega
            rw [this]
            have hp := pow_pos_int hq_pos (s - (2 * (s - (r + 1)) + 2))
            have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ q ^ (s - (2 * (s - (r + 1)) + 2)) by omega)
              (pow_nonneg_int (by omega : 0 ≤ q) (2 * (s - (r + 1)) + 2))
            rwa [Int.mul_one] at this
          have hlhs_eq : (2 : Int) ^ s * ((2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) *
              (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1))))) =
              q ^ (2 * (s - (r + 1))) * ((2 * M₁) * (2 * M₁) * (8 : Int) ^ s) := by
            have hq2' : q ^ (s - (r + 1)) * q ^ (s - (r + 1)) = q ^ (2 * (s - (r + 1))) := by
              rw [← Int.pow_add]; congr 1; omega
            calc (2 : Int) ^ s * ((2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))) *
                  (2 * M₁ * ((2 : Int) ^ s * q ^ (s - (r + 1)))))
                = (q ^ (s - (r + 1)) * q ^ (s - (r + 1))) *
                  ((2 * M₁) * (2 * M₁) * ((2 : Int) ^ s * ((2 : Int) ^ s * (2 : Int) ^ s))) := by ac_rfl
              _ = q ^ (2 * (s - (r + 1))) * ((2 * M₁) * (2 * M₁) * (8 : Int) ^ s) := by rw [hq2', h8s]
          rw [hlhs_eq, hrhs]
          have hmid1 : (2 * M₁) * (2 * M₁) * (8 : Int) ^ s ≤ q ^ 2 :=
            Int.le_trans (Int.mul_le_mul_of_nonneg_left h8_le (Int.mul_nonneg (by omega) (by omega))) hq2_ge
          exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hmid1 (pow_nonneg_int (by omega) _))
            (Int.le_trans hq_split hq_le)
        · rw [ite_eq_right hkAB] at habs
          have h0d : deltaInt 1 q badB A B = 0 := by omega
          rw [h0d, Int.mul_zero, Int.zero_mul]
          exact Int.mul_nonneg (pow_nonneg_int (by omega) _) (pow_nonneg_int (by omega) _)
      -- Sum `quad_dom_abs` over all `(A, B)` with `2 ≤ |A|, 2 ≤ |B|, Δ(A, B) ≠ 0`!
      have hdom :
          2 * M₁ * (2 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) ≤
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B)
              else 0)) := by
        rw [← Int.mul_assoc, ← sumList_mul_left]
        apply sumList_le; intro A hA
        rw [← sumList_mul_left]
        apply sumList_le; intro B hB
        by_cases h22 : 2 ≤ A.length ∧ 2 ≤ B.length
        · by_cases hne : deltaInt 1 q badB A B ≠ 0
          · rw [ite_eq_left h22, ite_eq_left ⟨h22.1, h22.2, hne⟩]
            have hq_nn_A : 0 ≤ (q - 1) ^ A.length := pow_nonneg_int (by omega) _
            have hq_nn_B : 0 ≤ (q - 1) ^ B.length := pow_nonneg_int (by omega) _
            have hqab := (quad_dom_abs hq_nn_A hq_nn_B (hsq1 A hA B hB h22.1 h22.2) (U A) (U B)).2
            have heq : 2 * M₁ * 2 * (U A * U B * deltaInt 1 q badB A B) =
                2 * (U A * U B * (2 * M₁ * deltaInt 1 q badB A B)) := by ac_rfl
            omega
          · have hd0 : deltaInt 1 q badB A B = 0 := by omega
            have hnot : ¬ (2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0) := fun h => hne h.2.2
            rw [ite_eq_left h22, ite_eq_right hnot, hd0, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
        · have hnot : ¬ (2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0) := fun h => h22 ⟨h.1, h.2.1⟩
          simp [h22, hnot]
      -- Split RHS into `A`-side + `B`-side; each row has `≤ M₁` nonzero entries via `deltaCritList`!
      have hrhs_le :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B)
              else 0)) ≤
          2 * M₁ * sumList (allSubsetsUpTo N r) (fun A =>
            if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by
        have hsplit : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B)
              else 0)) =
            2 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                  (q - 1) ^ A.length * (U A * U A)
                else 0)) := by
          have hadd : sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                  (q - 1) ^ A.length * (U A * U A) + (q - 1) ^ B.length * (U B * U B)
                else 0)) =
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                    (q - 1) ^ A.length * (U A * U A) else 0)) +
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                    (q - 1) ^ B.length * (U B * U B) else 0)) := by
            rw [← sumList_add]
            apply sumList_congr; intro A _; rw [← sumList_add]
            apply sumList_congr; intro B _
            split <;> simp
          rw [hadd]
          have hswap : sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                  (q - 1) ^ B.length * (U B * U B) else 0)) =
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                    (q - 1) ^ A.length * (U A * U A) else 0)) := by
            rw [sumList_swap]
            apply sumList_congr; intro B hB
            apply sumList_congr; intro A hA
            obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
            obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
            rw [deltaInt_symm 1 q badB hAc.1 hBc.1]
            by_cases h1 : 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB B A ≠ 0
            · have h2 : 2 ≤ B.length ∧ 2 ≤ A.length ∧ deltaInt 1 q badB B A ≠ 0 := ⟨h1.2.1, h1.1, h1.2.2⟩
              rw [ite_eq_left h1, ite_eq_left h2]
            · have h2 : ¬ (2 ≤ B.length ∧ 2 ≤ A.length ∧ deltaInt 1 q badB B A ≠ 0) :=
                fun h => h1 ⟨h.2.1, h.1, h.2.2⟩
              rw [ite_eq_right h1, ite_eq_right h2]
          rw [hswap]; omega
        rw [hsplit]
        have hrow : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                (q - 1) ^ A.length * (U A * U A) else 0)) ≤
            M₁ * sumList (allSubsetsUpTo N r) (fun A =>
              if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro A hA
          obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
          by_cases hA2 : 2 ≤ A.length
          · rw [ite_eq_left hA2]
            let P := fun B => decide (2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0)
            have hterm_nn : 0 ≤ (q - 1) ^ A.length * (U A * U A) :=
              Int.mul_nonneg (pow_nonneg_int (by omega) _) (sq_nonneg _)
            have hcnt := sumList_indicator_le_count (L := allSubsetsUpTo N r) P
              (f := fun B => if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                (q - 1) ^ A.length * (U A * U A) else 0) hterm_nn
              (fun B _ hF => by
                have hnf : ¬ (2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0) := of_decide_eq_false hF
                have hnot : ¬ (2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0) := fun h => hnf ⟨h.2.1, h.2.2⟩
                exact ite_eq_right hnot)
              (fun B _ hT => by
                have ht : 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 := of_decide_eq_true hT
                have heq : (if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                  (q - 1) ^ A.length * (U A * U A) else 0) = (q - 1) ^ A.length * (U A * U A) :=
                  ite_eq_left ⟨hA2, ht.1, ht.2⟩
                rw [heq]; exact Int.le_refl _)
            have hsub : ∀ B ∈ allSubsetsUpTo N r, P B = true → B ∈ deltaCritList H A := by
              intro B hB hT
              obtain ⟨hBc, hBlen⟩ := mem_allSubsetsUpTo.mp hB
              have ht := of_decide_eq_true hT
              exact mem_deltaCritList_of_deltaInt_ne_zero H hAc.1 hBc.1 hA2 hAlen hBlen ht.2
            have hflen := filter_length_le_of_subset (allSubsetsUpTo_nodup N r) P hsub
            have hdlen := deltaCritList_length_le H hAc.1 hAlen
            have hM : (((allSubsetsUpTo N r).filter P).length : Int) ≤ M₁ :=
              Int.ofNat_le.mpr (Nat.le_trans hflen hdlen)
            exact Int.le_trans hcnt (Int.mul_le_mul_of_nonneg_right hM hterm_nn)
          · rw [ite_eq_right hA2, Int.mul_zero]
            have h0s : sumList (allSubsetsUpTo N r) (fun B =>
                if 2 ≤ A.length ∧ 2 ≤ B.length ∧ deltaInt 1 q badB A B ≠ 0 then
                  (q - 1) ^ A.length * (U A * U A) else 0) = 0 :=
              sumList_eq_zero (fun B _ => by simp [hA2])
            omega
        have hmul2 := Int.mul_le_mul_of_nonneg_left hrow (by decide : (0 : Int) ≤ 2)
        have heq : 2 * (M₁ * sumList (allSubsetsUpTo N r) (fun A =>
            if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)) =
            2 * M₁ * sumList (allSubsetsUpTo N r) (fun A =>
              if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) := by ac_rfl
        omega
      have hcomb := Int.le_trans hdom hrhs_le
      apply Classical.byContradiction; intro hneg
      have hlt := Int.mul_neg_of_pos_of_neg h2M1_pos (by omega :
        sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0) -
        2 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0)) < 0)
      rw [Int.mul_sub] at hlt; omega
    have hT2 : 0 ≤ (q - 1) * (
        sumList (allSubsetsUpTo N r) (fun A =>
          if 2 ≤ A.length then (q - 1) ^ A.length * (U A * U A) else 0)
        - 2 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if 2 ≤ A.length ∧ 2 ≤ B.length then U A * U B * deltaInt 1 q badB A B else 0))) :=
      Int.mul_nonneg (by omega) hT2_inner
    -- Term 3 (Half 2): `∑_{|A|=r} (q-1)^{r+1} U_A^2 + 4 ∑_{|A|=r, |B|=r} U_A U_B R_boost(A, B) ≥ 0`!
    have hT3 : 0 ≤
        sumList (allSubsetsUpTo N r) (fun A =>
          if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0)
        + 4 * sumList (allSubsetsUpTo N r) (fun A =>
          sumList (allSubsetsUpTo N r) (fun B =>
            if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0)) := by
      let M₂ : Int := (maxBoostResDegree r Δ₂ Δ_twin : Int)
      let P : Int := ((r + r * r * Δ₂ * (r + 1) : Nat) : Int)
      let Bmax : Int := (2 : Int) ^ (2 * r) * P
      -- Show `-4 * ∑_{|A|=r,|B|=r} U_A U_B R_boost ≤ 4 * Bmax * M₂ * ∑_{|A|=r} U_A^2 ≤ (q-1)^{r+1} * ∑_{|A|=r} U_A^2`!
      have hpt3 :
          - (4 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0))) ≤
          2 * Bmax * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then
                U A * U A + U B * U B
              else 0)) := by
        have hneg_in : - (4 * sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0))) =
            sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r then - (4 * (U A * U B * boostResidual N r badB A B)) else 0)) := by
          have : -(4 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0))) =
              (-4) * sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if A.length = r ∧ B.length = r then U A * U B * boostResidual N r badB A B else 0)) := by omega
          rw [this, ← sumList_mul_left]
          apply sumList_congr; intro A _; rw [← sumList_mul_left]
          apply sumList_congr; intro B _
          split <;> omega
        rw [hneg_in, ← sumList_mul_left]
        apply sumList_le; intro A hA
        rw [← sumList_mul_left]
        apply sumList_le; intro B hB
        obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
        obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
        by_cases hrr : A.length = r ∧ B.length = r
        · by_cases hne : boostResidual N r badB A B ≠ 0
          · rw [ite_eq_left hrr, ite_eq_left ⟨hrr.1, hrr.2, hne⟩]
            have habs := abs_boostResidual_le hr H (N := N) hAc.1 hBc.1 hrr.1 hrr.2
            have hBmax_nn : 0 ≤ Bmax := Int.mul_nonneg (pow_nonneg_int (by decide) _) (Int.natCast_nonneg _)
            have hcs : -(2 * (U A * U B * boostResidual N r badB A B)) ≤ Bmax * (U A * U A + U B * U B) := by
              -- `Bmax * (x^2 + y^2) + 2 x y r ≥ (|r| - |r|) ...` directly via `quad_dom_abs`!
              have hsq : boostResidual N r badB A B * boostResidual N r badB A B ≤ Bmax * Bmax := by
                have hdsq : boostResidual N r badB A B * boostResidual N r badB A B =
                    (Int.natAbs (boostResidual N r badB A B) : Int) * (Int.natAbs (boostResidual N r badB A B) : Int) := by
                  cases boostResidual N r badB A B with
                  | ofNat n => simp
                  | negSucc n => rfl
                rw [hdsq]
                exact Int.mul_le_mul habs habs (Int.natCast_nonneg _) hBmax_nn
              have hqab := (quad_dom_abs hBmax_nn hBmax_nn hsq (U A) (U B)).1
              have e2 : Bmax * (U A * U A) + Bmax * (U B * U B) = Bmax * (U A * U A + U B * U B) := (Int.mul_add _ _ _).symm
              omega
            have h2k : 2 * Bmax * (U A * U A + U B * U B) = 2 * (Bmax * (U A * U A + U B * U B)) := Int.mul_assoc _ _ _
            omega
          · have hr0 : boostResidual N r badB A B = 0 := by omega
            have hnot : ¬ (A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0) := fun h => hne h.2.2
            rw [ite_eq_left hrr, ite_eq_right hnot, hr0, Int.mul_zero, Int.mul_zero]; exact Int.le_refl 0
        · have hnot : ¬ (A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0) := fun h => hrr ⟨h.1, h.2.1⟩
          simp [hrr, hnot]
      have hsym_cnt :
          sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then
                U A * U A + U B * U B else 0)) ≤
          2 * M₂ * sumList (allSubsetsUpTo N r) (fun A =>
            if A.length = r then U A * U A else 0) := by
        have hadd : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then
                U A * U A + U B * U B else 0)) =
            2 * sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then
                  U A * U A else 0)) := by
          have hs : sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then
                  U A * U A + U B * U B else 0)) =
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0)) +
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U B * U B else 0)) := by
            rw [← sumList_add]; apply sumList_congr; intro A _; rw [← sumList_add]
            apply sumList_congr; intro B _; split <;> simp
          rw [hs]
          have hsw : sumList (allSubsetsUpTo N r) (fun A =>
              sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U B * U B else 0)) =
              sumList (allSubsetsUpTo N r) (fun A =>
                sumList (allSubsetsUpTo N r) (fun B =>
                  if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0)) := by
            rw [sumList_swap]
            apply sumList_congr; intro B hB; apply sumList_congr; intro A hA
            obtain ⟨hAc, _⟩ := mem_allSubsetsUpTo.mp hA
            obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
            rw [boostResidual_symm N r badB hAc.1 hBc.1]
            by_cases h1 : A.length = r ∧ B.length = r ∧ boostResidual N r badB B A ≠ 0
            · have h2 : B.length = r ∧ A.length = r ∧ boostResidual N r badB B A ≠ 0 := ⟨h1.2.1, h1.1, h1.2.2⟩
              rw [ite_eq_left h1, ite_eq_left h2]
            · have h2 : ¬ (B.length = r ∧ A.length = r ∧ boostResidual N r badB B A ≠ 0) := fun h => h1 ⟨h.2.1, h.1, h.2.2⟩
              rw [ite_eq_right h1, ite_eq_right h2]
          rw [hsw]; omega
        rw [hadd]
        have hrow : sumList (allSubsetsUpTo N r) (fun A =>
            sumList (allSubsetsUpTo N r) (fun B =>
              if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0)) ≤
            M₂ * sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0) := by
          rw [← sumList_mul_left]
          apply sumList_le; intro A hA
          obtain ⟨hAc, hAlen⟩ := mem_allSubsetsUpTo.mp hA
          by_cases hAr : A.length = r
          · rw [ite_eq_left hAr]
            let PB := fun B => decide (B.length = r ∧ boostResidual N r badB A B ≠ 0)
            have hcnt := sumList_indicator_le_count (L := allSubsetsUpTo N r) PB
              (f := fun B => if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0)
              (sq_nonneg (U A))
              (fun B _ hF => by
                have hnf := of_decide_eq_false hF
                have hnot : ¬ (A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0) := fun h => hnf ⟨h.2.1, h.2.2⟩
                exact ite_eq_right hnot)
              (fun B _ hT => by
                have ht := of_decide_eq_true hT
                have heq : (if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0) =
                  U A * U A := ite_eq_left ⟨hAr, ht.1, ht.2⟩
                rw [heq]; exact Int.le_refl _)
            have hsub : ∀ B ∈ allSubsetsUpTo N r, PB B = true → B ∈ boostResList H A := by
              intro B hB hT
              obtain ⟨hBc, _⟩ := mem_allSubsetsUpTo.mp hB
              have ht := of_decide_eq_true hT
              exact mem_boostResList_of_ne_zero hr H hAc.1 hBc.1 hAr ht.1 ht.2
            have hflen := filter_length_le_of_subset (allSubsetsUpTo_nodup N r) PB hsub
            have hblen := boostResList_length_le H hAc.1 hAlen
            exact Int.le_trans hcnt (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_trans hflen hblen)) (sq_nonneg _))
          · rw [ite_eq_right hAr, Int.mul_zero]
            have h0s : sumList (allSubsetsUpTo N r) (fun B =>
                if A.length = r ∧ B.length = r ∧ boostResidual N r badB A B ≠ 0 then U A * U A else 0) = 0 :=
              sumList_eq_zero (fun B _ => by simp [hAr])
            omega
        have hmul2 := Int.mul_le_mul_of_nonneg_left hrow (by decide : (0 : Int) ≤ 2)
        have heq : 2 * (M₂ * sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0)) =
            2 * M₂ * sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0) := by ac_rfl
        omega
      -- Finally `4 * M₂ * Bmax ≤ q - 1 ≤ (q - 1) * (q - 1)^r`!
      have hcoef : 4 * M₂ * Bmax ≤ (q - 1) * (q - 1) ^ r := by
        have h1 : 4 * M₂ * Bmax ≤ q - 1 := by
          dsimp only [q, criticalDenom, M₂, Bmax, P]
          have hnn1 : (0 : Int) ≤ 2 * (8 : Int) ^ r * (maxDeltaCritDegree r Δ₂ Δ_twin : Int) :=
            Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int (by decide) r)) (Int.natCast_nonneg _)
          have heq : 4 * (maxBoostResDegree r Δ₂ Δ_twin : Int) * ((2 : Int) ^ (2 * r) * ((r + r * r * Δ₂ * (r + 1) : Nat) : Int)) =
              4 * (maxBoostResDegree r Δ₂ Δ_twin : Int) * (2 : Int) ^ (2 * r) * ((r + r * r * Δ₂ * (r + 1) : Nat) : Int) := by ac_rfl
          omega
        have hpow_ge1 : (1 : Int) ≤ (q - 1) ^ r := by
          have := pow_pos_int hqm1_pos r; omega
        have h2 := Int.mul_le_mul_of_nonneg_left hpow_ge1 (by omega : 0 ≤ q - 1)
        rw [Int.mul_one] at h2
        exact Int.le_trans h1 h2
      have hsumU_nn : 0 ≤ sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0) :=
        sumList_nonneg (fun A _ => by split; exact sq_nonneg _; exact Int.le_refl 0)
      have hBmax_nn : 0 ≤ Bmax := Int.mul_nonneg (pow_nonneg_int (by decide) _) (Int.natCast_nonneg _)
      have hstep1 := Int.le_trans hpt3 (Int.mul_le_mul_of_nonneg_left hsym_cnt (by omega : 0 ≤ 2 * Bmax))
      have heq4 : 2 * Bmax * (2 * M₂ * sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0)) =
          (4 * M₂ * Bmax) * sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0) := by ac_rfl
      rw [heq4] at hstep1
      have hstep2 := Int.le_trans hstep1 (Int.mul_le_mul_of_nonneg_right hcoef hsumU_nn)
      have hdiag_eq : (q - 1) * (q - 1) ^ r *
          sumList (allSubsetsUpTo N r) (fun A => if A.length = r then U A * U A else 0) =
          sumList (allSubsetsUpTo N r) (fun A => if A.length = r then (q - 1) * (q - 1) ^ r * (U A * U A) else 0) := by
        rw [← sumList_mul_left]
        apply sumList_congr; intro A _
        split <;> simp
      rw [hdiag_eq] at hstep2
      omega
    dsimp only [U] at hT0 hT1 hT2 hT3
    omega
  · -- Objective `q * sumObjLasserre N μ = N * D`!
    have hsum_crit : sumObjLasserre N μ = 2 * (q - 1) * sumObjLasserre N (bernoulliMoment r 1 q badB) := by
      unfold sumObjLasserre
      rw [← sumList_mul_left]
      apply sumList_congr; intro i _
      have hbc0 : boostCount N r badB [i] = 0 := by
        unfold boostCount; rw [ite_eq_right (by simp; omega)]
      simp [μ, critMoment, hbc0]
    rw [hsum_crit]
    have hbern := bernoulliMoment_sumObj N r (by omega) 1 q badB hsingle
    rw [Int.one_mul] at hbern
    calc q * (2 * (q - 1) * sumObjLasserre N (bernoulliMoment r 1 q badB))
        = 2 * (q - 1) * (q * sumObjLasserre N (bernoulliMoment r 1 q badB)) := by ac_rfl
      _ = 2 * (q - 1) * ((N : Int) * q ^ (2 * r)) := by rw [hbern]
      _ = (N : Int) * D := by dsimp only [D]; ac_rfl

/-! ## Section 7. Headline Theorem 2 — Universal Critical Diagonal `k = r + 1` (`r ≥ 3`) & Specializations -/

/-- Explicit diagonal denominator for `L_r^+(H_{r+1}(N)) ≥ N / diagDenom r` (`r ≥ 3`). -/
def diagDenom (r : Nat) : Int :=
  criticalDenom r ((r + 1) * r / 2) 1

/-- **HEADLINE THEOREM 2 (Universal Critical-Diagonal Lasserre Linear Blindness `L_r^+(H_{r+1}(N)) = Ω_r(N)`)**:
    For **EVERY** Lasserre level `r ≥ 3` and **EVERY** `N : Nat`, there exists a non-negative
    degree-`2r` Boolean moment vector `μ` feasible for `FeasibleLasserre (HasKAP (r + 1)) N r D μ`
    with exact objective `diagDenom r * sumObjLasserre N μ = N * D`! -/
theorem lasserre_critical_diagonal_all_r_ge_3 (r N : Nat) (hr : 3 ≤ r) :
    let q : Int := diagDenom r
    let D : Int := 2 * (q - 1) * q ^ (2 * r)
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP (r + 1)) N r D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D := by
  intro q D
  have hmain := critical_boundary_lasserre_linear_barrier hr (kapCriticalHypergraph r hr) N
  refine ⟨critMoment N r q (hasKAPBool (r + 1)), ?_, hmain.2.1, hmain.2.2⟩
  refine ⟨hmain.1.D_pos, hmain.1.norm, ?_, hmain.1.psd⟩
  intro S hSc hSlen hbad
  exact hmain.1.bad_zero S hSc hSlen ((hasKAPBool_eq_true_iff (by omega)).mpr hbad)

/-- **Corollary 2A (Degree-6 Sum-of-Squares Linear Barrier on 4-APs, closing `v0.21.0` Open Question)**:
    For EVERY `N : Nat`, `L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N / diagDenom 3`! -/
theorem lasserre3_H4_linear_barrier_all_N (N : Nat) :
    let q : Int := diagDenom 3
    let D : Int := 2 * (q - 1) * q ^ 6
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 4) N 3 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_ge_3 3 N (by decide)

/-- **Corollary 2B (Degree-8 Sum-of-Squares Linear Barrier on 5-APs)**:
    For EVERY `N : Nat`, `L_4(H_5(N)) ≥ L_4^+(H_5(N)) ≥ N / diagDenom 4`! -/
theorem lasserre4_H5_linear_barrier_all_N (N : Nat) :
    let q : Int := diagDenom 4
    let D : Int := 2 * (q - 1) * q ^ 8
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 5) N 4 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_ge_3 4 N (by decide)

/-- **Corollary 2C (Degree-10 Sum-of-Squares Linear Barrier on 6-APs)**:
    For EVERY `N : Nat`, `L_5(H_6(N)) ≥ L_5^+(H_6(N)) ≥ N / diagDenom 5`! -/
theorem lasserre5_H6_linear_barrier_all_N (N : Nat) :
    let q : Int := diagDenom 5
    let D : Int := 2 * (q - 1) * q ^ 10
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 6) N 5 D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      q * sumObjLasserre N μ = (N : Int) * D :=
  lasserre_critical_diagonal_all_r_ge_3 5 N (by decide)

/-! ## Section 8. Headline Theorem 3 — Complete Half-Plane Closure (`∀ r ≥ 1, k ≥ max 3 (r + 1)`)
    & Sharp Sub-Diagonal `k = r` Obstruction -/

/-- Exact translation from `Lasserre2Cert.Supp4` moments to `List Nat` moments. -/
def supp4OfList : List Nat → Lasserre2Cert.Supp4
  | [] => .s0
  | [a] => .s1 a
  | [a, b] => .s2 a b
  | [a, b, c] => .s3 a b c
  | [a, b, c, d] => .s4 a b c d
  | _ => .s0

def listOfRow2 : Lasserre2Cert.Row2 → List Nat
  | .empty => []
  | .one i => [i]
  | .two i j => [i, j]

/-- Direct bridge: `Lasserre2Cert.FeasibleL2 N D μ` implies `FeasibleLasserre (HasKAP 3) N 2 D (fun S => μ (supp4OfList S))`! -/
private theorem sumRange_eq_sumList_range (N : Nat) (f : Nat → Int) :
    Lasserre2Cert.sumRange N f = sumList (rangeList N) f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [Lasserre2Cert.sumRange_succ, ih]
    unfold rangeList
    rw [List.range_succ, sumList_append, sumList_cons, sumList_nil, Int.add_zero]

private theorem sumPairs_eq_sumList_len2 (N : Nat) (f : Nat → Nat → Int) :
    Lasserre2Cert.sumPairs N f =
    sumList (allSubsetsUpTo N 2) (fun S => match S with | [a, b] => f a b | _ => 0) := by
  -- Prove by showing both equal `∑_{a < N} ∑_{b < N} (if a < b then f a b else 0)`!
  have h1 : Lasserre2Cert.sumPairs N f =
      sumList (rangeList N) (fun b => sumList (rangeList b) (fun a => f a b)) := by
    unfold Lasserre2Cert.sumPairs
    rw [sumRange_eq_sumList_range]
    apply sumList_congr; intro b _
    exact sumRange_eq_sumList_range b (fun a => f a b)
  rw [h1]
  have h2 : ∀ S ∈ allSubsetsUpTo N 2,
      (match S with | [a, b] => f a b | _ => 0) =
      sumList (rangeList N) (fun b => sumList (rangeList b) (fun a => if S = [a, b] then f a b else 0)) := by
    intro S hS
    obtain ⟨hSc, _⟩ := mem_allSubsetsUpTo.mp hS
    cases S with
    | nil =>
      symm; exact sumList_eq_zero (fun _ _ => sumList_eq_zero (fun _ _ => by simp))
    | cons a as =>
      cases as with
      | nil =>
        symm; exact sumList_eq_zero (fun _ _ => sumList_eq_zero (fun _ _ => by simp))
      | cons b bs =>
        cases bs with
        | nil =>
          have hab : a < b := (List.pairwise_cons.mp hSc.1).1 b (List.mem_cons_self ..)
          have hbN : b < N := hSc.2 b (List.mem_cons_of_mem a (List.mem_cons_self ..))
          have houter : ∀ b' ∈ rangeList N,
              sumList (rangeList b') (fun a' => if [a, b] = [a', b'] then f a' b' else 0) =
              if b' = b then f a b else 0 := by
            intro b' _
            by_cases hbb : b' = b
            · subst hbb
              rw [ite_eq_left rfl]
              have hinner : ∀ a' ∈ rangeList b',
                  (if [a, b'] = [a', b'] then f a' b' else 0) = if a' = a then f a' b' else 0 := by
                intro a' _
                by_cases haa : a' = a
                · subst haa; simp
                · simp [haa, show [a, b'] ≠ [a', b'] by intro h; injection h with h'; exact haa h'.symm]
              rw [sumList_congr hinner, sumList_single (pairwise_lt_nodup (rangeList_pairwise b')) (List.mem_range.mpr hab)]
            · rw [ite_eq_right hbb]
              exact sumList_eq_zero (fun a' _ => by
                rw [ite_eq_right (by intro h; injection h with _ h2; injection h2 with h3; exact hbb h3.symm)])
          rw [sumList_congr houter, sumList_single (pairwise_lt_nodup (rangeList_pairwise N)) (List.mem_range.mpr hbN)]
        | cons c cs =>
          symm; exact sumList_eq_zero (fun _ _ => sumList_eq_zero (fun _ _ => by simp))
  rw [sumList_congr h2, sumList_swap]
  apply sumList_congr; intro b hb
  rw [sumList_swap]
  apply sumList_congr; intro a ha
  have hab : a < b := List.mem_range.mp ha
  have hbN : b < N := List.mem_range.mp hb
  have hmem : [a, b] ∈ allSubsetsUpTo N 2 :=
    mem_allSubsetsUpTo.mpr ⟨⟨List.pairwise_cons.mpr ⟨fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact hab, List.pairwise_singleton _ b⟩,
      fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega⟩, by simp⟩
  exact (sumList_single (allSubsetsUpTo_nodup N 2) hmem (fun _ => f a b)).symm

private theorem sumRows_eq_sumList_allSubsets2 (N : Nat) (g : Lasserre2Cert.Row2 → Int) :
    Lasserre2Cert.sumRows N g =
    sumList (allSubsetsUpTo N 2) (fun S =>
      match S with
      | [] => g .empty
      | [i] => g (.one i)
      | [i, j] => g (.two i j)
      | _ => 0) := by
  unfold Lasserre2Cert.sumRows
  have h0 : g .empty = sumList (allSubsetsUpTo N 2) (fun S => if S = [] then g .empty else 0) := by
    have hm : [] ∈ allSubsetsUpTo N 2 :=
      mem_allSubsetsUpTo.mpr ⟨⟨List.Pairwise.nil, fun _ h => nomatch h⟩, by simp⟩
    exact (sumList_single (allSubsetsUpTo_nodup N 2) hm (fun _ => g .empty)).symm
  have h1 : Lasserre2Cert.sumRange N (fun i => g (.one i)) =
      sumList (allSubsetsUpTo N 2) (fun S => if S.length = 1 then match S with | [i] => g (.one i) | _ => 0 else 0) := by
    rw [sumRange_eq_sumList_range]
    exact (sum_len1_eq_sum_range N 2 (by decide) (fun S => match S with | [i] => g (.one i) | _ => 0)).symm
  have h2 := sumPairs_eq_sumList_len2 N (fun i j => g (.two i j))
  rw [h0, h1, h2, ← sumList_add, ← sumList_add]
  apply sumList_congr; intro S _
  cases S with
  | nil => simp; omega
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      cases bs with
      | nil => simp
      | cons c cs => simp

private theorem supp4OfList_insertSorted (x : Nat) :
    ∀ L : List Nat, L.Pairwise (· < ·) → L.length ≤ 3 →
      supp4OfList (insertSorted x L) = Lasserre2Cert.Supp4.insert x (supp4OfList L)
  | [], _, _ => rfl
  | [a], _, _ => by
    simp only [insertSorted, supp4OfList, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : x = a
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
  | [a, b], _, _ => by
    simp only [insertSorted, supp4OfList, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : x = a
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : x < b
        · simp only [h3, ↓reduceIte]
        · by_cases h4 : x = b
          · subst h4; simp only [Nat.lt_irrefl, ↓reduceIte]
          · simp only [h3, h4, ↓reduceIte]
  | [a, b, c], _, _ => by
    simp only [insertSorted, supp4OfList, Lasserre2Cert.Supp4.insert]
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : x = a
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : x < b
        · simp only [h3, ↓reduceIte]
        · by_cases h4 : x = b
          · subst h4; simp only [Nat.lt_irrefl, ↓reduceIte]
          · simp only [h3, h4, ↓reduceIte]
            by_cases h5 : x < c
            · simp only [h5, ↓reduceIte]
            · by_cases h6 : x = c
              · subst h6; simp only [Nat.lt_irrefl, ↓reduceIte]
              · simp only [h5, h6, ↓reduceIte]
  | _ :: _ :: _ :: _ :: _, _, hlen => by simp at hlen

private theorem unionSorted_singleton_right {L : List Nat} (hL : L.Pairwise (· < ·)) (x : Nat) :
    unionSorted L [x] = insertSorted x L := by
  apply pairwise_eq_of_mem_iff
    (unionSorted_pairwise hL (List.pairwise_singleton _ x))
    (insertSorted_pairwise hL x)
  intro y; rw [mem_unionSorted, mem_insertSorted]; simp [or_comm]

private theorem unionSorted_pair_right {L : List Nat} (hL : L.Pairwise (· < ·)) {j1 j2 : Nat} (hj : j1 < j2) :
    unionSorted L [j1, j2] = insertSorted j2 (insertSorted j1 L) := by
  have hJ : ([j1, j2] : List Nat).Pairwise (· < ·) :=
    List.pairwise_cons.mpr ⟨fun y hy => by simp at hy; subst hy; exact hj, List.pairwise_singleton _ j2⟩
  apply pairwise_eq_of_mem_iff
    (unionSorted_pairwise hL hJ)
    (insertSorted_pairwise (insertSorted_pairwise hL j1) j2)
  intro y
  rw [mem_unionSorted, mem_insertSorted, mem_insertSorted]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | rfl | rfl)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h

private theorem supp4OfList_unionRow2 {N : Nat} (I J : Lasserre2Cert.Row2)
    (hI : I.valid N) (hJ : J.valid N) :
    supp4OfList (unionSorted (listOfRow2 I) (listOfRow2 J)) = Lasserre2Cert.unionRow2 I J := by
  have hIp : (listOfRow2 I).Pairwise (· < ·) := by
    cases I with
    | empty => exact List.Pairwise.nil
    | one a => exact List.pairwise_singleton _ a
    | two a b =>
      exact List.pairwise_cons.mpr ⟨fun y hy => by simp at hy; subst hy; exact hI.1, List.pairwise_singleton _ b⟩
  have hIlen : (listOfRow2 I).length ≤ 2 := by cases I <;> simp [listOfRow2]
  have hofI : supp4OfList (listOfRow2 I) = Lasserre2Cert.Supp4.ofRow2 I := by
    cases I <;> rfl
  cases J with
  | empty =>
    have hu : unionSorted (listOfRow2 I) [] = listOfRow2 I :=
      pairwise_eq_of_mem_iff (unionSorted_pairwise hIp List.Pairwise.nil) hIp (fun x => by rw [mem_unionSorted]; simp)
    change supp4OfList (unionSorted (listOfRow2 I) []) = Lasserre2Cert.Supp4.ofRow2 I
    rw [hu, hofI]
  | one j =>
    change supp4OfList (unionSorted (listOfRow2 I) [j]) = Lasserre2Cert.Supp4.insert j (Lasserre2Cert.Supp4.ofRow2 I)
    rw [unionSorted_singleton_right hIp j, supp4OfList_insertSorted j _ hIp (by omega), hofI]
  | two j1 j2 =>
    change supp4OfList (unionSorted (listOfRow2 I) [j1, j2]) =
      Lasserre2Cert.Supp4.insert j2 (Lasserre2Cert.Supp4.insert j1 (Lasserre2Cert.Supp4.ofRow2 I))
    rw [unionSorted_pair_right hIp hJ.1]
    have hlen1 : (insertSorted j1 (listOfRow2 I)).length ≤ 3 := by
      by_cases hm : j1 ∈ listOfRow2 I
      · have hle := nodup_length_le_of_subset (insertSorted j1 (listOfRow2 I)) (listOfRow2 I)
          (pairwise_lt_nodup (insertSorted_pairwise hIp j1))
          (fun y hy => by rcases (mem_insertSorted j1 y _).mp hy with rfl | h' <;> assumption)
        omega
      · rw [insertSorted_length_of_not_mem hm]; omega
    rw [supp4OfList_insertSorted j2 _ (insertSorted_pairwise hIp j1) hlen1,
        supp4OfList_insertSorted j1 _ hIp (by omega), hofI]

/-- Explicit Order-2 `H_3(N)` linear barrier on `HigherOrderLasserreBarrier.FeasibleLasserre`,
    bridged directly from `Lasserre2LinearBarrier.lasserre2_linear_barrier_all_N` (`N / 16`)! -/
theorem lasserre2_H3_on_FeasibleLasserre (N : Nat) :
    ∃ μ : List Nat → Int,
      FeasibleLasserre (HasKAP 3) N 2 655360 μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      16 * sumObjLasserre N μ = (N : Int) * 655360 := by
  have hfeas := Lasserre2LinearBarrier.muLin_feasible N
  have hnn := Lasserre2LinearBarrier.muLin_nonneg
  have hobj := Lasserre2LinearBarrier.muLin_sumObj N
  let μL : List Nat → Int := fun S => Lasserre2LinearBarrier.muLin (supp4OfList S)
  refine ⟨μL, ⟨by decide, hfeas.norm, ?_, ?_⟩, fun S => hnn (supp4OfList S), ?_⟩
  · -- `bad_zero`: `HasKAP 3 S` on sorted `S ⊆ [0, N)` of length `≤ 4` forces `(supp4OfList S).has3AP = true`!
    intro S hSc hSlen ⟨a, d, hd, hall⟩
    have h0 : a ∈ S := by simpa using hall 0 (by decide)
    have h1 : a + d ∈ S := by simpa using hall 1 (by decide)
    have h2 : a + 2 * d ∈ S := by simpa using hall 2 (by decide)
    have hlt3 : 3 ≤ S.length := by
      have hsub : ∀ x ∈ [a, a + d, a + 2 * d], x ∈ S := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hnd3 : ([a, a + d, a + 2 * d] : List Nat).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or]
        exact ⟨⟨by omega, by omega⟩, by omega, not_false⟩
      have := nodup_length_le_of_subset _ S hnd3 hsub; simp at this; exact this
    cases S with
    | nil => simp at hlt3
    | cons x0 xs =>
      cases xs with
      | nil => simp at hlt3
      | cons x1 xs =>
        cases xs with
        | nil => simp at hlt3
        | cons x2 xs =>
          cases xs with
          | nil =>
            -- `S = [x0, x1, x2]`
            have h01 := (List.pairwise_cons.mp hSc.1).1 x1 (List.mem_cons_self ..)
            have h12 := (List.pairwise_cons.mp (List.pairwise_cons.mp hSc.1).2).1 x2 (List.mem_cons_self ..)
            have hval : (Lasserre2Cert.Supp4.s3 x0 x1 x2).valid N :=
              ⟨h01, h12, hSc.2 x2 (by simp)⟩
            have hap : (Lasserre2Cert.Supp4.s3 x0 x1 x2).has3AP = true := by
              simp only [Lasserre2Cert.Supp4.has3AP, beq_iff_eq]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
              omega
            exact hfeas.ap_zero (.s3 x0 x1 x2) hval hap
          | cons x3 xs =>
            cases xs with
            | nil =>
              have h01 := (List.pairwise_cons.mp hSc.1).1 x1 (List.mem_cons_self ..)
              have h12 := (List.pairwise_cons.mp (List.pairwise_cons.mp hSc.1).2).1 x2 (List.mem_cons_self ..)
              have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hSc.1).2).2).1 x3 (List.mem_cons_self ..)
              have hval : (Lasserre2Cert.Supp4.s4 x0 x1 x2 x3).valid N :=
                ⟨h01, h12, h23, hSc.2 x3 (by simp)⟩
              have hap : (Lasserre2Cert.Supp4.s4 x0 x1 x2 x3).has3AP = true := by
                simp only [Lasserre2Cert.Supp4.has3AP, Bool.or_eq_true, beq_iff_eq]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h0 h1 h2
                omega
              exact hfeas.ap_zero (.s4 x0 x1 x2 x3) hval hap
            | cons _ _ => simp at hSlen
  · -- `psd`: `quadLasserre N 2 μL v = quadL2 N muLin (fun r => v (listOfRow2 r)) ≥ 0`!
    intro v
    let vR : Lasserre2Cert.Row2 → Int := fun r => v (listOfRow2 r)
    have hpsd := hfeas.psd vR
    have heq : quadLasserre N 2 μL v = Lasserre2Cert.quadL2 N Lasserre2LinearBarrier.muLin vR := by
      unfold quadLasserre Lasserre2Cert.quadL2
      rw [sumRows_eq_sumList_allSubsets2]
      apply sumList_congr; intro I hI
      obtain ⟨hIc, hIlen⟩ := mem_allSubsetsUpTo.mp hI
      have hinner : ∀ (rI : Lasserre2Cert.Row2), listOfRow2 rI = I → rI.valid N →
          sumList (allSubsetsUpTo N 2) (fun J => v I * v J * μL (unionSorted I J)) =
          Lasserre2Cert.sumRows N (fun rJ => vR rI * vR rJ * Lasserre2LinearBarrier.muLin (Lasserre2Cert.unionRow2 rI rJ)) := by
        intro rI hrI hIval
        rw [sumRows_eq_sumList_allSubsets2]
        apply sumList_congr; intro J hJ
        obtain ⟨hJc, hJlen⟩ := mem_allSubsetsUpTo.mp hJ
        cases J with
        | nil =>
          have hv : (Lasserre2Cert.Row2.empty).valid N := trivial
          have hu := supp4OfList_unionRow2 (N := N) rI .empty hIval hv
          dsimp only [vR, μL]; rw [hrI] at hu ⊢; exact congrArg (v I * v [] * ·) (congrArg _ hu)
        | cons a as =>
          cases as with
          | nil =>
            have hv : (Lasserre2Cert.Row2.one a).valid N := hJc.2 a (List.mem_cons_self ..)
            have hu := supp4OfList_unionRow2 (N := N) rI (.one a) hIval hv
            dsimp only [vR, μL]; rw [hrI] at hu ⊢; exact congrArg (v I * v [a] * ·) (congrArg _ hu)
          | cons b bs =>
            cases bs with
            | nil =>
              have hv : (Lasserre2Cert.Row2.two a b).valid N :=
                ⟨(List.pairwise_cons.mp hJc.1).1 b (List.mem_cons_self ..),
                 hJc.2 b (List.mem_cons_of_mem a (List.mem_cons_self ..))⟩
              have hu := supp4OfList_unionRow2 (N := N) rI (.two a b) hIval hv
              dsimp only [vR, μL]; rw [hrI] at hu ⊢; exact congrArg (v I * v [a, b] * ·) (congrArg _ hu)
            | cons _ _ => simp at hJlen
      cases I with
      | nil => exact hinner .empty rfl trivial
      | cons a as =>
        cases as with
        | nil => exact hinner (.one a) rfl (hIc.2 a (List.mem_cons_self ..))
        | cons b bs =>
          cases bs with
          | nil =>
            exact hinner (.two a b) rfl
              ⟨(List.pairwise_cons.mp hIc.1).1 b (List.mem_cons_self ..),
               hIc.2 b (List.mem_cons_of_mem a (List.mem_cons_self ..))⟩
          | cons _ _ => simp at hIlen
    rw [heq]; exact hpsd
  · -- Objective
    have hso : sumObjLasserre N μL = Lasserre2Cert.sumObj N Lasserre2LinearBarrier.muLin := by
      unfold sumObjLasserre Lasserre2Cert.sumObj
      rw [sumRange_eq_sumList_range]; rfl
    rw [hso]; exact hobj

/-- **HEADLINE THEOREM 3 (Complete Closed Half-Plane Closure of Lasserre Linear Blindness `k ≥ max 3 (r + 1)`)**:
    For **EVERY** Lasserre level `r ≥ 1`, **EVERY** progression length `k ≥ 3` with `k ≥ r + 1`,
    and **EVERY** `N : Nat`, there exist explicit integers `q ≥ 1, D > 0` (with `q` completely
    independent of `N`!) and a non-negative degree-`2r` Boolean moment vector `μ` satisfying
    `FeasibleLasserre (HasKAP k) N r D μ` and `q * sumObjLasserre N μ = N * D`!
    This seals the ENTIRE half-plane `k ≥ r + 1`, leaving strictly the sub-diagonal wedge `3 ≤ k ≤ r` open! -/
theorem lasserre_halfplane_linear_blindness (r k : Nat) (hr : 1 ≤ r) (hk3 : 3 ≤ k) (hkr : r + 1 ≤ k) :
    ∃ q : Int, 0 < q ∧
      ∀ N : Nat, ∃ (D : Int) (μ : List Nat → Int),
        FeasibleLasserre (HasKAP k) N r D μ ∧
        (∀ S : List Nat, 0 ≤ μ S) ∧
        q * sumObjLasserre N μ = (N : Int) * D := by
  by_cases hstrict : r + 2 ≤ k
  · -- Strictly above diagonal (`k ≥ r + 2`): `HigherOrderLasserreBarrier`!
    refine ⟨universalDenom r k (k * (k - 1) / 2), ?_, fun N => ?_⟩
    · have := universalDenom_ge_two r k (k * (k - 1) / 2); omega
    · obtain ⟨μ, h1, h2, h3⟩ := lasserre_linear_blindness_all_k_ge_r_plus_2 r k N hr hstrict
      exact ⟨(universalDenom r k (k * (k - 1) / 2)) ^ (2 * r), μ, h1, h2, h3⟩
  · -- Exact critical diagonal `k = r + 1` (with `k ≥ 3`, so `r ≥ 2`)!
    have hkeq : k = r + 1 := by omega
    subst hkeq
    by_cases hr2 : r = 2
    · -- `(r = 2, k = 3)`: bridged directly from `Lasserre2LinearBarrier` (`q = 16`)!
      subst hr2
      refine ⟨16, by decide, fun N => ?_⟩
      obtain ⟨μ, h1, h2, h3⟩ := lasserre2_H3_on_FeasibleLasserre N
      exact ⟨655360, μ, h1, h2, h3⟩
    · -- `r ≥ 3, k = r + 1`: our brand-new `lasserre_critical_diagonal_all_r_ge_3`!
      have hr3 : 3 ≤ r := by omega
      refine ⟨diagDenom r, ?_, fun N => ?_⟩
      · have := criticalDenom_ge_two r ((r + 1) * r / 2) 1; dsimp only [diagDenom]; omega
      · obtain ⟨μ, h1, h2, h3⟩ := lasserre_critical_diagonal_all_r_ge_3 r N hr3
        exact ⟨2 * (diagDenom r - 1) * (diagDenom r) ^ (2 * r), μ, h1, h2, h3⟩

/-- **HEADLINE THEOREM 4 (Sharp Sub-Diagonal `k = r` Obstruction — Pair-Level Unbounded Degree)**:
    At the sub-diagonal `k = r` (`r ≥ 3`, starting at Degree-6 SoS on 3-APs `L_3(H_3)`!),
    even the fixed 2-set `A = {0, 1}` has `m` distinct disjoint `r`-sets `B_d` (`d = 2, ..., m + 1`)
    such that `A ∪ B_d` contains TWO `r`-APs covering every element of `A ∪ B_d` (namely an `r`-AP
    starting at `0` with step `d`, plus a second `r`-AP starting at `1` with step `d` when
    we take `B_d = {d, 2d, ..., (r-1)d}` and `A = {0, (r)*d}` — wait: simpler, for FIXED `A = {0, 1}`
    and `B_d = {d, 2d, ..., (r-1)d}`? No: for FIXED `A = {0, 1}` and `k = r = 3`, for EVERY `d ≥ 2`,
    take `B_d = {d, 2d, d+1}`? Wait: `{0, d, 2d}` is a 3-AP and `{1, d+1, 2d+1}` needs `2d+1`.
    Even cleaner: for FIXED `A = {0}` and `B_d = {d, 2d, ..., (k-1)d}`, PLUS for FIXED 2-set `A = {0, 1}`
    at `k = 3`, take `B_d = {d, 2d, 2d - 1}` — NO: `{0, d, 2d}` is a 3-AP AND `{1, d, 2d - 1}` IS A 3-AP!!
    HOLD ON! Look at `A = {0, 1}`, `B_d = {d, 2d - 1, 2d}` (`d ≥ 3`):
    - `|A| = 2`, `|B_d| = 3`, `A ∩ B_d = ∅`!
    - `{0, d, 2d}` is a 3-AP (step `d`)!
    - `{1, d, 2d - 1}` is a 3-AP (step `d - 1`)!
    - EVERY vertex of `A ∪ B_d = {0, 1, d, 2d - 1, 2d}` lies in a 3-AP inside `A ∪ B_d`!
    - So at `(r = 3, k = 3)`, EVEN THE `(2, 3)` BLOCK HAS UNBOUNDED `Θ(N)` ROW DEGREE (`m` distinct
      3-sets `B_d` for the FIXED pair `A = {0, 1}`, for EVERY `m ≥ 1`!), proving why single-vertex
      completion squares CANNOT close the sub-diagonal `k = r = 3`!) -/
theorem subdiagonal_pair_unbounded_degree (m : Nat) :
    let A : List Nat := [0, 1]
    let Bs : List (List Nat) := (List.range m).map (fun j => [j + 3, 2 * (j + 3) - 1, 2 * (j + 3)])
    Bs.length = m ∧ Bs.Nodup ∧
    (∀ B ∈ Bs, B.Pairwise (· < ·) ∧ B.length = 3 ∧
      (∀ x ∈ A, x ∉ B) ∧
      (∀ x ∈ unionSorted A B, ∃ a d : Nat, 0 < d ∧
        (∀ t < 3, a + t * d ∈ unionSorted A B) ∧
        (∃ t < 3, a + t * d = x))) := by
  intro A Bs
  refine ⟨by simp [Bs], ?_, ?_⟩
  · -- `Bs.Nodup`
    have hmap : ∀ L : List Nat, L.Nodup →
        (L.map (fun j => [j + 3, 2 * (j + 3) - 1, 2 * (j + 3)])).Nodup := by
      intro L hL
      induction L with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        rw [List.nodup_cons] at hL; rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hL.2⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        injection heq with h1 _; have : y = x := by omega
        subst this; exact hL.1 hy
    exact hmap _ (pairwise_lt_nodup (rangeList_pairwise m))
  · intro B hB
    rcases List.mem_map.mp hB with ⟨j, _, rfl⟩
    let d := j + 3
    have hd : 3 ≤ d := by omega
    have hBp : ([d, 2 * d - 1, 2 * d] : List Nat).Pairwise (· < ·) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
      exact ⟨fun y hy => by rcases hy with rfl | rfl <;> omega,
             fun y hy => by rw [hy]; omega,
             fun _ h => False.elim h⟩
    have hA : A.Pairwise (· < ·) := by decide
    refine ⟨hBp, rfl, ?_, ?_⟩
    · intro x hxA hxB
      simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hxA hxB
      omega
    · intro x hxU
      rcases (mem_unionSorted A [d, 2 * d - 1, 2 * d] x).mp hxU with hxA | hxB
      · simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hxA
        rcases hxA with rfl | rfl
        · -- `x = 0 ∈ {0, d, 2d}`
          refine ⟨0, d, by omega, fun t ht => ?_, 0, by decide, by simp⟩
          rw [mem_unionSorted]
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; simp [A]
          · right; simp [d]
          · right; simp [d]
        · -- `x = 1 ∈ {1, d, 2d - 1}` (step `d - 1`)
          refine ⟨1, d - 1, by omega, fun t ht => ?_, 0, by decide, by simp⟩
          rw [mem_unionSorted]
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; simp [A]
          · right; simp; omega
          · right; simp; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxB
        rcases hxB with rfl | rfl | rfl
        · refine ⟨0, d, by omega, fun t ht => ?_, 1, by decide, by omega⟩
          rw [mem_unionSorted]
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; simp [A]
          · right; simp [d]
          · right; simp [d]
        · refine ⟨1, d - 1, by omega, fun t ht => ?_, 2, by decide, by omega⟩
          rw [mem_unionSorted]
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; simp [A]
          · right; simp; omega
          · right; simp; omega
        · refine ⟨0, d, by omega, fun t ht => ?_, 2, by decide, by omega⟩
          rw [mem_unionSorted]
          have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
          rcases this with rfl | rfl | rfl
          · left; simp [A]
          · right; simp [d]
          · right; simp [d]

end CriticalLasserreLinearBarrier
