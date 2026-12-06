import LasserreKMinus2Barrier

/-!
# First Unconditional All-`N` Order-3 Lasserre (Degree-6 SoS) Barrier on `H_3(N)`:
# `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ Ω(N^{2/3})` for EVERY `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`[propext, Classical.choice, Quot.sound]`), Lean 4.35.0.

## Proof Architecture (Imports `LasserreUniversalBarrier` & `LasserreKMinus2Barrier`)
1. **3-AP Row Reduction:** Since every 3-AP row `P ∈ B_3(N)` of `M_3(muTrunc 3 3 1 q)` is identically
   zero (`hasKAP 3 P → hasKAP 3 (P ∪ J) → μ(P ∪ J) = 0`), replacing `v` by
   `v'(I) = if hasKAP 3 I then 0 else v I` leaves `quadLasserre 3 N (muTrunc 3 3 1 q) v` unchanged.
   By `vHat_top_level`, `vHat 3 N 1 q v' P = v' P = 0` for every 3-AP `P`!
   Thus EVERY diagonal entry on active indices remains `q^|S|` (never dropping to `3 q^2`).
2. **Complete 11-Block Decomposition of Active Pairs `(S, T)`:**
   Every active pair `(S, T)` (`hasKAP 3 S = false`, `hasKAP 3 T = false`, `walshPerturbCoeff 3 1 q S T ≠ 0`)
   satisfies `c < |S| ≤ 3`, `c < |T| ≤ 3`, `|S| + |T| - c ≥ 3` (`c = |S ∩ T|`), yielding exactly
   11 `(s, u, c)` blocks governed by 3 universal degree-counting lemmas via `walshPerturbCoeff_eq_zero_of_isolated_right`:
   - `|T \ S| = 1`: `deg_out(S) ≤ 216` (`O(1)` — covers `(2,2,1), (3,3,2), (2,1,0), (3,2,1)`).
   - `|T \ S| = 2, |S \ T| = 1`: `deg_out(S) ≤ 108 * N` (`O(N)` — covers `(1,2,0), (2,3,1)`).
   - `|T \ S| = 2, |S \ T| ≥ 2`: `deg_out(S) ≤ 12960` (`O(1)` via 2×2 3-AP system `pairClose` — covers `(2,2,0), (3,3,1), (3,2,0)`).
   - `|T \ S| = 3`: `deg_out(S) ≤ 3924 * N` (`O(N)` — covers `(2,3,0), (3,3,0)`).
3. **Asymmetric Weighted Integer AM-GM Across All 11 Blocks (`two_mul_le_weighted_sq`):**
   Setting `q = 1300000 * t` for ANY `t ≥ 1` with `N ≤ t^3`, EVERY one of the 11 blocks satisfies
     `11^2 * 512^2 * D_out * D_in ≤ q^(s + u - 2c)`,
   proving `FeasibleLasserrePos 3 3 N ((1 + 1300000 * t)^6) (muTrunc 3 3 1 (1300000 * t))` with objective
     `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1300000 * t)`!
4. **Canonical `N^{2/3}` Formulation (`lasserre3_H3_omega_N_two_thirds`):**
   With explicit constructive `ceilCubeRoot N` (`1 ≤ ceilCubeRoot N`, `N ≤ (ceilCubeRoot N)^3`,
   and `(ceilCubeRoot N - 1)^3 < N` for `N ≥ 1`), this gives the first unconditional all-`N`
   Order-3 Lasserre / Degree-6 SoS barrier on `H_3(N)`: `L_3^+(H_3(N)) ≥ Ω(N^{2/3})` for ALL `N`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Lasserre3BarrierH3

open LasserreUniversalBarrier

/-! ## Section 1. 3-AP Closure Operators (`ap3Step`, `pairClose`) & Exact Linear Algebra -/

/-- All points completing some ordered pair `(a < b)` in `A` to a 3-AP. -/
def ap3Step (A : List Nat) : List Nat :=
  A.flatMap (fun a =>
    A.flatMap (fun b =>
      if a < b then
        [2 * b - a, (a + b) / 2] ++ (if b ≤ 2 * a then [2 * a - b] else [])
      else []))

theorem ap3Step_length_le (A : List Nat) : (ap3Step A).length ≤ 3 * A.length * A.length := by
  unfold ap3Step
  have h1 : (A.flatMap (fun a =>
      A.flatMap (fun b =>
        if a < b then [2 * b - a, (a + b) / 2] ++ (if b ≤ 2 * a then [2 * a - b] else [])
        else []))).length ≤ A.length * (A.length * 3) := by
    apply flatMap_length_le; intro a _
    apply flatMap_length_le; intro b _
    split
    · split <;> simp
    · simp
  have hassoc : A.length * (A.length * 3) = 3 * A.length * A.length := by ac_rfl
  rwa [hassoc] at h1

/-- If `a, b ∈ A`, `a ≠ b`, and `{a, b, y}` is a 3-AP (`x + z = 2 * m` for a permutation),
    then `y ∈ ap3Step A`! -/
theorem mem_ap3Step_of_ap3 {A : List Nat} {a b y : Nat}
    (ha : a ∈ A) (hb : b ∈ A) (hab_ne : a ≠ b)
    (hap : a + b = 2 * y ∨ a + y = 2 * b ∨ b + y = 2 * a) :
    y ∈ ap3Step A := by
  have hordered : ∀ u v : Nat, u ∈ A → v ∈ A → u < v →
      (u + v = 2 * y ∨ u + y = 2 * v ∨ v + y = 2 * u) → y ∈ ap3Step A := by
    intro u v hu hv huv h
    unfold ap3Step
    rw [List.mem_flatMap]; refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, hv, ?_⟩
    simp only [huv, ite_true, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases h with h1 | h2 | h3
    · left; right; omega
    · left; left; omega
    · right
      have hle : v ≤ 2 * u := by omega
      simp only [hle, ite_true, List.mem_singleton]; omega
  rcases (show a < b ∨ b < a by omega) with hlt | hgt
  · exact hordered a b ha hb hlt hap
  · exact hordered b a hb ha hgt (by
      rcases hap with h | h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl (by omega)))

/-- Characterization: if `hasKAP 3 U = true` and `y ∈ U` belongs to a 3-AP inside `U`,
    then there exist distinct `p, q ∈ U` with `p ≠ y, q ≠ y` forming a 3-AP with `y`. -/
theorem ap3_triple_of_mem {a d t0 : Nat} (_hd : 0 < d) (ht0 : t0 < 3) :
    ∃ t1 t2 : Nat, t1 < 3 ∧ t2 < 3 ∧ t1 ≠ t0 ∧ t2 ≠ t0 ∧ t1 ≠ t2 ∧
      ((a + t1 * d) + (a + t2 * d) = 2 * (a + t0 * d) ∨
       (a + t1 * d) + (a + t0 * d) = 2 * (a + t2 * d) ∨
       (a + t2 * d) + (a + t0 * d) = 2 * (a + t1 * d)) := by
  have h : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact ⟨1, 2, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inr (by omega))⟩
  · exact ⟨0, 2, by omega, by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
  · exact ⟨0, 1, by omega, by omega, by omega, by omega, by omega, Or.inr (Or.inl (by omega))⟩

/-- All points solving the 2×2 system `{x1, y1, y2}` and `{x2, y1, y2}` both being 3-APs (`x1 ≠ x2`). -/
def pairClose (A : List Nat) : List Nat :=
  A.flatMap (fun x1 =>
    A.flatMap (fun x2 =>
      [(2 * x1 + x2) / 3, (4 * x1 - x2) / 3]))

theorem pairClose_length_le (A : List Nat) : (pairClose A).length ≤ 2 * A.length * A.length := by
  unfold pairClose
  have h1 : (A.flatMap (fun x1 => A.flatMap (fun x2 => [(2 * x1 + x2) / 3, (4 * x1 - x2) / 3]))).length ≤
      A.length * (A.length * 2) := by
    apply flatMap_length_le; intro _ _
    apply flatMap_length_le; intro _ _
    simp
  have hassoc : A.length * (A.length * 2) = 2 * A.length * A.length := by ac_rfl
  rwa [hassoc] at h1

/-- Exact 2×2 linear algebra lemma: if `x1, x2 ∈ A`, `x1 ≠ x2`, and BOTH `{x1, y1, y2}` and
    `{x2, y1, y2}` satisfy a 3-AP equation, then `y1 ∈ pairClose A ∧ y2 ∈ pairClose A`! -/
theorem mem_pairClose_of_two_ap3 {A : List Nat} {x1 x2 y1 y2 : Nat}
    (hx1 : x1 ∈ A) (hx2 : x2 ∈ A) (hne : x1 ≠ x2)
    (h1 : y1 + y2 = 2 * x1 ∨ x1 + y2 = 2 * y1 ∨ x1 + y1 = 2 * y2)
    (h2 : y1 + y2 = 2 * x2 ∨ x2 + y2 = 2 * y1 ∨ x2 + y1 = 2 * y2) :
    y1 ∈ pairClose A ∧ y2 ∈ pairClose A := by
  have hmem : ∀ u v z : Nat, u ∈ A → v ∈ A →
      (z = (2 * u + v) / 3 ∨ z = (4 * u - v) / 3) → z ∈ pairClose A := by
    intro u v z hu hv hz
    unfold pairClose
    rw [List.mem_flatMap]; refine ⟨u, hu, ?_⟩
    rw [List.mem_flatMap]; refine ⟨v, hv, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact hz
  rcases h1 with e1 | e1 | e1 <;> rcases h2 with e2 | e2 | e2
  · omega
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inl (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inr (by omega))⟩
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inr (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inl (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inr (by omega))⟩
  · omega
  · exact ⟨hmem x1 x2 y1 hx1 hx2 (Or.inl (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inr (by omega)), hmem x2 x1 y2 hx2 hx1 (Or.inl (by omega))⟩
  · exact ⟨hmem x2 x1 y1 hx2 hx1 (Or.inl (by omega)), hmem x1 x2 y2 hx1 hx2 (Or.inl (by omega))⟩
  · omega

/-- Helper: given `S, T` strictly sorted with `walshPerturbCoeff 3 1 q S T ≠ 0` and `y ∈ T`, `y ∉ S`,
    constructively extract a 3-AP `(a, d)` inside `unionSorted S T` containing `y`! -/
theorem exists_ap3_in_union_of_ne_zero {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    {y : Nat} (hyT : y ∈ T) (hyS : y ∉ S) :
    ∃ p r : Nat, p ∈ unionSorted S T ∧ r ∈ unionSorted S T ∧ p ≠ y ∧ r ≠ y ∧ p ≠ r ∧
      (p + r = 2 * y ∨ p + y = 2 * r ∨ r + y = 2 * p) := by
  let U := unionSorted S T
  let okPair (a b : Nat) : Bool :=
    (a < b) && hasAPFrom 3 a (b - a) U && (List.range 3).any (fun t => a + t * (b - a) == y)
  by_cases hany : U.any (fun a => U.any (fun b => okPair a b)) = true
  · rw [List.any_eq_true] at hany; rcases hany with ⟨a, _, hb⟩
    rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hok⟩
    simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hab, hap⟩, ht⟩
    rw [List.any_eq_true] at ht; rcases ht with ⟨t0, ht0, heq0⟩
    rw [List.mem_range] at ht0; rw [beq_iff_eq] at heq0
    have hd : 0 < b - a := by omega
    rcases ap3_triple_of_mem (a := a) (d := b - a) hd ht0 with ⟨t1, t2, ht1, ht2, h10, h20, h12, heq⟩
    have hmem : ∀ t < 3, a + t * (b - a) ∈ U := by
      intro t ht'; unfold hasAPFrom at hap; rw [List.all_eq_true] at hap
      exact List.contains_iff_mem.mp (hap t (List.mem_range.mpr ht'))
    refine ⟨a + t1 * (b - a), a + t2 * (b - a), hmem t1 ht1, hmem t2 ht2, ?_, ?_, ?_, ?_⟩
    · intro h; rw [← heq0] at h
      have : t1 * (b - a) = t0 * (b - a) := by omega
      exact h10 (Nat.eq_of_mul_eq_mul_right hd this)
    · intro h; rw [← heq0] at h
      have : t2 * (b - a) = t0 * (b - a) := by omega
      exact h20 (Nat.eq_of_mul_eq_mul_right hd this)
    · intro h
      have : t1 * (b - a) = t2 * (b - a) := by omega
      exact h12 (Nat.eq_of_mul_eq_mul_right hd this)
    · rwa [heq0] at heq
  · exfalso
    have hiso : ∀ a d : Nat, 0 < d → (∀ t < 3, a + t * d ∈ U) → ∀ t < 3, a + t * d ≠ y := by
      intro a d hd hap t0 ht0 heq0
      apply hany; rw [List.any_eq_true]
      refine ⟨a, by have := hap 0 (by omega); simp at this; exact this, ?_⟩
      rw [List.any_eq_true]
      refine ⟨a + d, by have := hap 1 (by omega); simp at this; exact this, ?_⟩
      simp only [okPair, Bool.and_eq_true, decide_eq_true_eq]
      have hsub : a + d - a = d := by omega
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hsub]; unfold hasAPFrom; rw [List.all_eq_true]
        intro t ht; rw [List.mem_range] at ht
        exact List.contains_iff_mem.mpr (hap t ht)
      · rw [hsub, List.any_eq_true]
        exact ⟨t0, List.mem_range.mpr ht0, beq_iff_eq.mpr heq0⟩
    exact hne (walshPerturbCoeff_eq_zero_of_isolated_right (by omega) 1 q hSpw hTpw hyT hyS hiso)

/-- Helper: if `hasKAP 3 A = false`, NO three distinct elements `p, q, r ∈ A` can form a 3-AP! -/
theorem not_ap3_of_hasKAP_false {A : List Nat} (hfree : hasKAP 3 A = false)
    {p q r : Nat} (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
    (_hpq : p ≠ q) (_hpr : p ≠ r) (_hqr : q ≠ r)
    (hap : p + q = 2 * r ∨ p + r = 2 * q ∨ q + r = 2 * p) : False := by
  have hord : ∀ x y z : Nat, x ∈ A → y ∈ A → z ∈ A → x < y → x + z = 2 * y → False := by
    intro x y z hx hy hz hxy heq
    have hd : 0 < y - x := by omega
    have hkap : hasKAP 3 A = true := by
      apply hasKAP_of_exists_ap (a := x) (d := y - x) (by omega) hd
      intro t ht
      have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht3 with rfl | rfl | rfl
      · simpa using hx
      · have : x + 1 * (y - x) = y := by omega
        rwa [this]
      · have : x + 2 * (y - x) = z := by omega
        rwa [this]
    rw [hkap] at hfree; cases hfree
  rcases hap with h1 | h2 | h3
  · rcases (show p < r ∨ r < p by omega) with hlt | hgt
    · exact hord p r q hp hr hq hlt h1
    · exact hord q r p hq hr hp (by omega) (by omega)
  · rcases (show p < q ∨ q < p by omega) with hlt | hgt
    · exact hord p q r hp hq hr hlt h2
    · exact hord r q p hr hq hp (by omega) (by omega)
  · rcases (show q < p ∨ p < q by omega) with hlt | hgt
    · exact hord q p r hq hp hr hlt h3
    · exact hord r p q hr hp hq (by omega) (by omega)

/-- Helper: `unionSorted (interSorted S T) (diffSorted T S) = T`. -/
theorem unionSorted_inter_diff {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    unionSorted (interSorted S T) (diffSorted T S) = T := by
  apply eq_of_pairwise_mem_iff
    (unionSorted_pairwise (interSorted_pairwise hSpw hTpw) (diffSorted_pairwise hTpw hSpw)) hTpw
  intro x
  rw [mem_unionSorted_iff, mem_interSorted_iff hSpw hTpw, mem_diffSorted_iff hTpw hSpw]
  by_cases hxS : x ∈ S
  · exact ⟨fun h => by rcases h with h1 | h2; exact h1.2; exact h2.1, fun hxT => Or.inl ⟨hxS, hxT⟩⟩
  · exact ⟨fun h => by rcases h with h1 | h2; exact h1.2; exact h2.1, fun hxT => Or.inr ⟨hxT, hxS⟩⟩

theorem diffSorted_length_eq {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    (diffSorted T S).length + (interSorted S T).length = T.length := by
  have hdisj : ∀ x, x ∈ interSorted S T → x ∉ diffSorted T S := by
    intro x h1 h2
    exact ((mem_diffSorted_iff hTpw hSpw x).mp h2).2 ((mem_interSorted_iff hSpw hTpw x).mp h1).1
  have hl := unionSorted_length_disjoint (interSorted_pairwise hSpw hTpw) (diffSorted_pairwise hTpw hSpw) hdisj
  rw [unionSorted_inter_diff hSpw hTpw] at hl
  omega

theorem interSorted_sublist_left {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) :
    (interSorted S T).Sublist S := by
  rw [pairwise_sublist_iff_subset (interSorted_pairwise hSpw hTpw) hSpw]
  intro x hx; exact ((mem_interSorted_iff hSpw hTpw x).mp hx).1

/-! ## Section 2. The Four Universal Degree-Counting Lemmas (`D_b1`, `D_b2_lin`, `D_b2_const`, `D_b3_lin`) -/

/-- Candidate list for `|T \ S| = 1`: length `≤ 216` (for `|S| ≤ 3`). -/
def candB1 (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K => (ap3Step S).map (fun y => unionSorted K [y]))

theorem candB1_length_le {S : List Nat} (hSlen : S.length ≤ 3) : (candB1 S).length ≤ 216 := by
  unfold candB1
  have h1 : ((powerList S).flatMap (fun K => (ap3Step S).map (fun y => unionSorted K [y]))).length ≤
      (powerList S).length * (3 * S.length * S.length) := by
    apply flatMap_length_le; intro _ _
    rw [List.length_map]; exact ap3Step_length_le S
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 8 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hsq : 3 * S.length * S.length ≤ 27 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * (3 * S.length * S.length) ≤ 8 * 27 := Nat.mul_le_mul h2S hsq
  omega

/-- **DEGREE LEMMA 1 (`|T \ S| = 1`):** `T ∈ candB1 S`, so count `≤ 216`! -/
theorem mem_candB1_of_diff1 {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiff1 : (diffSorted T S).length = 1) :
    T ∈ candB1 S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiff1; simp at hdiff1
  | cons y rest =>
    cases rest with
    | cons _ _ => rw [hd] at hdiff1; simp at hdiff1
    | nil =>
      have hy_diff : y ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_self ..
      have hyTS := (mem_diffSorted_iff hTpw hSpw y).mp hy_diff
      rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hyTS.1 hyTS.2 with
        ⟨p, r, hpU, hrU, hpy, hry, hpr, hap⟩
      -- Every element of `unionSorted S T` other than `y` lies in `S`!
      have hmemS : ∀ z ∈ unionSorted S T, z ≠ y → z ∈ S := by
        intro z hz hzy
        rw [mem_unionSorted_iff] at hz
        rcases hz with hzS | hzT
        · exact hzS
        · by_cases h : z ∈ S
          · exact h
          · have hzd : z ∈ diffSorted T S := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
            rw [hd, List.mem_singleton] at hzd; exact absurd hzd hzy
      have hpS : p ∈ S := hmemS p hpU hpy
      have hrS : r ∈ S := hmemS r hrU hry
      have hy_ap : y ∈ ap3Step S := mem_ap3Step_of_ap3 hpS hrS hpr hap
      unfold candB1
      rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
      rw [List.mem_map]; refine ⟨y, hy_ap, ?_⟩
      have hun := unionSorted_inter_diff hSpw hTpw
      rwa [hd] at hun

/-- Candidate list for `|T \ S| = 2, |S| ≤ 2`: length `≤ 108 * N`. -/
def candB2Lin (N : Nat) (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K =>
    (List.range N).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2]))))

theorem candB2Lin_length_le (N : Nat) {S : List Nat} (hSlen : S.length ≤ 2) :
    (candB2Lin N S).length ≤ 108 * N := by
  unfold candB2Lin
  have h1 : ((powerList S).flatMap (fun K =>
      (List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2]))))).length ≤
      (powerList S).length * (N * 27) := by
    apply flatMap_length_le; intro K _
    have h2 : ((List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
        (List.range N).length * 27 := by
      apply flatMap_length_le; intro y1 _
      rw [List.length_map]
      have hap := ap3Step_length_le (y1 :: S)
      simp only [List.length_cons] at hap
      have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 27 := by
        have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
        rcases this with h | h | h <;> rw [h] <;> decide
      omega
    simpa [List.length_range] using h2
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 4 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * (N * 27) ≤ 4 * (N * 27) := Nat.mul_le_mul_right _ h2S
  have heq : 4 * (N * 27) = 108 * N := by ac_rfl
  omega

/-- Helper: `unionSorted [y1] [y2] = [y1, y2]` when `y1 < y2`. -/
theorem unionSorted_pair_eq {y1 y2 : Nat} (h : y1 < y2) :
    unionSorted [y1] [y2] = [y1, y2] := by
  unfold unionSorted; simp [h, unionSorted]

theorem unionSorted_pair_eq_swap {y1 y2 : Nat} (h : y1 < y2) :
    unionSorted [y2] [y1] = [y1, y2] := by
  rw [unionSorted_comm]; exact unionSorted_pair_eq h

/-- **DEGREE LEMMA 2 (`|T \ S| = 2, |S| ≤ 2`):** `T ∈ candB2Lin N S`, so count `≤ 108 * N`! -/
theorem mem_candB2Lin_of_diff2 {N : Nat} {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·)) (hTlt : ∀ x ∈ T, x < N)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiff2 : (diffSorted T S).length = 2) :
    T ∈ candB2Lin N S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiff2; simp at hdiff2
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hd] at hdiff2; simp at hdiff2
    | cons y2 r2 =>
      cases r2 with
      | cons _ _ => rw [hd] at hdiff2; simp at hdiff2
      | nil =>
        have hdpw := diffSorted_pairwise hTpw hSpw
        rw [hd, List.pairwise_cons] at hdpw
        have hy12 : y1 < y2 := hdpw.1 y2 (List.mem_cons_self ..)
        have hy1_diff : y1 ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_self ..
        have hy2_diff : y2 ∈ diffSorted T S := by rw [hd]; exact List.mem_cons_of_mem y1 (List.mem_cons_self ..)
        have hy1TS := (mem_diffSorted_iff hTpw hSpw y1).mp hy1_diff
        have hy2TS := (mem_diffSorted_iff hTpw hSpw y2).mp hy2_diff
        rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy2TS.1 hy2TS.2 with
          ⟨p, r, hpU, hrU, hpy2, hry2, hpr, hap⟩
        have hmem_y1S : ∀ z ∈ unionSorted S T, z ≠ y2 → z ∈ y1 :: S := by
          intro z hz hzy2
          rw [mem_unionSorted_iff] at hz
          rcases hz with hzS | hzT
          · exact List.mem_cons_of_mem y1 hzS
          · by_cases h : z ∈ S
            · exact List.mem_cons_of_mem y1 h
            · have hzd : z ∈ diffSorted T S := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
              rw [hd] at hzd
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hzd
              rcases hzd with rfl | rfl
              · exact List.mem_cons_self ..
              · exact absurd rfl hzy2
        have hy2_ap : y2 ∈ ap3Step (y1 :: S) :=
          mem_ap3Step_of_ap3 (hmem_y1S p hpU hpy2) (hmem_y1S r hrU hry2) hpr hap
        unfold candB2Lin
        rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
        rw [List.mem_flatMap]; refine ⟨y1, List.mem_range.mpr (hTlt y1 hy1TS.1), ?_⟩
        rw [List.mem_map]; refine ⟨y2, hy2_ap, ?_⟩
        rw [unionSorted_pair_eq hy12]
        have hun := unionSorted_inter_diff hSpw hTpw
        rwa [hd] at hun

/-- Candidate list for `|T \ S| = 2, |S \ T| ≥ 2` (`|S| ≤ 3`): `O(1)` length `≤ 12960`! -/
def candB2Const (S : List Nat) : List (List Nat) :=
  (powerList S).flatMap (fun K =>
    ((ap3Step S).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))) ++
    ((pairClose S).flatMap (fun y1 =>
      (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))))

theorem candB2Const_length_le {S : List Nat} (hSlen : S.length ≤ 3) :
    (candB2Const S).length ≤ 12960 := by
  unfold candB2Const
  have h1 : ((powerList S).flatMap (fun K =>
      ((ap3Step S).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))) ++
      ((pairClose S).flatMap (fun y1 =>
        (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))))).length ≤
      (powerList S).length * 1620 := by
    apply flatMap_length_le; intro K _
    rw [List.length_append]
    have hA : ((ap3Step S).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤ 1296 := by
      have ha1 : ((ap3Step S).flatMap (fun y1 =>
          (ap3Step (y1 :: S)).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
          (ap3Step S).length * 48 := by
        apply flatMap_length_le; intro y1 _
        rw [List.length_map]
        have h := ap3Step_length_le (y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 48 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have ha2 : (ap3Step S).length ≤ 27 := by
        have h := ap3Step_length_le S
        have hsq : 3 * S.length * S.length ≤ 27 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have ha3 : (ap3Step S).length * 48 ≤ 27 * 48 := Nat.mul_le_mul_right 48 ha2
      omega
    have hB : ((pairClose S).flatMap (fun y1 =>
        (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤ 324 := by
      have hb1 : (pairClose S).length ≤ 18 := by
        have h := pairClose_length_le S
        have hsq : 2 * S.length * S.length ≤ 18 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have hb2 : ((pairClose S).flatMap (fun y1 =>
          (pairClose S).map (fun y2 => unionSorted K (unionSorted [y1] [y2])))).length ≤
          (pairClose S).length * 18 := by
        apply flatMap_length_le; intro _ _; rw [List.length_map]; exact hb1
      have hb3 : (pairClose S).length * 18 ≤ 18 * 18 := Nat.mul_le_mul_right 18 hb1
      omega
    omega
  rw [powerList_length] at h1
  have h2S : 2 ^ S.length ≤ 8 := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
    rcases this with h | h | h | h <;> rw [h] <;> decide
  have hmul : 2 ^ S.length * 1620 ≤ 8 * 1620 := Nat.mul_le_mul_right 1620 h2S
  omega

/-- **DEGREE LEMMA 3 (`|T \ S| = 2, |S \ T| ≥ 2`, `S` 3-AP-free):**
    `T ∈ candB2Const S`, so count `≤ 12960` (COMPLETELY INDEPENDENT OF `N`!) -/
theorem mem_candB2Const_of_diff2_ge2 {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hSfree : hasKAP 3 S = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hdiffT2 : (diffSorted T S).length = 2)
    (hdiffS2 : 2 ≤ (diffSorted S T).length) :
    T ∈ candB2Const S := by
  cases hd : diffSorted T S with
  | nil => rw [hd] at hdiffT2; simp at hdiffT2
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hd] at hdiffT2; simp at hdiffT2
    | cons y2 r2 =>
      cases r2 with
      | cons _ _ => rw [hd] at hdiffT2; simp at hdiffT2
      | nil =>
        have hdpw := diffSorted_pairwise hTpw hSpw
        rw [hd, List.pairwise_cons] at hdpw
        have hy12 : y1 < y2 := hdpw.1 y2 (List.mem_cons_self ..)
        have hy1TS := (mem_diffSorted_iff hTpw hSpw y1).mp (by rw [hd]; exact List.mem_cons_self ..)
        have hy2TS := (mem_diffSorted_iff hTpw hSpw y2).mp (by rw [hd]; exact List.mem_cons_of_mem y1 (List.mem_cons_self ..))
        have hmem_S_or_y : ∀ z ∈ unionSorted S T, z ∈ S ∨ z = y1 ∨ z = y2 := by
          intro z hz; rw [mem_unionSorted_iff] at hz
          rcases hz with hzS | hzT
          · exact Or.inl hzS
          · by_cases h : z ∈ S
            · exact Or.inl h
            · have hzd := (mem_diffSorted_iff hTpw hSpw z).mpr ⟨hzT, h⟩
              rw [hd] at hzd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hzd
              exact Or.inr hzd
        -- Case split: does EITHER `y1` or `y2` lie in `ap3Step S`?
        by_cases h1in : y1 ∈ ap3Step S
        · -- `y1 ∈ ap3Step S`, and `y2 ∈ ap3Step (y1 :: S)`!
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy2TS.1 hy2TS.2 with
            ⟨p, r, hpU, hrU, hpy2, hry2, hpr, hap⟩
          have hp' : p ∈ y1 :: S := by
            rcases hmem_S_or_y p hpU with h | rfl | rfl
            · exact List.mem_cons_of_mem y1 h
            · exact List.mem_cons_self ..
            · exact absurd rfl hpy2
          have hr' : r ∈ y1 :: S := by
            rcases hmem_S_or_y r hrU with h | rfl | rfl
            · exact List.mem_cons_of_mem y1 h
            · exact List.mem_cons_self ..
            · exact absurd rfl hry2
          have hy2_ap : y2 ∈ ap3Step (y1 :: S) := mem_ap3Step_of_ap3 hp' hr' hpr hap
          unfold candB2Const
          rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
          rw [List.mem_append]; left
          rw [List.mem_flatMap]; refine ⟨y1, h1in, ?_⟩
          rw [List.mem_map]; refine ⟨y2, hy2_ap, ?_⟩
          rw [unionSorted_pair_eq hy12]
          have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun
        · by_cases h2in : y2 ∈ ap3Step S
          · -- `y2 ∈ ap3Step S`, and `y1 ∈ ap3Step (y2 :: S)`!
            rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hy1TS.1 hy1TS.2 with
              ⟨p, r, hpU, hrU, hpy1, hry1, hpr, hap⟩
            have hp' : p ∈ y2 :: S := by
              rcases hmem_S_or_y p hpU with h | rfl | rfl
              · exact List.mem_cons_of_mem y2 h
              · exact absurd rfl hpy1
              · exact List.mem_cons_self ..
            have hr' : r ∈ y2 :: S := by
              rcases hmem_S_or_y r hrU with h | rfl | rfl
              · exact List.mem_cons_of_mem y2 h
              · exact absurd rfl hry1
              · exact List.mem_cons_self ..
            have hy1_ap : y1 ∈ ap3Step (y2 :: S) := mem_ap3Step_of_ap3 hp' hr' hpr hap
            unfold candB2Const
            rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
            rw [List.mem_append]; left
            rw [List.mem_flatMap]; refine ⟨y2, h2in, ?_⟩
            rw [List.mem_map]; refine ⟨y1, hy1_ap, ?_⟩
            rw [unionSorted_pair_eq_swap hy12]
            have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun
          · -- NEITHER `y1` nor `y2` lies in `ap3Step S`!
            -- Extract TWO distinct elements `x1 < x2` in `diffSorted S T`:
            cases hdS : diffSorted S T with
            | nil => rw [hdS] at hdiffS2; simp at hdiffS2
            | cons x1 s1 =>
              cases s1 with
              | nil => rw [hdS] at hdiffS2; simp at hdiffS2
              | cons x2 s2 =>
                have hds_pw := diffSorted_pairwise hSpw hTpw
                rw [hdS, List.pairwise_cons] at hds_pw
                have hx12 : x1 < x2 := hds_pw.1 x2 (List.mem_cons_self ..)
                have hx1ST := (mem_diffSorted_iff hSpw hTpw x1).mp (by rw [hdS]; exact List.mem_cons_self ..)
                have hx2ST := (mem_diffSorted_iff hSpw hTpw x2).mp (by rw [hdS]; exact List.mem_cons_of_mem x1 (List.mem_cons_self ..))
                have hne_sym : walshPerturbCoeff 3 1 q T S ≠ 0 := by rwa [walshPerturbCoeff_symm]
                -- Helper: ANY `x ∈ S \ T` must form a 3-AP `{x, y1, y2}`!
                have hx_forms : ∀ x, x ∈ S → x ∉ T →
                    y1 + y2 = 2 * x ∨ x + y2 = 2 * y1 ∨ x + y1 = 2 * y2 := by
                  intro x hxS hxT
                  rcases exists_ap3_in_union_of_ne_zero hTpw hSpw hne_sym hxS hxT with
                    ⟨p, r, hpU, hrU, hpx, hrx, hpr, hap⟩
                  rw [unionSorted_comm] at hpU hrU
                  rcases hmem_S_or_y p hpU with hpS | rfl | rfl <;>
                  rcases hmem_S_or_y r hrU with hrS | rfl | rfl
                  · exact False.elim (not_ap3_of_hasKAP_false hSfree hpS hrS hxS hpr hpx hrx hap)
                  · exact False.elim (h1in (mem_ap3Step_of_ap3 hpS hxS hpx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inl (by omega)
                      · exact Or.inr (Or.inr (by omega)))))
                  · exact False.elim (h2in (mem_ap3Step_of_ap3 hpS hxS hpx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inl (by omega)
                      · exact Or.inr (Or.inr (by omega)))))
                  · exact False.elim (h1in (mem_ap3Step_of_ap3 hrS hxS hrx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inr (Or.inr (by omega))
                      · exact Or.inl (by omega))))
                  · exact absurd rfl hpr
                  · rcases hap with h | h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (Or.inr (by omega))
                    · exact Or.inr (Or.inl (by omega))
                  · exact False.elim (h2in (mem_ap3Step_of_ap3 hrS hxS hrx (by
                      rcases hap with h | h | h
                      · exact Or.inr (Or.inl (by omega))
                      · exact Or.inr (Or.inr (by omega))
                      · exact Or.inl (by omega))))
                  · rcases hap with h | h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (Or.inl (by omega))
                    · exact Or.inr (Or.inr (by omega))
                  · exact absurd rfl hpr
                have hpair := mem_pairClose_of_two_ap3 hx1ST.1 hx2ST.1 (by omega)
                  (hx_forms x1 hx1ST.1 hx1ST.2) (hx_forms x2 hx2ST.1 hx2ST.2)
                unfold candB2Const
                rw [List.mem_flatMap]; refine ⟨interSorted S T, mem_powerList_iff.mpr (interSorted_sublist_left hSpw hTpw), ?_⟩
                rw [List.mem_append]; right
                rw [List.mem_flatMap]; refine ⟨y1, hpair.1, ?_⟩
                rw [List.mem_map]; refine ⟨y2, hpair.2, ?_⟩
                rw [unionSorted_pair_eq hy12]
                have hun := unionSorted_inter_diff hSpw hTpw; rwa [hd] at hun

/-- Candidate list for `|T \ S| = 3` (`T` disjoint from `S`, `|S| ≤ 3`): length `≤ 3924 * N`! -/
def candB3Lin (N : Nat) (S : List Nat) : List (List Nat) :=
  ((List.range N).flatMap (fun y1 =>
    (ap3Step (y1 :: S)).flatMap (fun y2 =>
      (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))) ++
  ((List.range N).flatMap (fun y1 =>
    (pairClose S).flatMap (fun y2 =>
      (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))))

theorem candB3Lin_length_le (N : Nat) {S : List Nat} (hSlen : S.length ≤ 3) :
    (candB3Lin N S).length ≤ 3924 * N := by
  unfold candB3Lin
  rw [List.length_append]
  have hA : ((List.range N).flatMap (fun y1 =>
      (ap3Step (y1 :: S)).flatMap (fun y2 =>
        (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
      3600 * N := by
    have h1 : ((List.range N).flatMap (fun y1 =>
        (ap3Step (y1 :: S)).flatMap (fun y2 =>
          (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
        (List.range N).length * 3600 := by
      apply flatMap_length_le; intro y1 _
      have h2 : ((ap3Step (y1 :: S)).flatMap (fun y2 =>
          (ap3Step (y2 :: y1 :: S)).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))).length ≤
          (ap3Step (y1 :: S)).length * 75 := by
        apply flatMap_length_le; intro y2 _
        rw [List.length_map]
        have h := ap3Step_length_le (y2 :: y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1 + 1) * (S.length + 1 + 1) ≤ 75 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have h3 : (ap3Step (y1 :: S)).length ≤ 48 := by
        have h := ap3Step_length_le (y1 :: S)
        simp only [List.length_cons] at h
        have hsq : 3 * (S.length + 1) * (S.length + 1) ≤ 48 := by
          have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
          rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
        omega
      have h4 : (ap3Step (y1 :: S)).length * 75 ≤ 48 * 75 := Nat.mul_le_mul_right 75 h3
      omega
    rw [List.length_range] at h1; omega
  have hB : ((List.range N).flatMap (fun y1 =>
      (pairClose S).flatMap (fun y2 =>
        (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
      324 * N := by
    have hp : (pairClose S).length ≤ 18 := by
      have h := pairClose_length_le S
      have hsq : 2 * S.length * S.length ≤ 18 := by
        have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
        rcases this with h' | h' | h' | h' <;> rw [h'] <;> decide
      omega
    have h1 : ((List.range N).flatMap (fun y1 =>
        (pairClose S).flatMap (fun y2 =>
          (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3]))))).length ≤
        (List.range N).length * 324 := by
      apply flatMap_length_le; intro y1 _
      have h2 : ((pairClose S).flatMap (fun y2 =>
          (pairClose S).map (fun y3 => unionSorted [y1] (unionSorted [y2] [y3])))).length ≤
          (pairClose S).length * 18 := by
        apply flatMap_length_le; intro _ _; rw [List.length_map]; exact hp
      have h3 : (pairClose S).length * 18 ≤ 18 * 18 := Nat.mul_le_mul_right 18 hp
      omega
    rw [List.length_range] at h1; omega
  omega

/-- Helper: `unionSorted [a] (unionSorted [b] [c]) = [x, y, z]` for ANY permutation of `{x, y, z}` (`x < y < z`). -/
theorem unionSorted_triple_perm {x y z u v w : Nat}
    (hxy : x < y) (hyz : y < z)
    (hset : ∀ t, (t = u ∨ t = v ∨ t = w) ↔ (t = x ∨ t = y ∨ t = z)) :
    unionSorted [u] (unionSorted [v] [w]) = [x, y, z] := by
  have hpw1 : (unionSorted [u] (unionSorted [v] [w])).Pairwise (· < ·) :=
    unionSorted_pairwise (List.pairwise_singleton _ _)
      (unionSorted_pairwise (List.pairwise_singleton _ _) (List.pairwise_singleton _ _))
  have hpw2 : ([x, y, z] : List Nat).Pairwise (· < ·) := by
    simp [hxy, hyz, Nat.lt_trans hxy hyz]
  apply eq_of_pairwise_mem_iff hpw1 hpw2
  intro t
  rw [mem_unionSorted_iff, mem_unionSorted_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact hset t

/-- **DEGREE LEMMA 4 (`|T \ S| = 3`, `T` disjoint from `S`, both 3-AP-free):**
    `T ∈ candB3Lin N S`, so count `≤ 3924 * N`! -/
theorem mem_candB3Lin_of_diff3 {N : Nat} {q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hTlt : ∀ x ∈ T, x < N) (hTfree : hasKAP 3 T = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0)
    (hTlen : T.length = 3) (hdisj0 : (interSorted S T).length = 0) :
    T ∈ candB3Lin N S := by
  cases hTeq : T with
  | nil => rw [hTeq] at hTlen; simp at hTlen
  | cons y1 r1 =>
    cases r1 with
    | nil => rw [hTeq] at hTlen; simp at hTlen
    | cons y2 r2 =>
      cases r2 with
      | nil => rw [hTeq] at hTlen; simp at hTlen
      | cons y3 r3 =>
        cases r3 with
        | cons _ _ => rw [hTeq] at hTlen; simp at hTlen
        | nil =>
          subst hTeq
          have hpw := List.pairwise_cons.mp hTpw
          have hy12 : y1 < y2 := hpw.1 y2 (List.mem_cons_self ..)
          have hy23 : y2 < y3 := (List.pairwise_cons.mp hpw.2).1 y3 (List.mem_cons_self ..)
          have hdisj : ∀ z, z ∈ [y1, y2, y3] → z ∉ S := by
            intro z hzT hzS
            have hmem := (mem_interSorted_iff hSpw hTpw z).mpr ⟨hzS, hzT⟩
            have hnil := List.eq_nil_of_length_eq_zero hdisj0
            rw [hnil] at hmem; cases hmem
          have hy1_nS : y1 ∉ S := hdisj y1 (by simp)
          have hy2_nS : y2 ∉ S := hdisj y2 (by simp)
          have hy3_nS : y3 ∉ S := hdisj y3 (by simp)
          have hmemU : ∀ z ∈ unionSorted S [y1, y2, y3], z ∈ S ∨ z = y1 ∨ z = y2 ∨ z = y3 := by
            intro z hz; rw [mem_unionSorted_iff] at hz
            rcases hz with h | h
            · exact Or.inl h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact Or.inr h
          -- Extract a 3-AP witness for EACH of `y1, y2, y3`!
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy1_nS with
            ⟨p1, r1, hp1, hr1, hp1y, hr1y, hp1r1, hap1⟩
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy2_nS with
            ⟨p2, r2, hp2, hr2, hp2y, hr2y, hp2r2, hap2⟩
          rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne (by simp) hy3_nS with
            ⟨p3, r3, hp3, hr3, hp3y, hr3y, hp3r3, hap3⟩
          -- Helper: if ANY permutation `(u, v, w)` of `(y1, y2, y3)` has `v ∈ ap3Step (u :: S)`,
          -- then `w ∈ ap3Step (v :: u :: S)` automatically, putting `[y1, y2, y3] ∈ candB3Lin N S`!
          have hcloseA : ∀ u v w : Nat,
              (∀ t, (t = u ∨ t = v ∨ t = w) ↔ (t = y1 ∨ t = y2 ∨ t = y3)) →
              u < N → v ∈ ap3Step (u :: S) →
              [y1, y2, y3] ∈ candB3Lin N S := by
            intro u v w hset huN hv_ap
            have hwT : w ∈ [y1, y2, y3] := by
              have := (hset w).mp (Or.inr (Or.inr rfl))
              simp only [List.mem_cons, List.not_mem_nil, or_false]; exact this
            have hw_nS : w ∉ S := hdisj w hwT
            rcases exists_ap3_in_union_of_ne_zero hSpw hTpw hne hwT hw_nS with
              ⟨pw, rw_, hpwU, hrwU, hpww, hrww, hpwrw, hapw⟩
            have hmem_vuS : ∀ z ∈ unionSorted S [y1, y2, y3], z ≠ w → z ∈ v :: u :: S := by
              intro z hz hzw
              rcases hmemU z hz with hzS | hz1 | hz2 | hz3
              · exact List.mem_cons_of_mem v (List.mem_cons_of_mem u hzS)
              · have := (hset z).mpr (Or.inl hz1)
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
              · have := (hset z).mpr (Or.inr (Or.inl hz2))
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
              · have := (hset z).mpr (Or.inr (Or.inr hz3))
                rcases this with rfl | rfl | rfl
                · exact List.mem_cons_of_mem v (List.mem_cons_self ..)
                · exact List.mem_cons_self ..
                · exact absurd rfl hzw
            have hw_ap : w ∈ ap3Step (v :: u :: S) :=
              mem_ap3Step_of_ap3 (hmem_vuS pw hpwU hpww) (hmem_vuS rw_ hrwU hrww) hpwrw hapw
            unfold candB3Lin
            rw [List.mem_append]; left
            rw [List.mem_flatMap]; refine ⟨u, List.mem_range.mpr huN, ?_⟩
            rw [List.mem_flatMap]; refine ⟨v, hv_ap, ?_⟩
            rw [List.mem_map]; refine ⟨w, hw_ap, ?_⟩
            exact unionSorted_triple_perm hy12 hy23 hset
          -- Helper: check if `y2`'s 3-AP `(p2, r2)` avoids `y3` → `y2 ∈ ap3Step (y1 :: S)` → DONE!
          by_cases h2_no3 : p2 ≠ y3 ∧ r2 ≠ y3
          · have hp2' : p2 ∈ y1 :: S := by
              rcases hmemU p2 hp2 with h | rfl | rfl | rfl
              · exact List.mem_cons_of_mem y1 h
              · exact List.mem_cons_self ..
              · exact absurd rfl hp2y
              · exact absurd rfl h2_no3.1
            have hr2' : r2 ∈ y1 :: S := by
              rcases hmemU r2 hr2 with h | rfl | rfl | rfl
              · exact List.mem_cons_of_mem y1 h
              · exact List.mem_cons_self ..
              · exact absurd rfl hr2y
              · exact absurd rfl h2_no3.2
            exact hcloseA y1 y2 y3 (fun _ => Iff.rfl) (hTlt y1 (by simp))
              (mem_ap3Step_of_ap3 hp2' hr2' hp2r2 hap2)
          · -- Otherwise `y3 ∈ {p2, r2}`, so `y2`'s 3-AP is `{x2, y2, y3}` with `x2 ∈ S` (since `T` is 3-AP-free!).
            -- Symmetrically check if `y3`'s 3-AP avoids `y2`!
            by_cases h3_no2 : p3 ≠ y2 ∧ r3 ≠ y2
            · have hp3' : p3 ∈ y1 :: S := by
                rcases hmemU p3 hp3 with h | rfl | rfl | rfl
                · exact List.mem_cons_of_mem y1 h
                · exact List.mem_cons_self ..
                · exact absurd rfl h3_no2.1
                · exact absurd rfl hp3y
              have hr3' : r3 ∈ y1 :: S := by
                rcases hmemU r3 hr3 with h | rfl | rfl | rfl
                · exact List.mem_cons_of_mem y1 h
                · exact List.mem_cons_self ..
                · exact absurd rfl h3_no2.2
                · exact absurd rfl hr3y
              exact hcloseA y1 y3 y2 (fun t => by
                constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y1 (by simp))
                (mem_ap3Step_of_ap3 hp3' hr3' hp3r3 hap3)
            · -- Check if `y1`'s 3-AP avoids `y3` (`y1 ∈ ap3Step (y2 :: S)`) OR avoids `y2` (`y1 ∈ ap3Step (y3 :: S)`)!
              by_cases h1_no3 : p1 ≠ y3 ∧ r1 ≠ y3
              · have hp1' : p1 ∈ y2 :: S := by
                  rcases hmemU p1 hp1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y2 h
                  · exact absurd rfl hp1y
                  · exact List.mem_cons_self ..
                  · exact absurd rfl h1_no3.1
                have hr1' : r1 ∈ y2 :: S := by
                  rcases hmemU r1 hr1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y2 h
                  · exact absurd rfl hr1y
                  · exact List.mem_cons_self ..
                  · exact absurd rfl h1_no3.2
                exact hcloseA y2 y1 y3 (fun t => by
                  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y2 (by simp))
                  (mem_ap3Step_of_ap3 hp1' hr1' hp1r1 hap1)
              · -- IMPOSSIBLE for `y1`'s 3-AP to contain BOTH `y2` AND `y3` (since `T = [y1, y2, y3]` is 3-AP-free!)
                -- So `y1`'s 3-AP contains `y3` and NOT `y2` → `y1 ∈ ap3Step (y3 :: S)` → DONE!
                have h1_no2 : p1 ≠ y2 ∧ r1 ≠ y2 := by
                  constructor <;> intro heq
                  · subst heq
                    have hr13 : r1 = y3 := by
                      by_cases h : r1 = y3
                      · exact h
                      · exact False.elim (h1_no3 ⟨by omega, h⟩)
                    subst hr13
                    exact not_ap3_of_hasKAP_false hTfree (by simp) (by simp) (by simp)
                      (by omega) (by omega) (by omega) hap1
                  · subst heq
                    have hp13 : p1 = y3 := by
                      by_cases h : p1 = y3
                      · exact h
                      · exact False.elim (h1_no3 ⟨h, by omega⟩)
                    subst hp13
                    exact not_ap3_of_hasKAP_false hTfree (by simp) (by simp) (by simp)
                      (by omega) (by omega) (by omega) hap1
                have hp1' : p1 ∈ y3 :: S := by
                  rcases hmemU p1 hp1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y3 h
                  · exact absurd rfl hp1y
                  · exact absurd rfl h1_no2.1
                  · exact List.mem_cons_self ..
                have hr1' : r1 ∈ y3 :: S := by
                  rcases hmemU r1 hr1 with h | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem y3 h
                  · exact absurd rfl hr1y
                  · exact absurd rfl h1_no2.2
                  · exact List.mem_cons_self ..
                exact hcloseA y3 y1 y2 (fun t => by
                  constructor <;> (rintro (rfl | rfl | rfl) <;> simp)) (hTlt y3 (by simp))
                  (mem_ap3Step_of_ap3 hp1' hr1' hp1r1 hap1)

/-! ## Section 3. 11-Block Classification & Asymmetric Weighted Integer AM-GM -/

/-- Exact 13 active block IDs `0..12` for `(S.length, T.length, (interSorted S T).length)`:
    0:(2,2,1), 1:(3,3,2), 2:(1,2,0), 3:(2,1,0), 4:(2,3,1), 5:(3,2,1),
    6:(2,2,0), 7:(3,3,1), 8:(2,3,0), 9:(3,2,0), 10:(3,3,0), 11:(1,3,0), 12:(3,1,0). -/
def blockId (s u c : Nat) : Nat :=
  if s = 2 ∧ u = 2 ∧ c = 1 then 0
  else if s = 3 ∧ u = 3 ∧ c = 2 then 1
  else if s = 1 ∧ u = 2 ∧ c = 0 then 2
  else if s = 2 ∧ u = 1 ∧ c = 0 then 3
  else if s = 2 ∧ u = 3 ∧ c = 1 then 4
  else if s = 3 ∧ u = 2 ∧ c = 1 then 5
  else if s = 2 ∧ u = 2 ∧ c = 0 then 6
  else if s = 3 ∧ u = 3 ∧ c = 1 then 7
  else if s = 2 ∧ u = 3 ∧ c = 0 then 8
  else if s = 3 ∧ u = 2 ∧ c = 0 then 9
  else if s = 3 ∧ u = 3 ∧ c = 0 then 10
  else if s = 1 ∧ u = 3 ∧ c = 0 then 11
  else if s = 3 ∧ u = 1 ∧ c = 0 then 12
  else 13

/-- Transpose of block ID `b` when swapping `(S, T) ↔ (T, S)`. -/
def blockDual (b : Nat) : Nat :=
  match b with
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 6
  | 7 => 7
  | 8 => 9
  | 9 => 8
  | 10 => 10
  | 11 => 12
  | 12 => 11
  | _ => 13

theorem blockId_swap (s u c : Nat) (hs : s ≤ 3) (hu : u ≤ 3) (hc : c ≤ 3) :
    blockId u s c = blockDual (blockId s u c) := by
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;> decide

/-- Explicit positive integer out-degree bound `D_out(b, t)` for block `b < 13` when `N ≤ t^3` (`t ≥ 1`). -/
def blockOutBound (b t : Nat) : Nat :=
  match b with
  | 0 => 216
  | 1 => 216
  | 2 => 108 * t ^ 3
  | 3 => 216
  | 4 => 108 * t ^ 3
  | 5 => 216
  | 6 => 12960
  | 7 => 12960
  | 8 => 3924 * t ^ 3
  | 9 => 12960
  | 10 => 3924 * t ^ 3
  | 11 => 3924 * t ^ 3
  | 12 => 216
  | _ => 1

theorem blockOutBound_pos (b t : Nat) (ht : 1 ≤ t) : 1 ≤ blockOutBound b t := by
  have ht3 : 1 ≤ t ^ 3 := Nat.pow_pos ht
  unfold blockOutBound
  split <;> omega

/-- Every nonzero active pair `(S, T)` lands in one of the 13 blocks `b < 13`! -/
theorem blockId_lt_13_of_active {N : Nat} {q : Int} {S T : List Nat}
    (hS : S ∈ subsetsLe N 3) (hT : T ∈ subsetsLe N 3)
    (hSfree : hasKAP 3 S = false) (hTfree : hasKAP 3 T = false)
    (hne : walshPerturbCoeff 3 1 q S T ≠ 0) :
    blockId S.length T.length (interSorted S T).length < 13 := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hTspec := mem_subsetsLe_iff.mp hT
  have hUge : 3 ≤ (unionSorted S T).length :=
    length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero (by omega) 1 q hSspec.2.1 hTspec.2.1 hne
  have hsum := unionSorted_length_add_interSorted_length S T
  have hcleS := interSorted_length_le_left S T
  have hcleT : (interSorted S T).length ≤ T.length := by
    rw [interSorted_comm]; exact interSorted_length_le_left T S
  -- Cannot have `c = S.length` (then `S ⊆ T`, so `unionSorted S T = T`, contradicting `hTfree`!)
  have hcltS : (interSorted S T).length < S.length := by
    by_cases heq : (interSorted S T).length = S.length
    · exfalso
      have hsub := interSorted_sublist_left hSspec.2.1 hTspec.2.1
      have hIS : interSorted S T = S := hsub.eq_of_length heq
      have hUT : unionSorted S T = T := by
        apply eq_of_pairwise_mem_iff (unionSorted_pairwise hSspec.2.1 hTspec.2.1) hTspec.2.1
        intro z; rw [mem_unionSorted_iff]
        constructor
        · rintro (hzS | hzT)
          · rw [← hIS] at hzS; exact ((mem_interSorted_iff hSspec.2.1 hTspec.2.1 z).mp hzS).2
          · exact hzT
        · exact Or.inr
      have hkapST : hasKAP 3 (unionSorted S T) = true := by
        cases h : hasKAP 3 (unionSorted S T)
        · exfalso; apply hne; unfold walshPerturbCoeff
          apply sumList_eq_zero; intro I hI; apply sumList_eq_zero; intro J hJ
          have hf : hasKAP 3 (unionSorted I J) = false := by
            cases h1 : hasKAP 3 (unionSorted I J)
            · rfl
            · exfalso
              have hm := hasKAP_mono (fun z hz => by
                rw [mem_unionSorted_iff] at hz ⊢
                rcases hz with h1' | h2'
                · exact Or.inl ((mem_powerList_iff.mp hI).subset h1')
                · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2')) h1
              rw [hm] at h; cases h
          simp [hf]
        · rfl
      rw [hUT, hTfree] at hkapST; cases hkapST
    · omega
  have hcltT : (interSorted S T).length < T.length := by
    by_cases heq : (interSorted S T).length = T.length
    · exfalso
      have hsub : (interSorted T S).Sublist T := interSorted_sublist_left hTspec.2.1 hSspec.2.1
      have hIT : interSorted T S = T := hsub.eq_of_length (by rw [interSorted_comm]; exact heq)
      have hUS : unionSorted S T = S := by
        apply eq_of_pairwise_mem_iff (unionSorted_pairwise hSspec.2.1 hTspec.2.1) hSspec.2.1
        intro z; rw [mem_unionSorted_iff]
        constructor
        · rintro (hzS | hzT)
          · exact hzS
          · rw [← hIT] at hzT; exact ((mem_interSorted_iff hTspec.2.1 hSspec.2.1 z).mp hzT).2
        · exact Or.inl
      have hkapST : hasKAP 3 (unionSorted S T) = true := by
        cases h : hasKAP 3 (unionSorted S T)
        · exfalso; apply hne; unfold walshPerturbCoeff
          apply sumList_eq_zero; intro I hI; apply sumList_eq_zero; intro J hJ
          have hf : hasKAP 3 (unionSorted I J) = false := by
            cases h1 : hasKAP 3 (unionSorted I J)
            · rfl
            · exfalso
              have hm := hasKAP_mono (fun z hz => by
                rw [mem_unionSorted_iff] at hz ⊢
                rcases hz with h1' | h2'
                · exact Or.inl ((mem_powerList_iff.mp hI).subset h1')
                · exact Or.inr ((mem_powerList_iff.mp hJ).subset h2')) h1
              rw [hm] at h; cases h
          simp [hf]
        · rfl
      rw [hUS, hSfree] at hkapST; cases hkapST
    · omega
  have hs' : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 := by omega
  have hu' : T.length = 0 ∨ T.length = 1 ∨ T.length = 2 ∨ T.length = 3 := by omega
  have hc' : (interSorted S T).length = 0 ∨ (interSorted S T).length = 1 ∨
             (interSorted S T).length = 2 ∨ (interSorted S T).length = 3 := by omega
  rcases hs' with hs | hs | hs | hs <;>
    rcases hu' with hu | hu | hu | hu <;>
    rcases hc' with hc | hc | hc | hc <;>
    (rw [hs] at hsum hcltS ⊢; rw [hu] at hsum hcltT ⊢; rw [hc] at hsum hcltS hcltT ⊢; first | omega | decide)

/-- Block-level row-count bound: for EVERY `b < 13`, EVERY `N ≤ t^3`, and EVERY 3-AP-free `S ∈ B_3(N)`,
    the number of 3-AP-free `T ∈ B_3(N)` in block `b` with `walshPerturbCoeff 3 1 q S T ≠ 0` is
    at most `blockOutBound b t`! -/
theorem block_row_count_le {N t b : Nat} (hNt : N ≤ t ^ 3) (hb : b < 13) (q : Int)
    {S : List Nat} (hS : S ∈ subsetsLe N 3) (hSfree : hasKAP 3 S = false) :
    ((subsetsLe N 3).filter (fun T =>
      decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
        blockId S.length T.length (interSorted S T).length = b))).length ≤
    blockOutBound b t := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hfilt_nod := (subsetsLe_nodup N 3).filter
    (fun T => decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
      blockId S.length T.length (interSorted S T).length = b))
  have hshape : ∀ s u c : Nat, s ≤ 3 → u ≤ 3 → c ≤ 3 → blockId s u c = b →
      (b = 0 → s = 2 ∧ u = 2 ∧ c = 1) ∧
      (b = 1 → s = 3 ∧ u = 3 ∧ c = 2) ∧
      (b = 2 → s = 1 ∧ u = 2 ∧ c = 0) ∧
      (b = 3 → s = 2 ∧ u = 1 ∧ c = 0) ∧
      (b = 4 → s = 2 ∧ u = 3 ∧ c = 1) ∧
      (b = 5 → s = 3 ∧ u = 2 ∧ c = 1) ∧
      (b = 6 → s = 2 ∧ u = 2 ∧ c = 0) ∧
      (b = 7 → s = 3 ∧ u = 3 ∧ c = 1) ∧
      (b = 8 → s = 2 ∧ u = 3 ∧ c = 0) ∧
      (b = 9 → s = 3 ∧ u = 2 ∧ c = 0) ∧
      (b = 10 → s = 3 ∧ u = 3 ∧ c = 0) ∧
      (b = 11 → s = 1 ∧ u = 3 ∧ c = 0) ∧
      (b = 12 → s = 3 ∧ u = 1 ∧ c = 0) := by
    intro s u c hs hu hc hbeq
    have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
    have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hs' with rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hc' with rfl | rfl | rfl | rfl <;>
      (dsimp only [blockId] at hbeq; simp at hbeq; omega)
  have hb13 : b = 0 ∨ b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 12 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 7 ∨ b = 9 ∨ b = 8 ∨ b = 10 ∨ b = 11 := by
    omega
  rcases hb13 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Cases 0, 1, 3, 5, 12: `|T \ S| = 1` → `candB1 S` (≤ 216)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.1 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB1 S) ?_) (candB1_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.2.2 rfl
    have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    exact mem_candB1_of_diff1 hSspec.2.1 hTspec.2.1 hT.2.2.1 (by omega)
  -- Cases 2, 4: `|T \ S| = 2, |S| ≤ 2` → `candB2Lin N S` (≤ 108 * N ≤ 108 * t^3)
  · by_cases hS2 : S.length ≤ 2
    · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Lin N S) ?_)
        (Nat.le_trans (candB2Lin_length_le N hS2) (Nat.mul_le_mul_left 108 hNt))
      intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
      have hTspec := mem_subsetsLe_iff.mp hT.1
      have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.1 rfl
      have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
      exact mem_candB2Lin_of_diff2 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.2.1 (by omega)
    · have hempty : ((subsetsLe N 3).filter (fun T =>
          decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
            blockId S.length T.length (interSorted S T).length = 2))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro T hT hc; rw [decide_eq_true_eq] at hc
        have hTspec := mem_subsetsLe_iff.mp hT
        have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hc.2.2).2.2.1 rfl
        omega
      rw [hempty]; exact Nat.zero_le _
  · by_cases hS2 : S.length ≤ 2
    · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Lin N S) ?_)
        (Nat.le_trans (candB2Lin_length_le N hS2) (Nat.mul_le_mul_left 108 hNt))
      intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
      have hTspec := mem_subsetsLe_iff.mp hT.1
      have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.1 rfl
      have hdl := diffSorted_length_eq hSspec.2.1 hTspec.2.1
      exact mem_candB2Lin_of_diff2 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.2.1 (by omega)
    · have hempty : ((subsetsLe N 3).filter (fun T =>
          decide (hasKAP 3 T = false ∧ walshPerturbCoeff 3 1 q S T ≠ 0 ∧
            blockId S.length T.length (interSorted S T).length = 4))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro T hT hc; rw [decide_eq_true_eq] at hc
        have hTspec := mem_subsetsLe_iff.mp hT
        have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hc.2.2).2.2.2.2.1 rfl
        omega
      rw [hempty]; exact Nat.zero_le _
  -- Cases 6, 7, 9: `|T \ S| = 2, |S \ T| ≥ 2` → `candB2Const S` (≤ 12960)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB2Const S) ?_) (candB2Const_length_le hSspec.1)
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.1 rfl
    have hdlT := diffSorted_length_eq hSspec.2.1 hTspec.2.1
    have hdlS := diffSorted_length_eq hTspec.2.1 hSspec.2.1
    rw [interSorted_comm T S] at hdlS
    exact mem_candB2Const_of_diff2_ge2 hSspec.2.1 hTspec.2.1 hSfree hT.2.2.1 (by omega) (by omega)
  -- Cases 8, 10, 11: `|T \ S| = 3` → `candB3Lin N S` (≤ 3924 * N ≤ 3924 * t^3)
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2
  · apply Nat.le_trans (nodup_filter_length_le_list hfilt_nod (C := candB3Lin N S) ?_)
      (Nat.le_trans (candB3Lin_length_le N hSspec.1) (Nat.mul_le_mul_left 3924 hNt))
    intro T hT; rw [List.mem_filter, decide_eq_true_eq] at hT
    have hTspec := mem_subsetsLe_iff.mp hT.1
    have hsh := (hshape _ _ _ hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1) hT.2.2.2).2.2.2.2.2.2.2.2.2.2.2.1 rfl
    exact mem_candB3Lin_of_diff3 hSspec.2.1 hTspec.2.1 hTspec.2.2 hT.2.1 hT.2.2.1 hsh.2.1 hsh.2.2

/-- Exact block slack inequality: for EVERY `b < 13` and `t ≥ 1`, with `q = 1500000 * t`,
    `13^2 * 512^2 * blockOutBound b t * blockOutBound (blockDual b) t ≤ q ^ (s + u - 2*c)`! -/
theorem block_amgm_ineq {s u c t : Nat} (hs : s ≤ 3) (hu : u ≤ 3) (hc : c ≤ 3) (ht : 1 ≤ t)
    (hb : blockId s u c < 13) :
    (13 : Int) * (512 : Int) * (13 * 512) *
      ((blockOutBound (blockId s u c) t : Int) * (blockOutBound (blockDual (blockId s u c)) t : Int)) ≤
    ((1500000 * t : Nat) : Int) ^ (s + u - 2 * c) := by
  have hQ : ((1500000 * t : Nat) : Int) = (1500000 : Int) * (t : Int) := Int.natCast_mul 1500000 t
  have htI : (1 : Int) ≤ (t : Int) := by omega
  have ht2 : (1 : Int) ≤ (t : Int) ^ 2 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 2
    simpa [Int.one_pow] using this
  have ht3 : (1 : Int) ≤ (t : Int) ^ 3 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 3
    simpa [Int.one_pow] using this
  have ht3_4 : (t : Int) ^ 3 ≤ (t : Int) ^ 4 := int_pow_le_pow_right htI (by omega)
  have ht4 : (1 : Int) ≤ (t : Int) ^ 4 := by
    have := int_pow_le_pow_of_le (a := 1) (b := (t : Int)) (by omega) htI 4
    simpa [Int.one_pow] using this
  have ht5 : (t : Int) ^ 3 ≤ (t : Int) ^ 5 := int_pow_le_pow_right htI (by omega)
  have ht6 : (t : Int) ^ 3 * (t : Int) ^ 3 = (t : Int) ^ 6 := (Int.pow_add (t : Int) 3 3).symm
  have ht6_nn : (0 : Int) ≤ (t : Int) ^ 6 := int_pow_nonneg (by omega) 6
  have h3924 : (3924 : Int) * (t : Int) ^ 3 * (3924 * (t : Int) ^ 3) = (3924 * 3924) * (t : Int) ^ 6 := by
    rw [← ht6]; ac_rfl
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hs' with rfl | rfl | rfl | rfl <;>
    rcases hu' with rfl | rfl | rfl | rfl <;>
    rcases hc' with rfl | rfl | rfl | rfl <;>
    first
    | (simp [blockId] at hb; done)
    | (simp [blockId, blockDual, blockOutBound, hQ, Int.mul_pow]
       try rw [h3924]
       omega)

/-! ## Section 4. Main Theorem: Unconditional All-`N` Order-3 Lasserre Barrier on `H_3(N)` -/

/-- **MAIN THEOREM (UNCONDITIONAL ALL-`N` ORDER-3 LASSERRE / DEGREE-6 SoS BARRIER ON `H_3(N)`):**
    For EVERY `N, t : Nat` with `1 ≤ t` and `N ≤ t^3`, the truncated Bernoulli pseudodistribution
    `muTrunc 3 3 1 (1500000 * t)` is a valid nonnegative Order-3 Lasserre point on `H_3(N)` at
    scale `D = (1 + 1500000 * t)^6`, proving:
      `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1500000 * t)`! -/
theorem lasserre3_H3_two_thirds_all_N (N t : Nat) (ht : 1 ≤ t) (hNt : N ≤ t ^ 3) :
    FeasibleLasserrePos 3 3 N ((1 + 1500000 * t) ^ 6) (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) ∧
    ((1 : Int) + ((1500000 * t : Nat) : Int)) *
        sumObjLasserre N (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) =
      (N : Int) * (((1 + 1500000 * t) ^ 6 : Nat) : Int) := by
  let Q : Nat := 1500000 * t
  let qI : Int := (Q : Int)
  let D : Nat := (1 + Q) ^ 6
  have hQpos : 1 ≤ Q := by omega
  have hDpos : 0 < D := Nat.pow_pos (by omega)
  have hmu_nn : ∀ U, 0 ≤ muTrunc 3 3 (1 : Int) qI U := by
    intro U; unfold muTrunc muBern
    split
    · exact Int.le_refl 0
    · exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (int_pow_nonneg (by omega) _)
  have hnorm : muTrunc 3 3 (1 : Int) qI [] = (D : Int) := by
    have hno : hasKAP 3 [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp)
    unfold muTrunc muBern
    simp only [hno, Bool.false_eq_true, ite_false, List.length_nil, Int.pow_zero, Int.one_mul, Nat.sub_zero]
    change (1 + qI) ^ 6 = (((1 + Q) ^ 6 : Nat) : Int)
    have hcast : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
    rw [hcast, Int.natCast_pow]
  have hobj : ((1 : Int) + qI) * sumObjLasserre N (muTrunc 3 3 (1 : Int) qI) = (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muTrunc 3 3 (1 : Int) qI [i] = (1 + qI) ^ 5 := by
      intro i _
      have hno : hasKAP 3 [i] = false := hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp)
      unfold muTrunc muBern; simp [hno, Int.one_pow]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (1 + qI) * (1 + qI) ^ 5 = (D : Int) := by
      change (1 + qI) * (1 + qI) ^ 5 = (((1 + Q) ^ 6 : Nat) : Int)
      have hcast : (((1 + Q) ^ 6 : Nat) : Int) = (1 + qI) ^ 6 := by
        rw [Int.natCast_pow, Int.natCast_add]; rfl
      rw [hcast]
      calc (1 + qI) * (1 + qI) ^ 5 = (1 + qI) ^ 5 * (1 + qI) := Int.mul_comm _ _
        _ = (1 + qI) ^ 6 := (Int.pow_succ (1 + qI) 5).symm
    calc (1 + qI) * ((N : Int) * (1 + qI) ^ 5) = (N : Int) * ((1 + qI) * (1 + qI) ^ 5) := by ac_rfl
      _ = (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · intro U _ _ _ hkap; unfold muTrunc; simp [hkap]
  · intro v
    -- Step 1: Zero out `v` on every 3-AP row (`v' I = if hasKAP 3 I then 0 else v I`) without changing `quadLasserre`!
    let v' (I : List Nat) : Int := if hasKAP 3 I then 0 else v I
    have hv'_eq : quadLasserre 3 N (muTrunc 3 3 1 qI) v = quadLasserre 3 N (muTrunc 3 3 1 qI) v' := by
      unfold quadLasserre
      apply sumList_congr; intro I _
      apply sumList_congr; intro J _
      by_cases hI : hasKAP 3 I = true
      · have hIJ : hasKAP 3 (unionSorted I J) = true :=
          hasKAP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inl hz)) hI
        unfold muTrunc; simp [hIJ]
      · by_cases hJ : hasKAP 3 J = true
        · have hIJ : hasKAP 3 (unionSorted I J) = true :=
            hasKAP_mono (fun z hz => (mem_unionSorted_iff I J z).mpr (Or.inr hz)) hJ
          unfold muTrunc; simp [hIJ]
        · simp [v', hI, hJ]
    rw [hv'_eq]
    -- Step 2: Decompose `quadLasserre(muTrunc) = ∑ q^|S| w_S^2 - ∑ C(S, T) w_S w_T`.
    have hdecomp : quadLasserre 3 N (muTrunc 3 3 1 qI) v' =
        quadLasserre 3 N (muBern 3 1 qI) v' - quadLasserre 3 N (deltaTrunc 3 3 1 qI) v' := by
      unfold quadLasserre; rw [← sumList_sub]; apply sumList_congr; intro I _
      rw [← sumList_sub]; apply sumList_congr; intro J _
      unfold muTrunc muBern deltaTrunc
      by_cases hkap : hasKAP 3 (unionSorted I J) = true <;> simp [hkap]
    rw [hdecomp, bern_walsh_diag, walsh_perturbation_identity]
    let w (S : List Nat) : Int := vHat 3 N 1 qI v' S
    let C (S T : List Nat) : Int := walshPerturbCoeff 3 1 qI S T
    -- Key step: `w S = 0` for EVERY 3-AP `S ∈ B_3(N)`!
    have hw_zero_of_ap : ∀ S ∈ subsetsLe N 3, hasKAP 3 S = true → w S = 0 := by
      intro S hS hkap
      have hSspec := mem_subsetsLe_iff.mp hS
      have hSlen3 : S.length = 3 := by
        cases hlt : decide (S.length < 3)
        · have : ¬ S.length < 3 := of_decide_eq_false hlt; omega
        · exfalso
          have hf := hasKAP_false_of_length_lt (k := 3) hSspec.2.1 (of_decide_eq_true hlt)
          rw [hf] at hkap; cases hkap
      change vHat 3 N 1 qI v' S = 0
      rw [vHat_top_level 1 qI v' hS hSlen3]
      simp [v', hkap]
    have hdiag : sumList (subsetsLe N 3) (fun S => (1 * qI) ^ S.length * (w S * w S)) =
        sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
      apply sumList_congr; intro S _; rw [Int.one_mul]
    rw [hdiag]
    -- Step 3: Split `∑_{S, T} C(S, T) w S w T` into the 13 active blocks `b = 0..12`!
    let inBlock (b : Nat) (S T : List Nat) : Bool :=
      decide (hasKAP 3 S = false ∧ hasKAP 3 T = false ∧ C S T ≠ 0 ∧
        blockId S.length T.length (interSorted S T).length = b)
    have hsplit13 :
        sumList (subsetsLe N 3) (fun S => sumList (subsetsLe N 3) (fun T => C S T * w S * w T)) =
        sumList (List.range 13) (fun b =>
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) := by
      symm
      rw [sumList_swap]
      apply sumList_congr; intro S hS
      rw [sumList_swap]
      apply sumList_congr; intro T hT
      symm
      by_cases hact : hasKAP 3 S = false ∧ hasKAP 3 T = false ∧ C S T ≠ 0
      · have hblt : blockId S.length T.length (interSorted S T).length < 13 :=
          blockId_lt_13_of_active hS hT hact.1 hact.2.1 hact.2.2
        have hcongr : ∀ b ∈ List.range 13,
            (if inBlock b S T then C S T * w S * w T else 0) =
            (if b = blockId S.length T.length (interSorted S T).length then C S T * w S * w T else 0) := by
          intro b _
          by_cases heq : b = blockId S.length T.length (interSorted S T).length
          · subst heq; simp [inBlock, hact]
          · have hne' : blockId S.length T.length (interSorted S T).length ≠ b := fun h => heq h.symm
            simp [inBlock, hact, heq, hne']
        have hnod13 : (List.range 13).Nodup := by decide
        rw [sumList_congr hcongr, sumList_single_of_nodup hnod13 (List.mem_range.mpr hblt)]
      · have hlhs0 : C S T * w S * w T = 0 := by
          cases h1 : hasKAP 3 S
          · cases h2 : hasKAP 3 T
            · have hC0 : C S T = 0 := by
                by_cases hc : C S T = 0; exact hc; exact False.elim (hact ⟨h1, h2, hc⟩)
              simp [hC0]
            · rw [hw_zero_of_ap T hT h2]; simp
          · rw [hw_zero_of_ap S hS h1]; simp
        rw [hlhs0]; symm
        apply sumList_eq_zero; intro b _
        have hfb : inBlock b S T = false := by
          simp only [inBlock, decide_eq_false_iff_not]
          intro h; exact hact ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hfb]
    -- Step 4: Bound EACH block `b < 13` by `(1 / 13) * ∑_S qI^|S| w_S^2` (exact integer factor `26`)!
    have hblock_le : ∀ b ∈ List.range 13,
        (26 : Int) * sumList (subsetsLe N 3) (fun S =>
          sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) ≤
        (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
      intro b hb_mem
      have hb : b < 13 := List.mem_range.mp hb_mem
      let D1 : Nat := blockOutBound b t
      let D2 : Nat := blockOutBound (blockDual b) t
      have hD1pos : 1 ≤ D1 := blockOutBound_pos b t ht
      have hD2pos : 1 ≤ D2 := blockOutBound_pos (blockDual b) t ht
      have hpt : ∀ S ∈ subsetsLe N 3, ∀ T ∈ subsetsLe N 3,
          (26 : Int) * (D1 : Int) * (D2 : Int) * (if inBlock b S T then C S T * w S * w T else 0) ≤
          if inBlock b S T then
            (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
          else 0 := by
        intro S hS T hT
        by_cases hin : inBlock b S T = true
        · simp only [hin, ite_true]
          simp only [inBlock, decide_eq_true_eq] at hin
          rcases hin with ⟨hSf, hTf, hCne, hbeq⟩
          have hSspec := mem_subsetsLe_iff.mp hS
          have hTspec := mem_subsetsLe_iff.mp hT
          let c := (interSorted S T).length
          have hc_le : c ≤ 3 := Nat.le_trans (interSorted_length_le_left S T) hSspec.1
          have habs := walshPerturbCoeff_abs_bound (k := 3) (r := 3) (q := qI) (by omega)
            hSspec.2.1 hTspec.2.1 hSspec.1 hTspec.1
          have hC_sq : ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) *
                       ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) ≤
                       ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by
            have hbound1 : -((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) ≤
                (13 : Int) * (D1 : Int) * (D2 : Int) * C S T ∧
                (13 : Int) * (D1 : Int) * (D2 : Int) * C S T ≤
                (13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c) := by
              have hnn : (0 : Int) ≤ (13 : Int) * (D1 : Int) * (D2 : Int) := by
                exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.natCast_nonneg D1)) (Int.natCast_nonneg D2)
              have hlo := Int.mul_le_mul_of_nonneg_left habs.1 hnn
              have hhi := Int.mul_le_mul_of_nonneg_left habs.2 hnn
              rw [Int.mul_neg] at hlo
              exact ⟨hlo, hhi⟩
            have hsq1 : ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) *
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) ≤
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) *
                        ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) := by
              let X := (13 : Int) * (D1 : Int) * (D2 : Int) * C S T
              let B := (13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)
              have hdiff : 0 ≤ (B - X) * (B + X) := Int.mul_nonneg (by omega) (by omega)
              have hexp : (B - X) * (B + X) = B * B - X * X := by
                rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm B X]; omega
              change X * X ≤ B * B; omega
            have ham := block_amgm_ineq hSspec.1 hTspec.1 hc_le ht (by rw [hbeq]; exact hb)
            rw [hbeq] at ham
            have h2c_le : 2 * c ≤ S.length + T.length := by
              have h1 := interSorted_length_le_left S T
              have h2 : c ≤ T.length := by
                change (interSorted S T).length ≤ T.length
                rw [interSorted_comm]; exact interSorted_length_le_left T S
              omega
            have hq_split : qI ^ c * qI ^ c * qI ^ (S.length + T.length - 2 * c) =
                qI ^ S.length * qI ^ T.length := by
              rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
              congr 1; omega
            have hfac_nn : (0 : Int) ≤ (D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c) :=
              Int.mul_nonneg (Int.mul_nonneg (Int.natCast_nonneg D1) (Int.natCast_nonneg D2))
                (Int.mul_nonneg (int_pow_nonneg (by omega) c) (int_pow_nonneg (by omega) c))
            have hmul := Int.mul_le_mul_of_nonneg_right ham hfac_nn
            have h512 : (8 : Int) ^ 3 = 512 := rfl
            have hlhs_eq :
                ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) *
                ((13 : Int) * (D1 : Int) * (D2 : Int) * ((8 : Int) ^ 3 * qI ^ c)) =
                ((13 : Int) * 512 * (13 * 512) * ((D1 : Int) * (D2 : Int))) *
                ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c)) := by rw [h512]; ac_rfl
            have hrhs_eq :
                qI ^ (S.length + T.length - 2 * c) * ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c)) =
                ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by
              calc qI ^ (S.length + T.length - 2 * c) * ((D1 : Int) * (D2 : Int) * (qI ^ c * qI ^ c))
                = (D2 : Int) * (D1 : Int) * (qI ^ c * qI ^ c * qI ^ (S.length + T.length - 2 * c)) := by ac_rfl
                _ = (D2 : Int) * (D1 : Int) * (qI ^ S.length * qI ^ T.length) := by rw [hq_split]
                _ = ((D2 : Int) * qI ^ S.length) * ((D1 : Int) * qI ^ T.length) := by ac_rfl
            rw [hlhs_eq] at hsq1
            exact Int.le_trans hsq1 (by rw [← hrhs_eq]; exact hmul)
          have hApos : 0 < (D2 : Int) * qI ^ S.length := by
            have hqpos : 0 < qI ^ S.length := by
              have := int_pow_le_pow_of_le (a := 1) (b := qI) (by omega) (by omega) S.length
              simp [Int.one_pow] at this; omega
            exact Int.mul_pos (by omega) hqpos
          have hamgm := two_mul_le_weighted_sq hApos hC_sq (w S) (w T)
          have hl : (26 : Int) * (D1 : Int) * (D2 : Int) * (C S T * w S * w T) =
              2 * ((13 : Int) * (D1 : Int) * (D2 : Int) * C S T) * w S * w T := by
            have h26 : (26 : Int) = 2 * 13 := rfl
            rw [h26]; ac_rfl
          have hr : (D2 : Int) * qI ^ S.length * (w S * w S) + (D1 : Int) * qI ^ T.length * (w T * w T) =
              (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T)) := by
            rw [Int.mul_assoc, Int.mul_assoc]
          rw [hl, ← hr]; exact hamgm
        · simp [hin]
      have hsum_pt :
          (26 : Int) * (D1 : Int) * (D2 : Int) *
            sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) ≤
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro S hS
        rw [← sumList_mul_left]
        apply sumList_le; intro T hT
        exact hpt S hS T hT
      have hrhs_split :
          sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0)) =
          (D2 : Int) * sumList (subsetsLe N 3) (fun S =>
            (((subsetsLe N 3).filter (fun T => inBlock b S T)).length : Int) * (qI ^ S.length * (w S * w S))) +
          (D1 : Int) * sumList (subsetsLe N 3) (fun T =>
            (((subsetsLe N 3).filter (fun S => inBlock b S T)).length : Int) * (qI ^ T.length * (w T * w T))) := by
        have h1 : ∀ S ∈ subsetsLe N 3,
            sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then
                (D2 : Int) * (qI ^ S.length * (w S * w S)) + (D1 : Int) * (qI ^ T.length * (w T * w T))
              else 0) =
            (D2 : Int) * sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then qI ^ S.length * (w S * w S) else 0) +
            (D1 : Int) * sumList (subsetsLe N 3) (fun T =>
              if inBlock b S T then qI ^ T.length * (w T * w T) else 0) := by
          intro S _
          rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
          apply sumList_congr; intro T _
          split <;> simp
        rw [sumList_congr h1, sumList_add, sumList_mul_left, sumList_mul_left]
        congr 1
        · congr 1; apply sumList_congr; intro S _
          rw [← sumList_filter_indicator, sumList_const]
        · congr 1; rw [sumList_swap]
          apply sumList_congr; intro T _
          rw [← sumList_filter_indicator, sumList_const]
      have hcnt1 : ∀ S ∈ subsetsLe N 3,
          ((subsetsLe N 3).filter (fun T => inBlock b S T)).length ≤ D1 := by
        intro S hS
        by_cases hSf : hasKAP 3 S = false
        · have heq : (subsetsLe N 3).filter (fun T => inBlock b S T) =
              (subsetsLe N 3).filter (fun T => decide (hasKAP 3 T = false ∧ C S T ≠ 0 ∧
                blockId S.length T.length (interSorted S T).length = b)) := by
            congr 1; funext T; simp [inBlock, hSf]
          rw [heq]; exact block_row_count_le hNt hb qI hS hSf
        · have hempty : ((subsetsLe N 3).filter (fun T => inBlock b S T)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro T _ hc; simp only [inBlock, decide_eq_true_eq] at hc; exact hSf hc.1
          rw [hempty]; exact Nat.zero_le _
      have hcnt2 : ∀ T ∈ subsetsLe N 3,
          ((subsetsLe N 3).filter (fun S => inBlock b S T)).length ≤ D2 := by
        intro T hT
        by_cases hTf : hasKAP 3 T = false
        · have hdual_lt : blockDual b < 13 := by
            have : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨
                   b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hTspec := mem_subsetsLe_iff.mp hT
          have heq : (subsetsLe N 3).filter (fun S => inBlock b S T) =
              (subsetsLe N 3).filter (fun S => decide (hasKAP 3 S = false ∧ C T S ≠ 0 ∧
                blockId T.length S.length (interSorted T S).length = blockDual b)) := by
            apply List.filter_congr; intro S hS
            have hSspec := mem_subsetsLe_iff.mp hS
            have hcs : C S T = C T S := walshPerturbCoeff_symm 3 1 qI S T
            have hswap := blockId_swap S.length T.length (interSorted S T).length
              hSspec.1 hTspec.1 (Nat.le_trans (interSorted_length_le_left S T) hSspec.1)
            have hinv : ∀ x < 13, blockDual (blockDual x) = x := by
              intro x hx
              have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
                     x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 := by omega
              rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            simp only [inBlock, hTf, true_and, hcs, interSorted_comm T S, hswap]
            rw [decide_eq_decide]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, h2, ?_⟩
              have hlt13 : blockId S.length T.length (interSorted S T).length < 13 :=
                blockId_lt_13_of_active (q := qI) hS hT h1 hTf (by change C S T ≠ 0; rwa [hcs])
              have := congrArg blockDual h3
              rw [hinv _ hlt13, hinv _ hb] at this
              exact this
          rw [heq]; exact block_row_count_le hNt hdual_lt qI hT hTf
        · have hempty : ((subsetsLe N 3).filter (fun S => inBlock b S T)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro S _ hc; simp only [inBlock, decide_eq_true_eq] at hc; exact hTf hc.2.1
          rw [hempty]; exact Nat.zero_le _
      have hrhs_bound1 :
          sumList (subsetsLe N 3) (fun S =>
            (((subsetsLe N 3).filter (fun T => inBlock b S T)).length : Int) * (qI ^ S.length * (w S * w S))) ≤
          (D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro S hS
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hcnt1 S hS))
          (Int.mul_nonneg (int_pow_nonneg (by omega) _) (sq_nonneg _))
      have hrhs_bound2 :
          sumList (subsetsLe N 3) (fun T =>
            (((subsetsLe N 3).filter (fun S => inBlock b S T)).length : Int) * (qI ^ T.length * (w T * w T))) ≤
          (D2 : Int) * sumList (subsetsLe N 3) (fun T => qI ^ T.length * (w T * w T)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro T hT
        exact Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (hcnt2 T hT))
          (Int.mul_nonneg (int_pow_nonneg (by omega) _) (sq_nonneg _))
      have htot :
          ((D1 : Int) * (D2 : Int)) *
            ((26 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) ≤
          ((D1 : Int) * (D2 : Int)) *
            ((2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) := by
        have hm1 := Int.mul_le_mul_of_nonneg_left hrhs_bound1 (Int.natCast_nonneg D2)
        have hm2 := Int.mul_le_mul_of_nonneg_left hrhs_bound2 (Int.natCast_nonneg D1)
        rw [hrhs_split] at hsum_pt
        have hL : ((D1 : Int) * (D2 : Int)) * ((26 : Int) * sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))) =
            (26 : Int) * (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) := by ac_rfl
        have hR : (D2 : Int) * ((D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) +
            (D1 : Int) * ((D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
            ((D1 : Int) * (D2 : Int)) * ((2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) := by
          have h2 : (2 : Int) = 1 + 1 := rfl
          rw [h2, Int.add_mul, Int.one_mul, Int.mul_add]
          have hc1 : (D2 : Int) * ((D1 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
              (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by ac_rfl
          have hc2 : (D1 : Int) * ((D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S))) =
              (D1 : Int) * (D2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) := by ac_rfl
          rw [hc1, hc2]
        omega
      have hDpos : (0 : Int) < (D1 : Int) * (D2 : Int) := Int.mul_pos (by omega) (by omega)
      by_cases hlt : (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) <
          (26 : Int) * sumList (subsetsLe N 3) (fun S =>
            sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0))
      · exfalso
        have hp := Int.mul_pos hDpos (show (0 : Int) <
            (26 : Int) * sumList (subsetsLe N 3) (fun S =>
              sumList (subsetsLe N 3) (fun T => if inBlock b S T then C S T * w S * w T else 0)) -
            (2 : Int) * sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) by omega)
        rw [Int.mul_sub] at hp; omega
      · omega
    -- Step 5: Sum `hblock_le` over all `b ∈ List.range 13` and cancel `26`!
    have hsum13 := sumList_le hblock_le
    rw [sumList_mul_left, sumList_const, List.length_range] at hsum13
    rw [← hsplit13] at hsum13
    change 0 ≤ sumList (subsetsLe N 3) (fun S => qI ^ S.length * (w S * w S)) -
        sumList (subsetsLe N 3) (fun S => sumList (subsetsLe N 3) (fun T => C S T * w S * w T))
    omega

/-! ## Section 5. Explicit Constructive `ceilCubeRoot N` & `Ω(N^{2/3})` Corollary + Non-Vacuity -/

/-- Exact smallest `t ≥ 1` with `N ≤ t^3` (found linearly in `N` steps for total simplicity). -/
def ceilCubeRootAux (N : Nat) : Nat → Nat
  | 0 => 1
  | fuel + 1 =>
    let prev := ceilCubeRootAux N fuel
    if N ≤ prev ^ 3 then prev else prev + 1

def ceilCubeRoot (N : Nat) : Nat :=
  ceilCubeRootAux N N

theorem ceilCubeRootAux_ge_one (N fuel : Nat) : 1 ≤ ceilCubeRootAux N fuel := by
  induction fuel with
  | zero => exact Nat.le_refl 1
  | succ f ih =>
    unfold ceilCubeRootAux; dsimp only
    split <;> omega

theorem ceilCubeRootAux_spec (N fuel : Nat) :
    (N ≤ (ceilCubeRootAux N fuel) ^ 3 ∨ ceilCubeRootAux N fuel = fuel + 1) ∧
    (ceilCubeRootAux N fuel = 1 ∨ (ceilCubeRootAux N fuel - 1) ^ 3 < N) := by
  induction fuel with
  | zero =>
    unfold ceilCubeRootAux
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  | succ f ih =>
    unfold ceilCubeRootAux; dsimp only
    split
    · next h => exact ⟨Or.inl h, ih.2⟩
    · next h =>
      have heq : ceilCubeRootAux N f = f + 1 := by
        rcases ih.1 with h1 | h2
        · exact absurd h1 h
        · exact h2
      have hsub : ceilCubeRootAux N f + 1 - 1 = ceilCubeRootAux N f := by omega
      exact ⟨Or.inr (by omega), Or.inr (by rw [hsub]; omega)⟩

theorem ceilCubeRoot_ge_one (N : Nat) : 1 ≤ ceilCubeRoot N :=
  ceilCubeRootAux_ge_one N N

theorem le_ceilCubeRoot_cube (N : Nat) : N ≤ (ceilCubeRoot N) ^ 3 := by
  have h := (ceilCubeRootAux_spec N N).1
  rcases h with hle | heq
  · exact hle
  · unfold ceilCubeRoot; rw [heq]
    have h1 : N + 1 ≤ (N + 1) * (N + 1) := Nat.le_mul_of_pos_right (N + 1) (by omega)
    have h2 : (N + 1) * (N + 1) ≤ (N + 1) * (N + 1) * (N + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (N + 1) ^ 3 = (N + 1) * (N + 1) * (N + 1) := by
      simp [Nat.pow_succ, Nat.mul_assoc]
    omega

theorem ceilCubeRoot_tight (N : Nat) (hN : 1 ≤ N) : (ceilCubeRoot N - 1) ^ 3 < N := by
  rcases (ceilCubeRootAux_spec N N).2 with h1 | hlt
  · unfold ceilCubeRoot; rw [h1]; simp; omega
  · exact hlt

/-- **COROLLARY (`Ω(N^{2/3})` ORDER-3 LASSERRE BARRIER FOR EVERY `N : Nat`):**
    For EVERY `N : Nat`, letting `t = ceilCubeRoot N` (`1 ≤ t`, `N ≤ t^3`, and `(t - 1)^3 < N` for `N ≥ 1`),
    `L_3(H_3(N)) ≥ L_3^+(H_3(N)) ≥ N / (1 + 1500000 * ceilCubeRoot N) = Ω(N^{2/3})`! -/
theorem lasserre3_H3_omega_N_two_thirds (N : Nat) :
    let t := ceilCubeRoot N
    1 ≤ t ∧ N ≤ t ^ 3 ∧ (1 ≤ N → (t - 1) ^ 3 < N) ∧
    FeasibleLasserrePos 3 3 N ((1 + 1500000 * t) ^ 6) (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) ∧
    ((1 : Int) + ((1500000 * t : Nat) : Int)) *
        sumObjLasserre N (muTrunc 3 3 1 ((1500000 * t : Nat) : Int)) =
      (N : Int) * (((1 + 1500000 * t) ^ 6 : Nat) : Int) := by
  have hmain := lasserre3_H3_two_thirds_all_N N (ceilCubeRoot N) (ceilCubeRoot_ge_one N) (le_ceilCubeRoot_cube N)
  exact ⟨ceilCubeRoot_ge_one N, le_ceilCubeRoot_cube N, ceilCubeRoot_tight N, hmain.1, hmain.2⟩

/-- Non-vacuity check at `N = 8` (`ceilCubeRoot 8 = 2`): valid Order-3 Lasserre point on `H_3(8)`
    alongside rank-1 integral 3-AP-free witness `[0, 1, 3, 4]` (`r_3(8) = 4`). -/
theorem nonvacuity_L3_H3_N8 :
    FeasibleLasserrePos 3 3 8 ((1 + 3000000) ^ 6) (muTrunc 3 3 1 3000000) ∧
    FeasibleLasserrePos 3 3 8 1 (indicatorMoment [0, 1, 3, 4]) := by
  have h1 := lasserre3_H3_two_thirds_all_N 8 2 (by omega) (by decide)
  have h2 : FeasibleLasserrePos 3 3 8 1 (indicatorMoment [0, 1, 3, 4]) :=
    integral_feasible 3 3 8 [0, 1, 3, 4] (by decide)
  exact ⟨h1.1, h2⟩

end Lasserre3BarrierH3
