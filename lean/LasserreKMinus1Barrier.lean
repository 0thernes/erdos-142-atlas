-- SPDX-License-Identifier: Apache-2.0
import LasserreKMinus2Barrier

/-!
# Universal Critical-Diagonal $(k-1)$-Order / Degree-$(2k-2)$ Lasserre Linear Blindness
# on `H_k(N)` for EVERY `k ≥ 4` and EVERY `N : Nat`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly constructive
Lean 4.35.0 formalization (`[propext, Quot.sound]`).

## Mathematical Breakthrough
Prior to this theorem:
- `LasserreKMinus2Barrier.lean` proved universal linear blindness `L_r^+(H_k(N)) ≥ Ω_k(N)` ONLY
  for pure truncated Bernoulli (`r ≤ k - 2`), hitting a hard `Θ(N)` degree wall at `r = k - 1`.
- `Lasserre3H4Final.lean` crossed `r = k - 1` ONLY for the single hand-enumerated case `k = 4, r = 3`.

Here we shatter the `r = k - 2` barrier across the **ENTIRE INFINITE CRITICAL DIAGONAL `r = k - 1`**
for **EVERY integer `k ≥ 4` simultaneously** (`L_3^+(H_4)`, `L_4^+(H_5)`, `L_5^+(H_6)`, ...):
1. **Universal `Q_1` Vertex-Completion SoS + Top-Level `2(k-1)`-Set Cumulant Lift `orderedC2r`:**
   `muCrit k N q U = 4 * q * muTrunc (k - 1) k 1 q U + (if U.length = 2*(k-1) ∧ ¬hasKAP k U then 4 * orderedC2r k (k-1) N U else 0)`.
   Because `vHat (k-1) N 1 q v I = v I` identically at top level `|I| = k - 1`, `orderedC2r`
   enters `quadLasserre` directly in the Walsh basis with zero lower-level leakage!
2. **Exact `Q_1` Cancellation:**
   Subtracting `Q_1 = ∑_{a < N} 2 * (q * vHat [a] - 2 * ∑_{T ∈ A_a} vHat T)^2 ≥ 0` annihilates:
   - the entire `Θ(N)`-degree `(1, k-1)` and `(k-1, 1)` cross-blocks of `4 * q * deltaTrunc`, AND
   - the entire `Θ(N)`-degree diagonal partition of `(k-1, k-1)` via `+8 * compCountPair T1 T2`!
3. **2-Step Iterated Two-Point Rigidity (`candPool2`) & Pigeonhole Cross-Partition Domination:**
   Using `k ≥ 4` (`r = k - 1 ≥ 3`), every remaining nonzero residual pair `(S, T)` — across
   non-`(1, r)` `deltaTrunc` blocks, forbidden `Q_1` `(r, r)` pairs, AND cross-partition `orderedC2r`
   pairs (where Pigeonhole forces `|T_1 ∩ T_1'| ≥ 2`) — lies in `tuplesLe (candPool2 k S) (k - 1)`,
   bounding every row degree by an explicit `N`-independent constant `M_crit k`!
4. **Main Theorem (`lasserre_k_minus_1_linear_blindness`):**
   For EVERY `k ≥ 4` and EVERY `N : Nat`, with explicit `Q_crit k`:
     `FeasibleLasserrePos (k - 1) k N (4 * Q_crit k * (1 + Q_crit k)^(2*(k-1))) (muCrit k N (Q_crit k))`
   and `(1 + Q_crit k) * sumObjLasserre N (muCrit k N (Q_crit k)) = N * D`, i.e.,
     **`L_{k-1}(H_k(N)) ≥ L_{k-1}^+(H_k(N)) ≥ N / (1 + Q_crit k)` for ALL `k ≥ 4` and ALL `N`!**
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreKMinus1Barrier

open LasserreUniversalBarrier

/-! ## Section 1. Two-Point Rigidity, `(k+1)`-AP Gluing, and 2-Step Candidate Pool `candPool2` -/

/-- Exact `k`-AP two-point rigidity for an arbitrary pool `L`:
    if `a, b ∈ L` with `a < b` both lie in `apListGen k s d` (`d > 0`), then every point of
    `apListGen k s d` belongs to `candElems k L`. -/
theorem ap_subset_candElems_of_two_mem {k : Nat} {L : List Nat}
    {s d a b : Nat} (_hd : 0 < d) (hab : a < b)
    (haL : a ∈ L) (hbL : b ∈ L)
    (haP : a ∈ apListGen k s d) (hbP : b ∈ apListGen k s d) :
    ∀ t < k, s + t * d ∈ candElems k L := by
  rcases (mem_apListGen_iff k s d a).mp haP with ⟨i, hi, rfl⟩
  rcases (mem_apListGen_iff k s d b).mp hbP with ⟨j, hj, rfl⟩
  have hij : i < j :=
    match Nat.lt_or_ge i j with
    | Or.inl h => h
    | Or.inr hle => by
      have : j * d ≤ i * d := Nat.mul_le_mul_right d hle
      omega
  have hdiff : (s + j * d) - (s + i * d) = (j - i) * d := by
    have h1 : (j - i) * d = j * d - i * d := Nat.sub_mul j i d
    have h2 : i * d ≤ j * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hji_pos : 0 < j - i := by omega
  have hmod : ((s + j * d) - (s + i * d)) % (j - i) = 0 := by
    rw [hdiff, Nat.mul_mod_right]
  have hdiv : ((s + j * d) - (s + i * d)) / (j - i) = d := by
    rw [hdiff, Nat.mul_div_cancel_left d hji_pos]
  have hid_le : i * d ≤ s + i * d := Nat.le_add_left _ _
  have hs_eq : (s + i * d) - i * d = s := by omega
  intro t ht
  unfold candElems
  rw [List.mem_append]; right
  rw [List.mem_flatMap]; refine ⟨s + i * d, haL, ?_⟩
  rw [List.mem_flatMap]; refine ⟨s + j * d, hbL, ?_⟩
  simp only [hab, ite_true]
  rw [List.mem_flatMap]; refine ⟨i, List.mem_range.mpr hi, ?_⟩
  rw [List.mem_flatMap]; refine ⟨j, List.mem_range.mpr hj, ?_⟩
  simp only [hij, hmod, hdiv, hid_le, hs_eq, and_self, ite_true]
  exact (mem_apListGen_iff k s d _).mpr ⟨t, ht, rfl⟩

/-- Unordered version of `ap_subset_candElems_of_two_mem` (`a ≠ b`). -/
theorem ap_subset_candElems_of_two_ne {k : Nat} {L : List Nat}
    {s d a b : Nat} (hd : 0 < d) (hne : a ≠ b)
    (haL : a ∈ L) (hbL : b ∈ L)
    (haP : a ∈ apListGen k s d) (hbP : b ∈ apListGen k s d) :
    ∀ t < k, s + t * d ∈ candElems k L := by
  rcases (show a < b ∨ b < a by omega) with hlt | hgt
  · exact ap_subset_candElems_of_two_mem hd hlt haL hbL haP hbP
  · exact ap_subset_candElems_of_two_mem hd hgt hbL haL hbP haP

/-- Filtering split identity: `(L.filter p).length + (L.filter (!p)).length = L.length`. -/
theorem filter_length_split {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons x xs ih => cases hpx : p x <;> simp [List.filter, hpx] <;> omega

/-- If `P` is strictly increasing of length `k`, `T` is strictly increasing of length `k - 1`,
    and `T ⊆ P`, then `P` has a unique missing index `m < k` and `P \ {s + m*d} = T`. -/
private theorem sub_ap_missing_idx {k s d : Nat} (hk : 1 ≤ k) (hd : 0 < d) {T : List Nat}
    (hTpw : T.Pairwise (· < ·)) (hTlen : T.length = k - 1)
    (hsub : ∀ y ∈ T, y ∈ apListGen k s d) :
    ∃ m < k, ∀ t < k, s + t * d ∈ T ↔ t ≠ m := by
  let P := apListGen k s d
  have hPpw : P.Pairwise (· < ·) := apListGen_pairwise hd
  have hPlen : P.length = k := apListGen_length k s d
  let PinT := P.filter (fun x => T.contains x)
  let PnotT := P.filter (fun x => !(T.contains x))
  have hsp : PinT.length + PnotT.length = k := by
    rw [← hPlen]; exact filter_length_split P (fun x => T.contains x)
  have hPinT_eq : PinT = T := by
    apply eq_of_pairwise_mem_iff (hPpw.filter _) hTpw
    intro x
    rw [List.mem_filter, List.contains_iff_mem]
    exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩
  have hnotT_len : PnotT.length = 1 := by rw [hPinT_eq, hTlen] at hsp; omega
  cases hnt : PnotT with
  | nil => rw [hnt] at hnotT_len; simp at hnotT_len
  | cons z rest =>
    cases rest with
    | cons _ _ => rw [hnt] at hnotT_len; simp at hnotT_len
    | nil =>
      have hz_mem : z ∈ PnotT := by rw [hnt]; exact List.mem_cons_self ..
      rw [List.mem_filter] at hz_mem
      rcases (mem_apListGen_iff k s d z).mp hz_mem.1 with ⟨m, hm, rfl⟩
      refine ⟨m, hm, fun t ht => ?_⟩
      constructor
      · intro htT heq
        subst heq
        have hc : T.contains (s + t * d) = true := List.contains_iff_mem.mpr htT
        rw [hc] at hz_mem; simp at hz_mem
      · intro hne
        by_cases htT : s + t * d ∈ T
        · exact htT
        · exfalso
          have hin : s + t * d ∈ PnotT :=
            List.mem_filter.mpr ⟨(mem_apListGen_iff k s d _).mpr ⟨t, ht, rfl⟩, by simp [htT]⟩
          rw [hnt, List.mem_singleton] at hin
          have hmul : t * d = m * d := by omega
          exact hne (Nat.eq_of_mul_eq_mul_right hd hmul)

/-- Exact step recovery from the first 3 elements of a `(k-1)`-subset of a `k`-AP (`k ≥ 4`):
    `min (t1 - t0) (t2 - t1) = d` and `s = t0 ∨ s + d = t0`! -/
private theorem sub_ap_step_and_start {k s d : Nat} (hk : 4 ≤ k) (hd : 0 < d)
    {t0 t1 t2 : Nat} {rest : List Nat}
    (hTpw : (t0 :: t1 :: t2 :: rest).Pairwise (· < ·))
    (hTlen : (t0 :: t1 :: t2 :: rest).length = k - 1)
    (hsub : ∀ y ∈ (t0 :: t1 :: t2 :: rest), y ∈ apListGen k s d) :
    min (t1 - t0) (t2 - t1) = d ∧ (s = t0 ∨ s + d = t0) := by
  rcases sub_ap_missing_idx (by omega) hd hTpw hTlen hsub with ⟨m, hm, hiff⟩
  -- For any index `j < 4`, `s + j*d` is in `T` iff `j ≠ m`.
  have hmem : ∀ j < 4, j ≠ m → s + j * d ∈ (t0 :: t1 :: t2 :: rest) :=
    fun j hj hne => (hiff j (by omega)).mpr hne
  have hlt01 : t0 < t1 := (List.pairwise_cons.mp hTpw).1 t1 (by simp)
  have hlt12 : t1 < t2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hTpw).2).1 t2 (by simp)
  have hall_ge_t0 : ∀ x ∈ (t0 :: t1 :: t2 :: rest), t0 ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp hTpw).1 x hx')
  have hall_ge_t1 : ∀ x ∈ (t0 :: t1 :: t2 :: rest), x ≠ t0 → t1 ≤ x := by
    intro x hx hne
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hTpw).2).1 x hx'')
  have hall_ge_t2 : ∀ x ∈ (t0 :: t1 :: t2 :: rest), x ≠ t0 → x ≠ t1 → t2 ≤ x := by
    intro x hx hne0 hne1
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact absurd rfl hne0
    · rcases List.mem_cons.mp hx' with rfl | hx''
      · exact absurd rfl hne1
      · rcases List.mem_cons.mp hx'' with rfl | hx'''
        · exact Nat.le_refl _
        · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hTpw).2).2).1 x hx''')
  -- Recover indices `i0 < i1 < i2` of `t0, t1, t2` in `apListGen k s d`!
  rcases (mem_apListGen_iff k s d t0).mp (hsub t0 (by simp)) with ⟨i0, hi0, ht0_eq⟩
  rcases (mem_apListGen_iff k s d t1).mp (hsub t1 (by simp)) with ⟨i1, hi1, ht1_eq⟩
  rcases (mem_apListGen_iff k s d t2).mp (hsub t2 (by simp)) with ⟨i2, hi2, ht2_eq⟩
  have hne_i0 : i0 ≠ m := (hiff i0 hi0).mp (ht0_eq ▸ List.mem_cons_self ..)
  have hne_i1 : i1 ≠ m := (hiff i1 hi1).mp (ht1_eq ▸ by simp)
  have hne_i2 : i2 ≠ m := (hiff i2 hi2).mp (ht2_eq ▸ by simp)
  have hi01 : i0 < i1 :=
    match Nat.lt_or_ge i0 i1 with
    | Or.inl h => h
    | Or.inr hle => by have := Nat.mul_le_mul_right d hle; omega
  have hi12 : i1 < i2 :=
    match Nat.lt_or_ge i1 i2 with
    | Or.inl h => h
    | Or.inr hle => by have := Nat.mul_le_mul_right d hle; omega
  -- Check cases `m = 0`, `m = 1`, `m = 2`, `m ≥ 3`!
  have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  rcases hcase with rfl | rfl | rfl | hm3
  · -- m = 0: elements 1, 2, 3 are in T, so i0=1, i1=2, i2=3!
    have h1 := hall_ge_t0 _ (hmem 1 (by omega) (by omega))
    have hi0_eq : i0 = 1 := by
      have : i0 * d ≤ 1 * d := by omega
      have hle : i0 ≤ 1 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h2 := hall_ge_t1 _ (hmem 2 (by omega) (by omega)) (by omega)
    have hi1_eq : i1 = 2 := by
      have : i1 * d ≤ 2 * d := by omega
      have hle : i1 ≤ 2 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h3 := hall_ge_t2 _ (hmem 3 (by omega) (by omega)) (by omega) (by omega)
    have hi2_eq : i2 = 3 := by
      have : i2 * d ≤ 3 * d := by omega
      have hle : i2 ≤ 3 := Nat.le_of_mul_le_mul_right this hd
      omega
    subst hi0_eq; subst hi1_eq; subst hi2_eq
    constructor <;> omega
  · -- m = 1: elements 0, 2, 3 are in T, so i0=0, i1=2, i2=3!
    have h0 := hall_ge_t0 _ (hmem 0 (by omega) (by omega))
    have hi0_eq : i0 = 0 := by
      have : i0 * d ≤ 0 * d := by omega
      have hle : i0 ≤ 0 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h2 := hall_ge_t1 _ (hmem 2 (by omega) (by omega)) (by omega)
    have hi1_eq : i1 = 2 := by
      have : i1 * d ≤ 2 * d := by omega
      have hle : i1 ≤ 2 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h3 := hall_ge_t2 _ (hmem 3 (by omega) (by omega)) (by omega) (by omega)
    have hi2_eq : i2 = 3 := by
      have : i2 * d ≤ 3 * d := by omega
      have hle : i2 ≤ 3 := Nat.le_of_mul_le_mul_right this hd
      omega
    subst hi0_eq; subst hi1_eq; subst hi2_eq
    constructor <;> omega
  · -- m = 2: elements 0, 1, 3 are in T, so i0=0, i1=1, i2=3!
    have h0 := hall_ge_t0 _ (hmem 0 (by omega) (by omega))
    have hi0_eq : i0 = 0 := by
      have : i0 * d ≤ 0 * d := by omega
      have hle : i0 ≤ 0 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h1 := hall_ge_t1 _ (hmem 1 (by omega) (by omega)) (by omega)
    have hi1_eq : i1 = 1 := by
      have : i1 * d ≤ 1 * d := by omega
      have hle : i1 ≤ 1 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h3 := hall_ge_t2 _ (hmem 3 (by omega) (by omega)) (by omega) (by omega)
    have hi2_eq : i2 = 3 := by
      have : i2 * d ≤ 3 * d := by omega
      have hle : i2 ≤ 3 := Nat.le_of_mul_le_mul_right this hd
      omega
    subst hi0_eq; subst hi1_eq; subst hi2_eq
    constructor <;> omega
  · -- m ≥ 3: elements 0, 1, 2 are in T, so i0=0, i1=1, i2=2!
    have h0 := hall_ge_t0 _ (hmem 0 (by omega) (by omega))
    have hi0_eq : i0 = 0 := by
      have : i0 * d ≤ 0 * d := by omega
      have hle : i0 ≤ 0 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h1 := hall_ge_t1 _ (hmem 1 (by omega) (by omega)) (by omega)
    have hi1_eq : i1 = 1 := by
      have : i1 * d ≤ 1 * d := by omega
      have hle : i1 ≤ 1 := Nat.le_of_mul_le_mul_right this hd
      omega
    have h2 := hall_ge_t2 _ (hmem 2 (by omega) (by omega)) (by omega) (by omega)
    have hi2_eq : i2 = 2 := by
      have : i2 * d ≤ 2 * d := by omega
      have hle : i2 ≤ 2 := Nat.le_of_mul_le_mul_right this hd
      omega
    subst hi0_eq; subst hi1_eq; subst hi2_eq
    constructor <;> omega

/-- **THE `(k+1)`-AP GLUING LEMMA (`two_kaps_sharing_k_sub_1`):**
    For `k ≥ 4`, if two distinct `k`-APs `apListGen k s1 d1` and `apListGen k s2 d2` share a
    `(k-1)`-element sorted set `T`, with `a ∈ P1 \ T`, `x ∈ P2 \ T`, and `a ≠ x`, then
    BOTH `P1` and `P2` lie inside a single `(k+1)`-AP `apListGen (k+1) s0 d` (`d = d1 = d2`)! -/
theorem two_kaps_sharing_k_sub_1 {k s1 d1 s2 d2 a x : Nat} (hk : 4 ≤ k)
    (hd1 : 0 < d1) (hd2 : 0 < d2) {T : List Nat}
    (hTpw : T.Pairwise (· < ·)) (hTlen : T.length = k - 1)
    (hsub1 : ∀ y ∈ T, y ∈ apListGen k s1 d1)
    (hsub2 : ∀ y ∈ T, y ∈ apListGen k s2 d2)
    (haP1 : a ∈ apListGen k s1 d1) (haT : a ∉ T)
    (hxP2 : x ∈ apListGen k s2 d2) (hxT : x ∉ T)
    (hne : a ≠ x) :
    ∃ s0 d0 : Nat, 0 < d0 ∧
      a ∈ apListGen (k + 1) s0 d0 ∧
      x ∈ apListGen (k + 1) s0 d0 ∧
      ∀ y ∈ T, y ∈ apListGen (k + 1) s0 d0 := by
  cases T with
  | nil => simp at hTlen; omega
  | cons t0 r1 =>
    cases r1 with
    | nil => simp at hTlen; omega
    | cons t1 r2 =>
      cases r2 with
      | nil => simp at hTlen; omega
      | cons t2 rest =>
        have h1 := sub_ap_step_and_start hk hd1 hTpw hTlen hsub1
        have h2 := sub_ap_step_and_start hk hd2 hTpw hTlen hsub2
        have hd_eq : d1 = d2 := by omega
        subst hd_eq
        rcases h1.2 with hs1 | hs1 <;> rcases h2.2 with hs2 | hs2
        · -- s1 = t0 = s2 ⇒ P1 = P2 ⇒ a = x, contradiction!
          exfalso
          have hs_eq : s1 = s2 := by omega
          subst hs_eq
          rcases sub_ap_missing_idx (by omega) hd1 hTpw hTlen hsub1 with ⟨m, hm, hiff⟩
          rcases (mem_apListGen_iff k s1 d1 a).mp haP1 with ⟨ia, hia, rfl⟩
          rcases (mem_apListGen_iff k s1 d1 x).mp hxP2 with ⟨ix, hix, rfl⟩
          have hia_eq : ia = m := by
            by_cases h : ia = m
            · exact h
            · exact absurd ((hiff ia hia).mpr h) haT
          have hix_eq : ix = m := by
            by_cases h : ix = m
            · exact h
            · exact absurd ((hiff ix hix).mpr h) hxT
          subst hia_eq; subst hix_eq; exact hne rfl
        · -- s1 = t0, s2 + d1 = t0 ⇒ P2 = apListGen k s2 d1 and P1 = apListGen k (s2 + d1) d1 ⊆ apListGen (k+1) s2 d1!
          refine ⟨s2, d1, hd1, ?_, ?_, ?_⟩
          · rcases (mem_apListGen_iff k s1 d1 a).mp haP1 with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s2 d1 _).mpr ⟨t + 1, by omega, by
              have : (t + 1) * d1 = t * d1 + d1 := by rw [Nat.add_mul, Nat.one_mul]
              omega⟩
          · rcases (mem_apListGen_iff k s2 d1 x).mp hxP2 with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s2 d1 _).mpr ⟨t, by omega, rfl⟩
          · intro y hy
            rcases (mem_apListGen_iff k s2 d1 y).mp (hsub2 y hy) with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s2 d1 _).mpr ⟨t, by omega, rfl⟩
        · -- s1 + d1 = t0, s2 = t0 ⇒ both ⊆ apListGen (k+1) s1 d1!
          refine ⟨s1, d1, hd1, ?_, ?_, ?_⟩
          · rcases (mem_apListGen_iff k s1 d1 a).mp haP1 with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s1 d1 _).mpr ⟨t, by omega, rfl⟩
          · rcases (mem_apListGen_iff k s2 d1 x).mp hxP2 with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s1 d1 _).mpr ⟨t + 1, by omega, by
              have : (t + 1) * d1 = t * d1 + d1 := by rw [Nat.add_mul, Nat.one_mul]
              omega⟩
          · intro y hy
            rcases (mem_apListGen_iff k s1 d1 y).mp (hsub1 y hy) with ⟨t, ht, rfl⟩
            exact (mem_apListGen_iff (k + 1) s1 d1 _).mpr ⟨t, by omega, rfl⟩
        · -- s1 + d1 = t0 = s2 + d1 ⇒ s1 = s2 ⇒ a = x, contradiction!
          exfalso
          have hs_eq : s1 = s2 := by omega
          subst hs_eq
          rcases sub_ap_missing_idx (by omega) hd1 hTpw hTlen hsub1 with ⟨m, hm, hiff⟩
          rcases (mem_apListGen_iff k s1 d1 a).mp haP1 with ⟨ia, hia, rfl⟩
          rcases (mem_apListGen_iff k s1 d1 x).mp hxP2 with ⟨ix, hix, rfl⟩
          have hia_eq : ia = m := by
            by_cases h : ia = m
            · exact h
            · exact absurd ((hiff ia hia).mpr h) haT
          have hix_eq : ix = m := by
            by_cases h : ix = m
            · exact h
            · exact absurd ((hiff ix hix).mpr h) hxT
          subst hia_eq; subst hix_eq; exact hne rfl

/-- 1-step extended pool combining `k`-APs and `(k+1)`-APs through pairs in `L`. -/
def candPool1 (k : Nat) (L : List Nat) : List Nat :=
  candElems k L ++ candElems (k + 1) L

/-- 2-step iterated candidate pool `candPool2 k S = candPool1 k (candPool1 k S)`. -/
def candPool2 (k : Nat) (S : List Nat) : List Nat :=
  candPool1 k (candPool1 k S)

theorem mem_candElems_self {k : Nat} {L : List Nat} {x : Nat} (hx : x ∈ L) :
    x ∈ candElems k L := by
  unfold candElems; exact List.mem_append.mpr (Or.inl hx)

theorem mem_candPool1_self {k : Nat} {L : List Nat} {x : Nat} (hx : x ∈ L) :
    x ∈ candPool1 k L := by
  unfold candPool1; exact List.mem_append.mpr (Or.inl (mem_candElems_self hx))

theorem mem_candPool1_of_candElems {k : Nat} {L : List Nat} {x : Nat} (hx : x ∈ candElems k L) :
    x ∈ candPool1 k L := by
  unfold candPool1; exact List.mem_append.mpr (Or.inl hx)

theorem mem_candPool1_of_candElems_succ {k : Nat} {L : List Nat} {x : Nat}
    (hx : x ∈ candElems (k + 1) L) :
    x ∈ candPool1 k L := by
  unfold candPool1; exact List.mem_append.mpr (Or.inr hx)

theorem mem_candPool2_of_candPool1 {k : Nat} {S : List Nat} {x : Nat} (hx : x ∈ candPool1 k S) :
    x ∈ candPool2 k S :=
  mem_candPool1_self hx

/-- Explicit length bound on `candPool1 k L`. -/
def L1Bound (k n : Nat) : Nat :=
  2 * n + 2 * n * n * (k + 1) * (k + 1) * (k + 1)

theorem candPool1_length_le (k : Nat) (L : List Nat) :
    (candPool1 k L).length ≤ L1Bound k L.length := by
  unfold candPool1 L1Bound
  rw [List.length_append]
  have h1 := candElems_length_le k L
  have h2 := candElems_length_le (k + 1) L
  have hk3 : k * k * k ≤ (k + 1) * (k + 1) * (k + 1) := by
    have hle : k ≤ k + 1 := Nat.le_succ k
    exact Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
  have hmul : L.length * L.length * k * k * k ≤ L.length * L.length * (k + 1) * (k + 1) * (k + 1) := by
    have a1 : L.length * L.length * k * k * k = (L.length * L.length) * (k * k * k) := by ac_rfl
    have a2 : L.length * L.length * (k + 1) * (k + 1) * (k + 1) =
        (L.length * L.length) * ((k + 1) * (k + 1) * (k + 1)) := by ac_rfl
    rw [a1, a2]; exact Nat.mul_le_mul_left _ hk3
  have ha : 2 * L.length * L.length * (k + 1) * (k + 1) * (k + 1) =
      L.length * L.length * (k + 1) * (k + 1) * (k + 1) +
      L.length * L.length * (k + 1) * (k + 1) * (k + 1) := by
    have : 2 * L.length = L.length + L.length := by omega
    rw [this]
    simp only [Nat.add_mul]
  omega

theorem L1Bound_mono (k : Nat) {a b : Nat} (hab : a ≤ b) : L1Bound k a ≤ L1Bound k b := by
  unfold L1Bound
  have hsq : a * a ≤ b * b := Nat.mul_le_mul hab hab
  have h1 : 2 * a * a * (k + 1) * (k + 1) * (k + 1) ≤ 2 * b * b * (k + 1) * (k + 1) * (k + 1) := by
    have e1 : 2 * a * a * (k + 1) * (k + 1) * (k + 1) = (a * a) * (2 * (k + 1) * (k + 1) * (k + 1)) := by ac_rfl
    have e2 : 2 * b * b * (k + 1) * (k + 1) * (k + 1) = (b * b) * (2 * (k + 1) * (k + 1) * (k + 1)) := by ac_rfl
    rw [e1, e2]; exact Nat.mul_le_mul_right _ hsq
  omega

/-- Universal `N`-independent row-degree bound `M_crit k` for ALL residual blocks at `r = k - 1`. -/
def L2Bound (k : Nat) : Nat := L1Bound k (L1Bound k (k - 1))

def M_crit (k : Nat) : Nat := (L2Bound k + 1) ^ (k - 1)

theorem M_crit_pos (k : Nat) : 1 ≤ M_crit k := Nat.pow_pos (by omega)

theorem candPool2_length_le {k : Nat} {S : List Nat} (hSlen : S.length ≤ k - 1) :
    (candPool2 k S).length ≤ L2Bound k := by
  unfold candPool2 L2Bound
  have h1 : (candPool1 k S).length ≤ L1Bound k (k - 1) :=
    Nat.le_trans (candPool1_length_le k S) (L1Bound_mono k hSlen)
  exact Nat.le_trans (candPool1_length_le k (candPool1 k S)) (L1Bound_mono k h1)

/-! ## Section 2. Exact Decidable Extraction of a `k`-AP Containing a Non-Isolated Element -/

/-- Constructive extraction: if `walshPerturbCoeff k p q S T ≠ 0` and `y ∈ T \ S`,
    then `y` belongs to a `k`-AP `apListGen k a d ⊆ unionSorted S T`. -/
theorem exists_kap_of_walsh_ne_zero {k : Nat} (hk : 2 ≤ k) {p q : Int} {S T : List Nat}
    (hSpw : S.Pairwise (· < ·)) (hTpw : T.Pairwise (· < ·))
    (hne : walshPerturbCoeff k p q S T ≠ 0)
    {y : Nat} (hyT : y ∈ T) (hyS : y ∉ S) :
    ∃ a d : Nat, 0 < d ∧ (∀ t < k, a + t * d ∈ unionSorted S T) ∧ y ∈ apListGen k a d := by
  let U := unionSorted S T
  let okPair (a b : Nat) : Bool :=
    (a < b) && hasAPFrom k a (b - a) U && (List.range k).any (fun t => a + t * (b - a) == y)
  by_cases hany : U.any (fun a => U.any (fun b => okPair a b)) = true
  · rw [List.any_eq_true] at hany; rcases hany with ⟨a, _, hb⟩
    rw [List.any_eq_true] at hb; rcases hb with ⟨b, _, hok⟩
    simp only [okPair, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hab, hap⟩, ht⟩
    rw [List.any_eq_true] at ht; rcases ht with ⟨t0, ht0, heq0⟩
    rw [List.mem_range] at ht0; rw [beq_iff_eq] at heq0
    refine ⟨a, b - a, by omega, ?_, (mem_apListGen_iff k a (b - a) y).mpr ⟨t0, ht0, heq0⟩⟩
    intro t ht'
    unfold hasAPFrom at hap; rw [List.all_eq_true] at hap
    exact List.contains_iff_mem.mp (hap t (List.mem_range.mpr ht'))
  · exfalso
    have hiso : ∀ a d : Nat, 0 < d → (∀ t < k, a + t * d ∈ U) → ∀ t < k, a + t * d ≠ y := by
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
    exact hne (walshPerturbCoeff_eq_zero_of_isolated_right hk p q hSpw hTpw hyT hyS hiso)

/-- Helper: if `P = apListGen k s d` (`d > 0`) lies inside `unionSorted A B` with `B.Pairwise (· < ·)`
    and `B.length ≤ k - 1`, then EITHER `P` contains two distinct elements of `A` (so `P ⊆ candElems k A`),
    OR `B.length = k - 1` and `P` contains ALL of `B` plus a unique element `a ∈ A \ B`! -/
theorem kap_in_union_dichotomy {k s d : Nat} (hk : 1 ≤ k) (hd : 0 < d) {A B : List Nat}
    (hBpw : B.Pairwise (· < ·)) (hBlen : B.length ≤ k - 1)
    (hap : ∀ t < k, s + t * d ∈ unionSorted A B) :
    (∀ t < k, s + t * d ∈ candElems k A) ∨
    (B.length = k - 1 ∧ (∀ y ∈ B, y ∈ apListGen k s d) ∧
      ∃ a ∈ A, a ∉ B ∧ a ∈ apListGen k s d) := by
  let P := apListGen k s d
  have hPpw : P.Pairwise (· < ·) := apListGen_pairwise hd
  have hPlen : P.length = k := apListGen_length k s d
  let PA := P.filter (fun x => A.contains x)
  let PnotA := P.filter (fun x => !(A.contains x))
  have hsp : PA.length + PnotA.length = k := by
    rw [← hPlen]; exact filter_length_split P (fun x => A.contains x)
  have hPnotA_pw : PnotA.Pairwise (· < ·) := hPpw.filter _
  have hPnotA_subB : ∀ x ∈ PnotA, x ∈ B := by
    intro x hx
    rw [List.mem_filter] at hx
    rcases (mem_apListGen_iff k s d x).mp hx.1 with ⟨t, ht, rfl⟩
    have hm := (mem_unionSorted_iff A B _).mp (hap t ht)
    rcases hm with hA | hB
    · have hc : A.contains (s + t * d) = true := List.contains_iff_mem.mpr hA
      rw [hc] at hx; simp at hx
    · exact hB
  have hPnotA_sl : PnotA.Sublist B :=
    (pairwise_sublist_iff_subset hPnotA_pw hBpw).mpr hPnotA_subB
  have hPnotA_le : PnotA.length ≤ k - 1 := Nat.le_trans hPnotA_sl.length_le hBlen
  by_cases hge2 : 2 ≤ PA.length
  · left
    have hPA_pw : PA.Pairwise (· < ·) := hPpw.filter _
    cases hpa : PA with
    | nil => rw [hpa] at hge2; simp at hge2
    | cons a rest =>
      cases rest with
      | nil => rw [hpa] at hge2; simp at hge2
      | cons b _ =>
        rw [hpa, List.pairwise_cons] at hPA_pw
        have hab : a < b := hPA_pw.1 b (List.mem_cons_self ..)
        have ha : a ∈ PA := by rw [hpa]; exact List.mem_cons_self ..
        have hb : b ∈ PA := by rw [hpa]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
        rw [List.mem_filter, List.contains_iff_mem] at ha hb
        exact ap_subset_candElems_of_two_mem hd hab ha.2 hb.2 ha.1 hb.1
  · right
    -- `PA.length ≤ 1` and `PnotA.length ≤ k - 1` and `PA.length + PnotA.length = k`
    -- ⇒ `PA.length = 1` and `PnotA.length = k - 1 = B.length` ⇒ `PnotA = B`!
    have hPA1 : PA.length = 1 := by omega
    have hPnotA_eq_len : PnotA.length = k - 1 := by omega
    have hB_eq_len : B.length = k - 1 := by have := hPnotA_sl.length_le; omega
    have hPnotA_eq_B : PnotA = B := hPnotA_sl.eq_of_length (by omega)
    have hB_in_P : ∀ y ∈ B, y ∈ P := by
      intro y hy; rw [← hPnotA_eq_B, List.mem_filter] at hy; exact hy.1
    cases hpa : PA with
    | nil => rw [hpa] at hPA1; simp at hPA1
    | cons a rest =>
      cases rest with
      | cons _ _ => rw [hpa] at hPA1; simp at hPA1
      | nil =>
        have ha : a ∈ PA := by rw [hpa]; exact List.mem_cons_self ..
        rw [List.mem_filter, List.contains_iff_mem] at ha
        have ha_notB : a ∉ B := by
          intro haB
          rw [← hPnotA_eq_B, List.mem_filter] at haB
          have hc : A.contains a = true := List.contains_iff_mem.mpr ha.2
          rw [hc] at haB; simp at haB
        exact ⟨hB_eq_len, hB_in_P, a, ha.2, ha_notB, ha.1⟩

/-! ## Section 3. Critical-Diagonal `Q_1` Definitions, `orderedC2r`, and Exact Cancellation -/

/-- Boolean test: `a ∉ T` and `unionSorted [a] T` contains a `k`-AP. -/
def isKAPComp (k a : Nat) (T : List Nat) : Bool :=
  !(T.contains a) && hasKAP k (unionSorted [a] T)

/-- Number of vertices `a < N` completing BOTH `T1` and `T2` into `k`-APs. -/
def compCountPair (k N : Nat) (T1 T2 : List Nat) : Nat :=
  ((List.range N).filter (fun a => isKAPComp k a T1 && isKAPComp k a T2)).length

/-- Sum of `Int`-valued function over a list of lists, cast cleanly from `Nat`. -/
def sumNatList {α : Type} (L : List α) (f : α → Nat) : Nat :=
  L.foldr (fun x acc => f x + acc) 0

@[simp] theorem sumNatList_nil {α : Type} (f : α → Nat) : sumNatList [] f = 0 := rfl

@[simp] theorem sumNatList_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNatList (x :: xs) f = f x + sumNatList xs f := rfl

theorem sumNatList_cast {α : Type} (L : List α) (f : α → Nat) :
    (sumNatList L f : Int) = sumList L (fun x => (f x : Int)) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumNatList_cons, sumList_cons, Int.natCast_add, ih]

theorem sumNatList_le {α : Type} {L : List α} {f : α → Nat} {B : Nat}
    (h : ∀ x ∈ L, f x ≤ B) : sumNatList L f ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [sumNatList_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

/-- Top-level `2r`-set ordered partition completion count (`r = k - 1`):
    sums `compCountPair k N T1 (diffSorted U T1)` over all `r`-element sublists `T1` of `U`. -/
def orderedC2r (k r N : Nat) (U : List Nat) : Nat :=
  sumNatList ((powerList U).filter (fun T1 => T1.length == r))
    (fun T1 => compCountPair k N T1 (diffSorted U T1))

/-- Cross-partition completion count (excluding the two trivial partitions `T1` and `T2` of `T1 ∪ T2`). -/
def crossC2r (k r N : Nat) (T1 T2 : List Nat) : Nat :=
  sumNatList (((powerList (unionSorted T1 T2)).filter (fun X => X.length == r)).filter
      (fun X => !(X == T1) && !(X == T2)))
    (fun X => compCountPair k N X (diffSorted (unionSorted T1 T2) X))

/-- Universal critical-diagonal moment function at `r = k - 1`:
    `muCrit k N q U = 4 * q * muTrunc (k-1) k 1 q U + 1_{|U|=2(k-1) ∧ ¬hasKAP k U} * 4 * orderedC2r`. -/
def muCrit (k N : Nat) (q : Int) (U : List Nat) : Int :=
  4 * q * muTrunc (k - 1) k 1 q U +
  if U.length == 2 * (k - 1) && !(hasKAP k U) then
    4 * (orderedC2r k (k - 1) N U : Int)
  else 0

/-- Pure top-level lift term `liftTerm k N U`. -/
def liftTerm (k N : Nat) (U : List Nat) : Int :=
  if U.length == 2 * (k - 1) && !(hasKAP k U) then
    4 * (orderedC2r k (k - 1) N U : Int)
  else 0

private theorem nodup_map_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {L : List α} (hnd : L.Nodup) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

/-- Key lemma: `powerList L` is `Nodup` whenever `L` is strictly increasing. -/
theorem powerList_nodup {L : List Nat} (hL : L.Pairwise (· < ·)) : (powerList L).Nodup := by
  induction L with
  | nil => simp [powerList]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hL
    have hnd := ih hL.2
    simp only [powerList, List.nodup_append]
    refine ⟨hnd, ?_, ?_⟩
    · exact nodup_map_inj (fun a b h => by injection h) hnd
    · intro A hA B hB hEq
      rcases List.mem_map.mp hB with ⟨B', _, rfl⟩
      subst hEq
      have hsub := (mem_powerList_iff.mp hA)
      have hx_in_xs : x ∈ xs := hsub.subset (List.mem_cons_self ..)
      exact Nat.lt_irrefl x (hL.1 x hx_in_xs)

/-- Helper: `sublist_of_mem_powerList` + exact splitting of `sumNatList` on two distinct elements. -/
private theorem sumNatList_extract_two {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a b : α} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) (f : α → Nat) :
    sumNatList L f = f a + f b + sumNatList (L.filter (fun x => !(x == a) && !(x == b))) f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumNatList_cons, List.filter_cons]
    by_cases hxa : x = a
    · subst hxa
      have hxb : x ≠ b := hab
      have hb' : b ∈ xs := by
        rcases List.mem_cons.mp hb with rfl | h
        · exact absurd rfl hxb
        · exact h
      have hcond : (!(x == x) && !(x == b)) = false := by simp
      simp only [hcond, Bool.false_eq_true, ite_false]
      -- Extract `b` from `xs`!
      have h1 : ∀ M : List α, M.Nodup → x ∉ M → b ∈ M →
          sumNatList M f = f b + sumNatList (M.filter (fun y => !(y == x) && !(y == b))) f := by
        intro M hMnd hxM hbM
        induction M with
        | nil => cases hbM
        | cons y ys ihM =>
          rw [List.nodup_cons] at hMnd
          have hyx : y ≠ x := fun h => hxM (h ▸ List.mem_cons_self ..)
          have hxys : x ∉ ys := fun h => hxM (List.mem_cons_of_mem y h)
          simp only [sumNatList_cons, List.filter_cons]
          by_cases hyb : y = b
          · subst hyb
            have hc : (!(y == x) && !(y == y)) = false := by simp
            simp only [hc, Bool.false_eq_true, ite_false]
            have hfilt : ys.filter (fun z => !(z == x) && !(z == y)) = ys := by
              apply List.filter_eq_self.mpr
              intro z hz
              have hzx : z ≠ x := fun h => hxys (h ▸ hz)
              have hzy : z ≠ y := fun h => hMnd.1 (h ▸ hz)
              simp [beq_false_of_ne hzx, beq_false_of_ne hzy]
            rw [hfilt]
          · have hc : (!(y == x) && !(y == b)) = true := by
              simp [beq_false_of_ne hyx, beq_false_of_ne hyb]
            simp only [hc, ite_true, sumNatList_cons]
            have hb_ys : b ∈ ys := by
              rcases List.mem_cons.mp hbM with rfl | h
              · exact absurd rfl hyb
              · exact h
            have hrec := ihM hMnd.2 hxys hb_ys
            omega
      have hrest := h1 xs hnd.2 hnd.1 hb'
      omega
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hxa
          · exact h
        have hcond : (!(x == a) && !(x == x)) = false := by simp
        simp only [hcond, Bool.false_eq_true, ite_false]
        have h1 : ∀ M : List α, M.Nodup → x ∉ M → a ∈ M →
            sumNatList M f = f a + sumNatList (M.filter (fun y => !(y == a) && !(y == x))) f := by
          intro M hMnd hxM haM
          induction M with
          | nil => cases haM
          | cons y ys ihM =>
            rw [List.nodup_cons] at hMnd
            have hyx : y ≠ x := fun h => hxM (h ▸ List.mem_cons_self ..)
            have hxys : x ∉ ys := fun h => hxM (List.mem_cons_of_mem y h)
            simp only [sumNatList_cons, List.filter_cons]
            by_cases hya : y = a
            · subst hya
              have hc : (!(y == y) && !(y == x)) = false := by simp
              simp only [hc, Bool.false_eq_true, ite_false]
              have hfilt : ys.filter (fun z => !(z == y) && !(z == x)) = ys := by
                apply List.filter_eq_self.mpr
                intro z hz
                have hzx : z ≠ x := fun h => hxys (h ▸ hz)
                have hzy : z ≠ y := fun h => hMnd.1 (h ▸ hz)
                simp [beq_false_of_ne hzx, beq_false_of_ne hzy]
              rw [hfilt]
            · have hc : (!(y == a) && !(y == x)) = true := by
                simp [beq_false_of_ne hya, beq_false_of_ne hyx]
              simp only [hc, ite_true, sumNatList_cons]
              have ha_ys : a ∈ ys := by
                rcases List.mem_cons.mp haM with rfl | h
                · exact absurd rfl hya
                · exact h
              have hrec := ihM hMnd.2 hxys ha_ys
              omega
        have hrest := h1 xs hnd.2 hnd.1 ha'
        omega
      · have hcond : (!(x == a) && !(x == b)) = true := by
          simp [beq_false_of_ne hxa, beq_false_of_ne hxb]
        simp only [hcond, ite_true, sumNatList_cons]
        have ha' : a ∈ xs := by
          rcases List.mem_cons.mp ha with rfl | h
          · exact absurd rfl hxa
          · exact h
        have hb' : b ∈ xs := by
          rcases List.mem_cons.mp hb with rfl | h
          · exact absurd rfl hxb
          · exact h
        have hrec := ih hnd.2 ha' hb'
        omega

/-- Helper: `compCountPair` is symmetric in `T1, T2`. -/
theorem compCountPair_symm (k N : Nat) (T1 T2 : List Nat) :
    compCountPair k N T1 T2 = compCountPair k N T2 T1 := by
  unfold compCountPair
  congr 1
  apply List.filter_congr
  intro a _
  exact Bool.and_comm _ _

/-- Exact splitting of `orderedC2r k r N (unionSorted T1 T2)` for disjoint `r`-sets `T1, T2` (`r ≥ 1`):
    `orderedC2r = 2 * compCountPair T1 T2 + crossC2r T1 T2`! -/
theorem orderedC2r_split {k r N : Nat} (hr : 1 ≤ r) {T1 T2 : List Nat}
    (h1pw : T1.Pairwise (· < ·)) (h2pw : T2.Pairwise (· < ·))
    (h1len : T1.length = r) (h2len : T2.length = r)
    (hdisj : ∀ x, x ∈ T1 → x ∉ T2) :
    orderedC2r k r N (unionSorted T1 T2) =
      2 * compCountPair k N T1 T2 + crossC2r k r N T1 T2 := by
  let U := unionSorted T1 T2
  have hUpw : U.Pairwise (· < ·) := unionSorted_pairwise h1pw h2pw
  have hnd : ((powerList U).filter (fun X => X.length == r)).Nodup :=
    (powerList_nodup hUpw).filter _
  have hT1_mem : T1 ∈ (powerList U).filter (fun X => X.length == r) := by
    rw [List.mem_filter, mem_powerList_iff]
    refine ⟨(pairwise_sublist_iff_subset h1pw hUpw).mpr (fun x hx => (mem_unionSorted_iff T1 T2 x).mpr (Or.inl hx)), ?_⟩
    simp [h1len]
  have hT2_mem : T2 ∈ (powerList U).filter (fun X => X.length == r) := by
    rw [List.mem_filter, mem_powerList_iff]
    refine ⟨(pairwise_sublist_iff_subset h2pw hUpw).mpr (fun x hx => (mem_unionSorted_iff T1 T2 x).mpr (Or.inr hx)), ?_⟩
    simp [h2len]
  have hne : T1 ≠ T2 := by
    intro hEq; subst hEq
    cases T1 with
    | nil => simp at h1len; omega
    | cons x _ => exact hdisj x (List.mem_cons_self ..) (List.mem_cons_self ..)
  have hdiff1 : diffSorted U T1 = T2 := by
    apply eq_of_pairwise_mem_iff (diffSorted_pairwise hUpw h1pw) h2pw
    intro x
    rw [mem_diffSorted_iff hUpw h1pw, mem_unionSorted_iff]
    constructor
    · rintro ⟨h1 | h2, hn1⟩
      · exact absurd h1 hn1
      · exact h2
    · intro h2; exact ⟨Or.inr h2, fun h1 => hdisj x h1 h2⟩
  have hdiff2 : diffSorted U T2 = T1 := by
    apply eq_of_pairwise_mem_iff (diffSorted_pairwise hUpw h2pw) h1pw
    intro x
    rw [mem_diffSorted_iff hUpw h2pw, mem_unionSorted_iff]
    constructor
    · rintro ⟨h1 | h2, hn2⟩
      · exact h1
      · exact absurd h2 hn2
    · intro h1; exact ⟨Or.inl h1, fun h2 => hdisj x h1 h2⟩
  unfold orderedC2r crossC2r
  rw [sumNatList_extract_two hnd hT1_mem hT2_mem hne]
  dsimp only [U] at hdiff1 hdiff2 ⊢
  rw [hdiff1, hdiff2, compCountPair_symm k N T2 T1]
  have h2 : compCountPair k N T1 T2 + compCountPair k N T1 T2 = 2 * compCountPair k N T1 T2 := by omega
  rw [h2]
  congr 1
  congr 1
  apply List.filter_congr
  intro x _
  have hb : ∀ (A B : List Nat), (@BEq.beq (List Nat) instBEqOfDecidableEq A B) = (A == B) := by
    intro A B; by_cases h : A = B
    · subst h
      have h1 : (@BEq.beq (List Nat) instBEqOfDecidableEq A A) = true := by simp [BEq.beq]
      have h2' : (A == A) = true := beq_self_eq_true A
      rw [h1, h2']
    · have h1 : (@BEq.beq (List Nat) instBEqOfDecidableEq A B) = false := by simp [BEq.beq, h]
      have h2' : (A == B) = false := beq_false_of_ne h
      rw [h1, h2']
  rw [hb x T1, hb x T2]

/-- Exact value of `walshPerturbCoeff k 1 q [a] T` when `|T| = k - 1`:
    equals `1` if `isKAPComp k a T = true`, and `0` otherwise! -/
theorem walshPerturbCoeff_singleton_r {k : Nat} (hk : 2 ≤ k) (q : Int) {a : Nat} {T : List Nat}
    (hTpw : T.Pairwise (· < ·)) (hTlen : T.length = k - 1) :
    walshPerturbCoeff k 1 q [a] T = if isKAPComp k a T then 1 else 0 := by
  unfold walshPerturbCoeff
  have hpow : powerList [a] = [[], [a]] := rfl
  rw [hpow, sumList_cons, sumList_cons, sumList_nil, Int.add_zero]
  -- First sum (`I = []`): every `J ⊆ T` has `|J| ≤ k - 1 < k`, so `hasKAP k J = false`!
  have hI0 : sumList (powerList T) (fun J =>
      if hasKAP k (unionSorted ([] : List Nat) J) then
        (-1 : Int) ^ (([a].length - ([] : List Nat).length) + (T.length - J.length)) *
        (1 : Int) ^ ([a].length + T.length - (interSorted ([] : List Nat) J).length) *
        (1 + q) ^ (interSorted ([] : List Nat) J).length
      else 0) = 0 := by
    apply sumList_eq_zero; intro J hJ
    have hJsl := mem_powerList_iff.mp hJ
    have hJpw : J.Pairwise (· < ·) := hTpw.sublist hJsl
    have hJlt : J.length < k := by have := hJsl.length_le; omega
    have hno : hasKAP k (unionSorted [] J) = false := by
      simpa [unionSorted] using hasKAP_false_of_length_lt hJpw hJlt
    simp [hno]
  rw [hI0, Int.zero_add]
  -- Second sum (`I = [a]`): only `J = T` can have `|unionSorted [a] J| ≥ k` (and ONLY when `a ∉ T`)!
  by_cases haT : T.contains a = true
  · -- `a ∈ T` ⇒ `|unionSorted [a] J| ≤ |T| = k - 1 < k` for ALL `J ⊆ T`!
    have hcomp_f : isKAPComp k a T = false := by unfold isKAPComp; rw [haT]; rfl
    rw [hcomp_f]; simp only [Bool.false_eq_true, ite_false]
    apply sumList_eq_zero; intro J hJ
    have hJsl := mem_powerList_iff.mp hJ
    have hJpw : J.Pairwise (· < ·) := hTpw.sublist hJsl
    have hU_sub : (unionSorted [a] J).Sublist T := by
      apply (pairwise_sublist_iff_subset (unionSorted_pairwise (List.pairwise_singleton _ _) hJpw) hTpw).mpr
      intro x hx
      rw [mem_unionSorted_iff] at hx
      rcases hx with hx1 | hx2
      · rw [List.mem_singleton] at hx1; subst hx1; exact List.contains_iff_mem.mp haT
      · exact hJsl.subset hx2
    have hUlt : (unionSorted [a] J).length < k := by have := hU_sub.length_le; omega
    have hno : hasKAP k (unionSorted [a] J) = false :=
      hasKAP_false_of_length_lt (unionSorted_pairwise (List.pairwise_singleton _ _) hJpw) hUlt
    simp [hno]
  · -- `a ∉ T` ⇒ only `J = T` has `|unionSorted [a] J| = k`, all proper `J ⊂ T` have `< k`!
    have ha_not : a ∉ T := fun h => haT (List.contains_iff_mem.mpr h)
    have hT_in_p : T ∈ powerList T := mem_powerList_iff.mpr (List.Sublist.refl T)
    have hcongr : ∀ J ∈ powerList T,
        (if hasKAP k (unionSorted [a] J) then
          (-1 : Int) ^ (([a].length - [a].length) + (T.length - J.length)) *
          (1 : Int) ^ ([a].length + T.length - (interSorted [a] J).length) *
          (1 + q) ^ (interSorted [a] J).length
        else 0) =
        if J = T then (if hasKAP k (unionSorted [a] T) then 1 else 0) else 0 := by
      intro J hJ
      have hJsl := mem_powerList_iff.mp hJ
      have hJpw : J.Pairwise (· < ·) := hTpw.sublist hJsl
      by_cases hJT : J = T
      · subst hJT
        have hint : interSorted [a] J = [] := by
          apply eq_of_pairwise_mem_iff (interSorted_pairwise (List.pairwise_singleton _ _) hJpw) List.Pairwise.nil
          intro x
          rw [mem_interSorted_iff (List.pairwise_singleton _ _) hJpw]
          simp only [List.mem_singleton, List.not_mem_nil, iff_false, not_and]
          rintro rfl; exact ha_not
        rw [hint]
        simp [Int.one_pow]
      · have hlt : J.length < T.length := by
          have hle := hJsl.length_le
          by_cases heq : J.length = T.length
          · exact absurd (hJsl.eq_of_length heq) hJT
          · omega
        have hdisj : ∀ x, x ∈ ([a] : List Nat) → x ∉ J := by
          intro x hx hJmem
          rw [List.mem_singleton] at hx; subst hx
          exact ha_not (hJsl.subset hJmem)
        have hUlen := unionSorted_length_disjoint (List.pairwise_singleton _ _) hJpw hdisj
        have hUlt : (unionSorted [a] J).length < k := by simp at hUlen; omega
        have hno : hasKAP k (unionSorted [a] J) = false :=
          hasKAP_false_of_length_lt (unionSorted_pairwise (List.pairwise_singleton _ _) hJpw) hUlt
        simp [hJT, hno]
    rw [sumList_congr hcongr, sumList_single_of_nodup (powerList_nodup hTpw) hT_in_p]
    have hc : T.contains a = false := by cases h : T.contains a <;> simp_all
    unfold isKAPComp; rw [hc]; rfl

/-! ## Section 4. The Three Universal `N`-Independent Row-Degree & Coefficient Bounds -/

/-- **CASE 1 (NON-`(1, r)` / `(r, 1)` `deltaTrunc` RESIDUALS):**
    For `k ≥ 4`, `r = k - 1`, and ANY `S, T ∈ subsetsLe N r` with `walshPerturbCoeff k 1 q S T ≠ 0`
    and `¬ (S.length = 1 ∧ T.length = r)` and `¬ (S.length = r ∧ T.length = 1)`,
    we have `T ∈ tuplesLe (candPool2 k S) r`! -/
theorem non1r_walsh_mem_tuplesLe {k N : Nat} (hk : 4 ≤ k) (q : Int)
    {S T : List Nat} (hS : S ∈ subsetsLe N (k - 1)) (hT : T ∈ subsetsLe N (k - 1))
    (hne : walshPerturbCoeff k 1 q S T ≠ 0)
    (hnot1r : ¬ (S.length = 1 ∧ T.length = k - 1)) :
    T ∈ tuplesLe (candPool2 k S) (k - 1) := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hTspec := mem_subsetsLe_iff.mp hT
  apply mem_tuplesLe_of_subset hTspec.1
  intro y hyT
  by_cases hyS : y ∈ S
  · exact mem_candPool2_of_candPool1 (mem_candPool1_self hyS)
  · rcases exists_kap_of_walsh_ne_zero (by omega) hSspec.2.1 hTspec.2.1 hne hyT hyS with
      ⟨s1, d1, hd1, hap1, hyP1⟩
    rcases kap_in_union_dichotomy (by omega) hd1 hTspec.2.1 hTspec.1 hap1 with hcand | ⟨hTlen, hT_in_P1, a, haS, haT, haP1⟩
    · rcases (mem_apListGen_iff k s1 d1 y).mp hyP1 with ⟨t, ht, rfl⟩
      exact mem_candPool2_of_candPool1 (mem_candPool1_of_candElems (hcand t ht))
    · -- `T.length = k - 1`, `P1 = {a} ∪ T` (`a ∈ S \ T`). Since `¬ (|S| = 1 ∧ |T| = k - 1)`, `|S| ≥ 2`!
      have hS_ge2 : 2 ≤ S.length := by
        cases hSe : S with
        | nil => rw [hSe] at haS; cases haS
        | cons u rest =>
          cases rest with
          | nil => exact absurd ⟨by rw [hSe]; rfl, hTlen⟩ hnot1r
          | cons _ _ => simp
      -- Pick `x ∈ S` with `x ≠ a`!
      have hex_x : ∃ x ∈ S, x ≠ a := by
        cases hSe : S with
        | nil => rw [hSe] at hS_ge2; simp at hS_ge2
        | cons u rest =>
          cases rest with
          | nil => rw [hSe] at hS_ge2; simp at hS_ge2
          | cons v rest' =>
            have hpw := hSspec.2.1; rw [hSe, List.pairwise_cons] at hpw
            have huv : u < v := hpw.1 v (List.mem_cons_self ..)
            by_cases hua : u = a
            · exact ⟨v, by simp, by omega⟩
            · exact ⟨u, by simp, hua⟩
      rcases hex_x with ⟨x, hxS, hxa⟩
      -- Could `x ∈ T`? If `x ∈ T`, then `a, x ∈ S` are BOTH in `P1` ⇒ `y ∈ candElems k S`!
      by_cases hxT : x ∈ T
      · have hxP1 : x ∈ apListGen k s1 d1 := hT_in_P1 x hxT
        rcases (mem_apListGen_iff k s1 d1 y).mp hyP1 with ⟨t, ht, rfl⟩
        exact mem_candPool2_of_candPool1
          (mem_candPool1_of_candElems (ap_subset_candElems_of_two_ne hd1 hxa.symm haS hxS haP1 hxP1 t ht))
      · -- `x ∈ S \ T`! By symmetry, `x` lies in a `k`-AP `P2 ⊆ unionSorted T S = unionSorted S T`!
        have hne_sym : walshPerturbCoeff k 1 q T S ≠ 0 := by
          rw [walshPerturbCoeff_symm]; exact hne
        rcases exists_kap_of_walsh_ne_zero (by omega) hTspec.2.1 hSspec.2.1 hne_sym hxS hxT with
          ⟨s2, d2, hd2, hap2', hxP2⟩
        have hap2 : ∀ t < k, s2 + t * d2 ∈ unionSorted S T := by
          intro t ht; rw [unionSorted_comm]; exact hap2' t ht
        rcases kap_in_union_dichotomy (by omega) hd2 hTspec.2.1 hTspec.1 hap2 with hcand2 | ⟨_, hT_in_P2, x', hx'S, hx'T, hx'P2⟩
        · -- `P2 ⊆ candElems k S`. Since `|P2| = k` and `|S| ≤ k - 1`, `P2` hits `T` in some `v ∈ T \ S`!
          let P2 := apListGen k s2 d2
          have hP2_notS_pos : 1 ≤ (P2.filter (fun z => !(S.contains z))).length := by
            have hsp := filter_length_split P2 (fun z => S.contains z)
            have hPl : P2.length = k := apListGen_length k s2 d2
            have hsubS : (P2.filter (fun z => S.contains z)).Sublist S :=
              (pairwise_sublist_iff_subset ((apListGen_pairwise hd2).filter _) hSspec.2.1).mpr
                (fun z hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2)
            have hleS : (P2.filter (fun z => S.contains z)).length ≤ k - 1 :=
              Nat.le_trans hsubS.length_le hSspec.1
            omega
          cases hf : P2.filter (fun z => !(S.contains z)) with
          | nil => rw [hf] at hP2_notS_pos; simp at hP2_notS_pos
          | cons v _ =>
            have hv_in : v ∈ P2.filter (fun z => !(S.contains z)) := by rw [hf]; exact List.mem_cons_self ..
            rw [List.mem_filter] at hv_in
            rcases (mem_apListGen_iff k s2 d2 v).mp hv_in.1 with ⟨tv, htv, rfl⟩
            have hv_cand : s2 + tv * d2 ∈ candPool1 k S :=
              mem_candPool1_of_candElems (hcand2 tv htv)
            have hv_notS : s2 + tv * d2 ∉ S := by
              intro h; have hc := List.contains_iff_mem.mpr h; rw [hc] at hv_in; simp at hv_in
            have hvT : s2 + tv * d2 ∈ T := by
              rcases (mem_unionSorted_iff S T _).mp (hap2 tv htv) with hS' | hT'
              · exact absurd hS' hv_notS
              · exact hT'
            have hva_ne : a ≠ s2 + tv * d2 := fun heq => hv_notS (heq ▸ haS)
            have ha_pool : a ∈ candPool1 k S := mem_candPool1_self haS
            rcases (mem_apListGen_iff k s1 d1 y).mp hyP1 with ⟨ty, hty, rfl⟩
            exact mem_candPool1_of_candElems
              (ap_subset_candElems_of_two_ne hd1 hva_ne ha_pool hv_cand haP1 (hT_in_P1 _ hvT) ty hty)
        · -- `P2 = {x'} ∪ T`, and `x ∈ P2 \ T` ⇒ `x' = x ≠ a`! Apply `(k+1)`-AP Gluing Lemma!
          have hx'eq : x' = x := by
            rcases sub_ap_missing_idx (by omega) hd2 hTspec.2.1 hTlen hT_in_P2 with ⟨m, hm, hiff⟩
            rcases (mem_apListGen_iff k s2 d2 x').mp hx'P2 with ⟨ix', hix', rfl⟩
            rcases (mem_apListGen_iff k s2 d2 x).mp hxP2 with ⟨ix, hix, rfl⟩
            have h1 : ix' = m := by by_cases h : ix' = m; exact h; exact absurd ((hiff ix' hix').mpr h) hx'T
            have h2 : ix = m := by by_cases h : ix = m; exact h; exact absurd ((hiff ix hix).mpr h) hxT
            subst h1; subst h2; rfl
          subst hx'eq
          rcases two_kaps_sharing_k_sub_1 hk hd1 hd2 hTspec.2.1 hTlen hT_in_P1 hT_in_P2 haP1 haT hxP2 hxT hxa.symm with
            ⟨s0, d0, hd0, ha0, hx0, hT0⟩
          rcases (mem_apListGen_iff (k + 1) s0 d0 y).mp (hT0 y hyT) with ⟨ty, hty, rfl⟩
          exact mem_candPool2_of_candPool1
            (mem_candPool1_of_candElems_succ (ap_subset_candElems_of_two_ne hd0 hxa.symm haS hxS ha0 hx0 ty hty))

/-- Helper: if `isKAPComp k a T = true` with `|T| = k - 1` (`k ≥ 4`), then `a` and `T` form a `k`-AP
    `apListGen k s d` (`d > 0`), and `a ∈ candElems k T`! -/
theorem kap_of_isKAPComp {k a : Nat} (hk : 4 ≤ k) {T : List Nat}
    (hTpw : T.Pairwise (· < ·)) (hTlen : T.length = k - 1)
    (hcomp : isKAPComp k a T = true) :
    a ∉ T ∧ ∃ s d : Nat, 0 < d ∧ a ∈ apListGen k s d ∧ (∀ y ∈ T, y ∈ apListGen k s d) ∧
      a ∈ candElems k T := by
  unfold isKAPComp at hcomp
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hcomp
  have haT : a ∉ T := fun h => by have := List.contains_iff_mem.mpr h; rw [this] at hcomp; cases hcomp.1
  rcases hasKAP_exists_ap hcomp.2 with ⟨s, d, hd, hap⟩
  -- Since `|apListGen k s d| = k = |unionSorted [a] T|`, `apListGen k s d = unionSorted [a] T`!
  have hUpw : (unionSorted [a] T).Pairwise (· < ·) := unionSorted_pairwise (List.pairwise_singleton _ _) hTpw
  have hdisj : ∀ x, x ∈ ([a] : List Nat) → x ∉ T := by
    intro x hx; rw [List.mem_singleton] at hx; subst hx; exact haT
  have hUlen : (unionSorted [a] T).length = k := by
    have := unionSorted_length_disjoint (List.pairwise_singleton _ _) hTpw hdisj
    simp at this; omega
  have hPsl : (apListGen k s d).Sublist (unionSorted [a] T) :=
    (pairwise_sublist_iff_subset (apListGen_pairwise hd) hUpw).mpr
      (fun x hx => by rcases (mem_apListGen_iff k s d x).mp hx with ⟨t, ht, rfl⟩; exact hap t ht)
  have hPeq : apListGen k s d = unionSorted [a] T :=
    hPsl.eq_of_length (by rw [apListGen_length, hUlen])
  have haP : a ∈ apListGen k s d := by rw [hPeq, mem_unionSorted_iff]; left; simp
  have hTP : ∀ y ∈ T, y ∈ apListGen k s d := fun y hy => by rw [hPeq, mem_unionSorted_iff]; right; exact hy
  -- Pick two distinct elements of `T` (since `|T| = k - 1 ≥ 3`) to put `a ∈ candElems k T`!
  have hT2 : ∃ u v, u < v ∧ u ∈ T ∧ v ∈ T := by
    cases hTe : T with
    | nil => rw [hTe] at hTlen; simp at hTlen; omega
    | cons u rest =>
      cases rest with
      | nil => rw [hTe] at hTlen; simp at hTlen; omega
      | cons v _ =>
        have hpw' := hTpw; rw [hTe, List.pairwise_cons] at hpw'
        exact ⟨u, v, hpw'.1 v (List.mem_cons_self ..), by simp, by simp⟩
  rcases hT2 with ⟨u, v, huv, huT, hvT⟩
  rcases (mem_apListGen_iff k s d a).mp haP with ⟨ta, hta, ha_eq⟩
  have ha_cand : a ∈ candElems k T := by
    rw [← ha_eq]
    exact ap_subset_candElems_of_two_mem hd huv huT hvT (hTP u huT) (hTP v hvT) ta hta
  exact ⟨haT, s, d, hd, haP, hTP, ha_cand⟩

/-- **CASE 2 (FORBIDDEN `Q_1` `(r, r)` PAIRS):**
    For `k ≥ 4`, `r = k - 1`, if `T1, T2` are `r`-sets with `compCountPair k N T1 T2 > 0`
    and EITHER `(∃ v, v ∈ T1 ∧ v ∈ T2)` OR `hasKAP k (unionSorted T1 T2) = true`,
    then `T2 ∈ tuplesLe (candPool2 k T1) r`! -/
theorem forbidden_Q1_mem_tuplesLe {k N : Nat} (hk : 4 ≤ k)
    {T1 T2 : List Nat}
    (h1pw : T1.Pairwise (· < ·)) (h2pw : T2.Pairwise (· < ·))
    (h1len : T1.length = k - 1) (h2len : T2.length = k - 1)
    (hpos : 0 < compCountPair k N T1 T2)
    (hforb : (∃ v, v ∈ T1 ∧ v ∈ T2) ∨ hasKAP k (unionSorted T1 T2) = true) :
    T2 ∈ tuplesLe (candPool2 k T1) (k - 1) := by
  -- Extract a witness `a < N` completing BOTH `T1` and `T2`!
  unfold compCountPair at hpos
  cases hf : (List.range N).filter (fun a => isKAPComp k a T1 && isKAPComp k a T2) with
  | nil => rw [hf] at hpos; simp at hpos
  | cons a _ =>
    have ha_in : a ∈ (List.range N).filter (fun a => isKAPComp k a T1 && isKAPComp k a T2) := by
      rw [hf]; exact List.mem_cons_self ..
    rw [List.mem_filter, Bool.and_eq_true] at ha_in
    rcases kap_of_isKAPComp hk h1pw h1len ha_in.2.1 with ⟨haT1, _, _, _, _, _, ha_cand1⟩
    rcases kap_of_isKAPComp hk h2pw h2len ha_in.2.2 with ⟨haT2, s2, d2, hd2, haP2, hT2P2, _⟩
    have ha_pool1 : a ∈ candPool1 k T1 := mem_candPool1_of_candElems ha_cand1
    apply mem_tuplesLe_of_subset (by omega)
    intro y hy2
    rcases hforb with ⟨v, hv1, hv2⟩ | hkap
    · -- Overlap `v ∈ T1 ∩ T2`: `a, v ∈ candPool1 k T1` (`a ≠ v` since `a ∉ T1`) both lie in `P2`!
      have hav : a ≠ v := fun h => haT1 (h ▸ hv1)
      rcases (mem_apListGen_iff k s2 d2 y).mp (hT2P2 y hy2) with ⟨ty, hty, rfl⟩
      exact mem_candPool1_of_candElems
        (ap_subset_candElems_of_two_ne hd2 hav ha_pool1 (mem_candPool1_self hv1) haP2 (hT2P2 v hv2) ty hty)
    · -- `hasKAP k (unionSorted T1 T2) = true`: extract `k`-AP `E ⊆ unionSorted T1 T2`!
      rcases hasKAP_exists_ap hkap with ⟨sE, dE, hdE, hapE⟩
      rcases kap_in_union_dichotomy (by omega) hdE h2pw (by omega) hapE with hcandE | ⟨_, hT2_in_E, v, hvT1, hvT2, hvE⟩
      · -- `E ⊆ candElems k T1`. Since `|E| = k > k - 1 = |T1|`, `E` hits `T2` in some `v ∈ T2 \ T1`!
        let E := apListGen k sE dE
        have hE_notT1 : 1 ≤ (E.filter (fun z => !(T1.contains z))).length := by
          have hsp := filter_length_split E (fun z => T1.contains z)
          have hEl : E.length = k := apListGen_length k sE dE
          have hsub1 : (E.filter (fun z => T1.contains z)).Sublist T1 :=
            (pairwise_sublist_iff_subset ((apListGen_pairwise hdE).filter _) h1pw).mpr
              (fun z hz => List.contains_iff_mem.mp (List.mem_filter.mp hz).2)
          have hle1 : (E.filter (fun z => T1.contains z)).length ≤ k - 1 := by
            have := hsub1.length_le; omega
          omega
        cases hfe : E.filter (fun z => !(T1.contains z)) with
        | nil => rw [hfe] at hE_notT1; simp at hE_notT1
        | cons v _ =>
          have hv_in : v ∈ E.filter (fun z => !(T1.contains z)) := by rw [hfe]; exact List.mem_cons_self ..
          rw [List.mem_filter] at hv_in
          rcases (mem_apListGen_iff k sE dE v).mp hv_in.1 with ⟨tv, htv, rfl⟩
          have hv_not1 : sE + tv * dE ∉ T1 := by
            intro h; have hc := List.contains_iff_mem.mpr h; rw [hc] at hv_in; simp at hv_in
          have hv2 : sE + tv * dE ∈ T2 := by
            rcases (mem_unionSorted_iff T1 T2 _).mp (hapE tv htv) with h1 | h2
            · exact absurd h1 hv_not1
            · exact h2
          have hv_pool1 : sE + tv * dE ∈ candPool1 k T1 := mem_candPool1_of_candElems (hcandE tv htv)
          have hav : a ≠ sE + tv * dE := fun h => haT2 (h ▸ hv2)
          rcases (mem_apListGen_iff k s2 d2 y).mp (hT2P2 y hy2) with ⟨ty, hty, rfl⟩
          exact mem_candPool1_of_candElems
            (ap_subset_candElems_of_two_ne hd2 hav ha_pool1 hv_pool1 haP2 (hT2P2 _ hv2) ty hty)
      · -- `E = {v} ∪ T2` with `v ∈ T1 \ T2` and `a ∉ T1` ⇒ `a ≠ v`! Apply `(k+1)`-AP Gluing!
        have hav : a ≠ v := fun h => haT1 (h ▸ hvT1)
        rcases two_kaps_sharing_k_sub_1 hk hd2 hdE h2pw h2len hT2P2 hT2_in_E haP2 haT2 hvE hvT2 hav with
          ⟨s0, d0, hd0, ha0, hv0, hT20⟩
        rcases (mem_apListGen_iff (k + 1) s0 d0 y).mp (hT20 y hy2) with ⟨ty, hty, rfl⟩
        exact mem_candPool1_of_candElems_succ
          (ap_subset_candElems_of_two_ne hd0 hav ha_pool1 (mem_candPool1_self hvT1) ha0 hv0 ty hty)

/-- Helper: if `sumNatList L f > 0`, then `∃ x ∈ L, 0 < f x`. -/
theorem exists_pos_of_sumNatList_pos {α : Type} {L : List α} {f : α → Nat}
    (h : 0 < sumNatList L f) : ∃ x ∈ L, 0 < f x := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [sumNatList_cons] at h
    by_cases hx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · rcases ih (by omega) with ⟨y, hy, hfy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

/-- **CASE 3 (CROSS-PARTITION `crossC2r` PAIRS VIA PIGEONHOLE PRINCIPLE):**
    For `k ≥ 4`, `r = k - 1 ≥ 3`, if `T1, T2` are disjoint `r`-sets with `0 < crossC2r k r N T1 T2`,
    then `T2 ∈ tuplesLe (candPool2 k T1) r`! -/
theorem crossC2r_mem_tuplesLe {k N : Nat} (hk : 4 ≤ k)
    {T1 T2 : List Nat}
    (h1pw : T1.Pairwise (· < ·)) (h2pw : T2.Pairwise (· < ·))
    (h1len : T1.length = k - 1) (h2len : T2.length = k - 1)
    (hdisj : ∀ x, x ∈ T1 → x ∉ T2)
    (hpos : 0 < crossC2r k (k - 1) N T1 T2) :
    T2 ∈ tuplesLe (candPool2 k T1) (k - 1) := by
  unfold crossC2r at hpos
  rcases exists_pos_of_sumNatList_pos hpos with ⟨X, hXmem, hcomp_pos⟩
  rw [List.mem_filter, List.mem_filter, mem_powerList_iff] at hXmem
  rcases hXmem with ⟨⟨hXsl, hXlen_b⟩, hXne⟩
  have hXlen : X.length = k - 1 := beq_iff_eq.mp hXlen_b
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hXne
  have hX_ne1 : X ≠ T1 := fun h => by rw [h, beq_self_eq_true] at hXne; cases hXne.1
  have hX_ne2 : X ≠ T2 := fun h => by rw [h, beq_self_eq_true] at hXne; cases hXne.2
  let U := unionSorted T1 T2
  let Y := diffSorted U X
  have hUpw : U.Pairwise (· < ·) := unionSorted_pairwise h1pw h2pw
  have hXpw : X.Pairwise (· < ·) := hUpw.sublist hXsl
  have hYpw : Y.Pairwise (· < ·) := diffSorted_pairwise hUpw hXpw
  have hUlen : U.length = 2 * (k - 1) := by
    dsimp only [U]
    have := unionSorted_length_disjoint h1pw h2pw hdisj; omega
  have hYlen : Y.length = k - 1 := by
    have hUX : (unionSorted X Y).length = U.length := by
      have heq : unionSorted X Y = U := by
        apply eq_of_pairwise_mem_iff (unionSorted_pairwise hXpw hYpw) hUpw
        intro z; rw [mem_unionSorted_iff, mem_diffSorted_iff hUpw hXpw]
        by_cases hz : z ∈ X
        · exact ⟨fun _ => hXsl.subset hz, fun _ => Or.inl hz⟩
        · exact ⟨fun h => by rcases h with h1 | h2; exact absurd h1 hz; exact h2.1, fun hU => Or.inr ⟨hU, hz⟩⟩
      rw [heq]
    have hXY_disj : ∀ z, z ∈ X → z ∉ Y := fun z hz hY =>
      ((mem_diffSorted_iff hUpw hXpw z).mp hY).2 hz
    have hsum := unionSorted_length_disjoint hXpw hYpw hXY_disj
    omega
  -- Extract witness `a` completing BOTH `X` and `Y`!
  unfold compCountPair at hcomp_pos
  cases hfa : (List.range N).filter (fun a => isKAPComp k a X && isKAPComp k a Y) with
  | nil => rw [hfa] at hcomp_pos; simp at hcomp_pos
  | cons a _ =>
    have ha_in : a ∈ (List.range N).filter (fun a => isKAPComp k a X && isKAPComp k a Y) := by
      rw [hfa]; exact List.mem_cons_self ..
    rw [List.mem_filter, Bool.and_eq_true] at ha_in
    rcases kap_of_isKAPComp hk hXpw hXlen ha_in.2.1 with ⟨haX, sX, dX, hdX, haPX, hXPX, _⟩
    rcases kap_of_isKAPComp hk hYpw hYlen ha_in.2.2 with ⟨haY, sY, dY, hdY, haPY, hYPY, _⟩
    -- Pigeonhole on `T1` split between `X` and `Y` (`|T1| = k - 1 ≥ 3`):
    -- BOTH `T1 ∩ X` and `T1 ∩ Y` are non-empty (since `X ≠ T1` and `X ≠ T2`), AND one has size `≥ 2`!
    let T1X := T1.filter (fun z => X.contains z)
    let T1Y := T1.filter (fun z => !(X.contains z))
    have hsp : T1X.length + T1Y.length = T1.length := filter_length_split T1 (fun z => X.contains z)
    have hT1Y_subY : ∀ z ∈ T1Y, z ∈ Y := by
      intro z hz
      rw [List.mem_filter] at hz
      have hzU : z ∈ U := (mem_unionSorted_iff T1 T2 z).mpr (Or.inl hz.1)
      have hz_notX : z ∉ X := fun h => by
        have := List.contains_iff_mem.mpr h; rw [this] at hz; simp at hz
      exact (mem_diffSorted_iff hUpw hXpw z).mpr ⟨hzU, hz_notX⟩
    have hT1X_pos : 1 ≤ T1X.length := by
      by_cases h0 : T1X.length = 0
      · exfalso
        -- If `T1 ∩ X = ∅`, then `X ⊆ T2` and `|X| = |T2|` ⇒ `X = T2`!
        have hX_sub_T2 : X.Sublist T2 := by
          apply (pairwise_sublist_iff_subset hXpw h2pw).mpr
          intro z hzX
          rcases (mem_unionSorted_iff T1 T2 z).mp (hXsl.subset hzX) with hz1 | hz2
          · exfalso
            have hm : z ∈ T1X := List.mem_filter.mpr ⟨hz1, List.contains_iff_mem.mpr hzX⟩
            cases htx : T1X with
            | nil => rw [htx] at hm; cases hm
            | cons _ _ => rw [htx] at h0; simp at h0
          · exact hz2
        exact hX_ne2 (hX_sub_T2.eq_of_length (by omega))
      · omega
    have hT1Y_pos : 1 ≤ T1Y.length := by
      by_cases h0 : T1Y.length = 0
      · exfalso
        -- If `T1 \ X = ∅`, then `T1 ⊆ X` and `|T1| = |X|` ⇒ `X = T1`!
        have hT1_sub_X : T1.Sublist X := by
          apply (pairwise_sublist_iff_subset h1pw hXpw).mpr
          intro z hz1
          by_cases hzX : X.contains z = true
          · exact List.contains_iff_mem.mp hzX
          · exfalso
            have hm : z ∈ T1Y := List.mem_filter.mpr ⟨hz1, by cases h : X.contains z <;> simp_all⟩
            cases hty : T1Y with
            | nil => rw [hty] at hm; cases hm
            | cons _ _ => rw [hty] at h0; simp at h0
        exact hX_ne1 (hT1_sub_X.eq_of_length (by omega)).symm
      · omega
    -- Helper: if `A_sub` (filtered from `T1`) has `≥ 2` elems inside `P_big`, and `B_sub` (filtered from `T1`)
    -- has `≥ 1` elem inside `P_other`, then EVERY element of `X ∪ Y` lies in `candPool2 k T1`!
    have h_cover :
        ∀ (PA_set PB_set : List Nat) (sA dA sB dB : Nat),
          0 < dA → 0 < dB →
          a ∈ apListGen k sA dA → a ∈ apListGen k sB dB →
          (∀ z ∈ PA_set, z ∈ apListGen k sA dA) →
          (∀ z ∈ PB_set, z ∈ apListGen k sB dB) →
          a ∉ PB_set →
          (∃ u v, u < v ∧ u ∈ T1 ∧ v ∈ T1 ∧ u ∈ PA_set ∧ v ∈ PA_set) →
          (∃ w, w ∈ T1 ∧ w ∈ PB_set) →
          ∀ z, (z ∈ PA_set ∨ z ∈ PB_set) → z ∈ candPool2 k T1 := by
      intro PA_set PB_set sA dA sB dB hdA hdB haPA haPB hPA hPB ha_notB h2A h1B z hz
      rcases h2A with ⟨u, v, huv, hu1, hv1, huA, hvA⟩
      rcases h1B with ⟨w, hw1, hwB⟩
      have hA_cand : ∀ t < k, sA + t * dA ∈ candElems k T1 :=
        ap_subset_candElems_of_two_mem hdA huv hu1 hv1 (hPA u huA) (hPA v hvA)
      have ha_pool1 : a ∈ candPool1 k T1 := by
        rcases (mem_apListGen_iff k sA dA a).mp haPA with ⟨ta, hta, rfl⟩
        exact mem_candPool1_of_candElems (hA_cand ta hta)
      have haw : a ≠ w := fun h => ha_notB (h ▸ hwB)
      rcases hz with hzA | hzB
      · rcases (mem_apListGen_iff k sA dA z).mp (hPA z hzA) with ⟨tz, htz, rfl⟩
        exact mem_candPool2_of_candPool1 (mem_candPool1_of_candElems (hA_cand tz htz))
      · rcases (mem_apListGen_iff k sB dB z).mp (hPB z hzB) with ⟨tz, htz, rfl⟩
        exact mem_candPool1_of_candElems
          (ap_subset_candElems_of_two_ne hdB haw ha_pool1 (mem_candPool1_self hw1) haPB (hPB w hwB) tz htz)
    have hT2_in_XY : ∀ z ∈ T2, z ∈ X ∨ z ∈ Y := by
      intro z hz2
      by_cases hzX : z ∈ X
      · exact Or.inl hzX
      · exact Or.inr ((mem_diffSorted_iff hUpw hXpw z).mpr ⟨(mem_unionSorted_iff T1 T2 z).mpr (Or.inr hz2), hzX⟩)
    apply mem_tuplesLe_of_subset (by omega)
    intro z hz2
    by_cases hX2 : 2 ≤ T1X.length
    · -- `|T1 ∩ X| ≥ 2` and `|T1 ∩ Y| ≥ 1`!
      have h2X : ∃ u v, u < v ∧ u ∈ T1 ∧ v ∈ T1 ∧ u ∈ X ∧ v ∈ X := by
        have hpw : T1X.Pairwise (· < ·) := h1pw.filter (fun z => X.contains z)
        cases htx : T1X with
        | nil => rw [htx] at hX2; simp at hX2
        | cons u rest =>
          cases rest with
          | nil => rw [htx] at hX2; simp at hX2
          | cons v _ =>
            rw [htx, List.pairwise_cons] at hpw
            have hu : u ∈ T1X := by rw [htx]; exact List.mem_cons_self ..
            have hv : v ∈ T1X := by rw [htx]; exact List.mem_cons_of_mem u (List.mem_cons_self ..)
            rw [List.mem_filter, List.contains_iff_mem] at hu hv
            exact ⟨u, v, hpw.1 v (List.mem_cons_self ..), hu.1, hv.1, hu.2, hv.2⟩
      have h1Y : ∃ w, w ∈ T1 ∧ w ∈ Y := by
        cases hty : T1Y with
        | nil => rw [hty] at hT1Y_pos; simp at hT1Y_pos
        | cons w _ =>
          have hw : w ∈ T1Y := by rw [hty]; exact List.mem_cons_self ..
          exact ⟨w, (List.mem_filter.mp hw).1, hT1Y_subY w hw⟩
      exact h_cover X Y sX dX sY dY hdX hdY haPX haPY hXPX hYPY haY h2X h1Y z (hT2_in_XY z hz2)
    · -- `|T1 ∩ Y| ≥ 2` and `|T1 ∩ X| ≥ 1`!
      have hY2 : 2 ≤ T1Y.length := by omega
      have h2Y : ∃ u v, u < v ∧ u ∈ T1 ∧ v ∈ T1 ∧ u ∈ Y ∧ v ∈ Y := by
        have hpw : T1Y.Pairwise (· < ·) := h1pw.filter (fun z => !(X.contains z))
        cases hty : T1Y with
        | nil => rw [hty] at hY2; simp at hY2
        | cons u rest =>
          cases rest with
          | nil => rw [hty] at hY2; simp at hY2
          | cons v _ =>
            rw [hty, List.pairwise_cons] at hpw
            have hu : u ∈ T1Y := by rw [hty]; exact List.mem_cons_self ..
            have hv : v ∈ T1Y := by rw [hty]; exact List.mem_cons_of_mem u (List.mem_cons_self ..)
            exact ⟨u, v, hpw.1 v (List.mem_cons_self ..), (List.mem_filter.mp hu).1,
              (List.mem_filter.mp hv).1, hT1Y_subY u hu, hT1Y_subY v hv⟩
      have h1X : ∃ w, w ∈ T1 ∧ w ∈ X := by
        cases htx : T1X with
        | nil => rw [htx] at hT1X_pos; simp at hT1X_pos
        | cons w _ =>
          have hw : w ∈ T1X := by rw [htx]; exact List.mem_cons_self ..
          rw [List.mem_filter, List.contains_iff_mem] at hw
          exact ⟨w, hw.1, hw.2⟩
      exact h_cover Y X sY dY sX dX hdY hdX haPY haPX hYPY hXPX haX h2Y h1X z
        ((hT2_in_XY z hz2).symm)

/-- Row-count wrapper: any predicate `P T` implying `T ∈ tuplesLe (candPool2 k S) (k - 1)` has
    at most `M_crit k` hits among `T ∈ subsetsLe N (k - 1)`! -/
theorem row_count_le_M_crit {k N : Nat} {S : List Nat} (hS : S ∈ subsetsLe N (k - 1))
    (P : List Nat → Bool)
    (himp : ∀ T ∈ subsetsLe N (k - 1), P T = true → T ∈ tuplesLe (candPool2 k S) (k - 1)) :
    ((subsetsLe N (k - 1)).filter P).length ≤ M_crit k := by
  have hSspec := mem_subsetsLe_iff.mp hS
  have hle1 : ((subsetsLe N (k - 1)).filter P).length ≤ (tuplesLe (candPool2 k S) (k - 1)).length :=
    nodup_filter_length_le_list ((subsetsLe_nodup N (k - 1)).filter P)
      (fun T hT => by rw [List.mem_filter] at hT; exact himp T hT.1 hT.2)
  have hle2 : (tuplesLe (candPool2 k S) (k - 1)).length ≤ ((candPool2 k S).length + 1) ^ (k - 1) :=
    tuplesLe_length_le _ _
  have hle3 : ((candPool2 k S).length + 1) ^ (k - 1) ≤ M_crit k := by
    unfold M_crit
    exact Nat.pow_le_pow_left (Nat.add_le_add_right (candPool2_length_le hSspec.1) 1) _
  exact Nat.le_trans hle1 (Nat.le_trans hle2 hle3)

/-- Universal upper bound on `compCountPair k N T1 T2`: `≤ L1Bound k (k - 1)`! -/
theorem compCountPair_le_L1 {k N : Nat} (hk : 4 ≤ k) {T1 T2 : List Nat}
    (h1pw : T1.Pairwise (· < ·)) (h1len : T1.length = k - 1) :
    compCountPair k N T1 T2 ≤ L1Bound k (k - 1) := by
  unfold compCountPair
  have hnd : ((List.range N).filter (fun a => isKAPComp k a T1 && isKAPComp k a T2)).Nodup :=
    List.nodup_range.filter _
  have hle1 : ((List.range N).filter (fun a => isKAPComp k a T1 && isKAPComp k a T2)).length ≤
      (candPool1 k T1).length := by
    apply nodup_filter_length_le_list hnd
    intro a ha
    rw [List.mem_filter, Bool.and_eq_true] at ha
    rcases kap_of_isKAPComp hk h1pw h1len ha.2.1 with ⟨_, _, _, _, _, _, ha_cand⟩
    exact mem_candPool1_of_candElems ha_cand
  exact Nat.le_trans hle1 (Nat.le_trans (candPool1_length_le k T1) (L1Bound_mono k (by omega)))

/-- Universal upper bound on `crossC2r k (k-1) N T1 T2`: `≤ 4^(k-1) * L1Bound k (k - 1)`! -/
theorem crossC2r_le_bound {k N : Nat} (hk : 4 ≤ k) {T1 T2 : List Nat}
    (h1pw : T1.Pairwise (· < ·)) (h2pw : T2.Pairwise (· < ·))
    (h1len : T1.length = k - 1) (h2len : T2.length = k - 1)
    (hdisj : ∀ x, x ∈ T1 → x ∉ T2) :
    crossC2r k (k - 1) N T1 T2 ≤ 4 ^ (k - 1) * L1Bound k (k - 1) := by
  unfold crossC2r
  let U := unionSorted T1 T2
  have hUpw : U.Pairwise (· < ·) := unionSorted_pairwise h1pw h2pw
  have hUlen : U.length = 2 * (k - 1) := by
    dsimp only [U]
    have := unionSorted_length_disjoint h1pw h2pw hdisj; omega
  let L := ((powerList U).filter (fun X => X.length == k - 1)).filter (fun X => !(X == T1) && !(X == T2))
  have hsum : sumNatList L (fun X => compCountPair k N X (diffSorted U X)) ≤
      L.length * L1Bound k (k - 1) := by
    apply sumNatList_le; intro X hX
    rw [List.mem_filter, List.mem_filter, mem_powerList_iff] at hX
    exact compCountPair_le_L1 hk (hUpw.sublist hX.1.1) (beq_iff_eq.mp hX.1.2)
  have hLlen : L.length ≤ 4 ^ (k - 1) := by
    have h1 : L.length ≤ (powerList U).length :=
      Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
    rw [powerList_length, hUlen] at h1
    have h4 : 2 ^ (2 * (k - 1)) = 4 ^ (k - 1) := by
      rw [Nat.pow_mul]
    omega
  exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hLlen)

/-! ## Section 5. Exact `Q_1` Quadratic Decomposition & Universal Main Theorem (`∀ k ≥ 4, ∀ N`) -/

/-- The single universal vertex-completion Sum-of-Squares `Q_1 ≥ 0`! -/
def Q1Crit (k N : Nat) (q : Int) (v : List Nat → Int) : Int :=
  sumList (List.range N) (fun a =>
    let w := vHat (k - 1) N 1 q v
    let u := w [a]
    let z := sumList (subsetsLe N (k - 1)) (fun T =>
      if T.length == k - 1 && isKAPComp k a T then w T else 0)
    2 * ((q * u - 2 * z) * (q * u - 2 * z)))

theorem Q1Crit_nonneg (k N : Nat) (q : Int) (v : List Nat → Int) :
    0 ≤ Q1Crit k N q v := by
  unfold Q1Crit
  apply sumList_nonneg; intro a _
  exact Int.mul_nonneg (by omega) (sq_nonneg _)

/-- Exact algebraic expansion of `Q1Crit`:
    `Q1Crit = 2 * q^2 * ∑_{a<N} w([a])^2 - 8 * q * ∑_{a<N} ∑_{T ∈ A_a} w([a]) w(T)
              + 8 * ∑_{|T1|=|T2|=r} compCountPair(T1, T2) w(T1) w(T2)`! -/
theorem Q1Crit_expand {k N : Nat} (hk : 4 ≤ k) (q : Int) (v : List Nat → Int) :
    let w := vHat (k - 1) N 1 q v
    let B := subsetsLe N (k - 1)
    Q1Crit k N q v =
      sumList B (fun S => if S.length == 1 then 2 * q ^ 2 * (w S * w S) else 0)
      - 4 * q * sumList B (fun S => sumList B (fun T =>
          if (S.length == 1 && T.length == k - 1) || (S.length == k - 1 && T.length == 1) then
            walshPerturbCoeff k 1 q S T * w S * w T
          else 0))
      + 8 * sumList B (fun T1 => sumList B (fun T2 =>
          if T1.length == k - 1 && T2.length == k - 1 then
            (compCountPair k N T1 T2 : Int) * w T1 * w T2
          else 0)) := by
  intro w B
  let zFun (a : Nat) : Int :=
    sumList B (fun T => if T.length == k - 1 && isKAPComp k a T then w T else 0)
  -- Step 1: Expand each square `2 * (q * w [a] - 2 * zFun a)^2 = 2*q^2*w[a]^2 - 8*q*w[a]*zFun a + 8*(zFun a)^2`.
  have hsq : ∀ a ∈ List.range N,
      2 * ((q * w [a] - 2 * zFun a) * (q * w [a] - 2 * zFun a)) =
      2 * q ^ 2 * (w [a] * w [a]) - 8 * q * (w [a] * zFun a) + 8 * (zFun a * zFun a) := by
    intro a _
    have hq2 : q ^ 2 = q * q := by rw [Int.pow_succ, Int.pow_one]
    rw [hq2]
    have h1 : (q * w [a] - 2 * zFun a) * (q * w [a] - 2 * zFun a) =
        q * q * (w [a] * w [a]) - 4 * (q * (w [a] * zFun a)) + 4 * (zFun a * zFun a) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e1 : (q * w [a]) * (q * w [a]) = q * q * (w [a] * w [a]) := by ac_rfl
      have e2 : (q * w [a]) * (2 * zFun a) = 2 * (q * (w [a] * zFun a)) := by ac_rfl
      have e3 : (2 * zFun a) * (q * w [a]) = 2 * (q * (w [a] * zFun a)) := by ac_rfl
      have e4 : (2 * zFun a) * (2 * zFun a) = 4 * (zFun a * zFun a) := by
        have : (2 * zFun a) * (2 * zFun a) = (2 * 2) * (zFun a * zFun a) := by ac_rfl
        rw [this]; rfl
      rw [e1, e2, e3, e4]; omega
    rw [h1, Int.mul_add, Int.mul_sub]
    have m1 : 2 * (q * q * (w [a] * w [a])) = 2 * (q * q) * (w [a] * w [a]) := by ac_rfl
    have m2 : 2 * (4 * (q * (w [a] * zFun a))) = 8 * q * (w [a] * zFun a) := by
      have : (2 : Int) * 4 = 8 := rfl
      calc 2 * (4 * (q * (w [a] * zFun a))) = (2 * 4) * q * (w [a] * zFun a) := by ac_rfl
        _ = 8 * q * (w [a] * zFun a) := by rw [this]
    have m3 : 2 * (4 * (zFun a * zFun a)) = 8 * (zFun a * zFun a) := by
      have : (2 : Int) * 4 = 8 := rfl
      calc 2 * (4 * (zFun a * zFun a)) = (2 * 4) * (zFun a * zFun a) := by ac_rfl
        _ = 8 * (zFun a * zFun a) := by rw [this]
    rw [m1, m2, m3]
  unfold Q1Crit
  change sumList (List.range N) (fun a => 2 * ((q * w [a] - 2 * zFun a) * (q * w [a] - 2 * zFun a))) = _
  rw [sumList_congr hsq, sumList_add, sumList_sub]
  -- Pull constants out of LHS 2nd and 3rd sums!
  have hmulB : sumList (List.range N) (fun a => 8 * q * (w [a] * zFun a)) =
      8 * q * sumList (List.range N) (fun a => w [a] * zFun a) := sumList_mul_left _ _ _
  have hmulC : sumList (List.range N) (fun a => 8 * (zFun a * zFun a)) =
      8 * sumList (List.range N) (fun a => zFun a * zFun a) := sumList_mul_left _ _ _
  rw [hmulB, hmulC]
  -- Part A: `∑_{a < N} f [a] = ∑_{S ∈ B} (if S.length == 1 then f S else 0)`
  have hsingle_sum : ∀ f : List Nat → Int,
      sumList (List.range N) (fun a => f [a]) =
      sumList B (fun S => if S.length == 1 then f S else 0) := by
    intro f
    let L1 := (List.range N).map (fun a => [a])
    have hmap : ∀ L : List Nat, sumList L (fun a => f [a]) = sumList (L.map (fun a => [a])) f := by
      intro L; induction L with
      | nil => rfl
      | cons x xs ih => simp [sumList_cons, ih]
    have h1 : sumList (List.range N) (fun a => f [a]) = sumList L1 f := hmap (List.range N)
    have hL1_nd : L1.Nodup := nodup_map_inj (fun a b h => by injection h) List.nodup_range
    let B1 := B.filter (fun S => S.length == 1)
    have hB1_nd : B1.Nodup := (subsetsLe_nodup N (k - 1)).filter _
    have hiff : ∀ S, S ∈ L1 ↔ S ∈ B1 := by
      intro S
      rw [List.mem_map, List.mem_filter, mem_subsetsLe_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [List.mem_range] at ha
        exact ⟨⟨by simp; omega, List.pairwise_singleton _ _, fun x hx => by simp at hx; subst hx; exact ha⟩, rfl⟩
      · rintro ⟨⟨_, _, hlt⟩, hlen⟩
        cases S with
        | nil => simp at hlen
        | cons a rest =>
          cases rest with
          | cons _ _ => simp at hlen
          | nil => exact ⟨a, List.mem_range.mpr (hlt a (List.mem_cons_self ..)), rfl⟩
    have hfilt_go : ∀ L : List (List Nat),
        sumList (L.filter (fun S => S.length == 1)) f =
        sumList L (fun S => if S.length == 1 then f S else 0) := by
      intro L; induction L with
      | nil => rfl
      | cons S rest ih =>
        simp only [List.filter_cons, sumList_cons]
        cases h : (S.length == 1)
        · simp [ih]
        · simp [sumList_cons, ih]
    have hfilt_sum : sumList B1 f = sumList B (fun S => if S.length == 1 then f S else 0) := hfilt_go B
    rw [h1, sumList_eq_of_nodup_mem_iff hL1_nd hB1_nd hiff f, hfilt_sum]
  -- Part A applied to `2 * q^2 * w^2`:
  have hPartA : sumList (List.range N) (fun a => 2 * q ^ 2 * (w [a] * w [a])) =
      sumList B (fun S => if S.length == 1 then 2 * q ^ 2 * (w S * w S) else 0) :=
    hsingle_sum (fun S => 2 * q ^ 2 * (w S * w S))
  -- Part B: `8 * q * ∑_{a < N} w [a] * zFun a = 4 * q * ∑_{S, T} (if (1,r) || (r,1) then C(S,T) w S w T else 0)`!
  have hPartB : 8 * q * sumList (List.range N) (fun a => w [a] * zFun a) =
      4 * q * sumList B (fun S => sumList B (fun T =>
        if (S.length == 1 && T.length == k - 1) || (S.length == k - 1 && T.length == 1) then
          walshPerturbCoeff k 1 q S T * w S * w T
        else 0)) := by
    have hsplit_or : ∀ S ∈ B, ∀ T ∈ B,
        (if (S.length == 1 && T.length == k - 1) || (S.length == k - 1 && T.length == 1) then
          walshPerturbCoeff k 1 q S T * w S * w T else 0) =
        (if S.length == 1 && T.length == k - 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0) +
        (if S.length == k - 1 && T.length == 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0) := by
      intro S _ T _
      by_cases h1 : S.length = 1
      · have h1ne : (1 : Nat) ≠ k - 1 := by omega
        simp [h1, h1ne]
      · simp [beq_false_of_ne h1]
    rw [sumList_congr (fun S hS => sumList_congr (fun T hT => hsplit_or S hS T hT)),
        sumList_congr (fun S _ => sumList_add B _ _), sumList_add]
    have hsym : sumList B (fun S => sumList B (fun T =>
          if S.length == k - 1 && T.length == 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0)) =
        sumList B (fun S => sumList B (fun T =>
          if S.length == 1 && T.length == k - 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0)) := by
      rw [sumList_swap]
      apply sumList_congr; intro S _
      apply sumList_congr; intro T _
      rw [Bool.and_comm, walshPerturbCoeff_symm]
      by_cases hc : (S.length == 1 && T.length == k - 1) = true
      · simp only [hc, ite_true]; ac_rfl
      · simp [hc]
    rw [hsym]
    have h1r : sumList (List.range N) (fun a => w [a] * zFun a) =
        sumList B (fun S => sumList B (fun T =>
          if S.length == 1 && T.length == k - 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0)) := by
      have hlhs : sumList (List.range N) (fun a => w [a] * zFun a) =
          sumList (List.range N) (fun a => sumList B (fun T =>
            if T.length == k - 1 then walshPerturbCoeff k 1 q [a] T * w [a] * w T else 0)) := by
        apply sumList_congr; intro a _
        unfold zFun
        rw [← sumList_mul_left]
        apply sumList_congr; intro T hT
        have hTspec := mem_subsetsLe_iff.mp hT
        by_cases hTl : T.length = k - 1
        · have hw := walshPerturbCoeff_singleton_r (a := a) (by omega) q hTspec.2.1 hTl
          simp only [hTl, beq_self_eq_true, Bool.true_and, ite_true, hw]
          cases isKAPComp k a T <;> simp
        · simp [beq_false_of_ne hTl]
      rw [hlhs, hsingle_sum (fun S => sumList B (fun T =>
        if T.length == k - 1 then walshPerturbCoeff k 1 q S T * w S * w T else 0))]
      apply sumList_congr; intro S _
      by_cases hS1 : S.length = 1
      · simp only [hS1, beq_self_eq_true, Bool.true_and, ite_true]
      · simp only [beq_false_of_ne hS1, Bool.false_and, Bool.false_eq_true, ite_false]
        exact (sumList_zero _).symm
    rw [← h1r]
    have h84 : (8 : Int) * q = 4 * q + 4 * q := by omega
    rw [h84, Int.add_mul, Int.mul_add]
  -- Part C: `∑_{a < N} (zFun a)^2 = ∑_{T1, T2 ∈ B} (if |T1|=|T2|=r then compCountPair T1 T2 * w T1 * w T2 else 0)`!
  have hPartC : sumList (List.range N) (fun a => zFun a * zFun a) =
      sumList B (fun T1 => sumList B (fun T2 =>
        if T1.length == k - 1 && T2.length == k - 1 then
          (compCountPair k N T1 T2 : Int) * w T1 * w T2
        else 0)) := by
    have hexp : ∀ a ∈ List.range N, zFun a * zFun a =
        sumList B (fun T1 => sumList B (fun T2 =>
          if T1.length == k - 1 && T2.length == k - 1 then
            (if isKAPComp k a T1 && isKAPComp k a T2 then 1 else 0) * w T1 * w T2
          else 0)) := by
      intro a _
      unfold zFun
      rw [← sumList_mul_right]
      apply sumList_congr; intro T1 _
      rw [← sumList_mul_left]
      apply sumList_congr; intro T2 _
      cases (T1.length == k - 1) <;> cases (T2.length == k - 1) <;>
      cases (isKAPComp k a T1) <;> cases (isKAPComp k a T2) <;> simp
    rw [sumList_congr hexp, sumList_swap]
    apply sumList_congr; intro T1 _
    rw [sumList_swap]
    apply sumList_congr; intro T2 _
    by_cases h12 : (T1.length == k - 1 && T2.length == k - 1) = true
    · simp only [h12, ite_true]
      have hfac : ∀ a ∈ List.range N,
          (if isKAPComp k a T1 && isKAPComp k a T2 then (1 : Int) else 0) * w T1 * w T2 =
          (if isKAPComp k a T1 && isKAPComp k a T2 then (1 : Int) else 0) * (w T1 * w T2) := by
        intro a _; ac_rfl
      rw [sumList_congr hfac, sumList_mul_right]
      have hcnt : sumList (List.range N) (fun a => if isKAPComp k a T1 && isKAPComp k a T2 then (1 : Int) else 0) =
          (compCountPair k N T1 T2 : Int) := by
        unfold compCountPair
        have hgo : ∀ L : List Nat, ∀ p : Nat → Bool,
            sumList L (fun a => if p a then (1 : Int) else 0) = ((L.filter p).length : Int) := by
          intro L p; induction L with
          | nil => rfl
          | cons x xs ih =>
            simp only [sumList_cons, List.filter_cons]
            cases p x <;> simp [ih] <;> omega
        exact hgo (List.range N) _
      rw [hcnt]; ac_rfl
    · simp only [h12, Bool.false_eq_true, ite_false]
      exact sumList_zero _
  rw [hPartA, hPartB, hPartC]

/-- Exact top-level Walsh representation of `quadLasserre (k-1) N (liftTerm k N) v`:
    only disjoint `k`-AP-free `(k-1)`-sets survive, with `v I = vHat I`! -/
theorem quad_liftTerm_eq {k N : Nat} (hk : 4 ≤ k) (q : Int) (v : List Nat → Int) :
    let w := vHat (k - 1) N 1 q v
    let B := subsetsLe N (k - 1)
    quadLasserre (k - 1) N (liftTerm k N) v =
      8 * sumList B (fun T1 => sumList B (fun T2 =>
        if T1.length == k - 1 && T2.length == k - 1 &&
            (unionSorted T1 T2).length == 2 * (k - 1) && !(hasKAP k (unionSorted T1 T2)) then
          (compCountPair k N T1 T2 : Int) * w T1 * w T2
        else 0))
      + 4 * sumList B (fun T1 => sumList B (fun T2 =>
        if T1.length == k - 1 && T2.length == k - 1 &&
            (unionSorted T1 T2).length == 2 * (k - 1) && !(hasKAP k (unionSorted T1 T2)) then
          (crossC2r k (k - 1) N T1 T2 : Int) * w T1 * w T2
        else 0)) := by
  intro w B
  unfold quadLasserre
  rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
  apply sumList_congr; intro T1 hT1
  rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
  apply sumList_congr; intro T2 hT2
  have h1spec := mem_subsetsLe_iff.mp hT1
  have h2spec := mem_subsetsLe_iff.mp hT2
  unfold liftTerm
  by_cases hU : ((unionSorted T1 T2).length == 2 * (k - 1) && !(hasKAP k (unionSorted T1 T2))) = true
  · rw [Bool.and_eq_true] at hU
    have hUlen : (unionSorted T1 T2).length = 2 * (k - 1) := beq_iff_eq.mp hU.1
    have hsum := unionSorted_length_add_interSorted_length T1 T2
    have h1len : T1.length = k - 1 := by omega
    have h2len : T2.length = k - 1 := by omega
    have hint0 : (interSorted T1 T2).length = 0 := by omega
    have hdisj : ∀ x, x ∈ T1 → x ∉ T2 := by
      intro x hx1 hx2
      have hin : x ∈ interSorted T1 T2 := (mem_interSorted_iff h1spec.2.1 h2spec.2.1 x).mpr ⟨hx1, hx2⟩
      cases hi : interSorted T1 T2 with
      | nil => rw [hi] at hin; cases hin
      | cons _ _ => rw [hi] at hint0; simp at hint0
    have hv1 : w T1 = v T1 := vHat_top_level 1 q v hT1 h1len
    have hv2 : w T2 = v T2 := vHat_top_level 1 q v hT2 h2len
    have hsp := orderedC2r_split (k := k) (r := k - 1) (N := N) (by omega) h1spec.2.1 h2spec.2.1 h1len h2len hdisj
    have hcond : (T1.length == k - 1 && T2.length == k - 1 &&
        (unionSorted T1 T2).length == 2 * (k - 1) && !(hasKAP k (unionSorted T1 T2))) = true := by
      simp [h1len, h2len, hU.1, hU.2]
    rw [hcond]
    simp only [hU.1, hU.2, Bool.and_self, ite_true, hv1, hv2, hsp,
      Int.natCast_add, Int.natCast_mul]
    have h2c : ((2 : Nat) : Int) = 2 := rfl
    rw [h2c]
    have e1 : v T1 * v T2 * (4 * (2 * (compCountPair k N T1 T2 : Int) + (crossC2r k (k - 1) N T1 T2 : Int))) =
        8 * ((compCountPair k N T1 T2 : Int) * v T1 * v T2) +
        4 * ((crossC2r k (k - 1) N T1 T2 : Int) * v T1 * v T2) := by
      rw [Int.mul_add, Int.mul_add]
      have a1 : v T1 * v T2 * (4 * (2 * (compCountPair k N T1 T2 : Int))) =
          8 * ((compCountPair k N T1 T2 : Int) * v T1 * v T2) := by
        have : (4 : Int) * (2 * (compCountPair k N T1 T2 : Int)) = 8 * (compCountPair k N T1 T2 : Int) := by omega
        rw [this]; ac_rfl
      have a2 : v T1 * v T2 * (4 * (crossC2r k (k - 1) N T1 T2 : Int)) =
          4 * ((crossC2r k (k - 1) N T1 T2 : Int) * v T1 * v T2) := by ac_rfl
      rw [a1, a2]
    exact e1
  · have hcond : (T1.length == k - 1 && T2.length == k - 1 &&
        (unionSorted T1 T2).length == 2 * (k - 1) && !(hasKAP k (unionSorted T1 T2))) = false := by
      cases hc1 : (T1.length == k - 1) <;> cases hc2 : (T2.length == k - 1) <;>
      cases hU1 : ((unionSorted T1 T2).length == 2 * (k - 1)) <;>
      cases hU2 : (!(hasKAP k (unionSorted T1 T2))) <;> simp_all
    simp [hU, hcond]

/-- Explicit `N`-independent critical-diagonal denominator `Q_crit k`:
    `Q_crit k = 8 * M_crit k * 32^(k-1) * L1Bound k (k - 1)`. -/
def Q_crit (k : Nat) : Nat :=
  8 * M_crit k * 32 ^ (k - 1) * L1Bound k (k - 1)

theorem L1Bound_pos {k : Nat} (hk : 4 ≤ k) : 1 ≤ L1Bound k (k - 1) := by
  unfold L1Bound; omega

theorem Q_crit_pos {k : Nat} (hk : 4 ≤ k) : 1 ≤ Q_crit k := by
  unfold Q_crit
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (M_crit_pos k)) (Nat.pow_pos (by omega)))
    (L1Bound_pos hk)

/-- Helper: symmetric off-diagonal AM-GM domination over `B = subsetsLe N r` when row-degree `≤ M`! -/
private theorem sum_symm_amgm_le {r N : Nat} (M : Nat) (hM : 1 ≤ M)
    (A : List Nat → Int) (K : List Nat → List Nat → Int) (w : List Nat → Int)
    (hAnn : ∀ S ∈ subsetsLe N r, 0 ≤ A S)
    (hKsym : ∀ S ∈ subsetsLe N r, ∀ T ∈ subsetsLe N r, K S T = K T S)
    (hdeg : ∀ S ∈ subsetsLe N r, ((subsetsLe N r).filter (fun T => decide (K S T ≠ 0))).length ≤ M)
    (hdom : ∀ S ∈ subsetsLe N r, ∀ T ∈ subsetsLe N r, K S T ≠ 0 →
      (M : Int) * K S T * ((M : Int) * K S T) ≤ A S * A T) :
    sumList (subsetsLe N r) (fun S => sumList (subsetsLe N r) (fun T => K S T * w S * w T)) ≤
      sumList (subsetsLe N r) (fun S => A S * (w S * w S)) := by
  let B := subsetsLe N r
  have hMpos : (0 : Int) < (M : Int) := by omega
  have hpair : ∀ S ∈ B, ∀ T ∈ B,
      (2 : Int) * (M : Int) * (K S T * w S * w T) ≤
      if decide (K S T ≠ 0) then A S * (w S * w S) + A T * (w T * w T) else 0 := by
    intro S hS T hT
    by_cases hne : K S T ≠ 0
    · rw [decide_eq_true hne]; simp only [ite_true]
      by_cases hA0 : A S = 0
      · have hK0 : (M : Int) * K S T * ((M : Int) * K S T) ≤ 0 := by
          have := hdom S hS T hT hne; rw [hA0, Int.zero_mul] at this; exact this
        have hMK0 : (M : Int) * K S T = 0 := by
          by_cases h : (M : Int) * K S T = 0
          · exact h
          · have hpos : 0 < (M : Int) * K S T * ((M : Int) * K S T) := by
              by_cases hlt : 0 < (M : Int) * K S T
              · exact Int.mul_pos hlt hlt
              · have hneg : 0 < -((M : Int) * K S T) := by omega
                have hpos' := Int.mul_pos hneg hneg
                rw [Int.neg_mul_neg] at hpos'
                exact hpos'
            omega
        have : K S T = 0 := by
          have := Int.mul_eq_zero.mp hMK0
          rcases this with hM0 | hK0'
          · omega
          · exact hK0'
        exact absurd this hne
      · have hApos : 0 < A S := by have := hAnn S hS; omega
        have htw := two_mul_le_weighted_sq hApos (hdom S hS T hT hne) (w S) (w T)
        have heq : 2 * ((M : Int) * K S T) * w S * w T = 2 * (M : Int) * (K S T * w S * w T) := by ac_rfl
        rw [heq] at htw; exact htw
    · rw [decide_eq_false hne]; simp only [Bool.false_eq_true, ite_false]
      have h0 : K S T = 0 := by by_cases h : K S T = 0; exact h; exact absurd h hne
      rw [h0]; simp
  have hsum := sumList_le (L := B) (fun S hS =>
    sumList_le (L := B) (fun T hT => hpair S hS T hT))
  rw [sumList_congr (fun S _ => sumList_mul_left (2 * (M : Int)) B _), sumList_mul_left] at hsum
  have hrhs : sumList B (fun S => sumList B (fun T =>
        if decide (K S T ≠ 0) then A S * (w S * w S) + A T * (w T * w T) else 0)) ≤
      2 * (M : Int) * sumList B (fun S => A S * (w S * w S)) := by
    have hsplit : ∀ S ∈ B, ∀ T ∈ B,
        (if decide (K S T ≠ 0) then A S * (w S * w S) + A T * (w T * w T) else 0) =
        (if decide (K S T ≠ 0) then A S * (w S * w S) else 0) +
        (if decide (K S T ≠ 0) then A T * (w T * w T) else 0) := by
      intro S _ T _; split <;> simp
    rw [sumList_congr (fun S hS => sumList_congr (fun T hT => hsplit S hS T hT)),
        sumList_congr (fun S _ => sumList_add B _ _), sumList_add]
    have hsym_sum : sumList B (fun S => sumList B (fun T =>
          if decide (K S T ≠ 0) then A T * (w T * w T) else 0)) =
        sumList B (fun S => sumList B (fun T =>
          if decide (K S T ≠ 0) then A S * (w S * w S) else 0)) := by
      rw [sumList_swap]
      apply sumList_congr; intro S hS
      apply sumList_congr; intro T hT
      rw [hKsym T hT S hS]
    rw [hsym_sum]
    have hbound1 : sumList B (fun S => sumList B (fun T =>
          if decide (K S T ≠ 0) then A S * (w S * w S) else 0)) ≤
        (M : Int) * sumList B (fun S => A S * (w S * w S)) := by
      rw [← sumList_mul_left]
      apply sumList_le; intro S hS
      have hcnt : sumList B (fun T => if decide (K S T ≠ 0) then A S * (w S * w S) else 0) =
          ((B.filter (fun T => decide (K S T ≠ 0))).length : Int) * (A S * (w S * w S)) := by
        have hgo : ∀ L : List (List Nat), ∀ p : List Nat → Bool, ∀ c : Int,
            sumList L (fun x => if p x then c else 0) = ((L.filter p).length : Int) * c := by
          intro L p c; induction L with
          | nil => simp [sumList]
          | cons x xs ih =>
            simp only [sumList_cons, List.filter_cons]
            cases p x <;> simp [ih, Int.add_mul] <;> omega
        exact hgo B _ _
      rw [hcnt]
      have hle : ((B.filter (fun T => decide (K S T ≠ 0))).length : Int) ≤ (M : Int) :=
        Int.ofNat_le.mpr (hdeg S hS)
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (hAnn S hS) (sq_nonneg _))
    have h2M : 2 * (M : Int) * sumList B (fun S => A S * (w S * w S)) =
        (M : Int) * sumList B (fun S => A S * (w S * w S)) +
        (M : Int) * sumList B (fun S => A S * (w S * w S)) := by
      have h2 : (2 : Int) * (M : Int) = (M : Int) + (M : Int) := by omega
      rw [h2, Int.add_mul]
    rw [h2M]; omega
  have hcomb : 2 * (M : Int) * sumList B (fun S => sumList B (fun T => K S T * w S * w T)) ≤
      2 * (M : Int) * sumList B (fun S => A S * (w S * w S)) := Int.le_trans hsum hrhs
  exact Int.le_of_mul_le_mul_left hcomb (by omega)

/-- **MAIN THEOREM (UNIVERSAL CRITICAL-DIAGONAL LASSERRE/SoS LINEAR BLINDNESS — ALL `k ≥ 4`):**
    For EVERY `k ≥ 4` and EVERY `N : Nat`, the vertex-completed, top-level cumulant-lifted
    moment function `muCrit k N (Q_crit k)` is a valid nonnegative Order-`(k - 1)` (Degree-`(2k - 2)`)
    Lasserre pseudodistribution on `H_k(N)` at denominator `D = 4 * Q_crit k * (1 + Q_crit k)^(2*(k-1))`
    with exact linear objective:
      `(1 + Q_crit k) * sumObjLasserre N μ = N * D`,
    i.e., **`L_{k-1}(H_k(N)) ≥ L_{k-1}^+(H_k(N)) ≥ N / (1 + Q_crit k)` for EVERY `k ≥ 4` and EVERY `N`!** -/
theorem lasserre_k_minus_1_linear_blindness (k N : Nat) (hk : 4 ≤ k) :
    let Q := Q_crit k
    let D := 4 * Q * (1 + Q) ^ (2 * (k - 1))
    FeasibleLasserrePos (k - 1) k N D (muCrit k N (Q : Int)) ∧
    ((1 : Int) + (Q : Int)) * sumObjLasserre N (muCrit k N (Q : Int)) = (N : Int) * (D : Int) := by
  intro Q D
  let r := k - 1
  let M := M_crit k
  let qI : Int := (Q : Int)
  let B := subsetsLe N r
  have hMpos : 1 ≤ M := M_crit_pos k
  have hQpos : 1 ≤ Q := Q_crit_pos hk
  have hqIpos : 1 ≤ qI := Int.ofNat_le.mpr hQpos
  have hDpos : 0 < D := Nat.mul_pos (Nat.mul_pos (by omega) hQpos) (Nat.pow_pos (by omega))
  -- 1) Non-negativity of `muCrit`
  have hmu_nn : ∀ U, 0 ≤ muCrit k N qI U := by
    intro U; unfold muCrit muTrunc muBern
    have h1 : 0 ≤ 4 * qI * (if hasKAP k U then 0 else (1 : Int) ^ U.length * (1 + qI) ^ (2 * (k - 1) - U.length)) := by
      apply Int.mul_nonneg (by omega)
      split
      · exact Int.le_refl 0
      · exact Int.mul_nonneg (int_pow_nonneg (by omega) _) (int_pow_nonneg (by omega) _)
    have h2 : 0 ≤ if U.length == 2 * (k - 1) && !(hasKAP k U) then 4 * (orderedC2r k (k - 1) N U : Int) else 0 := by
      split
      · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
      · exact Int.le_refl 0
    exact Int.add_nonneg h1 h2
  -- 2) Normalization `muCrit [] = D`
  have hnorm : muCrit k N qI [] = (D : Int) := by
    have hno : hasKAP k [] = false := hasKAP_false_of_length_lt List.Pairwise.nil (by simp; omega)
    have hne2r : (([] : List Nat).length == 2 * (k - 1)) = false := by
      simp only [List.length_nil]; exact beq_false_of_ne (by omega)
    unfold muCrit muTrunc muBern
    rw [hne2r]
    simp only [hno, Bool.false_eq_true, ite_false, Bool.false_and, Int.add_zero,
      List.length_nil, Int.pow_zero, Int.one_mul, Nat.sub_zero]
    change 4 * qI * (1 + qI) ^ (2 * (k - 1)) = ((4 * Q * (1 + Q) ^ (2 * (k - 1)) : Nat) : Int)
    have hc1 : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
    rw [hc1, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]; rfl
  -- 3) Exact linear objective `(1 + Q) * sumObjLasserre = N * D`
  have hobj : ((1 : Int) + qI) * sumObjLasserre N (muCrit k N qI) = (N : Int) * (D : Int) := by
    unfold sumObjLasserre
    have h1 : ∀ i ∈ List.range N, muCrit k N qI [i] = 4 * qI * (1 + qI) ^ (2 * (k - 1) - 1) := by
      intro i _
      have hno : hasKAP k [i] = false :=
        hasKAP_false_of_length_lt (List.pairwise_singleton _ _) (by simp; omega)
      have hne2r : (([i] : List Nat).length == 2 * (k - 1)) = false := by
        simp only [List.length_singleton]; exact beq_false_of_ne (by omega)
      unfold muCrit muTrunc muBern
      rw [hne2r]
      simp [hno, Int.one_pow]
    rw [sumList_congr h1, sumList_const, List.length_range]
    have hpow : (1 + qI) * (4 * qI * (1 + qI) ^ (2 * (k - 1) - 1)) = (D : Int) := by
      have h2r : 2 * (k - 1) = (2 * (k - 1) - 1) + 1 := by omega
      change (1 + qI) * (4 * qI * (1 + qI) ^ (2 * (k - 1) - 1)) = ((4 * Q * (1 + Q) ^ (2 * (k - 1)) : Nat) : Int)
      have hc1 : (1 : Int) + qI = ((1 + Q : Nat) : Int) := by omega
      rw [hc1, Int.natCast_mul, Int.natCast_mul, Int.natCast_pow]
      conv => rhs; arg 2; rw [h2r]
      rw [Int.pow_succ]
      have h4 : ((4 : Nat) : Int) = 4 := rfl
      rw [h4]; ac_rfl
    calc
      (1 + qI) * ((N : Int) * (4 * qI * (1 + qI) ^ (2 * (k - 1) - 1)))
        = (N : Int) * ((1 + qI) * (4 * qI * (1 + qI) ^ (2 * (k - 1) - 1))) := by ac_rfl
      _ = (N : Int) * (D : Int) := by rw [hpow]
  refine ⟨⟨⟨hDpos, hnorm, ?_, ?_⟩, hmu_nn⟩, hobj⟩
  · -- 4) Exact vanishing on every `k`-AP-containing set `U`!
    intro U _ _ _ hkap
    unfold muCrit muTrunc; simp [hkap]
  · -- 5) Unconditional PSDness `0 ≤ quadLasserre (k - 1) N (muCrit k N qI) v`!
    intro v
    let w := vHat r N 1 qI v
    -- Decompose `quadLasserre muCrit = 4 * qI * (quad muBern - quad deltaTrunc) + quad liftTerm`!
    have hdecomp : quadLasserre r N (muCrit k N qI) v =
        4 * qI * quadLasserre r N (muBern r 1 qI) v
        - 4 * qI * quadLasserre r N (deltaTrunc r k 1 qI) v
        + quadLasserre r N (liftTerm k N) v := by
      unfold quadLasserre
      rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_sub, ← sumList_add]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_sub, ← sumList_add]
      apply sumList_congr; intro J _
      unfold muCrit liftTerm muTrunc muBern deltaTrunc
      by_cases hkap : hasKAP k (unionSorted I J) = true
      · simp only [hkap, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
          Int.add_zero, Int.mul_zero]
        omega
      · have hkapf : hasKAP k (unionSorted I J) = false := by
          cases h : hasKAP k (unionSorted I J) <;> simp_all
        simp only [hkapf, Bool.false_eq_true, ite_false, Int.mul_zero, Int.sub_zero]
        rw [Int.mul_add]
        have e1 : v I * v J * (4 * qI * ((1 : Int) ^ (unionSorted I J).length * (1 + qI) ^ (2 * (k - 1) - (unionSorted I J).length))) =
            4 * qI * (v I * v J * ((1 : Int) ^ (unionSorted I J).length * (1 + qI) ^ (2 * (k - 1) - (unionSorted I J).length))) := by ac_rfl
        dsimp only [r]; rw [e1]
    rw [hdecomp, bern_walsh_diag, walsh_perturbation_identity, quad_liftTerm_eq hk qI v]
    -- Simplify `4 * qI * ∑ (1 * qI)^|S| w^2 = ∑ 4 * qI^(|S|+1) w^2`!
    have hdiag : 4 * qI * sumList B (fun S => (1 * qI) ^ S.length * (w S * w S)) =
        sumList B (fun S => 2 * qI ^ (S.length + 1) * (w S * w S)) +
        sumList B (fun S => if S.length == 1 then 2 * qI ^ 2 * (w S * w S) else 0) +
        sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) +
        sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) +
        sumList B (fun S => if S.length ≠ 1 ∧ S.length ≠ r then 2 * qI ^ (S.length + 1) * (w S * w S) else 0) := by
      rw [← sumList_mul_left, ← sumList_add, ← sumList_add, ← sumList_add, ← sumList_add]
      apply sumList_congr; intro S _
      rw [Int.one_mul]
      have hpow : 4 * qI * (qI ^ S.length * (w S * w S)) = 4 * qI ^ (S.length + 1) * (w S * w S) := by
        rw [Int.pow_succ]; ac_rfl
      rw [hpow]
      have h4_eq : ∀ c : Int, 4 * c = 2 * c + 2 * c := fun c => by omega
      have h2_eq : ∀ c : Int, 2 * c = c + c := fun c => by omega
      by_cases h1 : S.length = 1
      · have h1nr : (1 : Nat) ≠ r := by omega
        simp [h1, h1nr, Int.mul_assoc]
        exact h4_eq (qI ^ 2 * (w S * w S))
      · by_cases hr' : S.length = r
        · have hrn1 : r ≠ 1 := by omega
          simp [hr', hrn1, Int.mul_assoc]
          have hA := h4_eq (qI ^ (r + 1) * (w S * w S))
          have hB := h2_eq (qI ^ (r + 1) * (w S * w S))
          omega
        · simp [beq_false_of_ne h1, beq_false_of_ne hr', h1, hr', Int.mul_assoc]
          exact h4_eq (qI ^ (S.length + 1) * (w S * w S))
    -- Define the 3 symmetric residual kernels `K1, K2, K3`!
    let K1 (S T : List Nat) : Int :=
      if (S.length == 1 && T.length == r) || (S.length == r && T.length == 1) then 0
      else 4 * qI * walshPerturbCoeff k 1 qI S T
    let K2 (T1 T2 : List Nat) : Int :=
      if T1.length == r && T2.length == r &&
          !((unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2))) then
        8 * (compCountPair k N T1 T2 : Int)
      else 0
    let K3 (T1 T2 : List Nat) : Int :=
      if T1.length == r && T2.length == r &&
          (unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2)) then
        -(4 * (crossC2r k r N T1 T2 : Int))
      else 0
    -- Exact algebraic identity: `quad = Q1Crit + spare_other + (D1 - ∑ K1) + (D2 - ∑ K2) + (D3 - ∑ K3)`!
    have halg :
        4 * qI * sumList B (fun S => (1 * qI) ^ S.length * (w S * w S))
        - 4 * qI * sumList B (fun S => sumList B (fun T => walshPerturbCoeff k 1 qI S T * w S * w T))
        + (8 * sumList B (fun T1 => sumList B (fun T2 =>
            if T1.length == r && T2.length == r &&
                (unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2)) then
              (compCountPair k N T1 T2 : Int) * w T1 * w T2 else 0))
          + 4 * sumList B (fun T1 => sumList B (fun T2 =>
            if T1.length == r && T2.length == r &&
                (unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2)) then
              (crossC2r k r N T1 T2 : Int) * w T1 * w T2 else 0))) =
        Q1Crit k N qI v
        + sumList B (fun S => if S.length ≠ 1 ∧ S.length ≠ r then 2 * qI ^ (S.length + 1) * (w S * w S) else 0)
        + (sumList B (fun S => 2 * qI ^ (S.length + 1) * (w S * w S))
            - sumList B (fun S => sumList B (fun T => K1 S T * w S * w T)))
        + (sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0)
            - sumList B (fun T1 => sumList B (fun T2 => K2 T1 T2 * w T1 * w T2)))
        + (sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0)
            - sumList B (fun T1 => sumList B (fun T2 => K3 T1 T2 * w T1 * w T2))) := by
      rw [hdiag, Q1Crit_expand hk qI v]
      -- Split `4*qI*∑ C = 4*qI*∑_{(1,r)∨(r,1)} C + ∑ K1`!
      have hK1_sp : 4 * qI * sumList B (fun S => sumList B (fun T => walshPerturbCoeff k 1 qI S T * w S * w T)) =
          4 * qI * sumList B (fun S => sumList B (fun T =>
            if (S.length == 1 && T.length == r) || (S.length == r && T.length == 1) then
              walshPerturbCoeff k 1 qI S T * w S * w T else 0))
          + sumList B (fun S => sumList B (fun T => K1 S T * w S * w T)) := by
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
        apply sumList_congr; intro S _
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
        apply sumList_congr; intro T _
        dsimp only [K1]
        by_cases hc : ((S.length == 1 && T.length == r) || (S.length == r && T.length == 1)) = true
        · simp [hc]
        · simp only [hc, Bool.false_eq_true, ite_false, Int.mul_zero, Int.zero_add]; ac_rfl
      -- Split `8*∑_{|T1|=|T2|=r} compCountPair = 8*∑_{disj,free} compCountPair + ∑ K2`!
      have hK2_sp : 8 * sumList B (fun T1 => sumList B (fun T2 =>
            if T1.length == r && T2.length == r then
              (compCountPair k N T1 T2 : Int) * w T1 * w T2 else 0)) =
          8 * sumList B (fun T1 => sumList B (fun T2 =>
            if T1.length == r && T2.length == r &&
                (unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2)) then
              (compCountPair k N T1 T2 : Int) * w T1 * w T2 else 0))
          + sumList B (fun T1 => sumList B (fun T2 => K2 T1 T2 * w T1 * w T2)) := by
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
        apply sumList_congr; intro T1 _
        rw [← sumList_mul_left, ← sumList_mul_left, ← sumList_add]
        apply sumList_congr; intro T2 _
        dsimp only [K2]
        cases (T1.length == r && T2.length == r) <;>
        cases ((unionSorted T1 T2).length == 2 * r) <;>
        cases (!(hasKAP k (unionSorted T1 T2))) <;>
        simp <;> ac_rfl
      -- Rewrite `- ∑ K3 = + 4 * ∑ crossC2r`!
      have hK3_eq : -sumList B (fun T1 => sumList B (fun T2 => K3 T1 T2 * w T1 * w T2)) =
          4 * sumList B (fun T1 => sumList B (fun T2 =>
            if T1.length == r && T2.length == r &&
                (unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2)) then
              (crossC2r k r N T1 T2 : Int) * w T1 * w T2 else 0)) := by
        rw [← sumList_mul_left]
        have hneg : ∀ L : List (List Nat), ∀ f : List Nat → Int,
            -sumList L f = sumList L (fun x => -f x) := by
          intro L f; induction L with | nil => rfl | cons x xs ih => simp only [sumList_cons]; rw [Int.neg_add, ih]
        rw [hneg]
        apply sumList_congr; intro T1 _
        rw [hneg, ← sumList_mul_left]
        apply sumList_congr; intro T2 _
        dsimp only [K3]
        split
        · have : -(-(4 * (crossC2r k r N T1 T2 : Int)) * w T1 * w T2) =
              4 * ((crossC2r k r N T1 T2 : Int) * w T1 * w T2) := by
            have e1 : -(4 * (crossC2r k r N T1 T2 : Int)) * w T1 * w T2 =
                -(4 * ((crossC2r k r N T1 T2 : Int) * w T1 * w T2)) := by
              rw [Int.neg_mul, Int.neg_mul]; congr 1; ac_rfl
            rw [e1]; omega
          exact this
        · simp
      rw [hK1_sp, hK2_sp, ← hK3_eq]
      dsimp only [r, B, w]
      omega
    rw [halg]
    -- Show each of the 5 terms is `≥ 0`!
    have hT0 : 0 ≤ Q1Crit k N qI v := Q1Crit_nonneg k N qI v
    have hT_spare : 0 ≤ sumList B (fun S => if S.length ≠ 1 ∧ S.length ≠ r then 2 * qI ^ (S.length + 1) * (w S * w S) else 0) := by
      apply sumList_nonneg; intro S _
      split
      · exact Int.mul_nonneg (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) _)) (sq_nonneg _)
      · exact Int.le_refl 0
    -- Term 1: `∑ K1 * w * w ≤ ∑ 2 * qI^(|S|+1) * w^2`!
    have hT1 : sumList B (fun S => sumList B (fun T => K1 S T * w S * w T)) ≤
        sumList B (fun S => 2 * qI ^ (S.length + 1) * (w S * w S)) := by
      apply sum_symm_amgm_le M hMpos (fun S => 2 * qI ^ (S.length + 1)) K1 w
      · intro S _; exact Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) _)
      · intro S _ T _
        dsimp only [K1]
        rw [Bool.or_comm, Bool.and_comm (S.length == 1), Bool.and_comm (S.length == r), walshPerturbCoeff_symm]
      · intro S hS
        apply row_count_le_M_crit hS
        intro T hT hne
        rw [decide_eq_true_eq] at hne
        dsimp only [K1] at hne
        by_cases h1r : (S.length == 1 && T.length == r) || (S.length == r && T.length == 1)
        · simp [h1r] at hne
        · simp only [h1r, Bool.false_eq_true, ite_false] at hne
          have hCne : walshPerturbCoeff k 1 qI S T ≠ 0 := fun h0 => hne (by rw [h0, Int.mul_zero])
          have hnot1r : ¬ (S.length = 1 ∧ T.length = r) := by
            rintro ⟨h1, h2⟩; apply h1r; simp [h1, h2]
          exact non1r_walsh_mem_tuplesLe hk qI hS hT hCne hnot1r
      · intro S hS T hT hne
        dsimp only [K1] at hne ⊢
        by_cases h1r : (S.length == 1 && T.length == r) || (S.length == r && T.length == 1)
        · simp [h1r] at hne
        · simp only [h1r, Bool.false_eq_true, ite_false] at hne ⊢
          have hCne : walshPerturbCoeff k 1 qI S T ≠ 0 := fun h0 => hne (by rw [h0, Int.mul_zero])
          have hSspec := mem_subsetsLe_iff.mp hS
          have hTspec := mem_subsetsLe_iff.mp hT
          have hUge := length_unionSorted_ge_k_of_walshPerturbCoeff_ne_zero (by omega) (1 : Int) qI hSspec.2.1 hTspec.2.1 hCne
          have hsum := unionSorted_length_add_interSorted_length S T
          let c := (interSorted S T).length
          have hc_le : c ≤ r := by
            have := (interSorted_length_le_of_sublist (I := S) (J := T) (S := S) (T := T)
              hSspec.2.1 hTspec.2.1 (List.Sublist.refl S) (List.Sublist.refl T))
            omega
          have hgap2 : 2 * c + 2 ≤ S.length + T.length := by omega
          have hCab := walshPerturbCoeff_abs_bound (k := k) hqIpos hSspec.2.1 hTspec.2.1 hSspec.1 hTspec.1
          -- `|C| ≤ 8^r * q^c ≤ 32^r * q^c`!
          have h832 : (8 : Int) ^ r ≤ (32 : Int) ^ r :=
            int_pow_le_pow_of_le (by omega) (by omega) r
          have hCab' : -( (32 : Int) ^ r * qI ^ c ) ≤ walshPerturbCoeff k 1 qI S T ∧
              walshPerturbCoeff k 1 qI S T ≤ (32 : Int) ^ r * qI ^ c := by
            have hB : (8 : Int) ^ r * qI ^ c ≤ (32 : Int) ^ r * qI ^ c :=
              Int.mul_le_mul_of_nonneg_right h832 (int_pow_nonneg (by omega) _)
            dsimp only [c] at hB ⊢
            exact ⟨by omega, by omega⟩
          -- `|M * 4 * qI * C| ≤ 4 * M * 32^r * qI^(c+1) ≤ 2 * Q * qI^(c+1) = 2 * qI^(c+2)`!
          have hM32 : 4 * (M : Int) * (32 : Int) ^ r ≤ 2 * qI := by
            have hL1 : 1 ≤ L1Bound k r := L1Bound_pos hk
            have hnat : 4 * M * 32 ^ r ≤ 2 * Q := by
              have h48 : 4 * M * 32 ^ r ≤ 8 * M * 32 ^ r :=
                Nat.mul_le_mul_right _ (by omega)
              have h8Q : 8 * M * 32 ^ r ≤ Q := by
                dsimp only [Q, Q_crit, M, r]
                exact Nat.le_trans (by omega : 8 * M_crit k * 32 ^ (k - 1) ≤ 8 * M_crit k * 32 ^ (k - 1) * 1)
                  (Nat.mul_le_mul_left _ hL1)
              omega
            have hcast : ((4 * M * 32 ^ r : Nat) : Int) ≤ ((2 * Q : Nat) : Int) := Int.ofNat_le.mpr hnat
            simpa [Int.natCast_mul, Int.natCast_pow, qI] using hcast
          have hK_le : -(2 * qI ^ (c + 2)) ≤ (M : Int) * (4 * qI * walshPerturbCoeff k 1 qI S T) ∧
              (M : Int) * (4 * qI * walshPerturbCoeff k 1 qI S T) ≤ 2 * qI ^ (c + 2) := by
            have hpos_m : 0 ≤ (M : Int) * (4 * qI) := Int.mul_nonneg (by omega) (by omega)
            have hlo := Int.mul_le_mul_of_nonneg_left hCab'.1 hpos_m
            have hhi := Int.mul_le_mul_of_nonneg_left hCab'.2 hpos_m
            have hbound : (M : Int) * (4 * qI) * ((32 : Int) ^ r * qI ^ c) ≤ 2 * qI ^ (c + 2) := by
              have e1 : (M : Int) * (4 * qI) * ((32 : Int) ^ r * qI ^ c) =
                  (4 * (M : Int) * (32 : Int) ^ r) * (qI * qI ^ c) := by ac_rfl
              have e2 : 2 * qI ^ (c + 2) = (2 * qI) * (qI * qI ^ c) := by
                rw [Int.pow_succ, Int.pow_succ]; ac_rfl
              rw [e1, e2]
              exact Int.mul_le_mul_of_nonneg_right hM32 (Int.mul_nonneg (by omega) (int_pow_nonneg (by omega) _))
            have hneg_e : (M : Int) * (4 * qI) * -((32 : Int) ^ r * qI ^ c) =
                -((M : Int) * (4 * qI) * ((32 : Int) ^ r * qI ^ c)) := Int.mul_neg _ _
            have hassoc : (M : Int) * (4 * qI) * walshPerturbCoeff k 1 qI S T =
                (M : Int) * (4 * qI * walshPerturbCoeff k 1 qI S T) := by ac_rfl
            rw [hassoc] at hlo hhi; rw [hneg_e] at hlo
            exact ⟨by omega, by omega⟩
          -- Square bound: `|x| ≤ B ⇒ x*x ≤ B*B`!
          have hsq_le : ∀ x B0 : Int, -B0 ≤ x → x ≤ B0 → x * x ≤ B0 * B0 := by
            intro x B0 hl hh
            have h1 : 0 ≤ (B0 - x) * (B0 + x) := Int.mul_nonneg (by omega) (by omega)
            have h2 : (B0 - x) * (B0 + x) = B0 * B0 - x * x := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add]
              have : x * B0 = B0 * x := Int.mul_comm _ _; omega
            omega
          have hs1 := hsq_le _ _ hK_le.1 hK_le.2
          have hs2 : (2 * qI ^ (c + 2)) * (2 * qI ^ (c + 2)) ≤
              (2 * qI ^ (S.length + 1)) * (2 * qI ^ (T.length + 1)) := by
            have eL : (2 * qI ^ (c + 2)) * (2 * qI ^ (c + 2)) = 4 * qI ^ (2 * c + 4) := by
              have h4 : (2 : Int) * 2 = 4 := rfl
              have ha : (c + 2) + (c + 2) = 2 * c + 4 := by omega
              calc (2 * qI ^ (c + 2)) * (2 * qI ^ (c + 2))
                  = (2 * 2) * (qI ^ (c + 2) * qI ^ (c + 2)) := by ac_rfl
                _ = 4 * qI ^ (2 * c + 4) := by rw [h4, ← Int.pow_add, ha]
            have eR : (2 * qI ^ (S.length + 1)) * (2 * qI ^ (T.length + 1)) =
                4 * qI ^ (S.length + T.length + 2) := by
              have h4 : (2 : Int) * 2 = 4 := rfl
              have ha : (S.length + 1) + (T.length + 1) = S.length + T.length + 2 := by omega
              calc (2 * qI ^ (S.length + 1)) * (2 * qI ^ (T.length + 1))
                  = (2 * 2) * (qI ^ (S.length + 1) * qI ^ (T.length + 1)) := by ac_rfl
                _ = 4 * qI ^ (S.length + T.length + 2) := by rw [h4, ← Int.pow_add, ha]
            rw [eL, eR]
            exact Int.mul_le_mul_of_nonneg_left (int_pow_le_pow_right hqIpos (by omega)) (by omega)
          exact Int.le_trans hs1 hs2
    -- Term 2: `∑ K2 * w * w ≤ ∑_{|S|=r} qI^(r+1) * w^2`!
    have hT2 : sumList B (fun T1 => sumList B (fun T2 => K2 T1 T2 * w T1 * w T2)) ≤
        sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) := by
      rw [sumList_congr (show ∀ S ∈ B, (if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) =
          (if S.length == r then qI ^ (r + 1) else 0) * (w S * w S) from fun S _ => by split <;> simp)]
      apply sum_symm_amgm_le M hMpos (fun S => if S.length == r then qI ^ (r + 1) else 0) K2 w
      · intro S _; split; exact int_pow_nonneg (by omega) _; exact Int.le_refl 0
      · intro T1 _ T2 _
        dsimp only [K2]
        rw [unionSorted_comm T1 T2, compCountPair_symm k N T1 T2]
        cases (T1.length == r) <;> cases (T2.length == r) <;> simp
      · intro T1 hT1
        apply row_count_le_M_crit hT1
        intro T2 hT2 hne
        rw [decide_eq_true_eq] at hne
        dsimp only [K2] at hne
        split at hne
        · next hcond =>
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond
          have h1len : T1.length = r := beq_iff_eq.mp hcond.1.1
          have h2len : T2.length = r := beq_iff_eq.mp hcond.1.2
          have h1spec := mem_subsetsLe_iff.mp hT1
          have h2spec := mem_subsetsLe_iff.mp hT2
          have hpos : 0 < compCountPair k N T1 T2 := by
            by_cases h0 : compCountPair k N T1 T2 = 0
            · rw [h0] at hne; simp at hne
            · omega
          have hforb : (∃ v, v ∈ T1 ∧ v ∈ T2) ∨ hasKAP k (unionSorted T1 T2) = true := by
            by_cases hkap : hasKAP k (unionSorted T1 T2) = true
            · exact Or.inr hkap
            · left
              have hnotlen : (unionSorted T1 T2).length ≠ 2 * r := by
                intro heq
                have htrue : ((unionSorted T1 T2).length == 2 * r && !(hasKAP k (unionSorted T1 T2))) = true := by
                  simp [heq, show hasKAP k (unionSorted T1 T2) = false by cases h : hasKAP k (unionSorted T1 T2) <;> simp_all]
                rw [htrue] at hcond; cases hcond.2
              have hsum := unionSorted_length_add_interSorted_length T1 T2
              have hint_pos : 1 ≤ (interSorted T1 T2).length := by omega
              cases hi : interSorted T1 T2 with
              | nil => rw [hi] at hint_pos; simp at hint_pos
              | cons v _ =>
                have hv : v ∈ interSorted T1 T2 := by rw [hi]; exact List.mem_cons_self ..
                exact ⟨v, (mem_interSorted_iff h1spec.2.1 h2spec.2.1 v).mp hv⟩
          exact forbidden_Q1_mem_tuplesLe hk h1spec.2.1 h2spec.2.1 h1len h2len hpos hforb
        · exact absurd rfl hne
      · intro T1 hT1 T2 hT2 hne
        dsimp only [K2] at hne ⊢
        split at hne
        · next hcond =>
          simp only [hcond, ite_true]
          rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
          have h1len : T1.length = r := beq_iff_eq.mp hcond.1.1
          have h2len : T2.length = r := beq_iff_eq.mp hcond.1.2
          simp only [h1len, h2len, beq_self_eq_true, ite_true]
          have h1spec := mem_subsetsLe_iff.mp hT1
          have hcc := compCountPair_le_L1 (N := N) (T2 := T2) hk h1spec.2.1 h1len
          have hlin : (M : Int) * (8 * (compCountPair k N T1 T2 : Int)) ≤ qI ^ (r + 1) := by
            have hnat : M * (8 * compCountPair k N T1 T2) ≤ Q := by
              have h1 : M * (8 * compCountPair k N T1 T2) ≤ 8 * M * L1Bound k r := by
                have e1 : M * (8 * compCountPair k N T1 T2) = (8 * M) * compCountPair k N T1 T2 := by ac_rfl
                rw [e1]; exact Nat.mul_le_mul_left _ hcc
              have h32 : 1 ≤ 32 ^ r := Nat.pow_pos (by omega)
              have h2 : 8 * M * L1Bound k r ≤ Q := by
                dsimp only [Q, Q_crit, M, r]
                have e2 : 8 * M_crit k * 32 ^ (k - 1) * L1Bound k (k - 1) =
                    (8 * M_crit k * L1Bound k (k - 1)) * 32 ^ (k - 1) := by ac_rfl
                rw [e2]
                exact Nat.le_trans (by omega : 8 * M_crit k * L1Bound k (k - 1) ≤ (8 * M_crit k * L1Bound k (k - 1)) * 1)
                  (Nat.mul_le_mul_left _ h32)
              exact Nat.le_trans h1 h2
            have hcast : ((M * (8 * compCountPair k N T1 T2) : Nat) : Int) ≤ qI := Int.ofNat_le.mpr hnat
            have hpow : qI ≤ qI ^ (r + 1) := by
              have := int_pow_le_pow_right hqIpos (show 1 ≤ r + 1 by omega)
              simpa [Int.pow_one] using this
            simpa [Int.natCast_mul] using Int.le_trans hcast hpow
          exact Int.mul_le_mul hlin hlin (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (int_pow_nonneg (by omega) _)
        · exact absurd rfl hne
    -- Term 3: `∑ K3 * w * w ≤ ∑_{|S|=r} qI^(r+1) * w^2`!
    have hT3 : sumList B (fun T1 => sumList B (fun T2 => K3 T1 T2 * w T1 * w T2)) ≤
        sumList B (fun S => if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) := by
      rw [sumList_congr (show ∀ S ∈ B, (if S.length == r then qI ^ (r + 1) * (w S * w S) else 0) =
          (if S.length == r then qI ^ (r + 1) else 0) * (w S * w S) from fun S _ => by split <;> simp)]
      apply sum_symm_amgm_le M hMpos (fun S => if S.length == r then qI ^ (r + 1) else 0) K3 w
      · intro S _; split; exact int_pow_nonneg (by omega) _; exact Int.le_refl 0
      · intro T1 _ T2 _
        dsimp only [K3]
        have hcr_sym : crossC2r k r N T1 T2 = crossC2r k r N T2 T1 := by
          unfold crossC2r
          rw [unionSorted_comm T1 T2]
          congr 1
          apply List.filter_congr; intro X _
          exact Bool.and_comm _ _
        rw [unionSorted_comm T1 T2, hcr_sym]
        cases (T1.length == r) <;> cases (T2.length == r) <;> simp
      · intro T1 hT1
        apply row_count_le_M_crit hT1
        intro T2 hT2 hne
        rw [decide_eq_true_eq] at hne
        dsimp only [K3] at hne
        split at hne
        · next hcond =>
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
          have h1len : T1.length = r := beq_iff_eq.mp hcond.1.1.1
          have h2len : T2.length = r := beq_iff_eq.mp hcond.1.1.2
          have hUlen : (unionSorted T1 T2).length = 2 * r := beq_iff_eq.mp hcond.1.2
          have h1spec := mem_subsetsLe_iff.mp hT1
          have h2spec := mem_subsetsLe_iff.mp hT2
          have hsum := unionSorted_length_add_interSorted_length T1 T2
          have hint0 : (interSorted T1 T2).length = 0 := by omega
          have hdisj : ∀ x, x ∈ T1 → x ∉ T2 := by
            intro x hx1 hx2
            have hin : x ∈ interSorted T1 T2 := (mem_interSorted_iff h1spec.2.1 h2spec.2.1 x).mpr ⟨hx1, hx2⟩
            cases hi : interSorted T1 T2 with
            | nil => rw [hi] at hin; cases hin
            | cons _ _ => rw [hi] at hint0; simp at hint0
          have hpos : 0 < crossC2r k r N T1 T2 := by
            by_cases h0 : crossC2r k r N T1 T2 = 0
            · rw [h0] at hne; simp at hne
            · omega
          exact crossC2r_mem_tuplesLe hk h1spec.2.1 h2spec.2.1 h1len h2len hdisj hpos
        · exact absurd rfl hne
      · intro T1 hT1 T2 hT2 hne
        dsimp only [K3] at hne ⊢
        split at hne
        · next hcond =>
          simp only [hcond, ite_true]
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hcond
          have h1len : T1.length = r := beq_iff_eq.mp hcond.1.1.1
          have h2len : T2.length = r := beq_iff_eq.mp hcond.1.1.2
          have hUlen : (unionSorted T1 T2).length = 2 * r := beq_iff_eq.mp hcond.1.2
          simp only [h1len, h2len, beq_self_eq_true, ite_true]
          have h1spec := mem_subsetsLe_iff.mp hT1
          have h2spec := mem_subsetsLe_iff.mp hT2
          have hsum := unionSorted_length_add_interSorted_length T1 T2
          have hint0 : (interSorted T1 T2).length = 0 := by omega
          have hdisj : ∀ x, x ∈ T1 → x ∉ T2 := by
            intro x hx1 hx2
            have hin : x ∈ interSorted T1 T2 := (mem_interSorted_iff h1spec.2.1 h2spec.2.1 x).mpr ⟨hx1, hx2⟩
            cases hi : interSorted T1 T2 with
            | nil => rw [hi] at hin; cases hin
            | cons _ _ => rw [hi] at hint0; simp at hint0
          have hcr := crossC2r_le_bound (N := N) hk h1spec.2.1 h2spec.2.1 h1len h2len hdisj
          have hlin : (M : Int) * (4 * (crossC2r k r N T1 T2 : Int)) ≤ qI ^ (r + 1) := by
            have hnat : M * (4 * crossC2r k r N T1 T2) ≤ Q := by
              have h1 : M * (4 * crossC2r k r N T1 T2) ≤ 4 * M * 4 ^ r * L1Bound k r := by
                have e1 : M * (4 * crossC2r k r N T1 T2) = (4 * M) * crossC2r k r N T1 T2 := by ac_rfl
                have e2 : 4 * M * 4 ^ r * L1Bound k r = (4 * M) * (4 ^ r * L1Bound k r) := by ac_rfl
                rw [e1, e2]; exact Nat.mul_le_mul_left _ hcr
              have h432 : 4 ^ r ≤ 32 ^ r := Nat.pow_le_pow_left (by omega) r
              have h2 : 4 * M * 4 ^ r * L1Bound k r ≤ Q := by
                dsimp only [Q, Q_crit, M, r]
                have e1 : 4 * M_crit k * 4 ^ (k - 1) * L1Bound k (k - 1) ≤ 8 * M_crit k * 4 ^ (k - 1) * L1Bound k (k - 1) := by
                  have h48 : 4 * M_crit k ≤ 8 * M_crit k := by omega
                  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h48)
                have e2 : 8 * M_crit k * 4 ^ (k - 1) * L1Bound k (k - 1) ≤ 8 * M_crit k * 32 ^ (k - 1) * L1Bound k (k - 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h432)
                exact Nat.le_trans e1 e2
              exact Nat.le_trans h1 h2
            have hcast : ((M * (4 * crossC2r k r N T1 T2) : Nat) : Int) ≤ qI := Int.ofNat_le.mpr hnat
            have hpow : qI ≤ qI ^ (r + 1) := by
              have := int_pow_le_pow_right hqIpos (show 1 ≤ r + 1 by omega)
              simpa [Int.pow_one] using this
            simpa [Int.natCast_mul] using Int.le_trans hcast hpow
          -- Note `((-x) * (-x) = x * x)`!
          have hneg_sq : (M : Int) * -(4 * (crossC2r k r N T1 T2 : Int)) *
              ((M : Int) * -(4 * (crossC2r k r N T1 T2 : Int))) =
              ((M : Int) * (4 * (crossC2r k r N T1 T2 : Int))) *
              ((M : Int) * (4 * (crossC2r k r N T1 T2 : Int))) := by
            rw [Int.mul_neg, Int.neg_mul_neg]
          rw [hneg_sq]
          exact Int.mul_le_mul hlin hlin (Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.natCast_nonneg _)))
            (int_pow_nonneg (by omega) _)
        · exact absurd rfl hne
    omega

/-! ## Section 6. Flagship Corollaries: First-Ever Degree-8 SoS on `H_5(N)` & Degree-10 SoS on `H_6(N)` -/

/-- **COROLLARY 1 (FIRST UNCONDITIONAL DEGREE-8 SoS LINEAR BARRIER ON `H_5(N)`):**
    For EVERY `N : Nat`, `L_4(H_5(N)) ≥ L_4^+(H_5(N)) ≥ N / (1 + Q_crit 5)`! -/
theorem lasserre4_H5_linear_all_N (N : Nat) :
    let Q := Q_crit 5
    let D := 4 * Q * (1 + Q) ^ 8
    FeasibleLasserrePos 4 5 N D (muCrit 5 N (Q : Int)) ∧
    ((1 : Int) + (Q : Int)) * sumObjLasserre N (muCrit 5 N (Q : Int)) = (N : Int) * (D : Int) :=
  lasserre_k_minus_1_linear_blindness 5 N (by decide)

/-- **COROLLARY 2 (FIRST UNCONDITIONAL DEGREE-10 SoS LINEAR BARRIER ON `H_6(N)`):**
    For EVERY `N : Nat`, `L_5(H_6(N)) ≥ L_5^+(H_6(N)) ≥ N / (1 + Q_crit 6)`! -/
theorem lasserre5_H6_linear_all_N (N : Nat) :
    let Q := Q_crit 6
    let D := 4 * Q * (1 + Q) ^ 10
    FeasibleLasserrePos 5 6 N D (muCrit 6 N (Q : Int)) ∧
    ((1 : Int) + (Q : Int)) * sumObjLasserre N (muCrit 6 N (Q : Int)) = (N : Int) * (D : Int) :=
  lasserre_k_minus_1_linear_blindness 6 N (by decide)

/-- **COROLLARY 3 (BASE CASE `k = 4, r = 3` RECOVERED FROM UNIVERSAL THEOREM):**
    For EVERY `N : Nat`, `L_3(H_4(N)) ≥ L_3^+(H_4(N)) ≥ N / (1 + Q_crit 4)`! -/
theorem lasserre3_H4_from_universal (N : Nat) :
    let Q := Q_crit 4
    let D := 4 * Q * (1 + Q) ^ 6
    FeasibleLasserrePos 3 4 N D (muCrit 4 N (Q : Int)) ∧
    ((1 : Int) + (Q : Int)) * sumObjLasserre N (muCrit 4 N (Q : Int)) = (N : Int) * (D : Int) :=
  lasserre_k_minus_1_linear_blindness 4 N (by decide)

/-- **COROLLARY 4 (POSITIVE LINEAR DENSITY FOR EVERY `k ≥ 4`):**
    Explicitly packages `∃ c > 0, ∀ N, ∃ D > 0, ∃ μ, FeasibleLasserrePos (k-1) k N D μ ∧ c * obj = N * D`. -/
theorem lasserre_critical_diagonal_all_k_ge_4 (k : Nat) (hk : 4 ≤ k) :
    ∃ c : Nat, 1 ≤ c ∧ ∀ N : Nat, ∃ D : Nat, ∃ μ : List Nat → Int,
      FeasibleLasserrePos (k - 1) k N D μ ∧
      (c : Int) * sumObjLasserre N μ = (N : Int) * (D : Int) :=
  ⟨1 + Q_crit k, by have := Q_crit_pos hk; omega, fun N =>
    ⟨4 * Q_crit k * (1 + Q_crit k) ^ (2 * (k - 1)), muCrit k N (Q_crit k : Int),
      by
        have h := lasserre_k_minus_1_linear_blindness k N hk
        refine ⟨h.1, ?_⟩
        have hc : ((1 + Q_crit k : Nat) : Int) = (1 : Int) + (Q_crit k : Int) := by omega
        rw [hc]; exact h.2⟩⟩

end LasserreKMinus1Barrier
