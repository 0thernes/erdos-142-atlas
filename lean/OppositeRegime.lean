import IntervalMaximum
import IntervalLaws

/-!
# Opposite-Regime Exact Formula (P1 Proposition 5.16, general `k ≥ 3`)

Zero-Mathlib Lean 4.35.0 proof of P1 Proposition 5.16 for ALL integers `k ≥ 3` and
ALL `1 ≤ N ≤ 2 * k`:
- `r k N = N` if `N < k`,
- `r k N = N - 1` if `k ≤ N ≤ 2 * k - 2`, or `N = 2 * k - 1` with `k` odd,
- `r k N = N - 2` if (`N = 2 * k - 1` with `k` even) or `N = 2 * k`.

No `sorry`, no `native_decide`, no custom axioms.
-/

namespace OppositeRegime

open Erdos142Patched

/-- A `Nodup` list in `[0, N)` missing an element `x < N` has length at most `N - 1`. -/
private theorem length_le_sub_one_of_not_mem {S : List Nat} {N x : Nat}
    (hnodup : S.Nodup) (hbound : ∀ y ∈ S, y < N) (hx : x < N) (hnot : x ∉ S) :
    S.length ≤ N - 1 := by
  have hsub : S ⊆ (List.range N).erase x := by
    intro y hy
    have hne : y ≠ x := fun h => hnot (h ▸ hy)
    exact List.nodup_range.mem_erase_iff.mpr ⟨hne, List.mem_range.mpr (hbound y hy)⟩
  have hle := hnodup.length_le_of_subset hsub
  have hmem : x ∈ List.range N := List.mem_range.mpr hx
  rw [List.length_erase_of_mem hmem, List.length_range] at hle
  exact hle

/-- A `Nodup` list in `[0, N)` missing two distinct elements `x, y < N` has length at most `N - 2`. -/
private theorem length_le_sub_two_of_not_mem {S : List Nat} {N x y : Nat}
    (hnodup : S.Nodup) (hbound : ∀ z ∈ S, z < N)
    (hx : x < N) (hy : y < N) (hxy : x ≠ y) (hnotx : x ∉ S) (hnoty : y ∉ S) :
    S.length ≤ N - 2 := by
  have hsub : S ⊆ ((List.range N).erase x).erase y := by
    intro z hz
    have hne_y : z ≠ y := fun h => hnoty (h ▸ hz)
    have hne_x : z ≠ x := fun h => hnotx (h ▸ hz)
    have hnd1 : ((List.range N).erase x).Nodup := List.Nodup.erase x List.nodup_range
    apply hnd1.mem_erase_iff.mpr
    refine ⟨hne_y, List.nodup_range.mem_erase_iff.mpr ⟨hne_x, List.mem_range.mpr (hbound z hz)⟩⟩
  have hle := hnodup.length_le_of_subset hsub
  have hmx : x ∈ List.range N := List.mem_range.mpr hx
  have hmy : y ∈ (List.range N).erase x :=
    List.nodup_range.mem_erase_iff.mpr ⟨hxy.symm, List.mem_range.mpr hy⟩
  rw [List.length_erase_of_mem hmy, List.length_erase_of_mem hmx, List.length_range] at hle
  omega

/-- Any `k`-AP-free list cannot contain all of `a, a+d, ..., a+(k-1)*d` (`d > 0`),
    so it omits some element of that progression. Constructive by induction on `k`. -/
private theorem exists_omitted_in_ap {k a d : Nat} {S : List Nat}
    (hfree : APFreeList k S) (hd : 0 < d) :
    ∃ i < k, a + i * d ∉ S := by
  suffices h : ∀ m, (∃ i < m, a + i * d ∉ S) ∨ (∀ i < m, a + i * d ∈ S) by
    cases h k with
    | inl hex => exact hex
    | inr hall => exact False.elim (hfree a d hd hall)
  intro m
  induction m with
  | zero =>
    right
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    cases ih with
    | inl hex =>
      obtain ⟨i, hi, hnot⟩ := hex
      exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hnot⟩
    | inr hall =>
      by_cases hm : a + m * d ∈ S
      · right
        intro i hi
        by_cases heq : i = m
        · subst heq; exact hm
        · exact hall i (by omega)
      · exact Or.inl ⟨m, Nat.lt_succ_self m, hm⟩

/-- Every `k`-AP-free subset of `[0, N)` with `k ≤ N` omits at least one element of `[0, k)`. -/
private theorem r_le_sub_one_of_ge {k N : Nat} (hk : 1 ≤ k) (hN : k ≤ N) :
    r k N ≤ N - 1 := by
  obtain ⟨S, hS, hcard⟩ := interval_r_attained hk N
  obtain ⟨i, hi, hnot⟩ := exists_omitted_in_ap (a := 0) (d := 1) hS.2.2 (by decide)
  rw [Nat.zero_add, Nat.mul_one] at hnot
  rw [← hcard]
  exact length_le_sub_one_of_not_mem hS.1 hS.2.1 (by omega) hnot

/-- Case 1: `N < k` implies `r k N = N`. -/
theorem r_eq_N_of_lt {k N : Nat} (h : N < k) : r k N = N :=
  interval_r_short h

/-- Case 2: `k ≤ N ≤ 2 * k - 2` (with `k ≥ 2`) implies `r k N = N - 1`. -/
theorem r_eq_sub_one_mid {k N : Nat} (hk : 2 ≤ k) (hlo : k ≤ N) (hhi : N ≤ 2 * k - 2) :
    r k N = N - 1 := by
  have hup : r k N ≤ N - 1 := r_le_sub_one_of_ge (by omega) hlo
  let S := (List.range N).erase (k - 1)
  have hnodup : S.Nodup := List.Nodup.erase (k - 1) List.nodup_range
  have hbound : ∀ x ∈ S, x < N := fun x hx =>
    List.mem_range.mp (List.mem_of_mem_erase hx)
  have hfree : APFreeList k S := by
    intro a d hd hall
    have hlast : a + (k - 1) * d < N := hbound _ (hall (k - 1) (by omega))
    by_cases hd2 : 2 ≤ d
    · have hmul : (k - 1) * 2 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd2
      omega
    · have hd1 : d = 1 := by omega
      subst hd1
      have ha : a ≤ k - 1 := by omega
      have hi : (k - 1) - a < k := by omega
      have hmem := hall ((k - 1) - a) hi
      have heq : a + ((k - 1) - a) * 1 = k - 1 := by omega
      rw [heq] at hmem
      have hne := (List.nodup_range.mem_erase_iff.mp hmem).1
      exact hne rfl
  have hlen : S.length = N - 1 := by
    dsimp [S]
    rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range]
  have hlo' : N - 1 ≤ r k N := by
    rw [← hlen]
    exact interval_length_le_r k N S ⟨hnodup, hbound, hfree⟩
  exact Nat.le_antisymm hup hlo'

/-- Case 3: `N = 2 * k - 1` with `k ≥ 3` odd implies `r k (2 * k - 1) = 2 * k - 2`. -/
theorem r_eq_sub_one_odd {k : Nat} (hk : 3 ≤ k) (hodd : k % 2 = 1) :
    r k (2 * k - 1) = 2 * k - 2 := by
  have hup : r k (2 * k - 1) ≤ 2 * k - 2 := by
    have := r_le_sub_one_of_ge (k := k) (N := 2 * k - 1) (by omega) (by omega)
    omega
  let S := (List.range (2 * k - 1)).erase (k - 1)
  have hnodup : S.Nodup := List.Nodup.erase (k - 1) List.nodup_range
  have hbound : ∀ x ∈ S, x < 2 * k - 1 := fun x hx =>
    List.mem_range.mp (List.mem_of_mem_erase hx)
  have hfree : APFreeList k S := by
    intro a d hd hall
    have hlast : a + (k - 1) * d < 2 * k - 1 := hbound _ (hall (k - 1) (by omega))
    by_cases hd3 : 3 ≤ d
    · have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
      omega
    · by_cases hd2 : d = 2
      · subst hd2
        have ha : a = 0 := by omega
        subst ha
        have hi : (k - 1) / 2 < k := by omega
        have hmem := hall ((k - 1) / 2) hi
        have heq : 0 + (k - 1) / 2 * 2 = k - 1 := by omega
        rw [heq] at hmem
        exact (List.nodup_range.mem_erase_iff.mp hmem).1 rfl
      · have hd1 : d = 1 := by omega
        subst hd1
        have ha : a ≤ k - 1 := by omega
        have hi : (k - 1) - a < k := by omega
        have hmem := hall ((k - 1) - a) hi
        have heq : a + ((k - 1) - a) * 1 = k - 1 := by omega
        rw [heq] at hmem
        exact (List.nodup_range.mem_erase_iff.mp hmem).1 rfl
  have hlen : S.length = 2 * k - 2 := by
    dsimp [S]
    rw [List.length_erase_of_mem (List.mem_range.mpr (by omega)), List.length_range]
    omega
  have hlo' : 2 * k - 2 ≤ r k (2 * k - 1) := by
    rw [← hlen]
    exact interval_length_le_r k (2 * k - 1) S ⟨hnodup, hbound, hfree⟩
  exact Nat.le_antisymm hup hlo'

/-- Case 4: `N = 2 * k - 1` with `k ≥ 3` even implies `r k (2 * k - 1) = 2 * k - 3`. -/
theorem r_eq_sub_two_even {k : Nat} (hk : 3 ≤ k) (heven : k % 2 = 0) :
    r k (2 * k - 1) = 2 * k - 3 := by
  have hk4 : 4 ≤ k := by omega
  have hup : r k (2 * k - 1) ≤ 2 * k - 3 := by
    obtain ⟨S, hS, hcard⟩ := interval_r_attained (k := k) (by omega) (2 * k - 1)
    rw [← hcard]
    -- Omitted element from [0, k) and from [k-1, 2k-1)
    obtain ⟨i1, hi1, hnot1⟩ := exists_omitted_in_ap (a := 0) (d := 1) hS.2.2 (by decide)
    rw [Nat.zero_add, Nat.mul_one] at hnot1
    obtain ⟨i2, hi2, hnot2⟩ := exists_omitted_in_ap (a := k - 1) (d := 1) hS.2.2 (by decide)
    rw [Nat.mul_one] at hnot2
    by_cases hdiff : i1 ≠ k - 1 + i2
    · have := length_le_sub_two_of_not_mem hS.1 hS.2.1 (by omega) (by omega) hdiff hnot1 hnot2
      omega
    · -- Both omissions must be k - 1, so k - 1 ∉ S.
      have hmid : k - 1 ∉ S := by
        have : i1 = k - 1 := by omega
        exact this ▸ hnot1
      -- Now the step-2 progression 0, 2, ..., 2(k-1) consists solely of even numbers,
      -- while k - 1 is odd, so it supplies a second distinct omitted element.
      obtain ⟨j, hj, hnot3⟩ := exists_omitted_in_ap (a := 0) (d := 2) hS.2.2 (by decide)
      rw [Nat.zero_add] at hnot3
      have hne : k - 1 ≠ j * 2 := by omega
      have := length_le_sub_two_of_not_mem hS.1 hS.2.1 (by omega) (by omega) hne hmid hnot3
      omega
  let S := ((List.range (2 * k - 1)).erase (k - 1)).erase 0
  have hnd1 : ((List.range (2 * k - 1)).erase (k - 1)).Nodup :=
    List.Nodup.erase (k - 1) List.nodup_range
  have hnodup : S.Nodup := List.Nodup.erase 0 hnd1
  have hbound : ∀ x ∈ S, x < 2 * k - 1 := fun x hx =>
    List.mem_range.mp (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
  have hnot_zero : 0 ∉ S := fun h => (hnd1.mem_erase_iff.mp h).1 rfl
  have hnot_mid : k - 1 ∉ S := fun h =>
    (List.nodup_range.mem_erase_iff.mp (List.mem_of_mem_erase h)).1 rfl
  have hfree : APFreeList k S := by
    intro a d hd hall
    have hlast : a + (k - 1) * d < 2 * k - 1 := hbound _ (hall (k - 1) (by omega))
    by_cases hd3 : 3 ≤ d
    · have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
      omega
    · by_cases hd2 : d = 2
      · subst hd2
        have ha : a = 0 := by omega
        subst ha
        have hmem := hall 0 (by omega)
        simp at hmem
        exact hnot_zero hmem
      · have hd1 : d = 1 := by omega
        subst hd1
        have ha : a ≤ k - 1 := by omega
        have hmem := hall ((k - 1) - a) (by omega)
        have heq : a + ((k - 1) - a) * 1 = k - 1 := by omega
        rw [heq] at hmem
        exact hnot_mid hmem
  have hlen : S.length = 2 * k - 3 := by
    dsimp [S]
    have hm1 : k - 1 ∈ List.range (2 * k - 1) := List.mem_range.mpr (by omega)
    have hm0 : 0 ∈ (List.range (2 * k - 1)).erase (k - 1) :=
      List.nodup_range.mem_erase_iff.mpr ⟨by omega, List.mem_range.mpr (by omega)⟩
    rw [List.length_erase_of_mem hm0, List.length_erase_of_mem hm1, List.length_range]
    omega
  have hlo' : 2 * k - 3 ≤ r k (2 * k - 1) := by
    rw [← hlen]
    exact interval_length_le_r k (2 * k - 1) S ⟨hnodup, hbound, hfree⟩
  exact Nat.le_antisymm hup hlo'

/-- Case 5: `N = 2 * k` with `k ≥ 3` implies `r k (2 * k) = 2 * k - 2`. -/
theorem r_eq_sub_two_double {k : Nat} (hk : 3 ≤ k) :
    r k (2 * k) = 2 * k - 2 := by
  have hup : r k (2 * k) ≤ 2 * k - 2 := by
    obtain ⟨S, hS, hcard⟩ := interval_r_attained (k := k) (by omega) (2 * k)
    rw [← hcard]
    obtain ⟨i1, hi1, hnot1⟩ := exists_omitted_in_ap (a := 0) (d := 1) hS.2.2 (by decide)
    rw [Nat.zero_add, Nat.mul_one] at hnot1
    obtain ⟨i2, hi2, hnot2⟩ := exists_omitted_in_ap (a := k) (d := 1) hS.2.2 (by decide)
    rw [Nat.mul_one] at hnot2
    have hdiff : i1 ≠ k + i2 := by omega
    have := length_le_sub_two_of_not_mem hS.1 hS.2.1 (by omega) (by omega) hdiff hnot1 hnot2
    omega
  let S := ((List.range (2 * k)).erase (k - 1)).erase k
  have hnd1 : ((List.range (2 * k)).erase (k - 1)).Nodup :=
    List.Nodup.erase (k - 1) List.nodup_range
  have hnodup : S.Nodup := List.Nodup.erase k hnd1
  have hbound : ∀ x ∈ S, x < 2 * k := fun x hx =>
    List.mem_range.mp (List.mem_of_mem_erase (List.mem_of_mem_erase hx))
  have hnot_k : k ∉ S := fun h => (hnd1.mem_erase_iff.mp h).1 rfl
  have hnot_km1 : k - 1 ∉ S := fun h =>
    (List.nodup_range.mem_erase_iff.mp (List.mem_of_mem_erase h)).1 rfl
  have hfree : APFreeList k S := by
    intro a d hd hall
    have hlast : a + (k - 1) * d < 2 * k := hbound _ (hall (k - 1) (by omega))
    by_cases hd3 : 3 ≤ d
    · have hmul : (k - 1) * 3 ≤ (k - 1) * d := Nat.mul_le_mul_left (k - 1) hd3
      omega
    · by_cases hd2 : d = 2
      · subst hd2
        have ha : a = 0 ∨ a = 1 := by omega
        rcases ha with rfl | rfl
        · -- a = 0: hits whichever of k - 1, k is even
          by_cases hev : k % 2 = 0
          · have hmem := hall (k / 2) (by omega)
            have heq : 0 + k / 2 * 2 = k := by omega
            rw [heq] at hmem
            exact hnot_k hmem
          · have hmem := hall ((k - 1) / 2) (by omega)
            have heq : 0 + (k - 1) / 2 * 2 = k - 1 := by omega
            rw [heq] at hmem
            exact hnot_km1 hmem
        · -- a = 1: hits whichever of k - 1, k is odd
          by_cases hev : k % 2 = 0
          · have hmem := hall ((k - 2) / 2) (by omega)
            have heq : 1 + (k - 2) / 2 * 2 = k - 1 := by omega
            rw [heq] at hmem
            exact hnot_km1 hmem
          · have hmem := hall ((k - 1) / 2) (by omega)
            have heq : 1 + (k - 1) / 2 * 2 = k := by omega
            rw [heq] at hmem
            exact hnot_k hmem
      · have hd1 : d = 1 := by omega
        subst hd1
        by_cases ha : a ≤ k - 1
        · have hmem := hall ((k - 1) - a) (by omega)
          have heq : a + ((k - 1) - a) * 1 = k - 1 := by omega
          rw [heq] at hmem
          exact hnot_km1 hmem
        · have ha_eq : a = k := by omega
          subst ha_eq
          have hmem := hall 0 (by omega)
          simp at hmem
          exact hnot_k hmem
  have hlen : S.length = 2 * k - 2 := by
    dsimp [S]
    have hm1 : k - 1 ∈ List.range (2 * k) := List.mem_range.mpr (by omega)
    have hm2 : k ∈ (List.range (2 * k)).erase (k - 1) :=
      List.nodup_range.mem_erase_iff.mpr ⟨by omega, List.mem_range.mpr (by omega)⟩
    rw [List.length_erase_of_mem hm2, List.length_erase_of_mem hm1, List.length_range]
    omega
  have hlo' : 2 * k - 2 ≤ r k (2 * k) := by
    rw [← hlen]
    exact interval_length_le_r k (2 * k) S ⟨hnodup, hbound, hfree⟩
  exact Nat.le_antisymm hup hlo'

/-- **P1 Proposition 5.16 (unified statement for all `k ≥ 3` and `1 ≤ N ≤ 2 * k`).** -/
theorem prop_5_16 {k N : Nat} (hk : 3 ≤ k) (hN1 : 1 ≤ N) (hN2 : N ≤ 2 * k) :
    r k N =
      if N < k then N
      else if N ≤ 2 * k - 2 then N - 1
      else if N = 2 * k - 1 then
        if k % 2 = 1 then N - 1 else N - 2
      else N - 2 := by
  by_cases h1 : N < k
  · simp [h1, r_eq_N_of_lt h1]
  · by_cases h2 : N ≤ 2 * k - 2
    · simp [h1, h2, r_eq_sub_one_mid (by omega) (by omega) h2]
    · by_cases h3 : N = 2 * k - 1
      · subst h3
        by_cases hodd : k % 2 = 1
        · have := r_eq_sub_one_odd hk hodd
          simp only [h1, h2, ↓reduceIte, hodd]
          omega
        · have heven : k % 2 = 0 := by omega
          have := r_eq_sub_two_even hk heven
          simp only [h1, h2, ↓reduceIte, hodd]
          omega
      · have h4 : N = 2 * k := by omega
        subst h4
        have := r_eq_sub_two_double hk
        simp only [h1, h2, h3, ↓reduceIte]
        omega

/-- Refutation of the historical erratum E19 (`OP01`): `r_k(2k-1) ≠ 2k-2` for every even `k ≥ 4`. -/
theorem refutes_op01_even {k : Nat} (hk : 4 ≤ k) (heven : k % 2 = 0) :
    r k (2 * k - 1) ≠ 2 * k - 2 := by
  rw [r_eq_sub_two_even (by omega) heven]
  omega

end OppositeRegime
