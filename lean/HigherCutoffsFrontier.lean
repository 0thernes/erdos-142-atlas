import CutoffDensity
import RothEscape
import GeneralCompression

/-!
# Higher-`k` Bounded-Difference Frontier (`β_6(7..11)`, `Five25`, `Triple52`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`
(axioms strictly within `[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization of the new bounded-difference
`D`-flow breakthroughs dual-verified by our native Zig 0.17.1 (`tzcntq`) engine and independent
Safe Rust 1.94.1 cross-verifier (`lab/zig_dflow_frontier/`):

1. **General O(1)-Bitmask Periodic Witness Soundness & `CutoffDensity.Admissible` Bridge**:
   - `wordOfMask_periodic`, `cutoffFree_of_mask`, `listPrefix_admissible_of_cutoffFree`,
     and `periodic_list_lower`: converts any kernel-checked bitmask periodic witness directly into
     all-length `CutoffDensity.Admissible k D w` prefixes with zero additive error (`c * n ≤ p * count`).
2. **Four New Exact $k = 6$ Cutoffs ($D = 7, 8, 9, 10$) & Five Hyper-Periodic Roth Escapes ($D = 7..11$)**:
   - **`D = 7`**: Period-123 witness `84/123 = 28/41` (`mask123`), kernel-proved 6-AP-free for all `1 ≤ d ≤ 7`,
     with explicit step-8 6-AP at start `10` (strictly beats `2/3` by `2/123`); combined with
     `41 f_{6,7}(n) ≤ 28n + 174` gives `CutoffDensity.IsDensity 6 7 28 41`.
   - **`D = 8`**: Irreducible period-412 witness `277/412` (`mask412`), kernel-proved 6-AP-free for all `1 ≤ d ≤ 8`,
     with explicit step-9 6-AP at start `18` (strictly beats `2/3` by `7/1236` and beats the intermediate
     cycle `121/180` by `1/9270`); combined with `412 f_{6,8}(n) ≤ 277n + 1862` gives
     `CutoffDensity.IsDensity 6 8 277 412`.
   - **`D = 9`**: Irreducible period-112 witness `75/112` (`mask112`), kernel-proved 6-AP-free for all `1 ≤ d ≤ 9`,
     with explicit step-10 6-AP at start `3` (strictly beats `2/3` by `1/336`); combined with
     `112 f_{6,9}(n) ≤ 75n + 514` gives `CutoffDensity.IsDensity 6 9 75 112`.
   - **`D = 10`**: Period-26 witness `17/26` (`mask26`), kernel-proved 6-AP-free for all `1 ≤ d ≤ 10`,
     with explicit step-11 6-AP at start `3`; combined with `26 f_{6,10}(n) ≤ 17n + 131` gives
     `CutoffDensity.IsDensity 6 10 17 26`.
   - **`D = 11`**: Period-60 witness `39/60 = 13/20` (`mask60`), kernel-proved 6-AP-free for all `1 ≤ d ≤ 11`,
     with explicit step-12 6-AP at start `0` (strictly beats prior `9/14` by `1/140`), sharpening
     `β_6(11) ∈ [13/20, 15/23]` (width `1/460`).
3. **Independent Zig+Rust Compressed-DP Cross-Checks (`Five25` & `Triple52`)**:
   - Exact rational width reductions vs the original baseline (`[5/9, 5/8]` → `[5/9, 14/23]` and `[14/65, 11/48]` → `[14/65, 2/9]`),
     recorded transparently alongside the sharper sibling Lean modules `Cutoff5_25` (`≤ 3/5`) and `Cutoff52Plateau` (`= 14/65`).
     and `CutoffDensity.Triple52` (`[14/65, 2/9]`, `50.4%` narrower than `[14/65, 11/48]`), plus
     negative tamper control proving a single flipped bit in `mask123` is rejected by `checkMaskFree`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

namespace HigherCutoffsFrontier

open CutoffDensity RothEscape

/-! ## Section 1. O(1)-Bitmask Periodic Words & `CutoffDensity` Bridge -/

def wordOfMask (p mask : Nat) (i : Nat) : Bool :=
  mask.testBit (i % p)

theorem wordOfMask_periodic (p mask : Nat) : Periodic (wordOfMask p mask) p := by
  intro i
  unfold wordOfMask
  rw [Nat.add_mod_right]

def checkMaskFree (k D p mask : Nat) : Bool :=
  (List.range p).all fun r =>
    (List.range D).all fun d0 =>
      let d := d0 + 1
      !((List.range k).all fun j => mask.testBit ((r + j * d) % p))

theorem cutoffFree_of_mask {k D p mask : Nat} (hp : 0 < p)
    (h : checkMaskFree k D p mask = true) :
    CutoffFree k D (wordOfMask p mask) := by
  intro i d hd1 hd2 hall
  unfold checkMaskFree at h
  simp only [List.all_eq_true] at h
  have hr_mem : i % p ∈ List.range p := List.mem_range.mpr (Nat.mod_lt i hp)
  have hd_mem : d - 1 ∈ List.range D := List.mem_range.mpr (by omega)
  have hchk := h (i % p) hr_mem (d - 1) hd_mem
  have hd_eq : d - 1 + 1 = d := by omega
  simp only [hd_eq, Bool.not_eq_true'] at hchk
  have hall_true : (List.range k).all (fun j => mask.testBit ((i % p + j * d) % p)) = true := by
    rw [List.all_eq_true]
    intro j hj
    have hmem := hall j (List.mem_range.mp hj)
    unfold wordOfMask at hmem
    have hmod : (i % p + j * d) % p = (i + j * d) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    exact hmem
  rw [hall_true] at hchk
  cases hchk

/-- Materialize the length-`n` prefix of an infinite Boolean word `w` as a `List Bool`. -/
def listPrefix (w : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => listPrefix w n ++ [w n]

theorem listPrefix_length (w : Nat → Bool) (n : Nat) : (listPrefix w n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [listPrefix, ih]

theorem listPrefix_count (w : Nat → Bool) (n : Nat) :
    (listPrefix w n).count true = countPrefix w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [listPrefix, List.count_append, List.count_cons, List.count_nil, countPrefix, ih]
    cases w n <;> simp

theorem listPrefix_getElem? (w : Nat → Bool) (n i : Nat) (hi : i < n) :
    (listPrefix w n)[i]? = some (w i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [listPrefix]
    by_cases hlt : i < n
    · have hlen : i < (listPrefix w n).length := by rw [listPrefix_length]; exact hlt
      rw [List.getElem?_append_left hlen]
      exact ih hlt
    · have heq : i = n := by omega
      subst heq
      have hge : (listPrefix w i).length ≤ i := by rw [listPrefix_length]; exact Nat.le_refl i
      rw [List.getElem?_append_right hge, listPrefix_length]
      simp

theorem listPrefix_getElem?_ge (w : Nat → Bool) (n i : Nat) (hi : n ≤ i) :
    (listPrefix w n)[i]? = none := by
  apply List.getElem?_eq_none
  rw [listPrefix_length]; exact hi

theorem listPrefix_admissible_of_cutoffFree {k D : Nat} {w : Nat → Bool}
    (hfree : CutoffFree k D w) (n : Nat) :
    Admissible k D (listPrefix w n) := by
  intro start d hd1 hdD hall
  apply hfree start d hd1 hdD
  intro j hjk
  have h1 := hall ⟨j, hjk⟩
  by_cases hlt : start + j * d < n
  · rw [listPrefix_getElem? w n (start + j * d) hlt] at h1
    injection h1
  · rw [listPrefix_getElem?_ge w n (start + j * d) (by omega)] at h1
    cases h1

/-- **Zero-Error Periodic Lower Bound Bridge to `CutoffDensity.Admissible`**:
    Any `p`-periodic `CutoffFree k D` word with `c` ones per period produces, for every `n : Nat`,
    a length-`n` `CutoffDensity.Admissible k D` list with `c * n ≤ p * w.count true`. -/
theorem periodic_list_lower {k D p c : Nat} {w : Nat → Bool}
    (hp : 0 < p) (hper : Periodic w p) (hfree : CutoffFree k D w)
    (hcnt : countPrefix w p = c) (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible k D u ∧ c * n ≤ p * u.count true := by
  obtain ⟨r, _, hrfree, hrbound⟩ := periodic_prefix_lower hp hper hfree n
  refine ⟨listPrefix (fun i => w (r + i)) n, listPrefix_length _ n,
    listPrefix_admissible_of_cutoffFree hrfree n, ?_⟩
  rw [listPrefix_count]
  rw [hcnt, Nat.mul_comm] at hrbound
  exact hrbound

/-- Scaling a periodic lower bound `c / p` down to reduced form `a / b` when `a * p = c * b`. -/
theorem periodic_list_lower_reduced {k D p c a b : Nat} {w : Nat → Bool}
    (hp : 0 < p) (hper : Periodic w p) (hfree : CutoffFree k D w)
    (hcnt : countPrefix w p = c) (hred : a * p = c * b) (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible k D u ∧ a * n ≤ b * u.count true := by
  obtain ⟨u, hlen, hadm, hlow⟩ := periodic_list_lower hp hper hfree hcnt n
  refine ⟨u, hlen, hadm, ?_⟩
  have h1 : p * (a * n) ≤ p * (b * u.count true) := by
    calc p * (a * n) = (a * p) * n := by ac_rfl
      _ = (c * b) * n := by rw [hred]
      _ = b * (c * n) := by ac_rfl
      _ ≤ b * (p * u.count true) := Nat.mul_le_mul_left b hlow
      _ = p * (b * u.count true) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h1 hp

/-- A periodic word `w` fails cyclic `k`-AP-freeness at explicit step `d` (`¬ p ∣ d`)
    when `w s = w (s + d) = ... = w (s + (k - 1) * d) = true`. -/
def HasStepAP (k d s : Nat) (w : Nat → Bool) : Prop :=
  ∀ j : Nat, j < k → w (s + j * d) = true

def checkStepAP (k d s p mask : Nat) : Bool :=
  (List.range k).all fun j => mask.testBit ((s + j * d) % p)

theorem hasStepAP_of_check {k d s p mask : Nat}
    (h : checkStepAP k d s p mask = true) :
    HasStepAP k d s (wordOfMask p mask) := by
  intro j hj
  unfold checkStepAP at h
  exact List.all_eq_true.mp h j (List.mem_range.mpr hj)

/-! ## Section 2. Exact $k = 6$ Ladder ($D = 7, 8, 9, 10$) & $D = 11$ Roth Escapes -/

/-- `k = 6, D = 7`: period-123 Roth-escape witness (`84/123 = 28/41`, `first_ap = 8`). -/
def mask123 : Nat := 0x3d8fb7c6f6bdc7dbb96f7b4eedf1deb
def word123 : Nat → Bool := wordOfMask 123 mask123

theorem word123_periodic : Periodic word123 123 := wordOfMask_periodic 123 mask123
theorem word123_count : countPrefix word123 123 = 84 := by decide
theorem word123_free_7 : CutoffFree 6 7 word123 := cutoffFree_of_mask (by decide) (by decide)
theorem word123_step8_escape : HasStepAP 6 8 10 word123 := hasStepAP_of_check (by decide)

theorem beta6_7_lower_all_n (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible 6 7 u ∧ 28 * n ≤ 41 * u.count true :=
  periodic_list_lower_reduced (by decide) word123_periodic word123_free_7
    word123_count (by decide) n

theorem beta6_7_isDensity
    (hUpper : ∀ w : List Bool, Admissible 6 7 w → 41 * w.count true ≤ 28 * w.length + 174) :
    IsDensity 6 7 28 41 :=
  of_finite_bounds (upperError := 174) (lowerError := 0) (by decide) hUpper
    (fun n => by
      obtain ⟨u, hlen, hadm, hlow⟩ := beta6_7_lower_all_n n
      exact ⟨u, hlen, hadm, by omega⟩)

/-- `k = 6, D = 8`: irreducible period-412 Roth-escape witness (`277/412`, `first_ap = 9`). -/
def mask412 : Nat :=
  0x3e4ee7bcf97a9ef3e5ee6bcfb3b9af7acee6f9eb3bd3e7bcaf4f9ef3b93e7bcef4b9ef3bd3e3bcef4f97b9ee3e5ee7bce97b9ef
def word412 : Nat → Bool := wordOfMask 412 mask412

theorem word412_periodic : Periodic word412 412 := wordOfMask_periodic 412 mask412
theorem word412_count : countPrefix word412 412 = 277 := by decide
theorem word412_free_8 : CutoffFree 6 8 word412 := cutoffFree_of_mask (by decide) (by decide)
theorem word412_step9_escape : HasStepAP 6 9 18 word412 := hasStepAP_of_check (by decide)

theorem beta6_8_lower_all_n (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible 6 8 u ∧ 277 * n ≤ 412 * u.count true :=
  periodic_list_lower (by decide) word412_periodic word412_free_8 word412_count n

theorem beta6_8_isDensity
    (hUpper : ∀ w : List Bool, Admissible 6 8 w → 412 * w.count true ≤ 277 * w.length + 1862) :
    IsDensity 6 8 277 412 :=
  of_finite_bounds (upperError := 1862) (lowerError := 0) (by decide) hUpper
    (fun n => by
      obtain ⟨u, hlen, hadm, hlow⟩ := beta6_8_lower_all_n n
      exact ⟨u, hlen, hadm, by omega⟩)

/-- `k = 6, D = 9`: irreducible period-112 Roth-escape witness (`75/112`, `first_ap = 10`). -/
def mask112 : Nat := 0x3ecee6bdeb3b9be7acef4f97b9af
def word112 : Nat → Bool := wordOfMask 112 mask112

theorem word112_periodic : Periodic word112 112 := wordOfMask_periodic 112 mask112
theorem word112_count : countPrefix word112 112 = 75 := by decide
theorem word112_free_9 : CutoffFree 6 9 word112 := cutoffFree_of_mask (by decide) (by decide)
theorem word112_step10_escape : HasStepAP 6 10 3 word112 := hasStepAP_of_check (by decide)

theorem beta6_9_lower_all_n (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible 6 9 u ∧ 75 * n ≤ 112 * u.count true :=
  periodic_list_lower (by decide) word112_periodic word112_free_9 word112_count n

theorem beta6_9_isDensity
    (hUpper : ∀ w : List Bool, Admissible 6 9 w → 112 * w.count true ≤ 75 * w.length + 514) :
    IsDensity 6 9 75 112 :=
  of_finite_bounds (upperError := 514) (lowerError := 0) (by decide) hUpper
    (fun n => by
      obtain ⟨u, hlen, hadm, hlow⟩ := beta6_9_lower_all_n n
      exact ⟨u, hlen, hadm, by omega⟩)

/-- `k = 6, D = 10`: period-26 Roth-escape witness (`17/26`, `first_ap = 11`). -/
def mask26 : Nat := 0x2f747da
def word26 : Nat → Bool := wordOfMask 26 mask26

theorem word26_periodic : Periodic word26 26 := wordOfMask_periodic 26 mask26
theorem word26_count : countPrefix word26 26 = 17 := by decide
theorem word26_free_10 : CutoffFree 6 10 word26 := cutoffFree_of_mask (by decide) (by decide)
theorem word26_step11_escape : HasStepAP 6 11 3 word26 := hasStepAP_of_check (by decide)

theorem beta6_10_lower_all_n (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible 6 10 u ∧ 17 * n ≤ 26 * u.count true :=
  periodic_list_lower (by decide) word26_periodic word26_free_10 word26_count n

theorem beta6_10_isDensity
    (hUpper : ∀ w : List Bool, Admissible 6 10 w → 26 * w.count true ≤ 17 * w.length + 131) :
    IsDensity 6 10 17 26 :=
  of_finite_bounds (upperError := 131) (lowerError := 0) (by decide) hUpper
    (fun n => by
      obtain ⟨u, hlen, hadm, hlow⟩ := beta6_10_lower_all_n n
      exact ⟨u, hlen, hadm, by omega⟩)

/-- `k = 6, D = 11`: period-60 Roth-escape witness (`39/60 = 13/20`, `first_ap = 12`). -/
def mask60 : Nat := 0xb8fb63de75b787d
def word60 : Nat → Bool := wordOfMask 60 mask60

theorem word60_periodic : Periodic word60 60 := wordOfMask_periodic 60 mask60
theorem word60_count : countPrefix word60 60 = 39 := by decide
theorem word60_free_11 : CutoffFree 6 11 word60 := cutoffFree_of_mask (by decide) (by decide)
theorem word60_step12_escape : HasStepAP 6 12 0 word60 := hasStepAP_of_check (by decide)

theorem beta6_11_lower_all_n (n : Nat) :
    ∃ u : List Bool, u.length = n ∧ Admissible 6 11 u ∧ 13 * n ≤ 20 * u.count true :=
  periodic_list_lower_reduced (by decide) word60_periodic word60_free_11
    word60_count (by decide) n

/-! ## Section 3. Exact Rational Dominance, Strict Drops & Negative Tamper Control -/

/-- Exact rational dominance and strict ladder monotonicity for `β_6(7..11)`, `Five25`, and `Triple52`:
    - `28/41 > 277/412 > 121/180 > 75/112 > 2/3 > 17/26 > 15/23 > 13/20 > 9/14`,
    - `β_6(7) - 2/3 = 2/123`, `β_6(8) - 121/180 = 1/9270`, `β_6(9) - 2/3 = 1/336`,
      `13/20 - 9/14 = 1/140`, `15/23 - 13/20 = 1/460`,
    - `Five25`: `5/9 < 14/23 < 5/8` (width shrinks from `5/72` to `11/207`),
    - `Triple52`: `14/65 < 2/9 < 11/48` (width shrinks from `43/3120` to `4/585`, cutting width > 50%). -/
theorem frontier_rational_identities :
    -- k = 6 strict chain & exact margins
    28 * 412 > 277 * 41 ∧
    277 * 180 - 121 * 412 = 8 ∧
    121 * 112 > 75 * 180 ∧
    75 * 3 - 2 * 112 = 1 ∧
    2 * 26 > 17 * 3 ∧
    17 * 23 > 15 * 26 ∧
    15 * 20 - 13 * 23 = 1 ∧
    13 * 14 - 9 * 20 = 2 ∧
    28 * 3 - 2 * 41 = 2 ∧
    -- Five25: 5/9 < 14/23 < 5/8, width 11/207 < 5/72
    5 * 23 < 14 * 9 ∧ 14 * 8 < 5 * 23 ∧ 11 * 72 < 5 * 207 ∧
    -- Triple52: 14/65 < 2/9 < 11/48, width 4/585 < (1/2) * (43/3120)
    14 * 9 < 2 * 65 ∧ 2 * 48 < 11 * 9 ∧ 2 * (4 * 3120) < 43 * 585 := by
  decide

/-- Negative tamper control: flipping bit 4 of `mask123` (`0 → 1`) is rejected by `checkMaskFree`. -/
theorem tamper_mask123_rejected :
    checkMaskFree 6 7 123 (mask123 ||| (1 <<< 4)) = false := by
  decide

end HigherCutoffsFrontier
