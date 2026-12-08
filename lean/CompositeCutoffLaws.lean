import CutoffDensity
import RothEscape
import HigherCutoffsFrontier
import CutoffK7ExactLadder

/-!
# Universal Composite Bounded-Difference Cutoff Laws (`β_k(< lpf(k))`, `β_{2m}(2..lpf(2m-1)-1)`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 formalization
(axioms strictly within `[propext, Classical.choice, Quot.sound]`).

## Main Machine-Checked Universal Theorems

1. **Universal Least-Prime-Factor Exact Cutoff Theorem (`beta_k_exact_below_lpf`)**:
   For **every integer `k ≥ 2`** (prime OR composite!) and **every `D ≥ 1`** with
   `∀ d, 1 ≤ d → d ≤ D → Nat.gcd d k = 1` (i.e. `D < lpf(k)`):
   `CutoffDensity.IsDensity k D (k - 1) k`.
   Unifies all prime-step theorems (`β_p(1..p-1) = (p-1)/p`) and every composite below its
   least prime factor (`β_9(1..2) = 8/9`, `β_15(1..2) = 14/15`, `β_25(1..4) = 24/25`,
   `β_35(1..4) = 34/35`, `β_49(1..6) = 48/49`, ...).

2. **Universal Even-`k` Parity-Block Exact Cutoff Theorem (`beta_even_half_split_exact`)**:
   - **Universal upper bound (`even_step2_parity_block_upper`)**: For **every `m ≥ 2`**,
     **every `D ≥ 2`**, and **every `(2*m, D)`-admissible word `w`**:
     `(2 * m - 1) * w.count true ≤ (2 * m - 2) * w.length + 6 * m`,
     proved via an exact telescoping parity-block potential over zero positions (zero DP,
     zero computer search!).
   - **Universal matching exact density (`beta_even_half_split_exact`)**: Whenever
     `∀ d, 1 ≤ d → d ≤ D → Nat.gcd d (2 * m - 1) = 1` (i.e. `2 ≤ D < lpf(2*m - 1)`):
     `CutoffDensity.IsDensity (2 * m) D (2 * m - 2) (2 * m - 1)`.
   - **Infinite Prime-Plus-One Family (`beta_prime_plus_one_exact`)**: For **every odd prime `p`**
     and **every `2 ≤ D < p`**: `β_{p+1}(D) = (p - 1)/p` exact!
     Unifies `β_4(2) = 2/3`, `β_6(2..4) = 4/5`, `β_8(2..6) = 6/7` (replacing the 25-state DP
     `phi25`!), and yields brand-new exact infinite ladders `β_10(2) = 8/9`,
     `β_12(2..10) = 10/11`, `β_14(2..12) = 12/13`, `β_18(2..16) = 16/17`, `β_20(2..18) = 18/19`.

3. **Exact `k = 9` Composite Lower Bound & Period-7 Staircase (`beta_9_lower_3_to_6`)**:
   Proves `β_9(1..2) = 8/9` exact and `β_9(3..6) ≥ 6/7` via the period-7 word `primeModWord 7`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CompositeCutoffLaws

open CutoffDensity RothEscape HigherCutoffsFrontier CutoffK7ExactLadder

/-! ## Section 1. Coprimality Predicate & Universal `β_k(1..lpf(k)-1) = (k-1)/k` -/

/-- Every step `1 ≤ d ≤ D` is coprime to modulus `M` (equivalently `D < lpf(M)`). -/
def AllStepsCoprime (M D : Nat) : Prop :=
  ∀ d : Nat, 1 ≤ d → d ≤ D → Nat.gcd d M = 1

theorem primeModWord_periodic (M : Nat) : Periodic (primeModWord M) M := by
  intro i; unfold primeModWord; rw [Nat.add_mod_right]

theorem primeModWord_block_count {M : Nat} (hM : 1 ≤ M) :
    ((List.range M).map (primeModWord M)).count true = M - 1 := by
  have haux : ∀ m : Nat, m ≤ M - 1 → ((List.range m).map (primeModWord M)).count true = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ih =>
      intro hm
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.count_append, ih (by omega)]
      have hval : primeModWord M m' = true := by
        unfold primeModWord
        rw [Nat.mod_eq_of_lt (by omega)]
        exact decide_eq_true (by omega)
      simp [hval]
  have hrange : List.range M = List.range (M - 1) ++ [M - 1] := by
    have hEq : M = (M - 1) + 1 := by omega
    conv => lhs; rw [hEq]
    exact List.range_succ
  rw [hrange, List.map_append, List.map_cons, List.map_nil, List.count_append, haux (M - 1) (Nat.le_refl _)]
  have hlast : primeModWord M (M - 1) = false := by
    unfold primeModWord
    rw [Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (fun h => h rfl)
  simp [hlast]

/-- For ANY `k ≥ M ≥ 2` and ANY `D` with `AllStepsCoprime M D`, `primeModWord M` is `CutoffFree k D`. -/
theorem primeModWord_cutoffFree_ge {k M D : Nat} (hM : 2 ≤ M) (hMk : M ≤ k)
    (hcop : AllStepsCoprime M D) :
    CutoffFree k D (primeModWord M) := by
  intro a d hd1 hd2 hall
  obtain ⟨j, hj_lt, hj_hit⟩ := exists_mod_hit_of_coprime (a := a) (by omega)
    (show M - 1 < M by omega) (hcop d hd1 hd2)
  have htrue := hall j (by omega)
  unfold primeModWord at htrue
  exact (of_decide_eq_true htrue) hj_hit

theorem primeModWord_lower_bound {k M D : Nat} (hM : 2 ≤ M) (hMk : M ≤ k)
    (hcop : AllStepsCoprime M D) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      (M - 1) * n ≤ M * w.count true + M * (M - 1) := by
  refine ⟨(List.range n).map (primeModWord M), by simp,
          admissible_range_of_cutoffFree (primeModWord_cutoffFree_ge hM hMk hcop) n,
          count_periodic_lower (primeModWord M) M (M - 1) (by omega)
            (primeModWord_periodic M) (primeModWord_block_count (by omega)) n⟩

/-- **MAIN THEOREM 1 (Universal Least-Prime-Factor Exact Cutoff Law):**
    For EVERY `k ≥ 2` (prime OR composite!) and EVERY `1 ≤ D` with `AllStepsCoprime k D`
    (i.e., `D < lpf(k)`): `β_k(D) = (k - 1)/k` EXACT! -/
theorem beta_k_exact_below_lpf {k D : Nat} (hk : 2 ≤ k) (hD1 : 1 ≤ D)
    (hcop : AllStepsCoprime k D) :
    IsDensity k D (k - 1) k := by
  apply of_finite_bounds (by omega) (upperError := k - 1) (lowerError := k * (k - 1))
  · intro w hadm
    exact step1_block_upper (by omega) hD1 w hadm
  · intro n
    exact primeModWord_lower_bound hk (Nat.le_refl k) hcop n

/-! ## Section 2. Universal Even-`k` Telescoping Parity-Block Upper Bound (`β_{2m}(D) ≤ (2m-2)/(2m-1)`) -/

/-- Extract the strictly increasing list of indices `j ≥ i` where `w[j - i] = false`. -/
def zeroPosAux : Nat → List Bool → List Nat
  | _, [] => []
  | i, false :: rest => i :: zeroPosAux (i + 1) rest
  | i, true :: rest => zeroPosAux (i + 1) rest

/-- Strictly increasing list predicate. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictlyInc (b :: rest)

/-- Last element of a nonempty list `a :: L`. -/
def lastD : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: rest => lastD b rest

private theorem zeroPosAux_length (i : Nat) (w : List Bool) :
    (zeroPosAux i w).length = w.count false := by
  induction w generalizing i with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp [zeroPosAux, ih]
    | true => simp [zeroPosAux, ih]

private theorem count_true_add_false (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => simp [List.length_cons]; omega
    | true => simp [List.length_cons]; omega

private theorem zeroPosAux_bounds (i : Nat) (w : List Bool) :
    ∀ x ∈ zeroPosAux i w, i ≤ x ∧ x < i + w.length := by
  induction w generalizing i with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    cases b with
    | false =>
      simp only [zeroPosAux, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · simp
      · have h := ih (i + 1) x hx'; simp only [List.length_cons]; omega
    | true =>
      have h := ih (i + 1) x hx; simp only [List.length_cons]; omega

private theorem zeroPosAux_strict (i : Nat) (w : List Bool) :
    StrictlyInc (zeroPosAux i w) := by
  induction w generalizing i with
  | nil => trivial
  | cons b rest ih =>
    cases b with
    | true => exact ih (i + 1)
    | false =>
      simp only [zeroPosAux]
      cases hz : zeroPosAux (i + 1) rest with
      | nil => trivial
      | cons y ys =>
        have hrec := ih (i + 1)
        rw [hz] at hrec
        have hlt : i + 1 ≤ y := (zeroPosAux_bounds (i + 1) rest y (by rw [hz]; simp)).1
        exact ⟨by omega, hrec⟩

private theorem mem_zeroPosAux_iff (i : Nat) (w : List Bool) (x : Nat) :
    x ∈ zeroPosAux i w ↔ i ≤ x ∧ w[x - i]? = some false := by
  induction w generalizing i with
  | nil =>
    simp only [zeroPosAux, List.not_mem_nil, false_iff, not_and]
    intro _; simp
  | cons b rest ih =>
    cases b with
    | false =>
      simp only [zeroPosAux, List.mem_cons, ih]
      by_cases hxi : x = i
      · subst hxi; simp
      · constructor
        · rintro (rfl | ⟨hle, hget⟩)
          · exact absurd rfl hxi
          · refine ⟨by omega, ?_⟩
            have heq : x - i = (x - (i + 1)) + 1 := by omega
            rw [heq]; simpa using hget
        · rintro ⟨hle, hget⟩
          right; refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq] at hget; simpa using hget
    | true =>
      simp only [zeroPosAux, ih]
      by_cases hxi : x = i
      · subst hxi; constructor <;> intro h <;> simp at h <;> omega
      · constructor
        · rintro ⟨hle, hget⟩
          refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq]; simpa using hget
        · rintro ⟨hle, hget⟩
          refine ⟨by omega, ?_⟩
          have heq : x - i = (x - (i + 1)) + 1 := by omega
          rw [heq] at hget; simpa using hget

private theorem strict_head_lt_mem {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) :
    ∀ x ∈ L, a < x := by
  induction L generalizing a with
  | nil => intro _ hx; cases hx
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxb
    · exact hst.1
    · exact Nat.lt_trans hst.1 (ih hst.2 x hxb)

private theorem strict_tail {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) :
    StrictlyInc L := by
  cases L with
  | nil => trivial
  | cons _ _ => exact hst.2

private theorem strict_append_right {A B : List Nat} (hst : StrictlyInc (A ++ B)) :
    StrictlyInc B := by
  induction A with
  | nil => exact hst
  | cons a as ih => exact ih (strict_tail hst)

private theorem lastD_le_of_strict {a : Nat} {L : List Nat} (hst : StrictlyInc (a :: L)) :
    a ≤ lastD a L := by
  induction L generalizing a with
  | nil => exact Nat.le_refl a
  | cons b bs ih =>
    exact Nat.le_trans (Nat.le_of_lt hst.1) (ih hst.2)

private theorem lastD_mem (a : Nat) (L : List Nat) : lastD a L ∈ a :: L := by
  induction L generalizing a with
  | nil => simp [lastD]
  | cons b bs ih => exact List.mem_cons_of_mem a (ih b)

private theorem lastD_append (a : Nat) (P R : List Nat) :
    lastD a (P ++ R) = lastD (lastD a P) R := by
  induction P generalizing a with
  | nil => rfl
  | cons b bs ih => exact ih b

/-- Step-1 AP-free bound: any interval `(lo, hi)` of indices `< w.length` containing no `false` has `hi - lo ≤ k`. -/
private theorem no_false_interval_le {k D : Nat} (hk : 1 ≤ k) (hD : 1 ≤ D) {w : List Bool}
    (hadm : Admissible k D w) {lo hi : Nat} (hhi : hi ≤ w.length)
    (hfree : ∀ x, lo < x → x < hi → w[x]? ≠ some false) :
    hi - lo ≤ k := by
  by_cases hgt : k < hi - lo
  · exfalso
    apply hadm (lo + 1) 1 (by decide) hD
    intro j
    have hlt : lo + 1 + j.val * 1 < w.length := by have := j.isLt; omega
    rw [List.getElem?_eq_getElem hlt]
    cases hb : w[lo + 1 + j.val * 1]'hlt with
    | true => rfl
    | false =>
      exfalso
      apply hfree (lo + 1 + j.val * 1) (by omega) (by have := j.isLt; omega)
      rw [List.getElem?_eq_getElem hlt, hb]
  · omega

/-- Step-2 AP-free bound: if `lo` and `hi` have the same parity (or `hi ≤ w.length`) and NO index
    `x ∈ (lo, hi)` with `x % 2 = p` is `false`, then at most `k - 1` indices of parity `p` lie in `(lo, hi)`. -/
private theorem no_false_step2_bound {k D : Nat} (hk : 1 ≤ k) (hD : 2 ≤ D) {w : List Bool}
    (hadm : Admissible k D w) {start : Nat} (hlast : start + (k - 1) * 2 < w.length)
    (hfree : ∀ j : Nat, j < k → w[start + j * 2]? ≠ some false) :
    False := by
  apply hadm start 2 (by decide) hD
  intro j
  have hlt : start + j.val * 2 < w.length := by
    have hj : j.val ≤ k - 1 := by have := j.isLt; omega
    have hmul : j.val * 2 ≤ (k - 1) * 2 := Nat.mul_le_mul_right 2 hj
    omega
  rw [List.getElem?_eq_getElem hlt]
  cases hb : w[start + j.val * 2]'hlt with
  | true => rfl
  | false =>
    exfalso
    apply hfree j.val j.isLt
    rw [List.getElem?_eq_getElem hlt, hb]

/-- Split a list `L` into maximal prefix `P` of elements with parity `p` and remaining tail `R`. -/
private def splitParity (p : Nat) : List Nat → List Nat × List Nat
  | [] => ([], [])
  | x :: xs =>
    if x % 2 = p then
      let (P, R) := splitParity p xs
      (x :: P, R)
    else ([], x :: xs)

private theorem splitParity_spec (p : Nat) (L : List Nat) :
    let (P, R) := splitParity p L
    L = P ++ R ∧ (∀ x ∈ P, x % 2 = p) ∧ (∀ y ys, R = y :: ys → y % 2 ≠ p) := by
  induction L with
  | nil => exact ⟨rfl, (fun _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons x xs ih =>
    unfold splitParity
    by_cases hx : x % 2 = p
    · simp only [hx, ite_true]
      rcases hsp : splitParity p xs with ⟨P, R⟩
      rw [hsp] at ih
      refine ⟨by rw [ih.1]; rfl, ?_, ih.2.2⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hx
      · exact ih.2.1 z hz'
    · simp only [hx, ite_false]
      refine ⟨rfl, (fun _ h => by cases h), ?_⟩
      intro y ys heq
      cases heq; exact hx

private theorem mem_le_lastD {a : Nat} {A : List Nat} (hA : StrictlyInc (a :: A)) :
    ∀ y ∈ a :: A, y ≤ lastD a A := by
  induction A generalizing a with
  | nil => intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; subst hy; exact Nat.le_refl _
  | cons b bs ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact lastD_le_of_strict hA
    · exact ih hA.2 y hy'

/-- A list `L` captures ALL zeros of `w` in the open interval `(lo, hi)`. -/
private def CoversZerosIn (w : List Bool) (lo hi : Nat) (L : List Nat) : Prop :=
  ∀ x : Nat, lo < x → x < hi → w[x]? = some false → x ∈ L

/-- **Exact Telescoping Parity-Block Charging Lemma (for ALL `m ≥ 2` and ALL `D ≥ 2`):**
    If `u < v` have opposite parities, `v :: L` is strictly increasing with elements `< w.length`
    covering ALL zeros of `w` in `(u, lastD v L)`, and `w` is `(2*m, D)`-admissible, then:
    ```
      2 * (lastD v L - u) - (v - u) ≤ 2 * (2 * m - 1) * (L.length + 1).
    ``` -/
private theorem telescoping_even_blocks {m D : Nat} (hm : 2 ≤ m) (hD : 2 ≤ D) {w : List Bool}
    (hadm : Admissible (2 * m) D w) :
    ∀ (len : Nat) (u v : Nat) (L : List Nat),
      L.length = len →
      u < v →
      u % 2 ≠ v % 2 →
      StrictlyInc (v :: L) →
      (∀ x ∈ v :: L, x < w.length) →
      CoversZerosIn w u (lastD v L) (v :: L) →
      2 * (lastD v L - u) - (v - u) ≤ 2 * (2 * m - 1) * (L.length + 1) := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro u v L hlen huv hpar hst hlt hcov
    have hvu_le : v - u ≤ 2 * m - 1 := by
      have h1 : v - u ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
        (Nat.le_of_lt (hlt v (by simp))) (fun x hux hxv hfalse => by
          have hxlt : x < lastD v L := Nat.lt_of_lt_of_le hxv (lastD_le_of_strict hst)
          have hmem := hcov x hux hxlt hfalse
          rcases List.mem_cons.mp hmem with rfl | hxL
          · omega
          · have := strict_head_lt_mem hst x hxL; omega)
      omega
    rcases hsp : splitParity (v % 2) L with ⟨P, R⟩
    have hspec := splitParity_spec (v % 2) L
    rw [hsp] at hspec
    rcases hspec with ⟨hL_eq, hP_par, hR_par⟩
    let vLast := lastD v P
    have hst_vP : StrictlyInc (v :: P) := by
      rw [hL_eq] at hst
      have haux : ∀ (A B : List Nat), StrictlyInc (A ++ B) → StrictlyInc A := by
        intro A; induction A with
        | nil => intro _ _; trivial
        | cons a as iha =>
          intro B hAB
          cases as with
          | nil => trivial
          | cons b bs => exact ⟨hAB.1, iha B hAB.2⟩
      exact haux (v :: P) R hst
    have hv_le_vLast : v ≤ vLast := lastD_le_of_strict hst_vP
    have hvLast_lt : vLast < w.length := hlt vLast (by
      rw [hL_eq]; exact List.mem_cons.mpr (by
        have hm' := lastD_mem v P
        rcases List.mem_cons.mp hm' with hEq | hP
        · exact Or.inl hEq
        · exact Or.inr (List.mem_append_left R hP)))
    -- Every element of v :: P has parity v % 2 ≠ u % 2!
    have hvP_par : ∀ x ∈ v :: P, x % 2 = v % 2 := by
      intro x hx; rcases List.mem_cons.mp hx with rfl | hxP
      · rfl
      · exact hP_par x hxP
    have hvL_par : vLast % 2 = v % 2 := hvP_par vLast (lastD_mem v P)
    cases R with
    | nil =>
      -- Base case: no more parity flips! lastD v L = vLast.
      have hL_P : L = P := by rw [hL_eq, List.append_nil]
      have hlast_eq : lastD v L = vLast := by rw [hL_P]
      rw [hlast_eq, hL_P]
      -- No zero of parity u % 2 lies in (u, vLast], so vLast - u ≤ 4*m - 1!
      have hvLast_u : vLast - u ≤ 4 * m - 1 := by
        by_cases hgt : 4 * m ≤ vLast - u
        · exfalso
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := u + 2)
            (by omega)
          intro j hj hfalse
          have hmem := hcov (u + 2 + j * 2) (by omega) (by rw [hlast_eq]; omega) hfalse
          rw [hL_P] at hmem
          have hpar_eq := hvP_par (u + 2 + j * 2) hmem
          omega
        · omega
      cases P with
      | nil =>
        change 2 * (v - u) - (v - u) ≤ 2 * (2 * m - 1) * (0 + 1)
        omega
      | cons p1 P' =>
        cases P' with
        | nil =>
          -- r = 2: single internal gap p1 - v ≤ 2*m!
          have hp1_v : p1 - v ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
            (Nat.le_of_lt (hlt p1 (by rw [hL_P]; simp))) (fun x hvx hxp hfalse => by
              have hmem := hcov x (by omega) (by rw [hlast_eq]; exact hxp) hfalse
              rw [hL_P] at hmem
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl <;> omega)
          change 2 * (p1 - u) - (v - u) ≤ 2 * (2 * m - 1) * (1 + 1)
          omega
        | cons p2 P'' =>
          -- r ≥ 3: vLast - u ≤ 4*m - 1 implies 2*(vLast - u) - (v - u) ≤ 8*m - 3 ≤ 12*m - 6!
          have hr3 : 3 ≤ (p1 :: p2 :: P'').length + 1 := by simp
          have hmul : 2 * (2 * m - 1) * 3 ≤ 2 * (2 * m - 1) * ((p1 :: p2 :: P'').length + 1) :=
            Nat.mul_le_mul_left (2 * (2 * m - 1)) hr3
          omega
    | cons w0 L' =>
      -- Recursive case: w0 has parity u % 2 (opposite to vLast)!
      have hw0_par : w0 % 2 = u % 2 := by
        have hne := hR_par w0 L' rfl; omega
      have hst_R : StrictlyInc (vLast :: w0 :: L') := by
        have haux : ∀ (a : Nat) (A B : List Nat), StrictlyInc (a :: (A ++ B)) → StrictlyInc (lastD a A :: B) := by
          intro a A; induction A generalizing a with
          | nil => intro B h; exact h
          | cons b bs iha => intro B h; exact iha b B h.2
        rw [hL_eq] at hst; exact haux v P (w0 :: L') hst
      have hvLast_lt_w0 : vLast < w0 := hst_R.1
      have hw0_lt : w0 < w.length := hlt w0 (by rw [hL_eq]; simp)
      have hlast_eq : lastD v L = lastD w0 L' := by
        rw [hL_eq, lastD_append]; rfl
      -- Step-2 bound between u and w0 (same parity, no zero of parity u % 2 in (u, w0))!
      have hw0_u : w0 - u ≤ 4 * m := by
        by_cases hgt : 4 * m < w0 - u
        · exfalso
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := u + 2)
            (by omega)
          intro j hj hfalse
          have hx_lt_end : u + 2 + j * 2 < lastD v L := by
            have := lastD_le_of_strict (strict_tail hst_R)
            rw [hlast_eq]; omega
          have hmem := hcov (u + 2 + j * 2) (by omega) hx_lt_end hfalse
          rw [hL_eq] at hmem
          rcases List.mem_cons.mp hmem with heq | hPR
          · omega
          · rcases List.mem_append.mp hPR with hP | hR
            · have := hP_par _ hP; omega
            · rcases List.mem_cons.mp hR with heq | hL'
              · omega
              · have := strict_head_lt_mem (strict_tail hst_R) _ hL'; omega
        · omega
      -- Step-1 odd flip gap w0 - vLast ≤ 2 * m - 1!
      have hw0_vLast : w0 - vLast ≤ 2 * m - 1 := by
        have h1 : w0 - vLast ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
          (Nat.le_of_lt hw0_lt) (fun x hvx hxw hfalse => by
            have hx_lt_end : x < lastD v L := by
              have := lastD_le_of_strict (strict_tail hst_R); rw [hlast_eq]; omega
            have hmem := hcov x (by omega) hx_lt_end hfalse
            rw [hL_eq] at hmem
            rcases List.mem_cons.mp hmem with rfl | hPR
            · omega
            · rcases List.mem_append.mp hPR with hP | hR
              · have := mem_le_lastD hst_vP x (List.mem_cons_of_mem v hP)
                omega
              · rcases List.mem_cons.mp hR with rfl | hL'
                · omega
                · have := strict_head_lt_mem (strict_tail hst_R) x hL'; omega)
        omega
      -- Block inequality: 2*(vLast - v) + (v - u) + (w0 - vLast) ≤ 2*(2*m - 1)*(P.length + 1)!
      have hblock : 2 * (vLast - v) + (v - u) + (w0 - vLast) ≤ 2 * (2 * m - 1) * (P.length + 1) := by
        cases P with
        | nil =>
          change w0 - v ≤ 2 * m - 1 at hw0_vLast
          change 2 * (v - v) + (v - u) + (w0 - v) ≤ 2 * (2 * m - 1) * (0 + 1)
          omega
        | cons p1 P' =>
          cases P' with
          | nil =>
            have hp1_lt_w0 : p1 < w0 := hvLast_lt_w0
            have hp1_v : p1 - v ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
              (Nat.le_of_lt (hlt p1 (by rw [hL_eq]; simp))) (fun x hvx hxp hfalse => by
                have hx_lt_end : x < lastD v L := by
                  have := lastD_le_of_strict (strict_tail hst_R)
                  rw [hlast_eq]; omega
                have hmem := hcov x (by omega) hx_lt_end hfalse
                rw [hL_eq] at hmem
                simp only [List.mem_cons, List.mem_append] at hmem
                rcases hmem with rfl | (hP | hR)
                · omega
                · simp at hP; omega
                · rcases hR with rfl | hL'
                  · omega
                  · have := strict_head_lt_mem (strict_tail hst_R) x hL'; omega)
            change w0 - p1 ≤ 2 * m - 1 at hw0_vLast
            change 2 * (p1 - v) + (v - u) + (w0 - p1) ≤ 2 * (2 * m - 1) * (1 + 1)
            omega
          | cons p2 P'' =>
            have hr3 : 3 ≤ (p1 :: p2 :: P'').length + 1 := by simp
            have hmul : 2 * (2 * m - 1) * 3 ≤ 2 * (2 * m - 1) * ((p1 :: p2 :: P'').length + 1) :=
              Nat.mul_le_mul_left (2 * (2 * m - 1)) hr3
            omega
      -- Induction hypothesis on (vLast, w0, L')!
      have hL'_lt : L'.length < len := by rw [← hlen, hL_eq]; simp; omega
      have hcov' : CoversZerosIn w vLast (lastD w0 L') (w0 :: L') := by
        intro x hvx hxend hfalse
        have hmem := hcov x (by omega) (by rw [hlast_eq]; exact hxend) hfalse
        rw [hL_eq] at hmem
        rcases List.mem_cons.mp hmem with rfl | hPR
        · omega
        · rcases List.mem_append.mp hPR with hP | hR
          · have := mem_le_lastD hst_vP x (List.mem_cons_of_mem v hP)
            omega
          · exact hR
      have hih := ih L'.length hL'_lt vLast w0 L' rfl hvLast_lt_w0 (by omega)
        (strict_tail hst_R) (fun x hx => hlt x (by rw [hL_eq]; exact List.mem_cons_of_mem v (List.mem_append_right P hx))) hcov'
      have hlen_eq : L.length + 1 = (P.length + 1) + (L'.length + 1) := by rw [hL_eq]; simp; omega
      have hlast_ge : w0 ≤ lastD w0 L' := lastD_le_of_strict (strict_tail hst_R)
      rw [hlast_eq, hlen_eq, Nat.mul_add]
      omega

/-- **MAIN UNIVERSAL UPPER BOUND (`even_step2_parity_block_upper`):**
    For EVERY `m ≥ 2`, EVERY `D ≥ 2`, and EVERY `(2*m, D)`-admissible word `w`:
    ```
      (2 * m - 1) * w.count true ≤ (2 * m - 2) * w.length + 6 * m.
    ``` -/
theorem even_step2_parity_block_upper {m D : Nat} (hm : 2 ≤ m) (hD : 2 ≤ D) (w : List Bool)
    (hadm : Admissible (2 * m) D w) :
    (2 * m - 1) * w.count true ≤ (2 * m - 2) * w.length + 6 * m := by
  have hcnt := count_true_add_false w
  let Z := zeroPosAux 0 w
  have hZ_len : Z.length = w.count false := zeroPosAux_length 0 w
  have hZ_st : StrictlyInc Z := zeroPosAux_strict 0 w
  have hZ_lt : ∀ x ∈ Z, x < w.length := fun x hx => by
    have := zeroPosAux_bounds 0 w x hx; omega
  have hZ_cov : ∀ x, x < w.length → w[x]? = some false → x ∈ Z := fun x _ hf =>
    (mem_zeroPosAux_iff 0 w x).mpr ⟨Nat.zero_le x, by simpa using hf⟩
  -- Enough to prove w.length ≤ (2 * m - 1) * Z.length + 6 * m!
  suffices hmain : w.length ≤ (2 * m - 1) * Z.length + 6 * m by
    have hmul : (2 * m - 1) * w.count true + (2 * m - 1) * Z.length = (2 * m - 1) * w.length := by
      rw [hZ_len, ← Nat.mul_add, hcnt]
    have h1 : (2 * m - 1) * w.length = (2 * m - 2) * w.length + w.length := by
      have : 2 * m - 1 = (2 * m - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
  cases hZ_eq : Z with
  | nil =>
    -- No zeros at all → w.length < 2 * m!
    have hle : w.length - 0 ≤ 2 * m := by
      by_cases hgt : 2 * m ≤ w.length
      · exfalso
        apply hadm 0 1 (by decide) (by omega)
        intro j
        have hlt : 0 + j.val * 1 < w.length := by have := j.isLt; omega
        rw [List.getElem?_eq_getElem hlt]
        cases hb : w[0 + j.val * 1]'hlt with
        | true => rfl
        | false =>
          have hmem := hZ_cov (0 + j.val * 1) hlt (by rw [List.getElem?_eq_getElem hlt, hb])
          rw [hZ_eq] at hmem; cases hmem
      · omega
    omega
  | cons z0 Z' =>
    rw [hZ_eq] at hZ_st hZ_lt
    rcases hsp : splitParity (z0 % 2) Z' with ⟨P0, R0⟩
    have hspec := splitParity_spec (z0 % 2) Z'
    rw [hsp] at hspec
    rcases hspec with ⟨hZ'_eq, hP0_par, hR0_par⟩
    cases R0 with
    | nil =>
      -- All zeros have parity z0 % 2 → opposite parity has ZERO zeros → w.length ≤ 4 * m!
      have hlen_le : w.length ≤ 4 * m := by
        by_cases hgt : 4 * m < w.length
        · exfalso
          let start := if z0 % 2 = 0 then 1 else 0
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := start)
            (by dsimp only [start]; split <;> omega)
          intro j hj hfalse
          have hlt : start + j * 2 < w.length := by dsimp only [start]; split <;> omega
          have hmem := hZ_cov (start + j * 2) hlt hfalse
          rw [hZ_eq, hZ'_eq, List.append_nil] at hmem
          rcases List.mem_cons.mp hmem with heq | hP0
          · dsimp only [start] at heq; split at heq <;> omega
          · have := hP0_par _ hP0; dsimp only [start] at this; split at this <;> omega
        · omega
      omega
    | cons v1 L1 =>
      -- First parity flip from u0 := lastD z0 P0 to v1!
      let u0 := lastD z0 P0
      have hst_B0 : StrictlyInc (z0 :: P0) := by
        rw [hZ'_eq] at hZ_st
        have haux : ∀ (A B : List Nat), StrictlyInc (A ++ B) → StrictlyInc A := by
          intro A; induction A with
          | nil => intro _ _; trivial
          | cons a as iha => intro B hAB; cases as with | nil => trivial | cons _ _ => exact ⟨hAB.1, iha B hAB.2⟩
        exact haux (z0 :: P0) (v1 :: L1) hZ_st
      have hst_tail : StrictlyInc (u0 :: v1 :: L1) := by
        have haux : ∀ (a : Nat) (A B : List Nat), StrictlyInc (a :: (A ++ B)) → StrictlyInc (lastD a A :: B) := by
          intro a A; induction A generalizing a with
          | nil => intro B h; exact h
          | cons b bs iha => intro B h; exact iha b B h.2
        rw [hZ'_eq] at hZ_st; exact haux z0 P0 (v1 :: L1) hZ_st
      have hu0_v1 : u0 < v1 := hst_tail.1
      have hv1_par : v1 % 2 ≠ z0 % 2 := hR0_par v1 L1 rfl
      have hu0_par : u0 % 2 = z0 % 2 := by
        rcases List.mem_cons.mp (lastD_mem z0 P0) with hEq | hP0
        · exact congrArg (· % 2) hEq
        · exact hP0_par u0 hP0
      -- No zero of parity v1 % 2 exists before v1 → v1 ≤ 4 * m!
      have hv1_le : v1 ≤ 4 * m := by
        by_cases hgt : 4 * m < v1
        · exfalso
          let start := v1 % 2
          apply no_false_step2_bound (k := 2 * m) (by omega) hD hadm (start := start)
            (by have := hZ_lt v1 (by rw [hZ'_eq]; simp); dsimp only [start]; omega)
          intro j hj hfalse
          have hlt_v1 : start + j * 2 < v1 := by dsimp only [start]; omega
          have hlt_w : start + j * 2 < w.length := Nat.lt_trans hlt_v1 (hZ_lt v1 (by rw [hZ'_eq]; simp))
          have hmem := hZ_cov (start + j * 2) hlt_w hfalse
          rw [hZ_eq, hZ'_eq] at hmem
          rcases List.mem_cons.mp hmem with heq | hPR
          · dsimp only [start] at heq; omega
          · rcases List.mem_append.mp hPR with hP0 | hR
            · have := hP0_par _ hP0; dsimp only [start] at this; omega
            · rcases List.mem_cons.mp hR with heq | hL1
              · omega
              · have := strict_head_lt_mem (strict_tail hst_tail) _ hL1; omega
        · omega
      -- Suffix after zEnd := lastD v1 L1 has no zeros → w.length - zEnd ≤ 2 * m!
      let zEnd := lastD v1 L1
      have hlast_Z : zEnd = lastD z0 Z' := by rw [hZ'_eq, lastD_append]; rfl
      have hle_end : ∀ y ∈ z0 :: Z', y ≤ zEnd := by
        rw [hlast_Z]; exact mem_le_lastD hZ_st
      have hsuf : w.length - zEnd ≤ 2 * m := no_false_interval_le (by omega) (by omega) hadm
        (Nat.le_refl w.length) (fun x hzx hxw hfalse => by
          have hmem := hZ_cov x hxw hfalse
          rw [hZ_eq] at hmem
          have := hle_end x hmem; omega)
      -- Apply telescoping_even_blocks to (u0, v1, L1)!
      have hcov1 : CoversZerosIn w u0 zEnd (v1 :: L1) := by
        intro x hux hxend hfalse
        have hxlt : x < w.length := Nat.lt_trans hxend (hZ_lt zEnd (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 (lastD_mem v1 L1))))
        have hmem := hZ_cov x hxlt hfalse
        rw [hZ_eq, hZ'_eq] at hmem
        rcases List.mem_cons.mp hmem with rfl | hPR
        · have := lastD_le_of_strict hst_B0; omega
        · rcases List.mem_append.mp hPR with hP0 | hR
          · have := mem_le_lastD hst_B0 x (List.mem_cons_of_mem z0 hP0)
            omega
          · exact hR
      have htel := telescoping_even_blocks hm hD hadm L1.length u0 v1 L1 rfl hu0_v1
        (by omega) (strict_tail hst_tail)
        (fun x hx => hZ_lt x (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 hx)))
        hcov1
      rw [Nat.mul_assoc 2 (2 * m - 1) (L1.length + 1)] at htel
      have hL1_le : L1.length + 1 ≤ (z0 :: Z').length := by rw [hZ'_eq]; simp; omega
      have hmul_le : (2 * m - 1) * (L1.length + 1) ≤ (2 * m - 1) * (z0 :: Z').length :=
        Nat.mul_le_mul_left (2 * m - 1) hL1_le
      have hu0_le_end : u0 ≤ zEnd := Nat.le_trans (Nat.le_of_lt hu0_v1) (lastD_le_of_strict (strict_tail hst_tail))
      have hzEnd_le : zEnd ≤ w.length := Nat.le_of_lt (hZ_lt zEnd (by rw [hZ'_eq]; exact List.mem_cons_of_mem z0 (List.mem_append_right P0 (lastD_mem v1 L1))))
      omega

/-- **MAIN THEOREM 2 (Universal Even-`k` Half-Split Exact Cutoff Law):**
    For EVERY `m ≥ 2` and EVERY `D ≥ 2` with `AllStepsCoprime (2 * m - 1) D`
    (i.e. `2 ≤ D < lpf(2 * m - 1)`):
    `β_{2m}(D) = (2m - 2) / (2m - 1)` EXACT! -/
theorem beta_even_half_split_exact {m D : Nat} (hm : 2 ≤ m) (hD2 : 2 ≤ D)
    (hcop : AllStepsCoprime (2 * m - 1) D) :
    IsDensity (2 * m) D (2 * m - 2) (2 * m - 1) := by
  apply of_finite_bounds (by omega) (upperError := 6 * m) (lowerError := (2 * m - 1) * (2 * m - 2))
  · intro w hadm
    exact even_step2_parity_block_upper hm hD2 w hadm
  · intro n
    exact primeModWord_lower_bound (k := 2 * m) (M := 2 * m - 1) (by omega) (by omega) hcop n

/-- **COROLLARY (Infinite Odd-Prime-Plus-One Exact Cutoff Family):**
    For EVERY odd prime `p ≥ 3` and EVERY `2 ≤ D < p`, `β_{p + 1}(D) = (p - 1) / p` EXACT! -/
theorem beta_prime_plus_one_exact {p D : Nat} (hp : IsPrime p) (hodd : p % 2 = 1)
    (hD2 : 2 ≤ D) (hDp : D < p) :
    IsDensity (p + 1) D (p - 1) p := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  let m := (p + 1) / 2
  have hm2 : 2 ≤ m := by omega
  have h2m : 2 * m = p + 1 := by omega
  have h2m1 : 2 * m - 1 = p := by omega
  have h2m2 : 2 * m - 2 = p - 1 := by omega
  have hcop : AllStepsCoprime (2 * m - 1) D := by
    intro d hd1 hd2; rw [h2m1]; exact hp.2 d hd1 (by omega)
  have hres := beta_even_half_split_exact hm2 hD2 hcop
  rwa [h2m2, h2m1, h2m] at hres

/-! ## Section 3. Concrete Exact Composite & Even-`k` Cutoff Ladders -/

private theorem allStepsCoprime_of_decide {M D : Nat}
    (h : (List.range D).all (fun i => Nat.gcd (i + 1) M == 1) = true) :
    AllStepsCoprime M D := by
  intro d hd1 hd2
  have h1 := List.all_eq_true.mp h (d - 1) (List.mem_range.mpr (by omega))
  have hEq : (d - 1) + 1 = d := by omega
  rw [hEq] at h1
  exact beq_iff_eq.mp h1

theorem beta_4_exact_D2 : IsDensity 4 2 2 3 :=
  beta_even_half_split_exact (m := 2) (by decide) (by decide) (allStepsCoprime_of_decide (by decide))

theorem beta_6_exact_D2_to_4 : ∀ D, 2 ≤ D → D ≤ 4 → IsDensity 6 D 4 5 := fun D h2 h4 =>
  beta_even_half_split_exact (m := 3) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 5) (D := 4) (by decide) d hd1 (by omega))

theorem beta_8_exact_D2_to_6 : ∀ D, 2 ≤ D → D ≤ 6 → IsDensity 8 D 6 7 := fun D h2 h6 =>
  beta_even_half_split_exact (m := 4) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 7) (D := 6) (by decide) d hd1 (by omega))

theorem beta_9_exact_1_to_2 : ∀ D, 1 ≤ D → D ≤ 2 → IsDensity 9 D 8 9 := fun D h1 h2 =>
  beta_k_exact_below_lpf (k := 9) (by decide) h1
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 9) (D := 2) (by decide) d hd1 (by omega))

theorem beta_10_exact_D2 : IsDensity 10 2 8 9 :=
  beta_even_half_split_exact (m := 5) (by decide) (by decide) (allStepsCoprime_of_decide (by decide))

theorem beta_12_exact_D2_to_10 : ∀ D, 2 ≤ D → D ≤ 10 → IsDensity 12 D 10 11 := fun D h2 h10 =>
  beta_even_half_split_exact (m := 6) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 11) (D := 10) (by decide) d hd1 (by omega))

theorem beta_14_exact_D2_to_12 : ∀ D, 2 ≤ D → D ≤ 12 → IsDensity 14 D 12 13 := fun D h2 h12 =>
  beta_even_half_split_exact (m := 7) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 13) (D := 12) (by decide) d hd1 (by omega))

theorem beta_15_exact_1_to_2 : ∀ D, 1 ≤ D → D ≤ 2 → IsDensity 15 D 14 15 := fun D h1 h2 =>
  beta_k_exact_below_lpf (k := 15) (by decide) h1
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 15) (D := 2) (by decide) d hd1 (by omega))

theorem beta_18_exact_D2_to_16 : ∀ D, 2 ≤ D → D ≤ 16 → IsDensity 18 D 16 17 := fun D h2 h16 =>
  beta_even_half_split_exact (m := 9) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 17) (D := 16) (by decide) d hd1 (by omega))

theorem beta_20_exact_D2_to_18 : ∀ D, 2 ≤ D → D ≤ 18 → IsDensity 20 D 18 19 := fun D h2 h18 =>
  beta_even_half_split_exact (m := 10) (by decide) h2
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 19) (D := 18) (by decide) d hd1 (by omega))

theorem beta_25_exact_1_to_4 : ∀ D, 1 ≤ D → D ≤ 4 → IsDensity 25 D 24 25 := fun D h1 h4 =>
  beta_k_exact_below_lpf (k := 25) (by decide) h1
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 25) (D := 4) (by decide) d hd1 (by omega))

theorem beta_35_exact_1_to_4 : ∀ D, 1 ≤ D → D ≤ 4 → IsDensity 35 D 34 35 := fun D h1 h4 =>
  beta_k_exact_below_lpf (k := 35) (by decide) h1
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 35) (D := 4) (by decide) d hd1 (by omega))

theorem beta_49_exact_1_to_6 : ∀ D, 1 ≤ D → D ≤ 6 → IsDensity 49 D 48 49 := fun D h1 h6 =>
  beta_k_exact_below_lpf (k := 49) (by decide) h1
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 49) (D := 6) (by decide) d hd1 (by omega))

/-- Period-7 witness giving `β_9(D) ≥ 6/7` for ALL `1 ≤ D ≤ 6`! -/
theorem beta_9_lower_3_to_6 : ∀ D, 1 ≤ D → D ≤ 6 → ∀ n : Nat,
    ∃ w : List Bool, w.length = n ∧ Admissible 9 D w ∧
      6 * n ≤ 7 * w.count true + 42 := fun D _ h6 n =>
  primeModWord_lower_bound (k := 9) (M := 7) (D := D) (by decide) (by decide)
    (fun d hd1 hd2 => allStepsCoprime_of_decide (M := 7) (D := 6) (by decide) d hd1 (by omega)) n

/-! ## Section 4. Certified Periodic Lower Bounds Closing `β_7(8) = 31/42` and `β_9(9) = 50/63` -/

/-- Periodic sequence defined by repeating a finite Boolean block `pat`. -/
def periodicBlockWord (pat : List Bool) (i : Nat) : Bool :=
  pat.getD (i % pat.length) false

private theorem periodicBlockWord_periodic (pat : List Bool) :
    Periodic (periodicBlockWord pat) pat.length := by
  intro i; unfold periodicBlockWord; rw [Nat.add_mod_right]

private theorem periodicBlockWord_block_count (pat : List Bool) :
    ((List.range pat.length).map (periodicBlockWord pat)).count true = pat.count true := by
  have hmap : (List.range pat.length).map (periodicBlockWord pat) = pat := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, periodicBlockWord, Nat.mod_eq_of_lt hi2,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hmap]

private def periodicBlockCheck (k D : Nat) (pat : List Bool) : Bool :=
  (List.range D).all fun d' =>
    let d := d' + 1
    (List.range pat.length).all fun a =>
      (List.range k).any fun j => !(periodicBlockWord pat (a + j * d))

private theorem periodicBlockWord_cutoffFree {k D : Nat} {pat : List Bool}
    (hL : 0 < pat.length) (hchk : periodicBlockCheck k D pat = true) :
    CutoffFree k D (periodicBlockWord pat) := by
  intro a d hd1 hd2 hall
  have h1 := List.all_eq_true.mp hchk (d - 1) (List.mem_range.mpr (by omega))
  have hd_eq : (d - 1) + 1 = d := by omega
  have h2 := List.all_eq_true.mp h1 (a % pat.length) (List.mem_range.mpr (Nat.mod_lt a hL))
  rcases List.any_eq_true.mp h2 with ⟨j, hj_mem, hj_false⟩
  have hj_lt : j < k := List.mem_range.mp hj_mem
  have htrue := hall j hj_lt
  have hmod_eq : periodicBlockWord pat (a % pat.length + j * d) = periodicBlockWord pat (a + j * d) := by
    unfold periodicBlockWord
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hd_eq, hmod_eq, htrue] at hj_false
  simp at hj_false

/-- General certified periodic lower bound: if a length-`L` block `pat` with `c` ones passes
    `periodicBlockCheck k D pat = true`, then every `n` admits an `(k, D)`-admissible word of
    length `n` with `c * n ≤ L * w.count true + L * c`. -/
theorem periodicBlock_lower_bound {k D : Nat} {pat : List Bool}
    (hL : 0 < pat.length) (hchk : periodicBlockCheck k D pat = true) (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible k D w ∧
      pat.count true * n ≤ pat.length * w.count true + pat.length * pat.count true := by
  refine ⟨(List.range n).map (periodicBlockWord pat), by simp,
          admissible_range_of_cutoffFree (periodicBlockWord_cutoffFree hL hchk) n,
          count_periodic_lower (periodicBlockWord pat) pat.length (pat.count true) hL
            (periodicBlockWord_periodic pat) (periodicBlockWord_block_count pat) n⟩

/-- Explicit period-84 witness (`62` ones, density `62/84 = 31/42`) for `(k, D) = (7, 8)`. -/
def witnessK7D8 : List Bool :=
  [true, false, true, true, true, false, false, true, true, true, true, true,
   false, true, true, true, true, true, false, false, true, true, true, false,
   true, true, true, true, false, true, true, true, true, false, true, true,
   false, true, false, true, false, false, true, true, true, true, true, false,
   true, true, true, true, true, true, false, true, true, true, false, true,
   true, false, true, true, true, true, true, false, false, true, false, true,
   true, true, true, false, true, true, true, true, false, true, true, true]

/-- Explicit period-63 witness (`50` ones, density `50/63`) for `(k, D) = (9, 9)`. -/
def witnessK9D9 : List Bool :=
  [true, true, true, true, true, true, true, true, false, false, false, false,
   false, true, true, true, true, true, true, true, true, false, true, true,
   false, true, true, true, true, true, true, false, true, true, true, true,
   true, true, false, true, true, true, true, true, true, false, true, true,
   true, true, true, true, false, true, true, true, true, true, true, false,
   true, true, false]

/-- **Certified Periodic Lower Bound Closing `β_7(8) = 31/42` (48/48 of `k = 7`!):**
    For EVERY `n : Nat`, there exists a `(7, 8)`-admissible word `w` of length `n` with
    `31 * n ≤ 42 * w.count true + 2604` (matching the Myhill–Nerode upper bound `31/42`
    and completing the double-step Roth-escape staircase `6/7 → 37/49 → 31/42 → 36/49`!). -/
theorem beta_7_lower_D8_31_42 (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible 7 8 w ∧
      31 * n ≤ 42 * w.count true + 2604 := by
  have hlen : witnessK7D8.length = 84 := by decide
  have hcnt : witnessK7D8.count true = 62 := by decide
  have hchk : periodicBlockCheck 7 8 witnessK7D8 = true := by decide
  obtain ⟨w, hwl, hwa, hwb⟩ := periodicBlock_lower_bound (by omega) hchk n
  rw [hlen, hcnt] at hwb
  exact ⟨w, hwl, hwa, by omega⟩

/-- **Certified Periodic Lower Bound Closing `β_9(9) = 50/63` (improving on `[29/37, 39/49]`!):**
    For EVERY `n : Nat`, there exists a `(9, 9)`-admissible word `w` of length `n` with
    `50 * n ≤ 63 * w.count true + 3150` (matching the Myhill–Nerode upper bound `50/63`!). -/
theorem beta_9_lower_D9_50_63 (n : Nat) :
    ∃ w : List Bool, w.length = n ∧ Admissible 9 9 w ∧
      50 * n ≤ 63 * w.count true + 3150 := by
  have hlen : witnessK9D9.length = 63 := by decide
  have hcnt : witnessK9D9.count true = 50 := by decide
  have hchk : periodicBlockCheck 9 9 witnessK9D9 = true := by decide
  obtain ⟨w, hwl, hwa, hwb⟩ := periodicBlock_lower_bound (by omega) hchk n
  rw [hlen, hcnt] at hwb
  exact ⟨w, hwl, hwa, hwb⟩

end CompositeCutoffLaws
