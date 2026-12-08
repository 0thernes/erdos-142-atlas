-- SPDX-License-Identifier: Apache-2.0
import RookFolnerFast

/-!
# Universal Coprime-Step Prime-Resonance No-Go Theorem (`∀ k ≥ 5`) and World-Record `SA_2(H_17) = 3856 / 4129`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only Lean 4.35.0.

## Link 4 — Two Interlocked Results

1. **Universal Unit-Determinant Convergent & Infinite-Window Coprime-Step No-Go Theorem (`∀ k ≥ 5`):**
   * For every integer `k`, the mod-`k` convergent `C(k) = (k² - 4k + 5) / (k² - 3k + 4)` exceeds the
     Round-2 Rook-Placement limit `R(k, 2) = (k³ - 4k² + 6k - 3) / (k³ - 3k² + 5k - 2)` with exact
     algebraic determinant `+2` (`rook_sa2_convergent_det_two`), and **unit determinant `+1`** after
     halving for every odd `k = 2m + 1` (`rook_sa2_odd_unit_det`):
     `5/7 vs 52/73` (`k=5`), `13/16 vs 186/229` (`k=7`), `41/46 vs 910/1021` (`k=11`),
     `61/67 vs 1596/1753` (`k=13`), `113/121 vs 3856/4129` (`k=17`).
   * The explicit 3-class mod-`k` pseudo-distribution `yModK3 k` (`D = (k - 2)(k² - 3k + 4)`) achieves
     density `C(k) > R(k, 2)`, satisfies **ALL** `SA_2` boolean non-negativity atoms (`|I| + |J| ≤ 3`)
     on all of `ℕ` (`yModK3_saAtom_nonneg`), and satisfies **EVERY** lifted `k`-AP constraint
     on **EVERY** progression `a, a+d, ..., a+(k-1)d` with `Nat.gcd d k = 1` across **ALL `N : Nat`**
     with **ZERO window bound** (`yModK3_coprime_step_ap_lift_nonneg`)!
   * Conversely, for **EVERY** step `d ≥ 1` with `Nat.gcd d k > 1`, `yModK3 k` breaks sharply at
     `a = 0, I = [], J = [1, 1 + k]` with exact violation `-(k - 2) < 0` (`yModK3_noncoprime_step_sharp_break`).
   * **Corollary (`yModK3_prime_step_dichotomy`):** For every prime `p ≥ 5`, no non-negative linear
     combination of lifted `SA_2` constraints restricted to steps `p ∤ d` — of ANY window size `M`
     or length `N` — can ever prove `SA_2(H_p(N))/N < (p² - 4p + 5)/(p² - 3p + 4)`.
     Step divisibility by `p` (via Følner prime `p ∈ primes` or explicit `d₀ = p`) is mathematically
     necessary for every prime `p ≥ 5`!

2. **World-Record Exact Prime Rung `lim SA_2(H_17(N)) / N = 3856 / 4129` (`sa2_H17_exact_limit_3856_over_4129`):**
   * Certifies the highest exact Round-2 Sherali–Adams limit to date via a 168-template, 290-pattern
     `RookFolnerFast` radix-trie Følner certificate (`M = 68`, `scale = 305752`, `15` primes `≤ 47`
     including the necessary resonance-breaking prime `17`), extending the unbroken machine-checked
     exact `SA_2` Rook-Duality ladder to **15 consecutive rungs `k = 3..17`**!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 250000
set_option maxHeartbeats 4000000

namespace SA2PrimeResonanceAllOddP

open SAHierarchyExact (sumR saAtom saAtomMulX)
open RookFolnerSA
open RookFolnerFast

/-! ## Section 1. Universal Exact Polynomials & Unit-Determinant Convergent Law -/

def rookNum2 (k : Int) : Int := k * k * k - 4 * k * k + 6 * k - 3
def rookDen2 (k : Int) : Int := k * k * k - 3 * k * k + 5 * k - 2
def convNum2 (k : Int) : Int := k * k - 4 * k + 5
def convDen2 (k : Int) : Int := k * k - 3 * k + 4

private theorem rookBoard_0_right (m : Nat) : rookBoard m 0 = 1 := by
  cases m <;> rfl

private theorem rookBoard_1_right (m : Nat) : rookBoard m 1 = m + 1 := by
  cases m with
  | zero => rfl
  | succ n =>
    change rookBoard (n + 1) 0 + (n + 1) * rookBoard n 0 = n + 1 + 1
    rw [rookBoard_0_right, rookBoard_0_right]; omega

private theorem rookBoard_2_right (m : Nat) : rookBoard m 2 = m * m + m + 1 := by
  cases m with
  | zero => rfl
  | succ n =>
    change rookBoard (n + 1) 1 + (n + 1) * rookBoard n 1 = (n + 1) * (n + 1) + (n + 1) + 1
    rw [rookBoard_1_right, rookBoard_1_right]
    have h1 : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by rw [Nat.mul_succ]
    omega

private theorem rookBoard_3_right (m : Nat) : rookBoard m 3 = m * m * m + 2 * m + 1 := by
  cases m with
  | zero => rfl
  | succ n =>
    change rookBoard (n + 1) 2 + (n + 1) * rookBoard n 2 =
      (n + 1) * (n + 1) * (n + 1) + 2 * (n + 1) + 1
    rw [rookBoard_2_right, rookBoard_2_right]
    grind

/-- Exact polynomial formulas for `rookNum k 2` and `rookD k 2` for every `k ≥ 3`. -/
theorem rook_sa2_exact_polys (k : Nat) (hk : 3 ≤ k) :
    (rookNum k 2 : Int) = rookNum2 (k : Int) ∧ (rookD k 2 : Int) = rookDen2 (k : Int) := by
  unfold rookNum rookD rookNum2 rookDen2
  rw [rookBoard_2_right (k - 2), rookBoard_3_right (k - 1)]
  have h1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  have h2 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
  simp only [Int.natCast_add, Int.natCast_mul, h1, h2]
  have hcast1 : ((1 : Nat) : Int) = 1 := rfl
  have hcast2 : ((2 : Nat) : Int) = 2 := rfl
  rw [hcast1, hcast2]
  constructor <;> grind

/-- **UNIVERSAL CONVERGENT DETERMINANT IDENTITY (`∀ k : Int`):**
    `convNum2 k * rookDen2 k - convDen2 k * rookNum2 k = 2`. -/
theorem rook_sa2_convergent_det_two (k : Int) :
    convNum2 k * rookDen2 k - convDen2 k * rookNum2 k = 2 := by
  unfold convNum2 convDen2 rookNum2 rookDen2; grind

/-- **EXACT UNIT-DETERMINANT CONVERGENT FOR EVERY ODD `k = 2m + 1`:**
    Halving `convNum2 (2m + 1)` and `convDen2 (2m + 1)` gives coprime integers
    `p_m = 2m² - 2m + 1`, `q_m = 2m² - m + 1` with `p_m * rookDen2 - q_m * rookNum2 = +1`! -/
theorem rook_sa2_odd_unit_det (m : Int) :
    let k := 2 * m + 1
    let pm := 2 * m * m - 2 * m + 1
    let qm := 2 * m * m - m + 1
    2 * pm = convNum2 k ∧ 2 * qm = convDen2 k ∧ pm * rookDen2 k - qm * rookNum2 k = 1 := by
  dsimp only []
  unfold convNum2 convDen2 rookNum2 rookDen2
  refine ⟨by grind, by grind, by grind⟩

/-! ## Section 2. Universal Infinite-Window Coprime-Step No-Go Theorem (`∀ k ≥ 5`) -/

/-- Exact integer moment values of the 3-class mod-`k` pseudo-distribution `yModK3 k`. -/
def y0Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 3 * (k : Int) + 4)
def y1Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 4 * (k : Int) + 5)
def y2Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 5 * (k : Int) + 7)
def yGenMod (k : Nat) : Int := ((k : Int) - 3) * ((k : Int) * (k : Int) - 5 * (k : Int) + 7)
def y2RepMod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 6 * (k : Int) + 10)
def yAll3Mod (k : Nat) : Int := ((k : Int) - 2) * ((k : Int) * (k : Int) - 6 * (k : Int) + 9)

/-- Classify an arbitrary triple `(a, b, c)` by its count of distinct residues mod `k`:
    all 3 equal -> `yAll3Mod k`, all 3 distinct -> `yGenMod k`, exactly 2 equal -> `y2RepMod k`. -/
def yTripleMod (k a b c : Nat) : Int :=
  let ra := a % k; let rb := b % k; let rc := c % k
  if ra = rb ∧ rb = rc then yAll3Mod k
  else if ra ≠ rb ∧ ra ≠ rc ∧ rb ≠ rc then yGenMod k
  else y2RepMod k

/-- Explicit 3-class mod-`k` pseudo-distribution `yModK3 k` evaluated directly on `Nodup` lists
    (invariant under all permutations of `S`, zero deduplication needed on `Nodup` inputs!). -/
def yModK3 (k : Nat) : List Nat → Int
  | [] => y0Mod k
  | [_] => y1Mod k
  | [_, _] => y2Mod k
  | [a, b, c] => yTripleMod k a b c
  | _ => 0

private theorem yTripleMod_all3 {k a b c : Nat} (h1 : a % k = b % k) (h2 : b % k = c % k) :
    yTripleMod k a b c = yAll3Mod k := by
  unfold yTripleMod; dsimp only []
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩)]

private theorem yTripleMod_distinct {k a b c : Nat}
    (h1 : a % k ≠ b % k) (h2 : a % k ≠ c % k) (h3 : b % k ≠ c % k) :
    yTripleMod k a b c = yGenMod k := by
  unfold yTripleMod; dsimp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h1 h.1)),
      ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2, h3⟩)]

private theorem yTripleMod_2rep_ab {k a b c : Nat} (h1 : a % k = b % k) (h2 : b % k ≠ c % k) :
    yTripleMod k a b c = y2RepMod k := by
  unfold yTripleMod; dsimp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.2)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.1 h1))]

private theorem yTripleMod_2rep_ac {k a b c : Nat} (h1 : a % k = c % k) (h2 : a % k ≠ b % k) :
    yTripleMod k a b c = y2RepMod k := by
  unfold yTripleMod; dsimp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2.1 h1))]

private theorem yTripleMod_2rep_bc {k a b c : Nat} (h1 : b % k = c % k) (h2 : a % k ≠ b % k) :
    yTripleMod k a b c = y2RepMod k := by
  unfold yTripleMod; dsimp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => h2 h.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => h.2.2 h1))]

private theorem yTripleMod_perm {k a b c a' b' c' : Nat}
    (hp : [a, b, c].Perm [a', b', c']) :
    yTripleMod k a b c = yTripleMod k a' b' c' := by
  have h1 : ∀ x y z : Nat, yTripleMod k y x z = yTripleMod k x y z := by
    intro x y z
    by_cases hxy : x % k = y % k <;> by_cases hyz : y % k = z % k <;> by_cases hxz : x % k = z % k
    · rw [yTripleMod_all3 hxy.symm hxz, yTripleMod_all3 hxy hyz]
    · exact absurd (hxy.trans hyz) hxz
    · exact absurd (hxy.symm.trans hxz) hyz
    · rw [yTripleMod_2rep_ab hxy.symm hxz, yTripleMod_2rep_ab hxy hyz]
    · exact absurd (hxz.trans hyz.symm) hxy
    · rw [yTripleMod_2rep_ac hyz (fun h => hxy h.symm), yTripleMod_2rep_bc hyz hxy]
    · rw [yTripleMod_2rep_bc hxz (fun h => hxy h.symm), yTripleMod_2rep_ac hxz hxy]
    · rw [yTripleMod_distinct (fun h => hxy h.symm) hyz hxz, yTripleMod_distinct hxy hxz hyz]
  have h2 : ∀ x y z : Nat, yTripleMod k x z y = yTripleMod k x y z := by
    intro x y z
    by_cases hxy : x % k = y % k <;> by_cases hyz : y % k = z % k <;> by_cases hxz : x % k = z % k
    · rw [yTripleMod_all3 hxz hyz.symm, yTripleMod_all3 hxy hyz]
    · exact absurd (hxy.trans hyz) hxz
    · exact absurd (hxy.symm.trans hxz) hyz
    · rw [yTripleMod_2rep_ac hxy hxz, yTripleMod_2rep_ab hxy hyz]
    · exact absurd (hxz.trans hyz.symm) hxy
    · rw [yTripleMod_2rep_bc hyz.symm hxz, yTripleMod_2rep_bc hyz hxy]
    · rw [yTripleMod_2rep_ab hxz (fun h => hyz h.symm), yTripleMod_2rep_ac hxz hxy]
    · rw [yTripleMod_distinct hxz hxy (fun h => hyz h.symm), yTripleMod_distinct hxy hxz hyz]
  have hpair : ∀ x y z y' z' : Nat, [y, z].Perm [y', z'] → yTripleMod k x y z = yTripleMod k x y' z' := by
    intro x y z y' z' hp2
    have hm : y' ∈ [y, z] := hp2.mem_iff.mpr (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h
    · rw [h] at hp2 ⊢
      have hz : z = z' := by simpa using List.perm_singleton.mp hp2.cons_inv
      rw [hz]
    · rw [h] at hp2 ⊢
      have hsw : [y, z].Perm [z, y] := List.Perm.swap z y []
      have hz : y = z' := by simpa using List.perm_singleton.mp (hsw.symm.trans hp2).cons_inv
      rw [← hz]; exact (h2 x y z).symm
  have hmem : a' ∈ [a, b, c] := hp.mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h
  · rw [h] at hp ⊢; exact hpair a b c b' c' hp.cons_inv
  · rw [h] at hp ⊢
    have hsw : [a, b, c].Perm [b, a, c] := List.Perm.swap b a [c]
    rw [← h1 a b c]; exact hpair b a c b' c' (hsw.symm.trans hp).cons_inv
  · rw [h] at hp ⊢
    have hsw1 : [a, b, c].Perm [a, c, b] := List.Perm.cons a (List.Perm.swap c b [])
    have hsw2 : [a, c, b].Perm [c, a, b] := List.Perm.swap c a [b]
    rw [← h2 a b c, ← h1 a c b]
    exact hpair c a b b' c' ((hsw1.trans hsw2).symm.trans hp).cons_inv

/-- Permutation invariance of `yModK3 k` on all `Nodup` lists. -/
theorem yModK3_perm (k : Nat) (L1 L2 : List Nat) (h1 : L1.Nodup) (h2 : L2.Nodup)
    (heq : ∀ x, x ∈ L1 ↔ x ∈ L2) : yModK3 k L1 = yModK3 k L2 := by
  have hp : L1.Perm L2 := (List.perm_ext_iff_of_nodup h1 h2).mpr heq
  have hlen : L1.length = L2.length := hp.length_eq
  match L1, L2 with
  | [], [] => rfl
  | [_], [_] => rfl
  | [_, _], [_, _] => rfl
  | [a, b, c], [a', b', c'] => exact yTripleMod_perm hp
  | _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _ => rfl
  | [], _ :: _ | _ :: _, []
  | [_], _ :: _ :: _ | _ :: _ :: _, [_]
  | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _]
  | [_, _, _], _ :: _ :: _ :: _ :: _ | _ :: _ :: _ :: _ :: _, [_, _, _] =>
    simp at hlen

-- Exact algebraic identities & inequalities for yModK3 (k >= 5):
private theorem yModK3_arith (k : Nat) (hk : 5 ≤ k) :
    let K : Int := (k : Int)
    (0 < y0Mod k) ∧
    (0 ≤ yAll3Mod k) ∧
    (yAll3Mod k ≤ yGenMod k) ∧
    (yGenMod k ≤ y2RepMod k) ∧
    (y2RepMod k ≤ y2Mod k) ∧
    (y0Mod k - y1Mod k = (K - 2) * (K - 1)) ∧
    (y1Mod k - y2Mod k = (K - 2) * (K - 2)) ∧
    (y0Mod k - 2 * y1Mod k + y2Mod k = K - 2) ∧
    (y1Mod k - 2 * y2Mod k + yAll3Mod k = 0) ∧
    (y1Mod k - 2 * y2Mod k + yGenMod k = K - 3) ∧
    (y1Mod k - 2 * y2Mod k + y2RepMod k = K - 2) ∧
    (y2Mod k - yAll3Mod k = (K - 2) * (K - 2)) ∧
    (y2Mod k - yGenMod k = K * K - 5 * K + 7) ∧
    (y2Mod k - y2RepMod k = (K - 2) * (K - 3)) := by
  dsimp only []
  have hK5' : (5 : Int) ≤ (k : Int) := by omega
  unfold y0Mod y1Mod y2Mod yGenMod y2RepMod yAll3Mod
  generalize (k : Int) = K at hK5' ⊢
  have hK5 : 5 ≤ K := hK5'
  have hq0 : 0 < K * K - 3 * K + 4 := by
    have : K * K ≥ 5 * K := Int.mul_le_mul_of_nonneg_right hK5 (by omega)
    omega
  have hq9 : 0 ≤ K * K - 6 * K + 9 := by
    have : (K - 3) * (K - 3) = K * K - 6 * K + 9 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [← this]; exact Int.mul_nonneg (by omega) (by omega)
  have hdiff_2r_g : (K - 2) * (K * K - 6 * K + 10) - (K - 3) * (K * K - 5 * K + 7) = 1 := by
    have e1 : (K - 2) * (K * K - 6 * K + 10) = K * (K * K) - 8 * (K * K) + 22 * K - 20 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have : K * (6 * K) = 6 * (K * K) := by rw [← Int.mul_assoc, Int.mul_comm K 6, Int.mul_assoc]
      rw [this]; omega
    have e2 : (K - 3) * (K * K - 5 * K + 7) = K * (K * K) - 8 * (K * K) + 22 * K - 21 := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
      have : K * (5 * K) = 5 * (K * K) := by rw [← Int.mul_assoc, Int.mul_comm K 5, Int.mul_assoc]
      rw [this]; omega
    rw [e1, e2]; omega
  have hdiff_2r_a : (K - 2) * (K * K - 6 * K + 10) - (K - 2) * (K * K - 6 * K + 9) = K - 2 := by
    rw [← Int.mul_sub]; omega
  have hdiff_2_2r : (K - 2) * (K * K - 5 * K + 7) - (K - 2) * (K * K - 6 * K + 10) = (K - 2) * (K - 3) := by
    rw [← Int.mul_sub]; congr 1; omega
  have hdiff_2_a : (K - 2) * (K * K - 5 * K + 7) - (K - 2) * (K * K - 6 * K + 9) = (K - 2) * (K - 2) := by
    rw [← Int.mul_sub]; congr 1; omega
  have hdiff_2_g : (K - 2) * (K * K - 5 * K + 7) - (K - 3) * (K * K - 5 * K + 7) = K * K - 5 * K + 7 := by
    rw [← Int.sub_mul]; omega
  have h01 : (K - 2) * (K * K - 3 * K + 4) - (K - 2) * (K * K - 4 * K + 5) = (K - 2) * (K - 1) := by
    rw [← Int.mul_sub]; congr 1; omega
  have h12 : (K - 2) * (K * K - 4 * K + 5) - (K - 2) * (K * K - 5 * K + 7) = (K - 2) * (K - 2) := by
    rw [← Int.mul_sub]; congr 1; omega
  have h012 : (K - 2) * (K * K - 3 * K + 4) - 2 * ((K - 2) * (K * K - 4 * K + 5)) +
      (K - 2) * (K * K - 5 * K + 7) = K - 2 := by
    have : (K - 2) * (K * K - 3 * K + 4) - 2 * ((K - 2) * (K * K - 4 * K + 5)) +
        (K - 2) * (K * K - 5 * K + 7) =
        ((K - 2) * (K * K - 3 * K + 4) - (K - 2) * (K * K - 4 * K + 5)) -
        ((K - 2) * (K * K - 4 * K + 5) - (K - 2) * (K * K - 5 * K + 7)) := by omega
    rw [this, h01, h12, ← Int.mul_sub]; omega
  have h12a : (K - 2) * (K * K - 4 * K + 5) - 2 * ((K - 2) * (K * K - 5 * K + 7)) +
      (K - 2) * (K * K - 6 * K + 9) = 0 := by
    have : (K - 2) * (K * K - 4 * K + 5) - 2 * ((K - 2) * (K * K - 5 * K + 7)) +
        (K - 2) * (K * K - 6 * K + 9) =
        ((K - 2) * (K * K - 4 * K + 5) - (K - 2) * (K * K - 5 * K + 7)) -
        ((K - 2) * (K * K - 5 * K + 7) - (K - 2) * (K * K - 6 * K + 9)) := by omega
    rw [this, h12, hdiff_2_a]; omega
  have h2_2r_nn : 0 ≤ (K - 2) * (K - 3) := Int.mul_nonneg (by omega) (by omega)
  refine ⟨Int.mul_pos (by omega) hq0, Int.mul_nonneg (by omega) hq9,
    by omega, by omega, by omega, h01, h12, h012, h12a, by omega, by omega, hdiff_2_a, hdiff_2_g, hdiff_2_2r⟩

/-- `yModK3 k` achieves the exact convergent density `C(k) = (k² - 4k + 5)/(k² - 3k + 4) > R(k, 2)`. -/
theorem yModK3_density_strictly_above_rook (k : Nat) (hk : 5 ≤ k) :
    0 < yModK3 k [] ∧
    convDen2 (k : Int) * yModK3 k [0] = convNum2 (k : Int) * yModK3 k [] ∧
    (rookNum k 2 : Int) * yModK3 k [] < (rookD k 2 : Int) * yModK3 k [0] := by
  have har := yModK3_arith k hk
  have hpoly := rook_sa2_exact_polys k (by omega)
  have hdet := rook_sa2_convergent_det_two (k : Int)
  refine ⟨har.1, ?_, ?_⟩
  · change convDen2 (k : Int) * y1Mod k = convNum2 (k : Int) * y0Mod k
    unfold convDen2 convNum2 y1Mod y0Mod; grind
  · change (rookNum k 2 : Int) * y0Mod k < (rookD k 2 : Int) * y1Mod k
    rw [hpoly.1, hpoly.2]
    unfold y0Mod y1Mod
    have hdiff : rookDen2 (k : Int) * (((k : Int) - 2) * ((k : Int) * (k : Int) - 4 * (k : Int) + 5)) -
        rookNum2 (k : Int) * (((k : Int) - 2) * ((k : Int) * (k : Int) - 3 * (k : Int) + 4)) =
        ((k : Int) - 2) * (convNum2 (k : Int) * rookDen2 (k : Int) - convDen2 (k : Int) * rookNum2 (k : Int)) := by
      unfold convNum2 convDen2
      rw [Int.mul_sub]
      have a1 : rookDen2 (k : Int) * (((k : Int) - 2) * ((k : Int) * (k : Int) - 4 * (k : Int) + 5)) =
          ((k : Int) - 2) * (((k : Int) * (k : Int) - 4 * (k : Int) + 5) * rookDen2 (k : Int)) := by
        rw [Int.mul_left_comm, Int.mul_comm (rookDen2 (k : Int))]
      have a2 : rookNum2 (k : Int) * (((k : Int) - 2) * ((k : Int) * (k : Int) - 3 * (k : Int) + 4)) =
          ((k : Int) - 2) * (((k : Int) * (k : Int) - 3 * (k : Int) + 4) * rookNum2 (k : Int)) := by
        rw [Int.mul_left_comm, Int.mul_comm (rookNum2 (k : Int))]
      rw [a1, a2]
    rw [hdet] at hdiff
    omega

/-- **ALL `SA_2` BOOLEAN NON-NEGATIVITY ATOMS HOLD UNCONDITIONALLY ON ALL OF `ℕ` (`∀ k ≥ 5`):**
    `0 ≤ saAtom (yModK3 k) I J` for EVERY `I, J : List Nat` with `|I| + |J| ≤ 3`. -/
theorem yModK3_saAtom_nonneg (k : Nat) (hk : 5 ≤ k) (I J : List Nat) (hlen : I.length + J.length ≤ 3) :
    0 ≤ saAtom (yModK3 k) I J := by
  have har := yModK3_arith k hk
  have htr : ∀ a b c : Nat, yAll3Mod k ≤ yTripleMod k a b c ∧ yTripleMod k a b c ≤ y2RepMod k := by
    intro a b c; unfold yTripleMod; dsimp only []
    split
    · exact ⟨Int.le_refl _, by omega⟩
    · split
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, Int.le_refl _⟩
  have h01nn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
  have h12nn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 2) := Int.mul_nonneg (by omega) (by omega)
  match J with
  | [] =>
    match I with
    | [] => change 0 ≤ y0Mod k; omega
    | [_] => change 0 ≤ y1Mod k; omega
    | [_, _] => change 0 ≤ y2Mod k; omega
    | [a, b, c] => have := htr a b c; change 0 ≤ yTripleMod k a b c; omega
    | _ :: _ :: _ :: _ :: _ => simp at hlen
  | [j0] =>
    match I with
    | [] => change 0 ≤ y0Mod k - y1Mod k; omega
    | [_] => change 0 ≤ y1Mod k - y2Mod k; omega
    | [a, b] => have := htr j0 a b; change 0 ≤ y2Mod k - yTripleMod k j0 a b; omega
    | _ :: _ :: _ :: _ => simp at hlen
  | [j0, j1] =>
    match I with
    | [] => change 0 ≤ (y0Mod k - y1Mod k) - (y1Mod k - y2Mod k); omega
    | [a] => have := htr j1 j0 a; change 0 ≤ (y1Mod k - y2Mod k) - (y2Mod k - yTripleMod k j1 j0 a); omega
    | _ :: _ :: _ => simp at hlen
  | [j0, j1, j2] =>
    match I with
    | [] =>
      have := htr j2 j1 j0
      change 0 ≤ ((y0Mod k - y1Mod k) - (y1Mod k - y2Mod k)) - ((y1Mod k - y2Mod k) - (y2Mod k - yTripleMod k j2 j1 j0))
      omega
    | _ :: _ => simp at hlen
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

-- Local `sumR` helpers (choice-free!):
private theorem sumR_congr_l {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR]; rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumR_le_l {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m); omega

private theorem sumR_add_l (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_mul_l (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

private theorem sumR_const_l (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumR_pick_l (n idx : Nat) (hidx : idx < n) (v : Int) :
    sumR n (fun j => if j = idx then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumR]
    by_cases h : m = idx
    · subst h
      have hz : sumR m (fun j => if j = m then v else 0) = 0 := by
        rw [sumR_congr_l (g := fun _ => (0 : Int)) (fun j hj => by simp [Nat.ne_of_lt hj]), sumR_const_l]; simp
      simp [hz]
    · have hlt : idx < m := by omega
      rw [ih hlt]; simp [h]

private theorem sumR_zero_of_all_zero (n : Nat) (f : Nat → Int) (h : ∀ j, j < n → f j = 0) :
    sumR n f = 0 := by
  rw [sumR_congr_l h, sumR_const_l, Int.mul_zero]

-- Choice-free coprime residue bijection: when gcd(d, k) = 1, (a + j*d) % k hits every residue r < k EXACTLY ONCE!
private theorem dvd_of_gcd_one_dvd_mul {k d m : Nat} (hcop : Nat.gcd d k = 1) (hdvd : k ∣ m * d) :
    k ∣ m := by
  have h1 : k ∣ Nat.gcd (m * d) (m * k) := Nat.dvd_gcd hdvd (Nat.dvd_mul_left k m)
  rw [Nat.gcd_mul_left, hcop, Nat.mul_one] at h1
  exact h1

private theorem ap_mod_k_inj {k a d j1 j2 : Nat} (hk : 1 ≤ k) (hcop : Nat.gcd d k = 1)
    (h1 : j1 < k) (h2 : j2 < k) (heq : (a + j1 * d) % k = (a + j2 * d) % k) : j1 = j2 := by
  have haux : ∀ u v : Nat, u ≤ v → v < k → (a + u * d) % k = (a + v * d) % k → u = v := by
    intro u v huv hvk he
    have hsub : ((v - u) * d) % k = 0 := by
      have hsum : a + v * d = (a + u * d) + (v - u) * d := by
        have : v = u + (v - u) := by omega
        conv => lhs; rw [this, Nat.add_mul, ← Nat.add_assoc]
      rw [hsum] at he
      have hmod := Nat.add_mod (a + u * d) ((v - u) * d) k
      rw [← he] at hmod
      have hlt1 : (a + u * d) % k < k := Nat.mod_lt _ (by omega)
      have hlt2 : ((v - u) * d) % k < k := Nat.mod_lt _ (by omega)
      have hdiv : ((a + u * d) % k + ((v - u) * d) % k) % k = (a + u * d) % k := hmod.symm
      by_cases hsum_lt : (a + u * d) % k + ((v - u) * d) % k < k
      · rw [Nat.mod_eq_of_lt hsum_lt] at hdiv; omega
      · have hge : k ≤ (a + u * d) % k + ((v - u) * d) % k := by omega
        have hlt3 : (a + u * d) % k + ((v - u) * d) % k - k < k := by omega
        have hsubk : ((a + u * d) % k + ((v - u) * d) % k) % k =
            (a + u * d) % k + ((v - u) * d) % k - k := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt3]
        rw [hsubk] at hdiv; omega
    have hdvd : k ∣ (v - u) * d := Nat.dvd_of_mod_eq_zero hsub
    have hdvd2 : k ∣ (v - u) := dvd_of_gcd_one_dvd_mul hcop hdvd
    rcases hdvd2 with ⟨q, hq⟩
    cases q with
    | zero => simp at hq; omega
    | succ q' =>
      have : k ≤ (v - u) := by rw [hq, Nat.mul_succ]; omega
      omega
  by_cases hle : j1 ≤ j2
  · exact haux j1 j2 hle h2 heq
  · exact (haux j2 j1 (by omega) h1 heq.symm).symm

-- Constructive pigeonhole: any injective map f : Fin k -> Fin k hits EVERY r < k!
private theorem nodup_le_length_sub {L1 L2 : List Nat} (h1 : L1.Nodup) (hsub : ∀ x ∈ L1, x ∈ L2) :
    L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx : x ∉ xs := (List.nodup_cons.mp h1).1
    have hxs : xs.Nodup := (List.nodup_cons.mp h1).2
    have hx2 : x ∈ L2 := hsub x (List.mem_cons_self ..)
    have hsub' : ∀ y ∈ xs, y ∈ L2.erase x := by
      intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hlen1 := ih hxs hsub'
    have hlen2 : (L2.erase x).length = L2.length - 1 := List.length_erase_of_mem hx2
    have hpos : 1 ≤ L2.length := by cases L2 with | nil => simp at hx2 | cons _ _ => simp
    simp only [List.length_cons]; omega

private theorem fin_inj_surj {k : Nat} (f : Nat → Nat) (hlt : ∀ j, j < k → f j < k)
    (hinj : ∀ j1 j2, j1 < k → j2 < k → f j1 = f j2 → j1 = j2) :
    ∀ r, r < k → ∃ j, j < k ∧ f j = r := by
  intro r hr
  let img := (List.range k).map f
  have himg_nd : img.Nodup := by
    have haux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < k) → (L.map f).Nodup := by
      intro L hnd hL; induction L with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
        refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun x hx => hL x (List.mem_cons_of_mem a hx))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, hfb⟩
        have hab := hinj b a (hL b (List.mem_cons_of_mem a hb)) (hL a (List.mem_cons_self ..)) hfb
        exact (List.nodup_cons.mp hnd).1 (hab ▸ hb)
    exact haux (List.range k) List.nodup_range (fun x hx => List.mem_range.mp hx)
  by_cases hmem : r ∈ img
  · rcases List.mem_map.mp hmem with ⟨j, hj, hfj⟩
    exact ⟨j, List.mem_range.mp hj, hfj⟩
  · exfalso
    have hsub : ∀ x ∈ img, x ∈ (List.range k).erase r := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
      have hne : f j ≠ r := fun he => hmem (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hlt j (List.mem_range.mp hj)))
    have hle := nodup_le_length_sub himg_nd hsub
    have hr_in : r ∈ List.range k := List.mem_range.mpr hr
    have her : ((List.range k).erase r).length = k - 1 := by
      rw [List.length_erase_of_mem hr_in, List.length_range]
    have hlen_img : img.length = k := by simp [img]
    omega

private theorem sumR_count_eq_mod {k a d r : Nat} (hk : 1 ≤ k) (hcop : Nat.gcd d k = 1) (hr : r < k) :
    sumR k (fun j => if (a + j * d) % k = r then (1 : Int) else 0) = 1 := by
  have hsurj := fin_inj_surj (fun j => (a + j * d) % k) (fun _ _ => Nat.mod_lt _ (by omega))
    (fun j1 j2 h1 h2 he => ap_mod_k_inj hk hcop h1 h2 he) r hr
  rcases hsurj with ⟨j0, hj0, hfj0⟩
  have hcongr : ∀ j, j < k → (if (a + j * d) % k = r then (1 : Int) else 0) =
      (if j = j0 then (1 : Int) else 0) := by
    intro j hj
    by_cases h : j = j0
    · subst h; simp [hfj0]
    · have hne : (a + j * d) % k ≠ r := fun he => h (ap_mod_k_inj hk hcop hj hj0 (he.trans hfj0.symm))
      simp [h, hne]
  rw [sumR_congr_l hcongr, sumR_pick_l k j0 hj0 1]

private theorem sumR_1hit_bound {k a d u : Nat} (hk : 1 ≤ k) (hcop : Nat.gcd d k = 1)
    (f : Nat → Int) (Bhit Bmiss : Int)
    (hpt : ∀ j, j < k → f j ≤ if (a + j * d) % k = u % k then Bhit else Bmiss) :
    sumR k f ≤ Bhit + ((k : Int) - 1) * Bmiss := by
  have h1 := sumR_le_l hpt
  have hrew : ∀ j, j < k → (if (a + j * d) % k = u % k then Bhit else Bmiss) =
      Bmiss + (Bhit - Bmiss) * (if (a + j * d) % k = u % k then (1 : Int) else 0) := by
    intro j _; by_cases h : (a + j * d) % k = u % k <;> simp [h] <;> omega
  rw [sumR_congr_l hrew, sumR_add_l, sumR_const_l, sumR_mul_l,
      sumR_count_eq_mod hk hcop (Nat.mod_lt u (by omega))] at h1
  rw [Int.sub_mul, Int.one_mul]; omega

private theorem sumR_2hit_bound {k a d u v : Nat} (hk : 2 ≤ k) (hcop : Nat.gcd d k = 1)
    (hne : u % k ≠ v % k) (f : Nat → Int) (Bu Bv Bgen : Int)
    (hpt : ∀ j, j < k → f j ≤
      if (a + j * d) % k = u % k then Bu
      else if (a + j * d) % k = v % k then Bv
      else Bgen) :
    sumR k f ≤ Bu + Bv + ((k : Int) - 2) * Bgen := by
  have h1 := sumR_le_l hpt
  have hrew : ∀ j, j < k →
      (if (a + j * d) % k = u % k then Bu else if (a + j * d) % k = v % k then Bv else Bgen) =
      Bgen + (Bu - Bgen) * (if (a + j * d) % k = u % k then (1 : Int) else 0) +
             (Bv - Bgen) * (if (a + j * d) % k = v % k then (1 : Int) else 0) := by
    intro j _
    by_cases hu : (a + j * d) % k = u % k
    · have hv : (a + j * d) % k ≠ v % k := fun h => hne (hu.symm.trans h)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hu),
          ite_eq_right_of_eq_false _ _ (eq_false hv)]; grind
    · by_cases hv : (a + j * d) % k = v % k
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_left_of_eq_true _ _ (eq_true hv)]; grind
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (eq_false hv)]; grind
  rw [sumR_congr_l hrew, sumR_add_l, sumR_add_l, sumR_const_l, sumR_mul_l, sumR_mul_l,
      sumR_count_eq_mod (by omega) hcop (Nat.mod_lt u (by omega)),
      sumR_count_eq_mod (by omega) hcop (Nat.mod_lt v (by omega))] at h1
  rw [Int.sub_mul]
  have h2 : (2 : Int) * Bgen = Bgen + Bgen := by omega
  rw [h2]; omega

/-- **MAIN LINK 4A THEOREM — UNIVERSAL INFINITE-WINDOW COPRIME-STEP NO-GO (`∀ k ≥ 5`):**
    For EVERY `k ≥ 5`, EVERY starting point `a : Nat`, EVERY step `d ≥ 1` with `Nat.gcd d k = 1`,
    and EVERY disjoint `Nodup` sets `I, J : List Nat` with `|I| + |J| ≤ 2` (NO window bound `M`,
    NO ambient bound `N`!), `yModK3 k` satisfies the lifted `SA_2` `k`-AP constraint! -/
theorem yModK3_coprime_step_ap_lift_nonneg (k a d : Nat) (hk : 5 ≤ k) (_hd : 1 ≤ d)
    (hcop : Nat.gcd d k = 1) (I J : List Nat) (hI : I.Nodup) (hJ : J.Nodup)
    (hdisj : ∀ x ∈ I, x ∉ J) (hlen : I.length + J.length ≤ 2) :
    0 ≤ ((k - 1 : Nat) : Int) * saAtom (yModK3 k) I J -
      sumR k (fun j => saAtomMulX (yModK3 k) I J (a + j * d)) := by
  rcases yModK3_arith k hk with ⟨h0p, ha3nn, ha3g, hg2r, h2r2, h01, h12, h012, h12a, h12g, h12r, h2a, h2g, h2r⟩
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hk1]
  have hK5 : (5 : Int) ≤ (k : Int) := by omega
  have h01nn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 1) := Int.mul_nonneg (by omega) (by omega)
  have h12nn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 2) := Int.mul_nonneg (by omega) (by omega)
  have h2rnn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 3) := Int.mul_nonneg (by omega) (by omega)
  have h4nn : 0 ≤ ((k : Int) - 2) * ((k : Int) - 4) := Int.mul_nonneg (by omega) (by omega)
  match I, J with
  | [], [] =>
    have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [] [] (a + j * d) ≤ y1Mod k := by
      intro j _; simp [saAtomMulX, saAtom, yModK3]
    have hs := sumR_le_l hpt
    rw [sumR_const_l] at hs
    change 0 ≤ ((k : Int) - 1) * y0Mod k - sumR k (fun j => saAtomMulX (yModK3 k) [] [] (a + j * d))
    have hgap : ((k : Int) - 1) * y0Mod k - (k : Int) * y1Mod k = 2 * (((k : Int) - 2) * ((k : Int) - 2)) := by
      unfold y0Mod y1Mod; grind
    omega
  | [u], [] =>
    have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [u] [] (a + j * d) ≤
        if (a + j * d) % k = u % k then y1Mod k else y2Mod k := by
      intro j _; unfold saAtomMulX
      by_cases hu : (a + j * d) = u
      · rw [hu]; simp [saAtom, yModK3]
      · have hne : a + j * d ∉ ([u] : List Nat) := by simp [hu]
        have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
        simp only [hne, hnil, ↓reduceIte, saAtom, yModK3]
        split <;> omega
    have hs := sumR_1hit_bound (by omega) hcop _ (y1Mod k) (y2Mod k) hpt
    change 0 ≤ ((k : Int) - 1) * y1Mod k - sumR k (fun j => saAtomMulX (yModK3 k) [u] [] (a + j * d))
    have hgap : ((k : Int) - 1) * y1Mod k - (y1Mod k + ((k : Int) - 1) * y2Mod k) = ((k : Int) - 2) * ((k : Int) - 3) := by
      unfold y1Mod y2Mod; grind
    omega
  | [], [v] =>
    have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [] [v] (a + j * d) ≤ y1Mod k - y2Mod k := by
      intro j _; unfold saAtomMulX
      have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
      by_cases hv : a + j * d ∈ ([v] : List Nat)
      · simp only [hnil, hv, ↓reduceIte]; omega
      · simp only [hnil, hv, ↓reduceIte, saAtom, yModK3]; exact Int.le_refl _
    have hs := sumR_le_l hpt
    rw [sumR_const_l] at hs
    change 0 ≤ ((k : Int) - 1) * (y0Mod k - y1Mod k) - sumR k (fun j => saAtomMulX (yModK3 k) [] [v] (a + j * d))
    have hgap : ((k : Int) - 1) * (y0Mod k - y1Mod k) - (k : Int) * (y1Mod k - y2Mod k) = (k : Int) - 2 := by
      unfold y0Mod y1Mod y2Mod; grind
    omega
  | [u, v], [] =>
    change 0 ≤ ((k : Int) - 1) * y2Mod k - sumR k (fun j => saAtomMulX (yModK3 k) [u, v] [] (a + j * d))
    by_cases huv : u % k = v % k
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [u, v] [] (a + j * d) ≤
          if (a + j * d) % k = u % k then y2Mod k else y2RepMod k := by
        intro j _; unfold saAtomMulX
        by_cases hmem : a + j * d ∈ ([u, v] : List Nat)
        · simp only [hmem, ↓reduceIte, saAtom, yModK3]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · simp [h]
          · simp [h, huv]
        · have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
          simp only [hmem, hnil, ↓reduceIte, saAtom, yModK3]
          by_cases he : (a + j * d) % k = u % k
          · simp only [he, ↓reduceIte]; rw [yTripleMod_all3 he huv]; omega
          · simp only [he, ↓reduceIte]; rw [yTripleMod_2rep_bc huv he]; exact Int.le_refl _
      have hs := sumR_1hit_bound (by omega) hcop _ (y2Mod k) (y2RepMod k) hpt
      have hgap : ((k : Int) - 1) * y2Mod k - (y2Mod k + ((k : Int) - 1) * y2RepMod k) = ((k : Int) - 2) * ((k : Int) - 4) := by
        unfold y2Mod y2RepMod; grind
      omega
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [u, v] [] (a + j * d) ≤
          if (a + j * d) % k = u % k then y2Mod k
          else if (a + j * d) % k = v % k then y2Mod k
          else yGenMod k := by
        intro j _; unfold saAtomMulX
        by_cases hmem : a + j * d ∈ ([u, v] : List Nat)
        · simp only [hmem, ↓reduceIte, saAtom, yModK3]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h
          · simp [h]
          · have hvu : v % k ≠ u % k := fun e => huv e.symm
            simp [h, hvu]
        · have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
          simp only [hmem, hnil, ↓reduceIte, saAtom, yModK3]
          by_cases hu : (a + j * d) % k = u % k
          · simp only [hu, ↓reduceIte]; rw [yTripleMod_2rep_ab hu huv]; omega
          · by_cases hv : (a + j * d) % k = v % k
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_left_of_eq_true _ _ (eq_true hv)]
              rw [yTripleMod_2rep_ac hv hu]; omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (eq_false hv)]
              rw [yTripleMod_distinct hu hv huv]; exact Int.le_refl _
      have hs := sumR_2hit_bound (by omega) hcop huv _ (y2Mod k) (y2Mod k) (yGenMod k) hpt
      have hgap : ((k : Int) - 1) * y2Mod k - (y2Mod k + y2Mod k + ((k : Int) - 2) * yGenMod k) = 0 := by
        unfold y2Mod yGenMod; grind
      omega
  | [u], [v] =>
    change 0 ≤ ((k : Int) - 1) * (y1Mod k - y2Mod k) - sumR k (fun j => saAtomMulX (yModK3 k) [u] [v] (a + j * d))
    by_cases huv : u % k = v % k
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [u] [v] (a + j * d) ≤
          if (a + j * d) % k = u % k then ((k : Int) - 2) * ((k : Int) - 2)
          else ((k : Int) - 2) * ((k : Int) - 3) := by
        intro j _; unfold saAtomMulX
        by_cases hu : a + j * d ∈ ([u] : List Nat)
        · have heq : a + j * d = u := by simpa using hu
          rw [ite_eq_left_of_eq_true _ _ (eq_true hu), heq]
          simp only [↓reduceIte, saAtom, yModK3]; omega
        · by_cases hv : a + j * d ∈ ([v] : List Nat)
          · have heq : a + j * d = v := by simpa using hv
            rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_left_of_eq_true _ _ (eq_true hv), heq]
            rw [ite_eq_left_of_eq_true _ _ (eq_true huv.symm)]; omega
          · simp only [hu, hv, ↓reduceIte, saAtom, yModK3]
            by_cases he : (a + j * d) % k = u % k
            · simp only [he, ↓reduceIte]; rw [yTripleMod_all3 (huv.symm.trans he.symm) he]; omega
            · simp only [he, ↓reduceIte]; rw [yTripleMod_2rep_ac huv.symm (fun e => he (e.symm.trans huv.symm))]; omega
      have hs := sumR_1hit_bound (by omega) hcop _ (((k : Int) - 2) * ((k : Int) - 2))
        (((k : Int) - 2) * ((k : Int) - 3)) hpt
      have hgap : ((k : Int) - 1) * (((k : Int) - 2) * ((k : Int) - 2)) -
          (((k : Int) - 2) * ((k : Int) - 2) + ((k : Int) - 1) * (((k : Int) - 2) * ((k : Int) - 3))) = (k : Int) - 2 := by
        grind
      rw [h12]; omega
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [u] [v] (a + j * d) ≤
          if (a + j * d) % k = u % k then ((k : Int) - 2) * ((k : Int) - 2)
          else if (a + j * d) % k = v % k then ((k : Int) - 2) * ((k : Int) - 3)
          else (k : Int) * (k : Int) - 5 * (k : Int) + 7 := by
        intro j _; unfold saAtomMulX
        by_cases hu : a + j * d ∈ ([u] : List Nat)
        · have heq : a + j * d = u := by simpa using hu
          rw [ite_eq_left_of_eq_true _ _ (eq_true hu), heq]
          simp only [↓reduceIte, saAtom, yModK3]; omega
        · by_cases hv : a + j * d ∈ ([v] : List Nat)
          · have heq : a + j * d = v := by simpa using hv
            have hvu : v % k ≠ u % k := fun e => huv e.symm
            rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_left_of_eq_true _ _ (eq_true hv), heq]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hvu), ite_eq_left_of_eq_true _ _ (eq_true rfl)]; omega
          · simp only [hu, hv, ↓reduceIte, saAtom, yModK3]
            by_cases h1 : (a + j * d) % k = u % k
            · simp only [h1, ↓reduceIte]
              rw [yTripleMod_2rep_bc h1 (fun e => huv (e.trans h1).symm)]
              have hle : ((k : Int) - 2) * ((k : Int) - 3) ≤ ((k : Int) - 2) * ((k : Int) - 2) :=
                Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              omega
            · by_cases h2 : (a + j * d) % k = v % k
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
                have hvu : v % k ≠ u % k := fun e => huv e.symm
                rw [yTripleMod_2rep_ab h2.symm (h2.symm ▸ hvu)]; omega
              · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
                rw [yTripleMod_distinct (fun e => h2 e.symm) (fun e => huv e.symm) h1]; omega
      have hs := sumR_2hit_bound (by omega) hcop huv _ (((k : Int) - 2) * ((k : Int) - 2))
        (((k : Int) - 2) * ((k : Int) - 3)) ((k : Int) * (k : Int) - 5 * (k : Int) + 7) hpt
      have hgap : ((k : Int) - 1) * (((k : Int) - 2) * ((k : Int) - 2)) -
          (((k : Int) - 2) * ((k : Int) - 2) + ((k : Int) - 2) * ((k : Int) - 3) +
           ((k : Int) - 2) * ((k : Int) * (k : Int) - 5 * (k : Int) + 7)) = 0 := by grind
      rw [h12]; omega
  | [], [u, v] =>
    change 0 ≤ ((k : Int) - 1) * ((y0Mod k - y1Mod k) - (y1Mod k - y2Mod k)) -
      sumR k (fun j => saAtomMulX (yModK3 k) [] [u, v] (a + j * d))
    by_cases huv : u % k = v % k
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [] [u, v] (a + j * d) ≤
          if (a + j * d) % k = u % k then (0 : Int) else (k : Int) - 2 := by
        intro j _; unfold saAtomMulX
        have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
        by_cases hmem : a + j * d ∈ ([u, v] : List Nat)
        · simp only [hnil, hmem, ↓reduceIte]; split <;> omega
        · simp only [hnil, hmem, ↓reduceIte, saAtom, yModK3]
          by_cases he : (a + j * d) % k = u % k
          · simp only [he, ↓reduceIte]; rw [yTripleMod_all3 huv.symm he.symm]; omega
          · simp only [he, ↓reduceIte]; rw [yTripleMod_2rep_ab huv.symm (fun e => he e.symm)]; omega
      have hs := sumR_1hit_bound (by omega) hcop _ 0 ((k : Int) - 2) hpt
      have hr : (y0Mod k - y1Mod k) - (y1Mod k - y2Mod k) = (k : Int) - 2 := by omega
      rw [hr]; omega
    · have hpt : ∀ j, j < k → saAtomMulX (yModK3 k) [] [u, v] (a + j * d) ≤
          if (a + j * d) % k = u % k then (k : Int) - 2
          else if (a + j * d) % k = v % k then (k : Int) - 2
          else (k : Int) - 3 := by
        intro j _; unfold saAtomMulX
        have hnil : a + j * d ∉ ([] : List Nat) := List.not_mem_nil
        by_cases hmem : a + j * d ∈ ([u, v] : List Nat)
        · simp only [hnil, hmem, ↓reduceIte]; split <;> (try split) <;> omega
        · simp only [hnil, hmem, ↓reduceIte, saAtom, yModK3]
          by_cases hu : (a + j * d) % k = u % k
          · simp only [hu, ↓reduceIte]; rw [yTripleMod_2rep_bc hu.symm (fun e => huv e.symm)]; omega
          · by_cases hv : (a + j * d) % k = v % k
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_left_of_eq_true _ _ (eq_true hv)]
              rw [yTripleMod_2rep_ac hv.symm (fun e => huv e.symm)]; omega
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (eq_false hv)]
              rw [yTripleMod_distinct (fun e => huv e.symm) (fun e => hv e.symm) (fun e => hu e.symm)]; omega
      have hs := sumR_2hit_bound (by omega) hcop huv _ ((k : Int) - 2) ((k : Int) - 2) ((k : Int) - 3) hpt
      have hr : (y0Mod k - y1Mod k) - (y1Mod k - y2Mod k) = (k : Int) - 2 := by omega
      rw [hr]
      have hgap : ((k : Int) - 1) * ((k : Int) - 2) -
          (((k : Int) - 2) + ((k : Int) - 2) + ((k : Int) - 2) * ((k : Int) - 3)) = 0 := by grind
      omega
  | _ :: _ :: _ :: _, _ => simp at hlen; omega
  | _, _ :: _ :: _ :: _ => simp at hlen; omega
  | _ :: _ :: _, _ :: _ => simp at hlen; omega
  | _ :: _, _ :: _ :: _ => simp at hlen; omega

/-- **MAIN LINK 4B THEOREM — SHARP BREAK FOR EVERY NON-COPRIME STEP (`∀ k ≥ 5, gcd(d, k) > 1`):**
    At `a = 0, I = [], J = [1, 1 + k]`, EVERY step `d ≥ 1` with `Nat.gcd d k > 1` violates the lifted
    `SA_2` constraint on `yModK3 k` by the EXACT negative slack `-(k - 2) < 0`! -/
theorem yModK3_noncoprime_step_sharp_break (k d : Nat) (hk : 5 ≤ k) (_hd : 1 ≤ d)
    (hgcd : 1 < Nat.gcd d k) :
    ((k - 1 : Nat) : Int) * saAtom (yModK3 k) [] [1, 1 + k] -
      sumR k (fun j => saAtomMulX (yModK3 k) [] [1, 1 + k] (0 + j * d)) = -((k : Int) - 2) := by
  rcases yModK3_arith k hk with ⟨_, _, _, _, _, _, _, h012, _, _, h12r, _, _, _⟩
  have hnot1 : ∀ j : Nat, (j * d) % k ≠ 1 := by
    intro j heq
    let g := Nat.gcd d k
    have hgd : g ∣ d := Nat.gcd_dvd_left d k
    have hgk : g ∣ k := Nat.gcd_dvd_right d k
    have hgjd : g ∣ j * d := Nat.dvd_trans hgd (Nat.dvd_mul_left d j)
    have hdiv : j * d = k * (j * d / k) + (j * d) % k := (Nat.div_add_mod (j * d) k).symm
    rw [heq] at hdiv
    have hgkq : g ∣ k * (j * d / k) := Nat.dvd_trans hgk (Nat.dvd_mul_right k _)
    have hg1 : g ∣ 1 := (Nat.dvd_add_right hgkq).mp (hdiv ▸ hgjd)
    have hle : g ≤ 1 := Nat.le_of_dvd (by decide) hg1
    omega
  have h1mod : (1 + k) % k = 1 % k := by rw [Nat.add_mod_right]
  have h1lt : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
  have hterm : ∀ j, j < k → saAtomMulX (yModK3 k) [] [1, 1 + k] (0 + j * d) = (k : Int) - 2 := by
    intro j _
    have hne1 : j * d ≠ 1 := fun h => hnot1 j (by rw [h, h1lt])
    have hne2 : j * d ≠ 1 + k := fun h => hnot1 j (by rw [h, h1mod, h1lt])
    have hnil : j * d ∉ ([] : List Nat) := List.not_mem_nil
    have hmem : j * d ∉ ([1, 1 + k] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hne1 h
      · exact hne2 h
    rw [Nat.zero_add]; unfold saAtomMulX
    simp only [hnil, hmem, ↓reduceIte, saAtom, yModK3]
    have hne1m : 1 % k ≠ (j * d) % k := fun h => hnot1 j (h.symm.trans h1lt)
    rw [yTripleMod_2rep_ab h1mod hne1m]; omega
  rw [sumR_congr_l hterm, sumR_const_l]
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hk1]
  change ((k : Int) - 1) * ((y0Mod k - y1Mod k) - (y1Mod k - y2Mod k)) - (k : Int) * ((k : Int) - 2) = -((k : Int) - 2)
  have hr : (y0Mod k - y1Mod k) - (y1Mod k - y2Mod k) = (k : Int) - 2 := by omega
  rw [hr, Int.sub_mul, Int.one_mul]; omega

/-- **COMPLETE PRIME-STEP DICHOTOMY & COPRIME-STEP DUAL NO-GO COROLLARY (`∀ p ≥ 5` prime):**
    For every prime `p ≥ 5` (`∀ d ≥ 1, d % p ≠ 0 → gcd(d, p) = 1`):
    (1) Every progression with step `p ∤ d` satisfies EVERY lifted `SA_2` constraint on `yModK3 p`
        over all of `ℕ` (zero window restriction!);
    (2) Every progression with step `p ∣ d` (`d ≥ 1`) violates `I = [], J = [1, 1 + p]` by `-(p - 2) < 0`;
    (3) Consequently, ANY finite non-negative linear combination of lifted `SA_2` constraints
        restricted to steps `p ∤ d` evaluates to `≥ 0` on `yModK3 p`, so NO such dual can ever
        certify an upper bound strictly below `C(p) = (p² - 4p + 5) / (p² - 3p + 4) > R(p, 2)`! -/
theorem yModK3_prime_step_dichotomy (p : Nat) (hp : 5 ≤ p)
    (hprime : ∀ d, 1 ≤ d → d % p ≠ 0 → Nat.gcd d p = 1) :
    (∀ (a d : Nat) (I J : List Nat), 1 ≤ d → d % p ≠ 0 →
      I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) → I.length + J.length ≤ 2 →
      0 ≤ ((p - 1 : Nat) : Int) * saAtom (yModK3 p) I J -
        sumR p (fun j => saAtomMulX (yModK3 p) I J (a + j * d))) ∧
    (∀ d : Nat, 1 ≤ d → d % p = 0 →
      ((p - 1 : Nat) : Int) * saAtom (yModK3 p) [] [1, 1 + p] -
        sumR p (fun j => saAtomMulX (yModK3 p) [] [1, 1 + p] (0 + j * d)) = -((p : Int) - 2)) := by
  refine ⟨?_, ?_⟩
  · intro a d I J hd hndiv hI hJ hdisj hlen
    exact yModK3_coprime_step_ap_lift_nonneg p a d hp hd (hprime d hd hndiv) I J hI hJ hdisj hlen
  · intro d hd hdiv
    have hdvd : p ∣ d := Nat.dvd_of_mod_eq_zero hdiv
    have hgp : Nat.gcd d p = p := Nat.gcd_eq_right hdvd
    exact yModK3_noncoprime_step_sharp_break p d hp hd (by omega)

/-! ## Section 3. World-Record Exact Prime Rung: `lim SA_2(H_17(N)) / N = 3856 / 4129` -/

def primes_H17 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
def primes_H17_no17 : List Nat := [2, 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47]
private def templates_H17_0 : List SATemplate := [
  { w := 605465, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 605465, a0 := 52, d0 := 1, I := [67, 68], J := [] },
  { w := 69272, a0 := 0, d0 := 1, I := [0, 2], J := [] },
  { w := 69272, a0 := 52, d0 := 1, I := [66, 68], J := [] },
  { w := 19064, a0 := 0, d0 := 1, I := [0, 8], J := [] },
  { w := 19064, a0 := 52, d0 := 1, I := [60, 68], J := [] },
  { w := 120652, a0 := 0, d0 := 1, I := [0, 12], J := [] },
  { w := 120652, a0 := 52, d0 := 1, I := [56, 68], J := [] },
  { w := 234598, a0 := 0, d0 := 1, I := [0, 13], J := [] },
  { w := 234598, a0 := 52, d0 := 1, I := [55, 68], J := [] },
  { w := 501921, a0 := 0, d0 := 1, I := [0, 15], J := [] },
  { w := 501921, a0 := 52, d0 := 1, I := [53, 68], J := [] },
  { w := 683968, a0 := 0, d0 := 1, I := [0, 16], J := [] },
  { w := 683968, a0 := 52, d0 := 1, I := [52, 68], J := [] },
  { w := 260397, a0 := 0, d0 := 1, I := [1, 2], J := [] },
  { w := 260397, a0 := 52, d0 := 1, I := [66, 67], J := [] },
  { w := 639954, a0 := 0, d0 := 1, I := [1, 4], J := [] },
  { w := 639954, a0 := 52, d0 := 1, I := [64, 67], J := [] },
  { w := 588226, a0 := 0, d0 := 1, I := [1, 5], J := [] },
  { w := 588226, a0 := 52, d0 := 1, I := [63, 67], J := [] },
  { w := 918556, a0 := 0, d0 := 1, I := [1, 6], J := [] },
  { w := 918556, a0 := 52, d0 := 1, I := [62, 67], J := [] },
  { w := 1080104, a0 := 0, d0 := 1, I := [1, 8], J := [] },
  { w := 1080104, a0 := 52, d0 := 1, I := [60, 67], J := [] }
]
private def templates_H17_1 : List SATemplate := [
  { w := 405970, a0 := 0, d0 := 1, I := [1, 10], J := [] },
  { w := 405970, a0 := 52, d0 := 1, I := [58, 67], J := [] },
  { w := 701072, a0 := 0, d0 := 1, I := [1, 12], J := [] },
  { w := 701072, a0 := 52, d0 := 1, I := [56, 67], J := [] },
  { w := 526800, a0 := 0, d0 := 1, I := [1, 14], J := [] },
  { w := 526800, a0 := 52, d0 := 1, I := [54, 67], J := [] },
  { w := 592046, a0 := 0, d0 := 1, I := [1, 15], J := [] },
  { w := 592046, a0 := 52, d0 := 1, I := [53, 67], J := [] },
  { w := 346496, a0 := 0, d0 := 1, I := [1], J := [31] },
  { w := 346496, a0 := 52, d0 := 1, I := [67], J := [37] },
  { w := 458628, a0 := 0, d0 := 1, I := [1], J := [33] },
  { w := 458628, a0 := 52, d0 := 1, I := [67], J := [35] },
  { w := 174272, a0 := 0, d0 := 1, I := [2, 3], J := [] },
  { w := 174272, a0 := 52, d0 := 1, I := [65, 66], J := [] },
  { w := 61924, a0 := 0, d0 := 1, I := [2, 6], J := [] },
  { w := 61924, a0 := 52, d0 := 1, I := [62, 66], J := [] },
  { w := 183481, a0 := 0, d0 := 1, I := [2, 14], J := [] },
  { w := 183481, a0 := 52, d0 := 1, I := [54, 66], J := [] },
  { w := 31862790, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 31862790, a0 := 52, d0 := 1, I := [64, 65], J := [] },
  { w := 67994, a0 := 0, d0 := 1, I := [3, 8], J := [] },
  { w := 67994, a0 := 52, d0 := 1, I := [60, 65], J := [] },
  { w := 110630, a0 := 0, d0 := 1, I := [3, 9], J := [] },
  { w := 110630, a0 := 52, d0 := 1, I := [59, 65], J := [] }
]
private def templates_H17_2 : List SATemplate := [
  { w := 242902, a0 := 0, d0 := 1, I := [3, 12], J := [] },
  { w := 242902, a0 := 52, d0 := 1, I := [56, 65], J := [] },
  { w := 217519, a0 := 0, d0 := 1, I := [3, 13], J := [] },
  { w := 217519, a0 := 52, d0 := 1, I := [55, 65], J := [] },
  { w := 112132, a0 := 0, d0 := 1, I := [3], J := [33] },
  { w := 112132, a0 := 52, d0 := 1, I := [65], J := [35] },
  { w := 43580, a0 := 0, d0 := 1, I := [4, 9], J := [] },
  { w := 43580, a0 := 52, d0 := 1, I := [59, 64], J := [] },
  { w := 231978, a0 := 0, d0 := 1, I := [4], J := [18] },
  { w := 231978, a0 := 52, d0 := 1, I := [64], J := [50] },
  { w := 458628, a0 := 0, d0 := 1, I := [4], J := [32] },
  { w := 458628, a0 := 52, d0 := 1, I := [64], J := [36] },
  { w := 381381, a0 := 0, d0 := 1, I := [5, 11], J := [] },
  { w := 381381, a0 := 52, d0 := 1, I := [57, 63], J := [] },
  { w := 440610, a0 := 0, d0 := 1, I := [6, 9], J := [] },
  { w := 440610, a0 := 52, d0 := 1, I := [59, 62], J := [] },
  { w := 363358, a0 := 0, d0 := 1, I := [6], J := [18] },
  { w := 363358, a0 := 52, d0 := 1, I := [62], J := [50] },
  { w := 458628, a0 := 0, d0 := 1, I := [6], J := [32] },
  { w := 458628, a0 := 52, d0 := 1, I := [62], J := [36] },
  { w := 32852, a0 := 0, d0 := 1, I := [7], J := [17] },
  { w := 32852, a0 := 52, d0 := 1, I := [61], J := [51] },
  { w := 458628, a0 := 0, d0 := 1, I := [7], J := [31] },
  { w := 458628, a0 := 52, d0 := 1, I := [61], J := [37] }
]
private def templates_H17_3 : List SATemplate := [
  { w := 45146, a0 := 0, d0 := 1, I := [8], J := [18] },
  { w := 45146, a0 := 52, d0 := 1, I := [60], J := [50] },
  { w := 240530, a0 := 0, d0 := 1, I := [10], J := [17] },
  { w := 240530, a0 := 52, d0 := 1, I := [58], J := [51] },
  { w := 140100, a0 := 0, d0 := 1, I := [11], J := [18] },
  { w := 140100, a0 := 52, d0 := 1, I := [57], J := [50] },
  { w := 413798, a0 := 0, d0 := 1, I := [11], J := [33] },
  { w := 413798, a0 := 52, d0 := 1, I := [57], J := [35] },
  { w := 413798, a0 := 0, d0 := 1, I := [12], J := [18] },
  { w := 413798, a0 := 52, d0 := 1, I := [56], J := [50] },
  { w := 44830, a0 := 0, d0 := 1, I := [12], J := [34] },
  { w := 44830, a0 := 52, d0 := 1, I := [56], J := [34] },
  { w := 917256, a0 := 0, d0 := 1, I := [13], J := [17] },
  { w := 917256, a0 := 52, d0 := 1, I := [55], J := [51] },
  { w := 365540, a0 := 0, d0 := 1, I := [13], J := [19] },
  { w := 365540, a0 := 52, d0 := 1, I := [55], J := [49] },
  { w := 363458, a0 := 0, d0 := 1, I := [13], J := [23] },
  { w := 363458, a0 := 52, d0 := 1, I := [55], J := [45] },
  { w := 374038, a0 := 0, d0 := 1, I := [13], J := [25] },
  { w := 374038, a0 := 52, d0 := 1, I := [55], J := [43] },
  { w := 458628, a0 := 0, d0 := 1, I := [13], J := [33] },
  { w := 458628, a0 := 52, d0 := 1, I := [55], J := [35] },
  { w := 226650, a0 := 0, d0 := 1, I := [14], J := [17] },
  { w := 226650, a0 := 52, d0 := 1, I := [54], J := [51] }
]
private def templates_H17_4 : List SATemplate := [
  { w := 458628, a0 := 0, d0 := 1, I := [14], J := [22] },
  { w := 458628, a0 := 52, d0 := 1, I := [54], J := [46] },
  { w := 458628, a0 := 0, d0 := 1, I := [14], J := [28] },
  { w := 458628, a0 := 52, d0 := 1, I := [54], J := [40] },
  { w := 458628, a0 := 0, d0 := 1, I := [14], J := [30] },
  { w := 458628, a0 := 52, d0 := 1, I := [54], J := [38] },
  { w := 330244, a0 := 0, d0 := 1, I := [15], J := [17] },
  { w := 330244, a0 := 52, d0 := 1, I := [53], J := [51] },
  { w := 93088, a0 := 0, d0 := 1, I := [15], J := [21] },
  { w := 93088, a0 := 52, d0 := 1, I := [53], J := [47] },
  { w := 84590, a0 := 0, d0 := 1, I := [15], J := [27] },
  { w := 84590, a0 := 52, d0 := 1, I := [53], J := [41] },
  { w := 70050, a0 := 0, d0 := 1, I := [15], J := [33] },
  { w := 70050, a0 := 52, d0 := 1, I := [53], J := [35] },
  { w := 458628, a0 := 0, d0 := 1, I := [16], J := [17] },
  { w := 458628, a0 := 52, d0 := 1, I := [52], J := [51] },
  { w := 128384, a0 := 0, d0 := 1, I := [16], J := [18] },
  { w := 128384, a0 := 52, d0 := 1, I := [52], J := [50] },
  { w := 95170, a0 := 0, d0 := 1, I := [16], J := [26] },
  { w := 95170, a0 := 52, d0 := 1, I := [52], J := [42] },
  { w := 458628, a0 := 0, d0 := 1, I := [16], J := [34] },
  { w := 458628, a0 := 52, d0 := 1, I := [52], J := [34] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [20, 33] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [35, 48] }
]
private def templates_H17_5 : List SATemplate := [
  { w := 148048, a0 := 0, d0 := 1, I := [], J := [21, 32] },
  { w := 148048, a0 := 52, d0 := 1, I := [], J := [36, 47] },
  { w := 310580, a0 := 0, d0 := 1, I := [], J := [22, 33] },
  { w := 310580, a0 := 52, d0 := 1, I := [], J := [35, 46] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [23, 32] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [36, 45] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [25, 32] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [36, 43] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [27, 32] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [36, 41] },
  { w := 31269530, a0 := 0, d0 := 1, I := [], J := [29, 30] },
  { w := 31269530, a0 := 52, d0 := 1, I := [], J := [38, 39] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [29, 32] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [36, 39] },
  { w := 458628, a0 := 0, d0 := 1, I := [], J := [32, 33] },
  { w := 458628, a0 := 52, d0 := 1, I := [], J := [35, 36] },
  { w := 31269530, a0 := 0, d0 := 2, I := [2], J := [3] },
  { w := 31269530, a0 := 36, d0 := 2, I := [66], J := [65] },
  { w := 458628, a0 := 0, d0 := 2, I := [2], J := [15] },
  { w := 458628, a0 := 36, d0 := 2, I := [66], J := [53] },
  { w := 31269530, a0 := 0, d0 := 2, I := [4], J := [3] },
  { w := 31269530, a0 := 36, d0 := 2, I := [64], J := [65] },
  { w := 458628, a0 := 0, d0 := 2, I := [4], J := [15] },
  { w := 458628, a0 := 36, d0 := 2, I := [64], J := [53] }
]
private def templates_H17_6 : List SATemplate := [
  { w := 458628, a0 := 0, d0 := 2, I := [6], J := [15] },
  { w := 458628, a0 := 36, d0 := 2, I := [62], J := [53] },
  { w := 458628, a0 := 0, d0 := 2, I := [8], J := [15] },
  { w := 458628, a0 := 36, d0 := 2, I := [60], J := [53] },
  { w := 503458, a0 := 0, d0 := 2, I := [10], J := [15] },
  { w := 503458, a0 := 36, d0 := 2, I := [58], J := [53] },
  { w := 458628, a0 := 0, d0 := 2, I := [12], J := [15] },
  { w := 458628, a0 := 36, d0 := 2, I := [56], J := [53] },
  { w := 95270, a0 := 0, d0 := 2, I := [12], J := [17] },
  { w := 95270, a0 := 36, d0 := 2, I := [56], J := [51] },
  { w := 987306, a0 := 0, d0 := 2, I := [14], J := [15] },
  { w := 987306, a0 := 36, d0 := 2, I := [54], J := [53] },
  { w := 70050, a0 := 0, d0 := 2, I := [], J := [15, 33] },
  { w := 70050, a0 := 36, d0 := 2, I := [], J := [35, 53] },
  { w := 458628, a0 := 0, d0 := 2, I := [], J := [17, 34] },
  { w := 458628, a0 := 36, d0 := 2, I := [], J := [34, 51] },
  { w := 917256, a0 := 0, d0 := 2, I := [], J := [34, 51] },
  { w := 917256, a0 := 36, d0 := 2, I := [], J := [17, 34] },
  { w := 917256, a0 := 2, d0 := 2, I := [34], J := [51] },
  { w := 917256, a0 := 34, d0 := 2, I := [34], J := [17] },
  { w := 917256, a0 := 0, d0 := 4, I := [0], J := [17] },
  { w := 917256, a0 := 4, d0 := 4, I := [68], J := [51] },
  { w := 917256, a0 := 0, d0 := 4, I := [], J := [51, 68] },
  { w := 917256, a0 := 4, d0 := 4, I := [], J := [0, 17] }
]
def templates_H17 : List SATemplate := ((templates_H17_0 ++ (templates_H17_1 ++ templates_H17_2)) ++ ((templates_H17_3 ++ templates_H17_4) ++ (templates_H17_5 ++ templates_H17_6)))

private def patterns_H17_0 : List (List Nat × Int) := [
  ([], 1178979712),
  ([0], -1262450008),
  ([0, 1], -16675012),
  ([0, 2], -311606156),
  ([0, 3], -3363312),
  ([0, 4], -236339668),
  ([0, 5], 6514960),
  ([0, 6], -171642824),
  ([0, 7], 5469576),
  ([0, 8], -167528896),
  ([0, 9], 6894780),
  ([0, 10], -161314040),
  ([0, 11], 12381628),
  ([0, 12], -162292648),
  ([0, 13], 80933336),
  ([0, 14], -15705940),
  ([0, 15], 143676956),
  ([0, 16], 6655464),
  ([0, 17], 157462280),
  ([0, 18], -7618248),
  ([0, 19], 141728828),
  ([0, 20], -5783736),
  ([0, 21], 138977060),
  ([0, 22], -5889292)
]
private def patterns_H17_1 : List (List Nat × Int) := [
  ([0, 23], 139894316),
  ([0, 24], -6420792),
  ([0, 25], 137142548),
  ([0, 26], -6420792),
  ([0, 27], 138059804),
  ([0, 28], -6420792),
  ([0, 29], 135308036),
  ([0, 30], -6420792),
  ([0, 31], 11147172),
  ([0, 32], -5503536),
  ([0, 33], 4430284),
  ([0, 34], 2751768),
  ([0, 35], 3669024),
  ([0, 37], 1834512),
  ([0, 39], 3669024),
  ([0, 41], 1834512),
  ([0, 43], 3669024),
  ([0, 45], 1834512),
  ([0, 47], 3669024),
  ([0, 49], 1834512),
  ([0, 51], 3669024),
  ([0, 68], 1834512),
  ([0, 1, 2], -1908834),
  ([0, 1, 3], -1814836)
]
private def patterns_H17_2 : List (List Nat × Int) := [
  ([0, 1, 4], -1722358),
  ([0, 1, 5], -2032036),
  ([0, 1, 6], -1760588),
  ([0, 1, 7], -1379476),
  ([0, 1, 8], -1087910),
  ([0, 1, 9], -587012),
  ([0, 1, 10], -987306),
  ([0, 1, 11], -1029388),
  ([0, 1, 12], -917256),
  ([0, 1, 13], -917256),
  ([0, 1, 14], -917256),
  ([0, 1, 15], -917256),
  ([0, 1, 16], -570760),
  ([0, 2, 3], -1814836),
  ([0, 2, 4], 1312924),
  ([0, 2, 5], -1908072),
  ([0, 2, 6], 803652),
  ([0, 2, 7], -1093940),
  ([0, 2, 8], 698260),
  ([0, 2, 9], -690606),
  ([0, 2, 10], 913336),
  ([0, 2, 11], -987306),
  ([0, 2, 12], 983432),
  ([0, 2, 13], -917256)
]
private def patterns_H17_3 : List (List Nat × Int) := [
  ([0, 2, 14], 462220),
  ([0, 2, 15], -917256),
  ([0, 2, 16], 170654),
  ([0, 2, 18], 587012),
  ([0, 2, 20], 987306),
  ([0, 2, 22], 917256),
  ([0, 2, 24], 917256),
  ([0, 2, 26], 917256),
  ([0, 2, 28], 917256),
  ([0, 2, 30], 917256),
  ([0, 2, 32], 570760),
  ([0, 3, 4], -1722358),
  ([0, 3, 5], -1908072),
  ([0, 3, 6], -1097138),
  ([0, 3, 7], -1509110),
  ([0, 3, 8], -1417000),
  ([0, 3, 9], -1786608),
  ([0, 3, 10], -551716),
  ([0, 3, 11], -458628),
  ([0, 3, 12], 104666),
  ([0, 3, 13], -917256),
  ([0, 3, 14], -917256),
  ([0, 3, 15], -257184),
  ([0, 3, 16], -917256)
]
private def patterns_H17_4 : List (List Nat × Int) := [
  ([0, 3, 18], -140100),
  ([0, 3, 33], 112132),
  ([0, 4, 5], -2032036),
  ([0, 4, 6], 803652),
  ([0, 4, 7], -1509110),
  ([0, 4, 8], 496084),
  ([0, 4, 9], -1046992),
  ([0, 4, 10], -12902),
  ([0, 4, 11], -917256),
  ([0, 4, 12], 825120),
  ([0, 4, 13], -987306),
  ([0, 4, 14], 83596),
  ([0, 4, 15], -917256),
  ([0, 4, 16], 250654),
  ([0, 4, 18], 690606),
  ([0, 4, 20], 458628),
  ([0, 4, 22], 987306),
  ([0, 4, 24], 917256),
  ([0, 4, 26], 917256),
  ([0, 4, 28], 917256),
  ([0, 4, 30], 917256),
  ([0, 4, 32], 917256),
  ([0, 5, 6], -1760588),
  ([0, 5, 7], -1093940)
]
private def patterns_H17_5 : List (List Nat × Int) := [
  ([0, 5, 8], -1417000),
  ([0, 5, 9], -1046992),
  ([0, 5, 10], -1141846),
  ([0, 5, 11], -1375884),
  ([0, 5, 12], -553798),
  ([0, 5, 13], -1012426),
  ([0, 5, 14], -987306),
  ([0, 5, 15], -787044),
  ([0, 5, 16], -917256),
  ([0, 5, 20], 140100),
  ([0, 6, 7], -1379476),
  ([0, 6, 8], 698260),
  ([0, 6, 9], -1786608),
  ([0, 6, 10], -12902),
  ([0, 6, 11], -1375884),
  ([0, 6, 12], 1642042),
  ([0, 6, 13], -543218),
  ([0, 6, 14], 591854),
  ([0, 6, 15], -78758),
  ([0, 6, 16], 41116),
  ([0, 6, 17], -44830),
  ([0, 6, 18], 1694412),
  ([0, 6, 20], 551716),
  ([0, 6, 21], 93088)
]
private def patterns_H17_6 : List (List Nat × Int) := [
  ([0, 6, 22], 458628),
  ([0, 6, 24], 987306),
  ([0, 6, 26], 917256),
  ([0, 6, 28], 917256),
  ([0, 6, 30], 917256),
  ([0, 6, 32], 917256),
  ([0, 7, 8], -1087910),
  ([0, 7, 9], -690606),
  ([0, 7, 10], -551716),
  ([0, 7, 11], -917256),
  ([0, 7, 12], -553798),
  ([0, 7, 13], -543218),
  ([0, 7, 14], -1201828),
  ([0, 7, 15], -805124),
  ([0, 7, 16], -987306),
  ([0, 8, 9], -587012),
  ([0, 8, 10], 913336),
  ([0, 8, 11], -458628),
  ([0, 8, 12], 825120),
  ([0, 8, 13], -1012426),
  ([0, 8, 14], 591854),
  ([0, 8, 15], -805124),
  ([0, 8, 16], -488808),
  ([0, 8, 17], -458628)
]
private def patterns_H17_7 : List (List Nat × Int) := [
  ([0, 8, 18], 962402),
  ([0, 8, 20], 917256),
  ([0, 8, 22], 917256),
  ([0, 8, 24], 917256),
  ([0, 8, 26], 987306),
  ([0, 8, 28], 917256),
  ([0, 8, 30], 917256),
  ([0, 8, 32], 458628),
  ([0, 9, 10], -987306),
  ([0, 9, 11], -987306),
  ([0, 9, 12], 104666),
  ([0, 9, 13], -987306),
  ([0, 9, 14], -987306),
  ([0, 9, 15], -78758),
  ([0, 9, 16], -987306),
  ([0, 9, 17], -458628),
  ([0, 9, 18], -140100),
  ([0, 9, 24], 458628),
  ([0, 10, 11], -1029388),
  ([0, 10, 12], 983432),
  ([0, 10, 13], -917256),
  ([0, 10, 14], 83596),
  ([0, 10, 15], -787044),
  ([0, 10, 16], 41116)
]
private def patterns_H17_8 : List (List Nat × Int) := [
  ([0, 10, 18], 962402),
  ([0, 10, 20], 917256),
  ([0, 10, 22], 917256),
  ([0, 10, 24], 553798),
  ([0, 10, 25], 95170),
  ([0, 10, 26], 1012426),
  ([0, 10, 28], 987306),
  ([0, 10, 30], 917256),
  ([0, 10, 32], 917256),
  ([0, 11, 12], -917256),
  ([0, 11, 13], -917256),
  ([0, 11, 14], -917256),
  ([0, 11, 15], -917256),
  ([0, 11, 16], -917256),
  ([0, 11, 17], -44830),
  ([0, 11, 33], 148048),
  ([0, 12, 13], -917256),
  ([0, 12, 14], 462220),
  ([0, 12, 15], -257184),
  ([0, 12, 16], 250654),
  ([0, 12, 18], 1694412),
  ([0, 12, 20], 917256),
  ([0, 12, 22], 917256),
  ([0, 12, 24], 917256)
]
private def patterns_H17_9 : List (List Nat × Int) := [
  ([0, 12, 26], 543218),
  ([0, 12, 27], 84590),
  ([0, 12, 28], 917256),
  ([0, 12, 30], 987306),
  ([0, 12, 32], 917256),
  ([0, 12, 34], 44830),
  ([0, 13, 14], -917256),
  ([0, 13, 15], -917256),
  ([0, 13, 16], -917256),
  ([0, 14, 15], -917256),
  ([0, 14, 16], 170654),
  ([0, 14, 18], 690606),
  ([0, 14, 20], 551716),
  ([0, 14, 22], 917256),
  ([0, 14, 24], 553798),
  ([0, 14, 26], 543218),
  ([0, 14, 28], 917256),
  ([0, 14, 30], 805124),
  ([0, 14, 32], 987306),
  ([0, 15, 16], -570760),
  ([0, 15, 18], -140100),
  ([0, 15, 20], 140100),
  ([0, 15, 21], 93088),
  ([0, 15, 24], 458628)
]
private def patterns_H17_10 : List (List Nat × Int) := [
  ([0, 15, 25], 95170),
  ([0, 15, 27], 84590),
  ([0, 15, 30], 692992),
  ([0, 15, 33], 458628),
  ([0, 16, 18], 587012),
  ([0, 16, 20], 458628),
  ([0, 16, 22], 458628),
  ([0, 16, 24], 917256),
  ([0, 16, 26], 1012426),
  ([0, 16, 28], 917256),
  ([0, 16, 30], 805124),
  ([0, 16, 34], 458628),
  ([0, 17, 34], -917256),
  ([0, 17, 51], -917256),
  ([0, 17, 68], -917256),
  ([0, 18, 20], 987306),
  ([0, 18, 22], 987306),
  ([0, 18, 24], 987306),
  ([0, 18, 26], 987306),
  ([0, 18, 28], 987306),
  ([0, 18, 30], 987306),
  ([0, 18, 32], 987306),
  ([0, 18, 33], 458628),
  ([0, 18, 34], 458628)
]
private def patterns_H17_11 : List (List Nat × Int) := [
  ([0, 20, 22], 917256),
  ([0, 20, 24], 917256),
  ([0, 20, 26], 917256),
  ([0, 20, 28], 917256),
  ([0, 20, 30], 917256),
  ([0, 20, 32], 917256),
  ([0, 22, 24], 917256),
  ([0, 22, 26], 917256),
  ([0, 22, 28], 917256),
  ([0, 22, 30], 917256),
  ([0, 22, 32], 917256),
  ([0, 22, 33], 148048),
  ([0, 22, 34], 44830),
  ([0, 24, 26], 917256),
  ([0, 24, 28], 917256),
  ([0, 24, 30], 917256),
  ([0, 24, 32], 458628),
  ([0, 26, 28], 917256),
  ([0, 26, 30], 917256),
  ([0, 26, 32], 917256),
  ([0, 28, 30], 917256),
  ([0, 28, 32], 917256),
  ([0, 30, 32], 570760),
  ([0, 30, 33], 112132)
]
private def patterns_H17_12 : List (List Nat × Int) := [
  ([0, 34, 51], -917256),
  ([0, 51, 68], -917256)
]
def patterns_H17 : List (List Nat × Int) := (((patterns_H17_0 ++ (patterns_H17_1 ++ patterns_H17_2)) ++ (patterns_H17_3 ++ (patterns_H17_4 ++ patterns_H17_5))) ++ ((patterns_H17_6 ++ (patterns_H17_7 ++ patterns_H17_8)) ++ ((patterns_H17_9 ++ patterns_H17_10) ++ (patterns_H17_11 ++ patterns_H17_12))))


private theorem match_H17_ok :
    checkTemplatesMatchPatList 17 68 templates_H17 patterns_H17 = some 22813073976 := by decide

private theorem cost_H17_ok :
    checkAndCostPatternsFast primes_H17 1178979712 (-1262450008) patterns_H17 = some 4832382216 := by decide

private theorem primes_H17_ge2 : ∀ p ∈ primes_H17, 2 ≤ p := by
  intro p hp; simp only [primes_H17, List.mem_cons, List.not_mem_nil, or_false] at hp; omega

/-- **WORLD-RECORD EXACT ZERO-GAP ROUND-2 LIMIT FOR `k = 17`:**
    (1) Lower bound for every `N`: `SA_2(H_17(N)) / N ≥ 3856 / 4129` (Rook-Placement law);
    (2) Upper bound for every `m ≥ 1` and explicit `N ≥ N_0(m)`:
        `SA_2(H_17(N)) / N ≤ 3856 / 4129 + 1 / m`.
    Together with previously formalized `k = 3..16`, this establishes the unbroken 15-rung
    exact Round-2 Sherali–Adams Rook-Duality ladder `lim SA_2(H_k(N))/N = R(k, 2)` for every
    integer `3 ≤ k ≤ 17`! -/
theorem sa2_H17_exact_limit_3856_over_4129 :
    (∀ N : Nat, SARoundSymFeasible 17 2 N 4129 (rookY 17 2) ∧
      sumR N (fun i => rookY 17 2 [i]) = (3856 : Int) * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, max (68 + 1) (1551289030368 + 1) * (listProd primes_H17) ^ (2 * (4832382216 + 1) * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int), SARoundSymFeasible 17 2 N D y →
          (4129 : Int) * (m : Int) * sumR N (fun i => y [i]) ≤
            ((3856 : Int) * (m : Int) + (4129 : Int)) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hrook := rook_sa_lower_all_k_r 17 2 N (by decide)
    have hD : rookD 17 2 = 4129 := by decide
    have hNum : rookNum 17 2 = 3856 := by decide
    rw [hD, hNum] at hrook; exact hrook
  · intro m hm N hN D y hfeas
    have hub := certified_folner_upper_limit_fast 17 68 primes_H17 primes_H17_ge2 (by decide)
      1178979712 1262450008 (by decide) templates_H17 patterns_H17 22813073976 4832382216 match_H17_ok cost_H17_ok
      m hm N hN D y hfeas
    have hsc : (305752 : Int) * ((4129 : Int) * (m : Int) * sumR N (fun i => y [i])) ≤
        (305752 : Int) * (((3856 : Int) * (m : Int) + (4129 : Int)) * (N : Int) * (D : Int)) := by
      have hmul1 : (305752 : Int) * (4129 : Int) = (1262450008 : Int) := by decide
      have hmul2 : (305752 : Int) * (3856 : Int) = (1178979712 : Int) := by decide
      have hl : (305752 : Int) * ((4129 : Int) * (m : Int) * sumR N (fun i => y [i])) =
          (1262450008 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, hmul1]
      have hr : (305752 : Int) * (((3856 : Int) * (m : Int) + (4129 : Int)) * (N : Int) * (D : Int)) =
          ((1178979712 : Int) * (m : Int) + (1262450008 : Int)) * (N : Int) * (D : Int) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_add, ← Int.mul_assoc, hmul2, hmul1]
      rw [hl, hr]; exact hub
    exact Int.le_of_mul_le_mul_left hsc (by decide : (0 : Int) < (305752 : Int))

/-- Live negative tamper control 1: tightening `c0` by 1 (`1178979711/1262450008 < 3856/4129`) is rejected. -/
theorem tamper_H17_tighter_rejected :
    checkAndCostPatternsFast primes_H17 1178979711 (-1262450008) patterns_H17 = none := by decide

/-- Live negative tamper control 2: dropping the first template from `templates_H17` fails the trie identity check. -/
theorem tamper_H17_dropped_tpl_rejected :
    checkTemplatesMatchPatList 17 68 templates_H17.tail patterns_H17 = none := by decide

/-- Live negative tamper control 3 (direct instantiation of Link 4A!): omitting the resonance-breaking
    prime `17` from `primes_H17` causes the Følner factorization verifier to reject the certificate. -/
theorem tamper_H17_omit_prime17_rejected :
    checkAndCostPatternsFast primes_H17_no17 1178979712 (-1262450008) patterns_H17 = none := by decide

end SA2PrimeResonanceAllOddP

