/-
  Lasserre3CapSetF33Exact.lean — Link 3 of the Degree-6 Cap-Set Sandwich Chain

  Exact Finite-Dimension Hierarchy Separation on F_3^3 (27 points):
    1. Explicit 9-cap in F_3^3 (`cap9_F33_valid`) and 20-cap in F_3^4 (`cap20_F34_valid`)
       verified line-free directly against `Lasserre3CapSetBarrier.HasAffineLine`.
    2. Pure UNCONSTRAINED Degree-6 Shear-Fourier upper bound on F_3^3:
         L_3^{SF}(H_3(F_3^3)) <= 91/10 = 9.1 < 10
       (`lasserre3_F3_3_unconstrained_upper_91_10`) using ONLY the two PSD blocks
       S0_F33 (4x4) >= 0 and M6_F33 (12x12) >= 0 with ZERO nonnegativity assumptions on
       any orbit moment y_t (t >= 2)! Lean proves an explicit 9-cap in F_3^3 and L_3^{SF} <= 91/10;
       alpha_3(F_3^3) = 9 is Pellegrino 1970 (not formalized). The comparison with the 9-cap is
       conditional on the hypothesis `UnconstrainedF33SF D y`.
    3. Literal, unconditional, zero-symmetry-assumption Order-2 Lasserre/SoS lower bound:
         L_2^+(H_3(F_3^3)) >= 52/5 = 10.4 > 10
       (`lasserre2_F3_3_feasible_52_5`) over ALL 379 subsets of F_3^3 of size <= 2
       (1 + 27 + 351 = 379), proved via exact finite F_3^3 Fourier Parseval inversion
       and Sylvester 3-square decompositions of Q0 (3x3) and Qa (3x3).
    4. Full-integer floor separation (`f33_full_integer_floor_separation`):
         9-cap <= L_3^{SF}(H_3(F_3^3)) <= 91/10 < 10 < 52/5 <= L_2^+(H_3(F_3^3)),
       under the hypothesis `UnconstrainedF33SF D y`; alpha_3(F_3^3) = 9 is Pellegrino 1970.

  Zero Mathlib, zero sorry, zero custom axioms, choice-free [propext, Quot.sound].
-/
import Lasserre3CapSetCert
import Lasserre3CapSetLinearBarrier

namespace Lasserre3CapSetF33Exact

open Lasserre3CapSetBarrier

-- ============================================================================
-- SECTION 1: EXPLICIT EXTREMAL CAP SETS IN F_3^3 (9-CAP) AND F_3^4 (20-CAP)
-- ============================================================================

def cap9_F33 : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26]
def cap20_F34 : List Nat := [0, 10, 11, 12, 15, 22, 23, 25, 26, 27, 40, 41, 43, 44, 46, 47, 48, 51, 63, 72]

theorem cap9_F33_valid :
    cap9_F33.length = 9 ∧ cap9_F33.Nodup ∧ (∀ x ∈ cap9_F33, x < 27) ∧
    HasAffineLine 3 cap9_F33 = false := by
  decide

theorem cap20_F34_valid :
    cap20_F34.length = 20 ∧ cap20_F34.Nodup ∧ (∀ x ∈ cap20_F34, x < 81) ∧
    HasAffineLine 4 cap20_F34 = false := by
  decide

-- ============================================================================
-- SECTION 2: PURE UNCONSTRAINED DEGREE-6 SHEAR-FOURIER DUAL ON F_3^3 (<= 91/10)
-- ============================================================================

def sumFin (m : Nat) (f : Nat → Int) : Int :=
  match m with
  | 0 => 0
  | k + 1 => sumFin k f + f k

theorem sumFin_nonneg (m : Nat) (f : Nat → Int) (hf : ∀ i, i < m → 0 ≤ f i) :
    0 ≤ sumFin m f := by
  induction m with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold sumFin
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf k (Nat.lt_succ_self k)
    omega

theorem sumFin_add (m : Nat) (f g : Nat → Int) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => rfl
  | succ k ih => unfold sumFin; rw [ih]; omega

theorem sumFin_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih => unfold sumFin; rw [ih, Int.mul_add]

theorem sumFin_mul_right (m : Nat) (f : Nat → Int) (c : Int) :
    sumFin m (fun i => f i * c) = sumFin m f * c := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih => unfold sumFin; rw [ih, Int.add_mul]

theorem sumFin_zero (m : Nat) : sumFin m (fun _ => (0 : Int)) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => unfold sumFin; rw [ih]; omega

theorem sumFin_swap (m1 m2 : Nat) (f : Nat → Nat → Int) :
    sumFin m1 (fun i => sumFin m2 (fun j => f i j)) =
    sumFin m2 (fun j => sumFin m1 (fun i => f i j)) := by
  induction m1 with
  | zero =>
    change 0 = sumFin m2 (fun _ => 0)
    induction m2 with
    | zero => rfl
    | succ k ih2 => simp [sumFin, ← ih2]
  | succ k ih =>
    change sumFin k (fun i => sumFin m2 (fun j => f i j)) + sumFin m2 (fun j => f k j) =
           sumFin m2 (fun j => sumFin k (fun i => f i j) + f k j)
    rw [ih, sumFin_add]

theorem sumFin_congr (m : Nat) (f g : Nat → Int) (h : ∀ i, i < m → f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
    unfold sumFin
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

def frobMat (m : Nat) (A B : Nat → Nat → Int) : Int :=
  sumFin m (fun i => sumFin m (fun j => A i j * B i j))

def IsPSDFin (m : Nat) (A : Nat → Nat → Int) : Prop :=
  (∀ i j, i < m → j < m → A i j = A j i) ∧
  (∀ v : Nat → Int, 0 ≤ sumFin m (fun i => sumFin m (fun j => v i * v j * A i j)))

private def matGet (M : Array (Array Int)) (i j : Nat) : Int :=
  (M.getD i #[]).getD j 0

private def vecGet (v : Array Int) (i : Nat) : Int := v.getD i 0

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← h2]; exact Int.mul_nonneg hn hn

private theorem le_of_pos_mul_nonneg {c x : Int} (hc : 0 < c) (h : 0 ≤ c * x) : 0 ≤ x := by
  by_cases hlt : x < 0
  · have hpos : 0 < c * (-x) := Int.mul_pos hc (by omega)
    rw [Int.mul_neg] at hpos; omega
  · omega

private def prodSc (sc : Array Int) : Nat → Int
  | 0 => 1
  | k + 1 => prodSc sc k * vecGet sc k

private def qFn (sc : Array Int) (i : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => qFn sc i k * (if k = i then 1 else vecGet sc k)

private theorem qFn_mul_sc (sc : Array Int) (i n : Nat) :
    qFn sc i n * (if i < n then vecGet sc i else 1) = prodSc sc n := by
  induction n with
  | zero => simp [qFn, prodSc]
  | succ k ih =>
    unfold qFn prodSc
    by_cases hki : k = i
    · subst hki
      have hlt : k < k + 1 := Nat.lt_succ_self k
      have hnlt : ¬ (k < k) := Nat.lt_irrefl k
      simp only [hlt, hnlt, ↓reduceIte, Int.mul_one] at ih ⊢
      rw [ih]
    · by_cases hik : i < k
      · have hik1 : i < k + 1 := Nat.lt_succ_of_lt hik
        simp only [hki, hik, hik1, ↓reduceIte] at ih ⊢
        rw [Int.mul_right_comm, ih]
      · have hik1 : ¬ (i < k + 1) := by omega
        simp only [hki, hik, hik1, ↓reduceIte, Int.mul_one] at ih ⊢
        rw [ih]

private theorem prodSc_pos (sc : Array Int) (m : Nat) (hsc : ∀ i, i < m → 0 < vecGet sc i) :
    ∀ n, n ≤ m → 0 < prodSc sc n := by
  intro n hn
  induction n with
  | zero => unfold prodSc; omega
  | succ k ih =>
    unfold prodSc
    exact Int.mul_pos (ih (Nat.le_of_succ_le hn)) (hsc k (Nat.lt_of_succ_le hn))

private theorem quad_diag_dom_unweighted_nonneg (m : Nat) (B : Nat → Nat → Int)
    (hB : IsPSDFin m B) (M' : Array (Array Int))
    (hMsym : ∀ i j, i < m → j < m → matGet M' i j = matGet M' j i)
    (hdd : ∀ i, i < m →
      matGet M' i i ≥ sumFin m (fun j => if i = j then 0 else Int.natAbs (matGet M' i j))) :
    0 ≤ frobMat m (fun i j => matGet M' i j) B := by
  have hBdiag : ∀ i, i < m → 0 ≤ B i i := by
    intro i hi
    have h := hB.2 (fun k => if k = i then 1 else 0)
    have hpick : ∀ (t : Nat) (ht : t < m) (val : Int), sumFin m (fun k => if k = t then val else 0) = val := by
      intro t ht val
      have hsum : ∀ n, sumFin n (fun k => if k = t then val else 0) = if t < n then val else 0 := by
        intro n; induction n with
        | zero => simp [sumFin]
        | succ k ih =>
          unfold sumFin; rw [ih]
          by_cases hkt : k = t
          · subst hkt; simp [Nat.lt_irrefl]
          · by_cases htk : t < k
            · simp [hkt, htk, Nat.lt_succ_of_lt htk]
            · have htk1 : ¬ (t < k + 1) := by omega
              simp [hkt, htk, htk1]
      have hs := hsum m; simp [ht] at hs; exact hs
    have hinner : ∀ a, a < m →
        sumFin m (fun j => (if a = i then (1 : Int) else 0) * (if j = i then (1 : Int) else 0) * B a j) =
        if a = i then B i i else 0 := by
      intro a _
      by_cases hai : a = i
      · subst hai
        have h1 : ∀ j, j < m → (if a = a then (1 : Int) else 0) * (if j = a then (1 : Int) else 0) * B a j =
            if j = a then B a a else 0 := by intro j _; by_cases hja : j = a <;> simp [hja]
        rw [sumFin_congr m _ _ h1]; simp only [↓reduceIte]; exact hpick a hi (B a a)
      · have h1 : ∀ j, j < m → (if a = i then (1 : Int) else 0) * (if j = i then (1 : Int) else 0) * B a j = 0 := by
          intro j _; simp [hai]
        rw [sumFin_congr m _ _ h1, sumFin_zero]; simp only [hai, ↓reduceIte]
    rw [sumFin_congr m _ _ hinner, hpick i hi (B i i)] at h; exact h
  have hBpair : ∀ i j, i < m → j < m → i ≠ j → ∀ sgn : Int, sgn * sgn = 1 →
      0 ≤ B i i + B j j + 2 * sgn * B i j := by
    intro i j hi hj hij sgn hsgn
    have h := hB.2 (fun k => (if k = i then 1 else 0) + (if k = j then sgn else 0))
    have hBsym : B j i = B i j := hB.1 j i hj hi
    have hpick : ∀ (t : Nat) (ht : t < m) (val : Int), sumFin m (fun k => if k = t then val else 0) = val := by
      intro t ht val
      have hsum : ∀ n, sumFin n (fun k => if k = t then val else 0) = if t < n then val else 0 := by
        intro n; induction n with
        | zero => simp [sumFin]
        | succ k ih =>
          unfold sumFin; rw [ih]
          by_cases hkt : k = t
          · subst hkt; simp [Nat.lt_irrefl]
          · by_cases htk : t < k
            · simp [hkt, htk, Nat.lt_succ_of_lt htk]
            · have htk1 : ¬ (t < k + 1) := by omega
              simp [hkt, htk, htk1]
      have hs := hsum m; simp [ht] at hs; exact hs
    have heval : ∀ (f : Nat → Int),
        sumFin m (fun k => ((if k = i then (1 : Int) else 0) + (if k = j then sgn else 0)) * f k) =
        f i + sgn * f j := by
      intro f
      have h1 : sumFin m (fun k => ((if k = i then (1 : Int) else 0) + (if k = j then sgn else 0)) * f k) =
          sumFin m (fun k => (if k = i then f i else 0) + (if k = j then sgn * f j else 0)) := by
        apply sumFin_congr; intro k _
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj; simp [hki]
          · simp [hki, hkj]
      rw [h1, sumFin_add, hpick i hi (f i), hpick j hj (sgn * f j)]
    have hstep1 : sumFin m (fun a => sumFin m (fun b =>
        ((if a = i then (1 : Int) else 0) + (if a = j then sgn else 0)) *
        ((if b = i then (1 : Int) else 0) + (if b = j then sgn else 0)) * B a b)) =
        sumFin m (fun a => ((if a = i then (1 : Int) else 0) + (if a = j then sgn else 0)) *
          sumFin m (fun b => ((if b = i then (1 : Int) else 0) + (if b = j then sgn else 0)) * B a b)) := by
      apply sumFin_congr; intro a _
      rw [← sumFin_mul_left]; apply sumFin_congr; intro b _; rw [Int.mul_assoc]
    rw [hstep1, heval (fun a => sumFin m (fun b => ((if b = i then (1 : Int) else 0) + (if b = j then sgn else 0)) * B a b)),
        heval (fun b => B i b), heval (fun b => B j b), hBsym] at h
    have hss : sgn * (sgn * B j j) = B j j := by rw [← Int.mul_assoc, hsgn, Int.one_mul]
    rw [Int.mul_add, hss] at h
    have h2s : sgn * B i j + sgn * B i j = 2 * sgn * B i j := by
      have h1 : (2 : Int) * sgn = sgn + sgn := by omega
      rw [h1, Int.add_mul]
    omega
  let term1 := sumFin m (fun i =>
    2 * (matGet M' i i - sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i)
  let term2 := sumFin m (fun i => sumFin m (fun j =>
    if i = j then 0 else
      (Int.natAbs (matGet M' i j) : Int) * (B i i + B j j + 2 * (if 0 ≤ matGet M' i j then 1 else -1) * B i j)))
  have ht1 : 0 ≤ term1 := by
    apply sumFin_nonneg; intro i hi
    have hd := hdd i hi; have hb := hBdiag i hi
    exact Int.mul_nonneg (by omega) hb
  have ht2 : 0 ≤ term2 := by
    apply sumFin_nonneg; intro i hi; apply sumFin_nonneg; intro j hj
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      have hsgn : (if 0 ≤ matGet M' i j then (1 : Int) else -1) * (if 0 ≤ matGet M' i j then (1 : Int) else -1) = 1 := by
        split <;> decide
      exact Int.mul_nonneg (Int.natCast_nonneg _) (hBpair i j hi hj hij _ hsgn)
  have hident : term1 + term2 = 2 * frobMat m (fun i j => matGet M' i j) B := by
    have hterm2_eq : term2 =
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => sumFin m (fun j => if i = j then 0 else 2 * matGet M' i j * B i j)) := by
      have hstep : term2 =
          sumFin m (fun i => sumFin m (fun j =>
            (if i = j then 0 else (Int.natAbs (matGet M' i j) : Int) * B i i) +
            (if i = j then 0 else (Int.natAbs (matGet M' i j) : Int) * B j j) +
            (if i = j then 0 else 2 * matGet M' i j * B i j))) := by
        apply sumFin_congr; intro i _; apply sumFin_congr; intro j _
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]
          have habs_sgn : (Int.natAbs (matGet M' i j) : Int) * (if 0 ≤ matGet M' i j then (1 : Int) else -1) = matGet M' i j := by
            by_cases hp : 0 ≤ matGet M' i j
            · simp only [hp, ↓reduceIte, Int.mul_one]; exact Int.natAbs_of_nonneg hp
            · simp only [hp, ↓reduceIte]
              have hneg : 0 ≤ -matGet M' i j := by omega
              have ha : (Int.natAbs (matGet M' i j) : Int) = -matGet M' i j := by
                rw [← Int.natAbs_neg]; exact Int.natAbs_of_nonneg hneg
              rw [ha]; omega
          rw [Int.mul_add, Int.mul_add]
          have h3 : (Int.natAbs (matGet M' i j) : Int) * (2 * (if 0 ≤ matGet M' i j then 1 else -1) * B i j) =
              2 * matGet M' i j * B i j := by
            rw [← Int.mul_assoc, Int.mul_left_comm (Int.natAbs (matGet M' i j) : Int) 2,
                Int.mul_assoc 2, habs_sgn, ← Int.mul_assoc]
          rw [h3]
      rw [hstep]
      have hdist : ∀ (f g h : Nat → Nat → Int),
          sumFin m (fun i => sumFin m (fun j => f i j + g i j + h i j)) =
          sumFin m (fun i => sumFin m (fun j => f i j)) +
          sumFin m (fun i => sumFin m (fun j => g i j)) +
          sumFin m (fun i => sumFin m (fun j => h i j)) := by
        intro f g h
        have h1 : ∀ i, sumFin m (fun j => f i j + g i j + h i j) =
            sumFin m (fun j => f i j) + sumFin m (fun j => g i j) + sumFin m (fun j => h i j) := by
          intro i; rw [sumFin_add, sumFin_add]
        simp only [h1]; rw [sumFin_add, sumFin_add]
      rw [hdist]
      have hp1 : sumFin m (fun i => sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int) * B i i)) =
          sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) := by
        apply sumFin_congr; intro i _
        rw [Int.mul_comm, ← sumFin_mul_left]; apply sumFin_congr; intro j _
        by_cases hij : i = j <;> simp [hij, Int.mul_comm]
      have hp2 : sumFin m (fun i => sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int) * B j j)) =
          sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) := by
        rw [sumFin_swap]; apply sumFin_congr; intro j hj
        rw [Int.mul_comm, ← sumFin_mul_left]; apply sumFin_congr; intro i hi
        by_cases hji : j = i
        · subst hji; simp
        · have hij : i ≠ j := fun h => hji h.symm
          simp only [hij, hji, ↓reduceIte]; rw [hMsym i j hi hj, Int.mul_comm]
      rw [hp1, hp2]
    rw [hterm2_eq]
    have hcomb : term1 +
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) =
        sumFin m (fun i => 2 * matGet M' i i * B i i) := by
      dsimp only [term1]
      rw [← sumFin_add, ← sumFin_add]; apply sumFin_congr; intro i _
      generalize sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int)) = S
      rw [Int.mul_sub, Int.sub_mul]
      have h2S : 2 * S * B i i = S * B i i + S * B i i := by
        have : (2 : Int) * S = S + S := by omega
        rw [this, Int.add_mul]
      omega
    have hassoc : term1 + (sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => sumFin m (fun j => if i = j then 0 else 2 * matGet M' i j * B i j))) =
        (term1 + sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i) +
        sumFin m (fun i => (sumFin m (fun j => if i = j then 0 else (Int.natAbs (matGet M' i j) : Int))) * B i i)) +
        sumFin m (fun i => sumFin m (fun j => if i = j then 0 else 2 * matGet M' i j * B i j)) := by omega
    rw [hassoc, hcomb]
    unfold frobMat; rw [← sumFin_mul_left, ← sumFin_add]; apply sumFin_congr; intro i hi
    rw [← sumFin_mul_left]
    have hdiag_split : 2 * matGet M' i i * B i i = sumFin m (fun j => if i = j then 2 * matGet M' i j * B i j else 0) := by
      have hsum : ∀ n, sumFin n (fun j => if i = j then 2 * matGet M' i j * B i j else 0) =
          if i < n then 2 * matGet M' i i * B i i else 0 := by
        intro n; induction n with
        | zero => simp [sumFin]
        | succ k ih =>
          unfold sumFin; rw [ih]
          by_cases hik : i = k
          · subst hik; simp [Nat.lt_irrefl]
          · by_cases hlt : i < k
            · simp [hik, hlt, Nat.lt_succ_of_lt hlt]
            · have hlt1 : ¬ (i < k + 1) := by omega
              simp [hik, hlt, hlt1]
      have hs := hsum m; simp [hi] at hs; exact hs.symm
    rw [hdiag_split, ← sumFin_add]; apply sumFin_congr; intro j _
    by_cases hij : i = j <;> simp [hij, Int.mul_assoc]
  omega

private theorem frob_cholesky_dd_nonneg (m : Nat) (W : Array (Array Int)) (A : Nat → Nat → Int)
    (hA : IsPSDFin m A) (g s : Int) (U Del : Array (Array Int)) (sc : Array Int)
    (hg : 0 < g) (hs : 0 < s)
    (hsc : ∀ i, i < m → 0 < vecGet sc i)
    (hDsym : ∀ i j, i < m → j < m → matGet Del i j = matGet Del j i)
    (hdd : ∀ i, i < m →
      matGet Del i i ≥
        sumFin m (fun j => if i = j then 0 else Int.natAbs (matGet Del i j)))
    (hfac : ∀ i j, i < m → j < m →
      s * s * matGet W i j * vecGet sc i * vecGet sc j =
        g * (sumFin m (fun k => matGet U k i * matGet U k j) + matGet Del i j)) :
    0 ≤ frobMat m (fun i j => matGet W i j) A := by
  have hq_mul : ∀ i, i < m → qFn sc i m * vecGet sc i = prodSc sc m := by
    intro i hi; have h := qFn_mul_sc sc i m; simp only [hi, ↓reduceIte] at h; exact h
  have hPpos : 0 < prodSc sc m := prodSc_pos sc m hsc m (Nat.le_refl m)
  let B (i j : Nat) : Int := qFn sc i m * qFn sc j m * A i j
  have hBpsd : IsPSDFin m B := by
    refine ⟨?_, ?_⟩
    · intro i j hi hj; dsimp only [B]; rw [hA.1 i j hi hj, Int.mul_comm (qFn sc i m) (qFn sc j m)]
    · intro w
      have h := hA.2 (fun k => w k * qFn sc k m)
      have heq : sumFin m (fun i => sumFin m (fun j => w i * w j * B i j)) =
                 sumFin m (fun i => sumFin m (fun j => (w i * qFn sc i m) * (w j * qFn sc j m) * A i j)) := by
        apply sumFin_congr; intro i _; apply sumFin_congr; intro j _
        dsimp only [B]
        have h1 : w i * w j * (qFn sc i m * qFn sc j m) = (w i * qFn sc i m) * (w j * qFn sc j m) := by
          rw [Int.mul_assoc (w i), Int.mul_left_comm (w j) (qFn sc i m), ← Int.mul_assoc (w i)]
        rw [← Int.mul_assoc, h1]
      rw [heq]; exact h
  have hquadU : 0 ≤ sumFin m (fun k => sumFin m (fun i => sumFin m (fun j =>
      matGet U k i * matGet U k j * B i j))) := by
    apply sumFin_nonneg; intro k _; exact hBpsd.2 (fun i => matGet U k i)
  have hquadD : 0 ≤ frobMat m (fun i j => matGet Del i j) B :=
    quad_diag_dom_unweighted_nonneg m B hBpsd Del hDsym hdd
  have hsumU : sumFin m (fun i => sumFin m (fun j =>
      (sumFin m (fun k => matGet U k i * matGet U k j)) * B i j)) =
      sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => matGet U k i * matGet U k j * B i j))) := by
    have h1 : ∀ i, sumFin m (fun j => (sumFin m (fun k => matGet U k i * matGet U k j)) * B i j) =
        sumFin m (fun k => sumFin m (fun j => matGet U k i * matGet U k j * B i j)) := by
      intro i
      have h2 : ∀ j, (sumFin m (fun k => matGet U k i * matGet U k j)) * B i j =
          sumFin m (fun k => matGet U k i * matGet U k j * B i j) := by
        intro j; rw [Int.mul_comm, ← sumFin_mul_left]
        apply sumFin_congr; intro k _; exact Int.mul_comm _ _
      simp only [h2]; exact sumFin_swap m m _
    simp only [h1]; exact sumFin_swap m m _
  have heq : (s * s * (prodSc sc m * prodSc sc m)) * frobMat m (fun i j => matGet W i j) A =
      g * (sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => matGet U k i * matGet U k j * B i j))) +
           frobMat m (fun i j => matGet Del i j) B) := by
    unfold frobMat
    rw [← sumFin_mul_left, ← hsumU, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro i hi
    rw [← sumFin_mul_left, ← sumFin_add, ← sumFin_mul_left]
    apply sumFin_congr; intro j hj
    dsimp only [B]
    have hfac_ij := hfac i j hi hj
    have hpi : prodSc sc m = qFn sc i m * vecGet sc i := (hq_mul i hi).symm
    have hpj : prodSc sc m = qFn sc j m * vecGet sc j := (hq_mul j hj).symm
    have hlhs : s * s * (prodSc sc m * prodSc sc m) * (matGet W i j * A i j) =
        (s * s * matGet W i j * vecGet sc i * vecGet sc j) * (qFn sc i m * qFn sc j m * A i j) := by
      rw [hpi]; conv => lhs; arg 1; arg 2; arg 2; rw [← hpi, hpj]
      grind
    rw [hlhs, hfac_ij, Int.mul_assoc, Int.add_mul]
  have hfacpos : 0 < s * s * (prodSc sc m * prodSc sc m) := Int.mul_pos (Int.mul_pos hs hs) (Int.mul_pos hPpos hPpos)
  have hrhs : 0 ≤ g * (sumFin m (fun k => sumFin m (fun i => sumFin m (fun j => matGet U k i * matGet U k j * B i j))) +
      frobMat m (fun i j => matGet Del i j) B) := Int.mul_nonneg (Int.le_of_lt hg) (by omega)
  rw [← heq] at hrhs
  exact le_of_pos_mul_nonneg hfacpos hrhs

-- Exact integer basis tensors S0_F33 (11x4x4) and M6_F33 (11x12x12) for the 11 line-free
-- AGL(3,3)-orbits of subsets of F_3^3 of size <= 6:
--   0: empty, 1: pt, 2: pair, 3: non-collinear 3-set, 4: coplanar 4-cap, 5: affine basis 4-cap,
--   6: 5-cap w/ coplanar 4-cap, 7: 5-cap w/o coplanar 4-cap, 8/9/10: the 3 orbits of 6-caps.

def S0_F33_basis : Array (Array (Array Int)) :=
#[
  #[#[1, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0]],
  #[#[0, 27, 0, 0],
  #[27, 27, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0]],
  #[#[0, 0, 351, 0],
  #[0, 702, 702, 0],
  #[351, 702, 351, 0],
  #[0, 0, 0, 0]],
  #[#[0, 0, 0, 2808],
  #[0, 0, 8424, 8424],
  #[0, 8424, 16848, 8424],
  #[2808, 8424, 8424, 2808]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 8424],
  #[0, 0, 12636, 25272],
  #[0, 8424, 25272, 25272]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 50544],
  #[0, 0, 75816, 151632],
  #[0, 50544, 151632, 151632]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 379080],
  #[0, 0, 379080, 1137240]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 126360],
  #[0, 0, 126360, 379080]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 1516320]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 505440]],
  #[#[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 0],
  #[0, 0, 0, 126360]]
]
def M6_F33_basis : Array (Array (Array Int)) :=
#[
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  #[#[1458, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 486, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  #[#[(-1458 : Int), 2916, 2187, (-1458 : Int), (-4374 : Int), (-2187 : Int), 0, 0, 2187, (-1458 : Int), 0, 2187],
  #[2916, 1458, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[2187, 0, 4374, 0, 0, 0, (-2187 : Int), 0, 0, 0, 0, 0],
  #[(-1458 : Int), 0, 0, 1458, 0, 0, 1458, 0, 0, 0, 0, 0],
  #[(-4374 : Int), 0, 0, 0, 4374, 0, 0, 0, 0, 0, 0, 0],
  #[(-2187 : Int), 0, 0, 0, 0, 1458, (-2187 : Int), 0, 0, 0, 0, 0],
  #[0, 0, (-2187 : Int), 1458, 0, (-2187 : Int), (-486 : Int), 972, 729, (-486 : Int), (-1458 : Int), (-729 : Int)],
  #[0, 0, 0, 0, 0, 0, 972, 486, 0, 0, 0, 0],
  #[2187, 0, 0, 0, 0, 0, 729, 0, 1458, 0, 0, 0],
  #[(-1458 : Int), 0, 0, 0, 0, 0, (-486 : Int), 0, 0, 486, 0, 0],
  #[0, 0, 0, 0, 0, 0, (-1458 : Int), 0, 0, 0, 1458, 0],
  #[2187, 0, 0, 0, 0, 0, (-729 : Int), 0, 0, 0, 0, 486]],
  #[#[(-1458 : Int), 3645, 4374, (-729 : Int), 4374, 2187, 0, (-729 : Int), (-4374 : Int), (-2187 : Int), (-4374 : Int), (-2187 : Int)],
  #[3645, 2916, 0, (-1458 : Int), 0, 0, 729, 0, 0, (-2916 : Int), 0, 0],
  #[4374, 0, (-4374 : Int), 0, (-4374 : Int), (-2187 : Int), 4374, 0, 0, 0, 0, 2187],
  #[(-729 : Int), (-1458 : Int), 0, 2916, 0, 0, 2187, 2916, 0, 0, 0, 0],
  #[4374, 0, (-4374 : Int), 0, (-4374 : Int), (-2187 : Int), 4374, 0, 0, 0, 0, (-2187 : Int)],
  #[2187, 0, (-2187 : Int), 0, (-2187 : Int), 0, 2187, 0, (-2187 : Int), 0, 2187, 0],
  #[0, 729, 4374, 2187, 4374, 2187, (-486 : Int), 1215, 1458, (-243 : Int), 1458, 729],
  #[(-729 : Int), 0, 0, 2916, 0, 0, 1215, 972, 0, (-486 : Int), 0, 0],
  #[(-4374 : Int), 0, 0, 0, 0, (-2187 : Int), 1458, 0, (-1458 : Int), 0, (-1458 : Int), (-729 : Int)],
  #[(-2187 : Int), (-2916 : Int), 0, 0, 0, 0, (-243 : Int), (-486 : Int), 0, 972, 0, 0],
  #[(-4374 : Int), 0, 0, 0, 0, 2187, 1458, 0, (-1458 : Int), 0, (-1458 : Int), (-729 : Int)],
  #[(-2187 : Int), 0, 2187, 0, (-2187 : Int), 0, 729, 0, (-729 : Int), 0, (-729 : Int), 0]],
  #[#[0, (-6561 : Int), 0, 0, 0, 0, 0, 2187, 0, 4374, 0, 0],
  #[(-6561 : Int), (-4374 : Int), 4374, (-4374 : Int), (-8748 : Int), (-4374 : Int), (-2187 : Int), 0, 4374, 0, 0, 4374],
  #[0, 4374, 8748, (-8748 : Int), (-4374 : Int), 4374, 0, (-4374 : Int), 0, 0, 4374, 4374],
  #[0, (-4374 : Int), (-8748 : Int), (-4374 : Int), 4374, (-4374 : Int), (-4374 : Int), 0, 0, 0, (-4374 : Int), (-4374 : Int)],
  #[0, (-8748 : Int), (-4374 : Int), 4374, 8748, 4374, 0, 0, (-4374 : Int), 4374, 0, (-4374 : Int)],
  #[0, (-4374 : Int), 4374, (-4374 : Int), 4374, 8748, 0, (-4374 : Int), (-4374 : Int), 4374, 4374, 0],
  #[0, (-2187 : Int), 0, (-4374 : Int), 0, 0, 0, (-2187 : Int), 0, 0, 0, 0],
  #[2187, 0, (-4374 : Int), 0, 0, (-4374 : Int), (-2187 : Int), (-1458 : Int), 1458, (-1458 : Int), (-2916 : Int), (-1458 : Int)],
  #[0, 4374, 0, 0, (-4374 : Int), (-4374 : Int), 0, 1458, 2916, (-2916 : Int), (-1458 : Int), 1458],
  #[4374, 0, 0, 0, 4374, 4374, 0, (-1458 : Int), (-2916 : Int), (-1458 : Int), 1458, (-1458 : Int)],
  #[0, 0, 4374, (-4374 : Int), 0, 4374, 0, (-2916 : Int), (-1458 : Int), 1458, 2916, 1458],
  #[0, 4374, 4374, (-4374 : Int), (-4374 : Int), 0, 0, (-1458 : Int), 1458, (-1458 : Int), 1458, 2916]],
  #[#[0, (-6561 : Int), 0, 13122, 0, 0, 0, (-6561 : Int), 0, 0, 0, 0],
  #[(-6561 : Int), 4374, 8748, 10935, 2187, 4374, 6561, 0, (-4374 : Int), 6561, (-15309 : Int), 0],
  #[0, 8748, 17496, 2187, (-21870 : Int), (-17496 : Int), 0, 4374, 0, (-15309 : Int), (-21870 : Int), (-8748 : Int)],
  #[13122, 10935, 2187, 4374, 8748, 4374, 0, (-6561 : Int), 15309, 0, 4374, 0],
  #[0, 2187, (-21870 : Int), 8748, 17496, (-17496 : Int), 0, 15309, 21870, (-4374 : Int), 0, 8748],
  #[0, 4374, (-17496 : Int), 4374, (-17496 : Int), (-8748 : Int), 0, 0, 8748, 0, (-8748 : Int), 0],
  #[0, 6561, 0, 0, 0, 0, 0, (-2187 : Int), 0, 4374, 0, 0],
  #[(-6561 : Int), 0, 4374, (-6561 : Int), 15309, 0, (-2187 : Int), 1458, 2916, 3645, 729, 1458],
  #[0, (-4374 : Int), 0, 15309, 21870, 8748, 0, 2916, 5832, 729, (-7290 : Int), (-5832 : Int)],
  #[0, 6561, (-15309 : Int), 0, (-4374 : Int), 0, 4374, 3645, 729, 1458, 2916, 1458],
  #[0, (-15309 : Int), (-21870 : Int), 4374, 0, (-8748 : Int), 0, 729, (-7290 : Int), 2916, 5832, (-5832 : Int)],
  #[0, 0, (-8748 : Int), 0, 8748, 0, 0, 1458, (-5832 : Int), 1458, (-5832 : Int), (-2916 : Int)]],
  #[#[0, 0, 0, (-6561 : Int), 0, 0, 0, 4374, 0, 2187, 0, 0],
  #[0, 0, 6561, 0, 6561, 6561, (-4374 : Int), 0, (-6561 : Int), 0, 10935, (-2187 : Int)],
  #[0, 6561, (-26244 : Int), 6561, 0, 0, 0, 6561, 0, 10935, 8748, 8748],
  #[(-6561 : Int), 0, 6561, 0, 6561, 6561, (-2187 : Int), 0, (-10935 : Int), 0, 6561, 2187],
  #[0, 6561, 0, 6561, (-26244 : Int), 0, 0, (-10935 : Int), (-8748 : Int), (-6561 : Int), 0, (-8748 : Int)],
  #[0, 6561, 0, 6561, 0, 0, 0, 2187, (-8748 : Int), (-2187 : Int), 8748, 0],
  #[0, (-4374 : Int), 0, (-2187 : Int), 0, 0, 0, 0, 0, (-2187 : Int), 0, 0],
  #[4374, 0, 6561, 0, (-10935 : Int), 2187, 0, 0, 2187, 0, 2187, 2187],
  #[0, (-6561 : Int), 0, (-10935 : Int), (-8748 : Int), (-8748 : Int), 0, 2187, (-8748 : Int), 2187, 0, 0],
  #[2187, 0, 10935, 0, (-6561 : Int), (-2187 : Int), (-2187 : Int), 0, 2187, 0, 2187, 2187],
  #[0, 10935, 8748, 6561, 0, 8748, 0, 2187, 0, 2187, (-8748 : Int), 0],
  #[0, (-2187 : Int), 8748, 2187, (-8748 : Int), 0, 0, 2187, 0, 2187, 0, 0]],
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, (-4374 : Int), (-15309 : Int), (-4374 : Int), (-8748 : Int), 8748, 0, 0, (-2187 : Int), 4374, (-8748 : Int), (-4374 : Int)],
  #[0, (-15309 : Int), 8748, (-8748 : Int), (-17496 : Int), 17496, 0, 2187, 0, (-8748 : Int), (-26244 : Int), 0],
  #[0, (-4374 : Int), (-8748 : Int), (-4374 : Int), (-15309 : Int), 8748, 0, (-4374 : Int), 8748, 0, 2187, 4374],
  #[0, (-8748 : Int), (-17496 : Int), (-15309 : Int), 8748, 17496, 0, 8748, 26244, (-2187 : Int), 0, 0],
  #[0, 8748, 17496, 8748, 17496, 8748, 0, 4374, 0, (-4374 : Int), 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 2187, (-4374 : Int), 8748, 4374, 0, (-1458 : Int), (-5103 : Int), (-1458 : Int), (-2916 : Int), 2916],
  #[0, (-2187 : Int), 0, 8748, 26244, 0, 0, (-5103 : Int), 2916, (-2916 : Int), (-5832 : Int), 5832],
  #[0, 4374, (-8748 : Int), 0, (-2187 : Int), (-4374 : Int), 0, (-1458 : Int), (-2916 : Int), (-1458 : Int), (-5103 : Int), 2916],
  #[0, (-8748 : Int), (-26244 : Int), 2187, 0, 0, 0, (-2916 : Int), (-5832 : Int), (-5103 : Int), 2916, 5832],
  #[0, (-4374 : Int), 0, 4374, 0, 0, 0, 2916, 5832, 2916, 5832, 2916]],
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, (-13122 : Int), 0, 6561, 0, (-13122 : Int), 0, 0, 0, (-2187 : Int), 8748, (-4374 : Int)],
  #[0, 0, 0, 0, 13122, (-13122 : Int), 0, 0, 0, 8748, 4374, 4374],
  #[0, 6561, 0, (-13122 : Int), 0, (-13122 : Int), 0, 2187, (-8748 : Int), 0, 0, 4374],
  #[0, 0, 13122, 0, 0, (-13122 : Int), 0, (-8748 : Int), (-4374 : Int), 0, 0, (-4374 : Int)],
  #[0, (-13122 : Int), (-13122 : Int), (-13122 : Int), (-13122 : Int), 0, 0, 4374, (-4374 : Int), (-4374 : Int), 4374, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 2187, (-8748 : Int), 4374, 0, (-4374 : Int), 0, 2187, 0, (-4374 : Int)],
  #[0, 0, 0, (-8748 : Int), (-4374 : Int), (-4374 : Int), 0, 0, 0, 0, 4374, (-4374 : Int)],
  #[0, (-2187 : Int), 8748, 0, 0, (-4374 : Int), 0, 2187, 0, (-4374 : Int), 0, (-4374 : Int)],
  #[0, 8748, 4374, 0, 0, 4374, 0, 0, 4374, 0, 0, (-4374 : Int)],
  #[0, (-4374 : Int), 4374, 4374, (-4374 : Int), 0, 0, (-4374 : Int), (-4374 : Int), (-4374 : Int), (-4374 : Int), 0]],
  #[#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 6561, 0, 0, 0, 0, 0, (-6561 : Int), 0],
  #[0, 0, 0, 6561, 13122, 0, 0, 0, 0, (-6561 : Int), 13122, 0],
  #[0, 0, 6561, 0, 0, 0, 0, 0, 6561, 0, 0, 0],
  #[0, 6561, 13122, 0, 0, 0, 0, 6561, (-13122 : Int), 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 6561, 0, 0, 0, 0, 0, 2187, 0],
  #[0, 0, 0, 6561, (-13122 : Int), 0, 0, 0, 0, 2187, 4374, 0],
  #[0, 0, (-6561 : Int), 0, 0, 0, 0, 0, 2187, 0, 0, 0],
  #[0, (-6561 : Int), 13122, 0, 0, 0, 0, 2187, 4374, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
]
def L_den_F33 : Int := 4149409680000000
def W0_F33 : Array (Array Int) :=
#[#[37759628088000000, (-2135178205762160 : Int), (-446586881330440 : Int), (-11606431301955 : Int)],
  #[(-2135178205762160 : Int), 120946731524320, 25224611278880, 649670582526],
  #[(-446586881330440 : Int), 25224611278880, 5312854631200, 128320363782],
  #[(-11606431301955 : Int), 649670582526, 128320363782, 7796704032]]
def W0_F33_U : Array (Array Int) :=
#[#[112187397, (-114193479 : Int), (-111460226 : Int), (-75902035 : Int)],
  #[0, 4643891, (-3192784 : Int), (-18942684 : Int)],
  #[0, 0, 7856694, (-77947607 : Int)],
  #[0, 0, 0, 19844798]]
def W0_F33_Del : Array (Array Int) :=
#[#[530650364391, (-71188797 : Int), (-53280598 : Int), (-31548090 : Int)],
  #[(-71188797 : Int), 530634883238, 48371810, 32752035],
  #[(-53280598 : Int), 48371810, 530602331032, 2036188],
  #[(-31548090 : Int), 32752035, 2036188, 530630822610]]
def W0_F33_sc : Array Int := #[1, 18, 84, 2201]
def W0_F33_g : Int := 3
def W0_F33_s : Int := 1
def W6_F33 : Array (Array Int) :=
#[#[65610157391220, 1054257422400, (-13581126299520 : Int), 1073757940320, 16456381381440, 14140710068160, 0, 19430302394880, 986041667520, (-427235515200 : Int), 38250539720640, (-26973007102080 : Int)],
  #[1054257422400, 27964396686720, (-8480979430560 : Int), 3027600551040, 8426849839200, (-10865032875840 : Int), (-19430302394880 : Int), 0, (-26420346033120 : Int), (-33134931704160 : Int), (-3689820669600 : Int), (-8570119034880 : Int)],
  #[(-13581126299520 : Int), (-8480979430560 : Int), 19848102994980, 10687302362880, (-1813092812960 : Int), 2979059316480, (-986041667520 : Int), 26420346033120, 0, 12161535384960, (-3526895773440 : Int), (-3140028815040 : Int)],
  #[1073757940320, 3027600551040, 10687302362880, 16067709584160, (-981507870720 : Int), (-117959350080 : Int), 427235515200, 33134931704160, (-12161535384960 : Int), 0, 9626827579200, (-9858690036000 : Int)],
  #[16456381381440, 8426849839200, (-1813092812960 : Int), (-981507870720 : Int), 16405468116960, (-741650307840 : Int), (-38250539720640 : Int), 3689820669600, 3526895773440, (-9626827579200 : Int), 0, (-14928649557120 : Int)],
  #[14140710068160, (-10865032875840 : Int), 2979059316480, (-117959350080 : Int), (-741650307840 : Int), 11169914929420, 26973007102080, 8570119034880, 3140028815040, 9858690036000, 14928649557120, 0],
  #[0, (-19430302394880 : Int), (-986041667520 : Int), 427235515200, (-38250539720640 : Int), 26973007102080, 196830472173660, 3162772267200, (-40743378898560 : Int), 3221273820960, 49369144144320, 42422130204480],
  #[19430302394880, 0, 26420346033120, 33134931704160, 3689820669600, 8570119034880, 3162772267200, 83893190060160, (-25442938291680 : Int), 9082801653120, 25280549517600, (-32595098627520 : Int)],
  #[986041667520, (-26420346033120 : Int), 0, (-12161535384960 : Int), 3526895773440, 3140028815040, (-40743378898560 : Int), (-25442938291680 : Int), 59544308984940, 32061907088640, (-5439278438880 : Int), 8937177949440],
  #[(-427235515200 : Int), (-33134931704160 : Int), 12161535384960, 0, (-9626827579200 : Int), 9858690036000, 3221273820960, 9082801653120, 32061907088640, 48203128752480, (-2944523612160 : Int), (-353878050240 : Int)],
  #[38250539720640, (-3689820669600 : Int), (-3526895773440 : Int), 9626827579200, 0, 14928649557120, 49369144144320, 25280549517600, (-5439278438880 : Int), (-2944523612160 : Int), 49216404350880, (-2224950923520 : Int)],
  #[(-26973007102080 : Int), (-8570119034880 : Int), (-3140028815040 : Int), (-9858690036000 : Int), (-14928649557120 : Int), 0, 42422130204480, (-32595098627520 : Int), 8937177949440, (-353878050240 : Int), (-2224950923520 : Int), 33509744788260]]
def W6_F33_U : Array (Array Int) :=
#[#[278631, 6717, (-86525 : Int), 9121, 104843, 120120, 0, 82527, 4188, (-1815 : Int), 162462, (-114563 : Int)],
  #[0, 272775, (-80657 : Int), 39181, 79678, (-144371 : Int), (-63224 : Int), (-2032 : Int), (-172040 : Int), (-215589 : Int), (-28013 : Int), (-52951 : Int)],
  #[0, 0, 197098, 212546, 54137, 47313, (-30313 : Int), 273349, (-68564 : Int), 20511, 28092, (-100242 : Int)],
  #[0, 0, 0, 171043, (-111489 : Int), (-35392 : Int), 55107, 114903, (-43902 : Int), 23994, 96059, 6381],
  #[0, 0, 0, 0, 104747, (-97673 : Int), (-201704 : Int), (-37504 : Int), 175154, 17600, (-53579 : Int), (-39449 : Int)],
  #[0, 0, 0, 0, 0, 67545, 95886, (-36296 : Int), 13166, (-88457 : Int), 127505, 107070],
  #[0, 0, 0, 0, 0, 0, 19810, (-19557 : Int), (-29168 : Int), (-19836 : Int), (-1695 : Int), 7078],
  #[0, 0, 0, 0, 0, 0, 0, 37791, (-14350 : Int), (-22269 : Int), 8531, (-380 : Int)],
  #[0, 0, 0, 0, 0, 0, 0, 0, 48001, 10509, 41362, 21975],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 20560, (-8107 : Int), (-3548 : Int)],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7664, 1390],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7812]]
def W6_F33_Del : Array (Array Int) :=
#[#[9922515, (-101547 : Int), 39051, 45561, 1395, (-19464 : Int), 0, (-139833 : Int), 6588, 111105, (-38610 : Int), 84789],
  #[(-101547 : Int), 10092582, (-88008 : Int), 14664, (-39321 : Int), (-127731 : Int), 96072, (-55059 : Int), 57660, 75438, 11301, (-360 : Int)],
  #[39051, (-88008 : Int), 10229511, 110246, 72667, 95531, (-11406 : Int), 234993, (-36308 : Int), 42426, (-58735 : Int), 49686],
  #[45561, 14664, 110246, 10310345, 30176, (-36867 : Int), 24001, 170498, (-64914 : Int), 10476, 90402, 35403],
  #[1395, (-39321 : Int), 72667, 30176, 10014896, 124524, 146780, 62197, (-114484 : Int), 63206, (-38892 : Int), (-26091 : Int)],
  #[(-19464 : Int), (-127731 : Int), 95531, (-36867 : Int), 124524, 10081316, (-102389 : Int), (-28837 : Int), 79584, 27451, (-62031 : Int), 159510],
  #[0, 96072, (-11406 : Int), 24001, 146780, (-102389 : Int), 9869201, 55938, 7218, (-77705 : Int), (-18197 : Int), 54359],
  #[(-139833 : Int), (-55059 : Int), 234993, 170498, 62197, (-28837 : Int), 55938, 10086203, (-111132 : Int), 13687, (-50667 : Int), 219918],
  #[6588, 57660, (-36308 : Int), (-64914 : Int), (-114484 : Int), 79584, 7218, (-111132 : Int), 9871211, (-208881 : Int), (-73110 : Int), (-69415 : Int)],
  #[111105, 75438, 42426, 10476, 63206, 27451, (-77705 : Int), 13687, (-208881 : Int), 9869694, (-42447 : Int), (-75645 : Int)],
  #[(-38610 : Int), 11301, (-58735 : Int), 90402, (-38892 : Int), (-62031 : Int), (-18197 : Int), (-50667 : Int), (-73110 : Int), (-42447 : Int), 9983305, 79635],
  #[84789, (-360 : Int), 49686, 35403, (-26091 : Int), 159510, 54359, 219918, (-69415 : Int), (-75645 : Int), 79635, 9938255]]
def W6_F33_sc : Array Int := #[2, 3, 3, 4, 3, 4, 1, 2, 2, 2, 2, 2]
def W6_F33_g : Int := 3380
def W6_F33_s : Int := 1

def S0_F33_eval (y : Nat → Int) (i j : Nat) : Int :=
  sumFin 11 (fun t => y t * matGet (S0_F33_basis.getD t #[]) i j)

def M6_F33_eval (y : Nat → Int) (i j : Nat) : Int :=
  sumFin 11 (fun t => y t * matGet (M6_F33_basis.getD t #[]) i j)

/-- Pure unconstrained Degree-6 Shear-Fourier feasibility on F_3^3:
    ONLY normalization y 0 = D and the two PSD moment blocks S0_F33 >= 0, M6_F33 >= 0!
    ZERO nonnegativity assumption on ANY y t (t >= 2)!! -/
structure UnconstrainedF33SF (D : Int) (y : Nat → Int) : Prop where
  hD : 0 < D
  hy0 : y 0 = D
  hS0 : IsPSDFin 4 (S0_F33_eval y)
  hM6 : IsPSDFin 12 (M6_F33_eval y)

private def checkDualF33 : Bool :=
  let okW0 :=
    (List.range 4).all fun i =>
      (vecGet W0_F33_sc i > 0) &&
      (List.range 4).all (fun j =>
        matGet W0_F33_Del i j == matGet W0_F33_Del j i &&
        W0_F33_s * W0_F33_s * matGet W0_F33 i j * vecGet W0_F33_sc i * vecGet W0_F33_sc j ==
          W0_F33_g * (sumFin 4 (fun k => matGet W0_F33_U k i * matGet W0_F33_U k j) + matGet W0_F33_Del i j)) &&
      (matGet W0_F33_Del i i ≥
        sumFin 4 (fun j => if i = j then 0 else Int.natAbs (matGet W0_F33_Del i j)))
  let okW6 :=
    (List.range 12).all fun i =>
      (vecGet W6_F33_sc i > 0) &&
      (List.range 12).all (fun j =>
        matGet W6_F33_Del i j == matGet W6_F33_Del j i &&
        W6_F33_s * W6_F33_s * matGet W6_F33 i j * vecGet W6_F33_sc i * vecGet W6_F33_sc j ==
          W6_F33_g * (sumFin 12 (fun k => matGet W6_F33_U k i * matGet W6_F33_U k j) + matGet W6_F33_Del i j)) &&
      (matGet W6_F33_Del i i ≥
        sumFin 12 (fun j => if i = j then 0 else Int.natAbs (matGet W6_F33_Del i j)))
  let okCoeff :=
    (List.range 11).all fun t =>
      let c := frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD t #[]) i j) +
               frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD t #[]) i j)
      if t == 0 then c * 10 == 91 * L_den_F33
      else if t == 1 then c == -(27 * L_den_F33)
      else c == 0
  okW0 && okW6 && okCoeff

private theorem checkDualF33_true : checkDualF33 = true := by decide

private theorem all_range_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).all p = true ↔ ∀ i, i < n → p i = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi; exact h i (List.mem_range.mpr hi)
  · intro h i hi; exact h i (List.mem_range.mp hi)

private theorem dualF33_linear_comb (y : Nat → Int) :
    frobMat 4 (fun i j => matGet W0_F33 i j) (S0_F33_eval y) +
    frobMat 12 (fun i j => matGet W6_F33 i j) (M6_F33_eval y) =
    sumFin 11 (fun t => y t * (
      frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD t #[]) i j) +
      frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD t #[]) i j))) := by
  have hlin : ∀ (m : Nat) (W : Nat → Nat → Int) (B : Array (Array (Array Int))),
      frobMat m W (fun i j => sumFin 11 (fun t => y t * matGet (B.getD t #[]) i j)) =
      sumFin 11 (fun t => y t * frobMat m W (fun i j => matGet (B.getD t #[]) i j)) := by
    intro m W B
    unfold frobMat
    have h1 : ∀ i, sumFin m (fun j => W i j * sumFin 11 (fun t => y t * matGet (B.getD t #[]) i j)) =
        sumFin 11 (fun t => sumFin m (fun j => y t * (W i j * matGet (B.getD t #[]) i j))) := by
      intro i
      have h2 : ∀ j, W i j * sumFin 11 (fun t => y t * matGet (B.getD t #[]) i j) =
          sumFin 11 (fun t => y t * (W i j * matGet (B.getD t #[]) i j)) := by
        intro j; rw [← sumFin_mul_left]
        apply sumFin_congr; intro t _
        rw [Int.mul_left_comm]
      simp only [h2]; exact sumFin_swap m 11 _
    simp only [h1]; rw [sumFin_swap m 11]
    apply sumFin_congr; intro t _
    rw [← sumFin_mul_left]
    apply sumFin_congr; intro i _
    rw [← sumFin_mul_left]
  have h0 := hlin 4 (fun i j => matGet W0_F33 i j) S0_F33_basis
  have h6 := hlin 12 (fun i j => matGet W6_F33 i j) M6_F33_basis
  unfold S0_F33_eval M6_F33_eval
  rw [h0, h6, ← sumFin_add]
  apply sumFin_congr; intro t _; rw [Int.mul_add]

/-- MAIN LINK 3A THEOREM: Pure unconstrained Degree-6 Shear-Fourier upper bound on F_3^3:
      L_3^{SF}(H_3(F_3^3)) <= 91/10 = 9.1 < 10
    with ZERO nonnegativity assumption on any y_t (t >= 2)! -/
theorem lasserre3_F3_3_unconstrained_upper_91_10 {D : Int} {y : Nat → Int}
    (hf : UnconstrainedF33SF D y) :
    10 * (27 * y 1) ≤ 91 * D := by
  have hchk := checkDualF33_true
  unfold checkDualF33 at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hW0, hW6⟩, hC⟩
  rw [all_range_iff] at hW0 hW6 hC
  have h0_nn : 0 ≤ frobMat 4 (fun i j => matGet W0_F33 i j) (S0_F33_eval y) := by
    apply frob_cholesky_dd_nonneg 4 W0_F33 (S0_F33_eval y) hf.hS0 W0_F33_g W0_F33_s
      W0_F33_U W0_F33_Del W0_F33_sc (by decide) (by decide)
    · intro i hi; have h := hW0 i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    · intro i j hi hj; have h := hW0 i hi; simp only [Bool.and_eq_true] at h
      have h2 := (all_range_iff 4 _).mp h.1.2 j hj; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
    · intro i hi; have h := hW0 i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    · intro i j hi hj; have h := hW0 i hi; simp only [Bool.and_eq_true] at h
      have h2 := (all_range_iff 4 _).mp h.1.2 j hj; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2
  have h6_nn : 0 ≤ frobMat 12 (fun i j => matGet W6_F33 i j) (M6_F33_eval y) := by
    apply frob_cholesky_dd_nonneg 12 W6_F33 (M6_F33_eval y) hf.hM6 W6_F33_g W6_F33_s
      W6_F33_U W6_F33_Del W6_F33_sc (by decide) (by decide)
    · intro i hi; have h := hW6 i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1
    · intro i j hi hj; have h := hW6 i hi; simp only [Bool.and_eq_true] at h
      have h2 := (all_range_iff 12 _).mp h.1.2 j hj; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1
    · intro i hi; have h := hW6 i hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
    · intro i j hi hj; have h := hW6 i hi; simp only [Bool.and_eq_true] at h
      have h2 := (all_range_iff 12 _).mp h.1.2 j hj; simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2
  have htot_nn : 0 ≤ frobMat 4 (fun i j => matGet W0_F33 i j) (S0_F33_eval y) +
                     frobMat 12 (fun i j => matGet W6_F33 i j) (M6_F33_eval y) := by omega
  rw [dualF33_linear_comb] at htot_nn
  -- Evaluate the 11-term sum using hC: only t = 0 and t = 1 are nonzero!
  have hc0 : (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 0 #[]) i j) +
              frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 0 #[]) i j)) * 10 =
              91 * L_den_F33 := by
    have h := hC 0 (by decide); simpa using h
  have hc1 : (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 1 #[]) i j) +
              frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 1 #[]) i j)) =
              -(27 * L_den_F33) := by
    have h := hC 1 (by decide); simpa using h
  have hcz : ∀ t, 2 ≤ t → t < 11 →
      (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD t #[]) i j) +
       frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD t #[]) i j)) = 0 := by
    intro t ht2 ht11
    have h := hC t ht11
    have ht0 : (t == 0) = false := by cases t <;> simp_all
    have ht1 : (t == 1) = false := by cases t with | zero => omega | succ k => cases k <;> simp_all
    rw [ht0, ht1] at h
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
    exact h
  have hsum_eval : sumFin 11 (fun t => y t * (
      frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD t #[]) i j) +
      frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD t #[]) i j))) =
      y 0 * (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 0 #[]) i j) +
             frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 0 #[]) i j)) +
      y 1 * (-(27 * L_den_F33)) := by
    let c : Nat → Int := fun t =>
      frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD t #[]) i j) +
      frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD t #[]) i j)
    have htail : ∀ k, 2 ≤ k → k ≤ 11 → sumFin k (fun t => y t * c t) = y 0 * c 0 + y 1 * c 1 := by
      intro k hk2 hk11
      induction k with
      | zero => omega
      | succ n ih =>
        by_cases hn : n < 2
        · have hn1 : n = 1 := by omega
          subst hn1; simp [sumFin]
        · unfold sumFin
          have hcn : c n = 0 := hcz n (by omega) (by omega)
          rw [ih (by omega) (by omega), hcn, Int.mul_zero, Int.add_zero]
    have h11 := htail 11 (by omega) (by omega)
    dsimp only [c] at h11
    rw [h11, hc1]
  rw [hsum_eval, hf.hy0] at htot_nn
  have h10 : 0 ≤ 10 * (D * (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 0 #[]) i j) +
      frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 0 #[]) i j)) +
      y 1 * (-(27 * L_den_F33))) := by omega
  have h10' : 10 * (D * (frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 0 #[]) i j) +
      frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 0 #[]) i j)) +
      y 1 * (-(27 * L_den_F33))) = L_den_F33 * (91 * D - 10 * (27 * y 1)) := by
    generalize frobMat 4 (fun i j => matGet W0_F33 i j) (fun i j => matGet (S0_F33_basis.getD 0 #[]) i j) +
               frobMat 12 (fun i j => matGet W6_F33 i j) (fun i j => matGet (M6_F33_basis.getD 0 #[]) i j) = c0 at hc0 ⊢
    grind
  rw [h10'] at h10
  have hLpos : 0 < L_den_F33 := by decide
  have hdiff := le_of_pos_mul_nonneg hLpos h10
  omega

-- ============================================================================
-- SECTION 3: LITERAL, UNCONDITIONAL L_2^+(H_3(F_3^3)) >= 52/5 = 10.4 > 10
--            VIA EXACT FINITE F_3^3 PARSEVAL IDENTITY & SYLVESTER 3-SQUARES
-- ============================================================================

def addF33 (x y : Nat) : Nat :=
  let a0 := x % 3; let a1 := (x / 3) % 3; let a2 := (x / 9) % 3
  let b0 := y % 3; let b1 := (y / 3) % 3; let b2 := (y / 9) % 3
  (a0 + b0) % 3 + 3 * ((a1 + b1) % 3) + 9 * ((a2 + b2) % 3)

def subF33 (x y : Nat) : Nat :=
  let a0 := x % 3; let a1 := (x / 3) % 3; let a2 := (x / 9) % 3
  let b0 := y % 3; let b1 := (y / 3) % 3; let b2 := (y / 9) % 3
  (a0 + 3 - b0) % 3 + 3 * ((a1 + 3 - b1) % 3) + 9 * ((a2 + 3 - b2) % 3)

def negF33 (x : Nat) : Nat := subF33 0 x

def dotF33 (x y : Nat) : Nat :=
  let a0 := x % 3; let a1 := (x / 3) % 3; let a2 := (x / 9) % 3
  let b0 := y % 3; let b1 := (y / 3) % 3; let b2 := (y / 9) % 3
  (a0 * b0 + a1 * b1 + a2 * b2) % 3

def c2F3 (r : Nat) : Int := if r % 3 = 0 then 2 else -1
def siF3 (r : Nat) : Int := if r % 3 = 0 then 0 else if r % 3 = 1 then 1 else -1


def dirs13F33 : Array Nat := #[1, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17]
def D_L2F33 : Int := 135000
def yi_L2F33 : Array Int := #[135000, 52000, 18811, 6592, 3069, 2204]
def c0_L2 : Int := 23358
def cp_L2 : Int := 6
def cq_L2 : Int := 18300
def Q0_00 : Int := 47385000
def Q0_01 : Int := 18252000
def Q0_02 : Int := 6602661
def Q0_11 : Int := 7034118
def Q0_12 : Int := 2545790
def Q0_22 : Int := 921775
def Qa_00 : Int := 2389608
def Qa_01 : Int := 1284912
def Qa_02 : Int := -1354392
def Qa_11 : Int := 691326
def Qa_12 : Int := -728280
def Qa_22 : Int := 768792
def M0_00 : Int := 3645000
def M0_01 : Int := 1404000
def M0_02 : Int := 507897
def M0_11 : Int := 541086
def M0_12 : Int := 195830
def M0_22 : Int := 92467
def M0_23 : Int := 69109
def Ma_00 : Int := 66378
def Ma_0p : Int := 35692
def Ma_0q : Int := -37622
def Ma_pp : Int := 19208
def Ma_po : Int := 19202
def Ma_qq : Int := 37622
def Ma_qo : Int := 19322
def Ma_pq : Int := -20230

def det3Mod3 (x0 x1 x2 x3 : Nat) : Nat :=
  let v1 := subF33 x1 x0; let v2 := subF33 x2 x0; let v3 := subF33 x3 x0
  let a0 := ((v1 % 3 : Nat) : Int); let a1 := (((v1 / 3) % 3 : Nat) : Int); let a2 := (((v1 / 9) % 3 : Nat) : Int)
  let b0 := ((v2 % 3 : Nat) : Int); let b1 := (((v2 / 3) % 3 : Nat) : Int); let b2 := (((v2 / 9) % 3 : Nat) : Int)
  let c0 := ((v3 % 3 : Nat) : Int); let c1 := (((v3 / 3) % 3 : Nat) : Int); let c2 := (((v3 / 9) % 3 : Nat) : Int)
  let d := a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)
  Int.toNat (((d % 3) + 3) % 3)

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.contains x then dedupNat xs else x :: dedupNat xs

/-- Explicit AGL(3,3)-invariant Order-2 pseudo-moment functional on F_3^3 achieving
    52/5 = 10.4 > 10 (99.81% of exact L_2^+(H_3(F_3^3)) = 10.41941...). -/
def muL2F33 (S : List Nat) : Int :=
  let U := dedupNat S
  if HasAffineLine 3 U then 0
  else match U with
  | [] => yi_L2F33.getD 0 0
  | [_] => yi_L2F33.getD 1 0
  | [_, _] => yi_L2F33.getD 2 0
  | [_, _, _] => yi_L2F33.getD 3 0
  | [x0, x1, x2, x3] =>
      if det3Mod3 x0 x1 x2 x3 = 0 then yi_L2F33.getD 4 0 else yi_L2F33.getD 5 0
  | _ => 0

/-- Canonical parameterization of all 379 subsets of F_3^3 of size <= 2:
    row = empty (1), single m (27), pair d m = {m - dirs13[d], m + dirs13[d]} (13 * 27 = 351). -/
def rowSubF33 (t m : Nat) : List Nat :=
  if t = 0 then [m]
  else
    let d := dirs13F33.getD (t - 1) 1
    let a := subF33 m d
    let b := addF33 m d
    if a < b then [a, b] else [b, a]

/-- All 379 canonical sorted subsets of Fin 27 of size <= 2: [], [x], [x, y] (x < y). -/
def allSubsets2F33 : List (List Nat) :=
  [[]] ++ (List.range 27).map (fun x => [x]) ++
  (List.range 27).flatMap (fun x =>
    ((List.range 27).filter (fun y => x < y)).map (fun y => [x, y]))

def allRowsParamF33 : List (List Nat) :=
  [[]] ++ (List.range 14).flatMap (fun t => (List.range 27).map (fun m => rowSubF33 t m))

/-- Explicit inverse mapping every pair [x, y] (x < y < 27) back to (d < 13, m < 27)
    such that rowSubF33 (d + 1) m = [x, y]! -/
private def dirIdxOfF33 (v : Nat) : Nat :=
  let key := if v < negF33 v then v else negF33 v
  (List.range 13).findIdx (fun d => dirs13F33.getD d 1 == key)

private theorem pair_bijection_check :
    (((List.range 13).all (fun d =>
      (List.range 27).all (fun m =>
        let a := subF33 m (dirs13F33.getD d 1)
        let b := addF33 m (dirs13F33.getD d 1)
        let x := if a < b then a else b
        let y := if a < b then b else a
        x < y && y < 27 && dirIdxOfF33 (subF33 y x) == d && f3Third 3 x y == m))) &&
    ((List.range 27).all (fun x =>
      (List.range 27).all (fun y =>
        if x < y then
          let d := dirIdxOfF33 (subF33 y x)
          let m := f3Third 3 x y
          d < 13 && m < 27 && rowSubF33 (d + 1) m == [x, y]
        else true)))) = true := by decide

private theorem sum_range_eq_sumFin (n : Nat) (f : Nat → Int) :
    ((List.range n).map f).sum = sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [sumFin]

private theorem sum_filter_range (n : Nat) (p : Nat → Bool) (f : Nat → Int) :
    (((List.range n).filter p).map f).sum = sumFin n (fun i => if p i then f i else 0) := by
  rw [← sum_range_eq_sumFin]
  have hgen : ∀ l : List Nat, ((l.filter p).map f).sum = (l.map (fun i => if p i then f i else 0)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih]
  exact hgen (List.range n)

private theorem sum_flatMap_range (n1 n2 : Nat) (f : Nat → Nat → Int) :
    (((List.range n1).flatMap (fun i => (List.range n2).map (fun j => f i j)))).sum =
    sumFin n1 (fun i => sumFin n2 (fun j => f i j)) := by
  induction n1 with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, sumFin]
    rw [sum_range_eq_sumFin]

private theorem sumFin_pick (n t : Nat) (ht : t < n) (val : Int) :
    sumFin n (fun i => if i = t then val else 0) = val := by
  have hgen : ∀ k, sumFin k (fun i => if i = t then val else 0) = if t < k then val else 0 := by
    intro k; induction k with
    | zero => simp [sumFin]
    | succ m ih =>
      unfold sumFin; rw [ih]
      by_cases hmt : m = t
      · subst hmt; simp [Nat.lt_irrefl]
      · by_cases htm : t < m
        · simp [hmt, htm, Nat.lt_succ_of_lt htm]
        · have htm1 : ¬ (t < m + 1) := by omega
          simp [hmt, htm, htm1]
  have hs := hgen n; simp [ht] at hs; exact hs

/-- Exact 379-element sum re-indexing: summing any f over allSubsets2F33 equals summing f over
    [], rowSubF33 0 m (27 singletons), and rowSubF33 (d + 1) m (13 x 27 = 351 pairs)! -/
private theorem sum_allSubsets2_eq_param (f : List Nat → Int) :
    (allSubsets2F33.map f).sum = f [] + sumFin 14 (fun t => sumFin 27 (fun m => f (rowSubF33 t m))) := by
  have hbi := pair_bijection_check
  simp only [Bool.and_eq_true] at hbi
  rcases hbi with ⟨hDM', hXY'⟩
  have hDM := (all_range_iff 13 _).mp hDM'
  have hXY := (all_range_iff 27 _).mp hXY'
  have hsplit14 : ∀ g : Nat → Int, sumFin 14 g = g 0 + sumFin 13 (fun d => g (d + 1)) := by
    intro g
    have hgen : ∀ n, sumFin (n + 1) g = g 0 + sumFin n (fun d => g (d + 1)) := by
      intro n; induction n with
      | zero => simp [sumFin]
      | succ k ih => unfold sumFin; rw [ih]; omega
    exact hgen 13
  unfold allSubsets2F33
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.add_zero, List.map_map, List.map_flatMap]
  rw [hsplit14]
  have h1 : ((List.range 27).map (f ∘ fun x => [x])).sum = sumFin 27 (fun m => f (rowSubF33 0 m)) := by
    rw [sum_range_eq_sumFin]; rfl
  -- Prove the 351-pair bijection sum equality via double sum with Kronecker delta!
  have h2 : (((List.range 27).flatMap (fun x =>
      ((List.range 27).filter (fun y => decide (x < y))).map (f ∘ fun y => [x, y])))).sum =
      sumFin 13 (fun d => sumFin 27 (fun m => f (rowSubF33 (d + 1) m))) := by
    have hlhs : (((List.range 27).flatMap (fun x =>
        ((List.range 27).filter (fun y => decide (x < y))).map (f ∘ fun y => [x, y])))).sum =
        sumFin 27 (fun x => sumFin 27 (fun y => if x < y then f [x, y] else 0)) := by
      have hgen : ∀ l : List Nat,
          (l.flatMap (fun x => ((List.range 27).filter (fun y => decide (x < y))).map (f ∘ fun y => [x, y]))).sum =
          (l.map (fun x => sumFin 27 (fun y => if x < y then f [x, y] else 0))).sum := by
        intro l; induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
          have hadd2 : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
          refine hadd2 ?_ rfl
          change (((List.range 27).filter (fun y => decide (x < y))).map (fun y => f [x, y])).sum = _
          rw [sum_filter_range 27 (fun y => decide (x < y)) (fun y => f [x, y])]
          apply sumFin_congr; intro y _; by_cases hxy : x < y <;> simp [hxy]
      rw [hgen (List.range 27), sum_range_eq_sumFin]
    rw [hlhs]
    -- Rewrite each side as the SAME 4-fold sum over (d, m, x, y) with indicator [x, y] = rowSubF33 (d+1) m!
    have hL : sumFin 27 (fun x => sumFin 27 (fun y => if x < y then f [x, y] else 0)) =
        sumFin 27 (fun x => sumFin 27 (fun y => sumFin 13 (fun d => sumFin 27 (fun m =>
          if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0)))) := by
      apply sumFin_congr; intro x hx; apply sumFin_congr; intro y hy
      by_cases hxy : x < y
      · have hchk := (all_range_iff 27 _).mp (hXY x hx) y hy
        simp only [hxy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
        rcases hchk with ⟨⟨hdlt, hmlt⟩, hrow⟩
        have hinner : ∀ d, d < 13 →
            sumFin 27 (fun m => if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0) =
            if d = dirIdxOfF33 (subF33 y x) then f [x, y] else 0 := by
          intro d _
          by_cases hd : d = dirIdxOfF33 (subF33 y x)
          · subst hd
            have h1 : ∀ m, m < 27 →
                (if x < y ∧ dirIdxOfF33 (subF33 y x) = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (dirIdxOfF33 (subF33 y x) + 1) m) else 0) =
                (if m = f3Third 3 x y then f [x, y] else 0) := by
              intro m _; by_cases hm : m = f3Third 3 x y
              · subst hm; simp [hxy, hrow]
              · simp [hm]
            rw [sumFin_congr 27 _ _ h1, sumFin_pick 27 _ hmlt (f [x, y])]; simp
          · have h1 : ∀ m, m < 27 →
                (if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0) = 0 := by
              intro m _; simp [hd]
            rw [sumFin_congr 27 _ _ h1, sumFin_zero]; simp [hd]
        rw [sumFin_congr 13 _ _ hinner, sumFin_pick 13 _ hdlt (f [x, y])]; simp [hxy]
      · simp only [hxy, ↓reduceIte, false_and]
        have hz : ∀ d, d < 13 → sumFin 27 (fun _ => (0 : Int)) = 0 := fun _ _ => sumFin_zero 27
        rw [sumFin_congr 13 _ _ hz, sumFin_zero]
    have hR : sumFin 13 (fun d => sumFin 27 (fun m => f (rowSubF33 (d + 1) m))) =
        sumFin 13 (fun d => sumFin 27 (fun m => sumFin 27 (fun x => sumFin 27 (fun y =>
          if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0)))) := by
      apply sumFin_congr; intro d hd; apply sumFin_congr; intro m hm
      have hchk := (all_range_iff 27 _).mp (hDM d hd) m hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨hxy0, hy27⟩, hd0⟩, hm0⟩
      let a := subF33 m (dirs13F33.getD d 1)
      let b := addF33 m (dirs13F33.getD d 1)
      let x0 := if a < b then a else b
      let y0 := if a < b then b else a
      have hx27 : x0 < 27 := Nat.lt_trans hxy0 hy27
      have huniq : ∀ x y, x < 27 → y < 27 →
          ((x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y) ↔ (x = x0 ∧ y = y0)) := by
        intro x y hx hy
        constructor
        · rintro ⟨hxy, rfl, rfl⟩
          have hxyc := (all_range_iff 27 _).mp (hXY x hx) y hy
          simp only [hxy, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hxyc
          have hrow := hxyc.2
          unfold rowSubF33 at hrow
          have hnz : dirIdxOfF33 (subF33 y x) + 1 ≠ 0 := Nat.succ_ne_zero _
          simp only [hnz, ↓reduceIte, Nat.add_sub_cancel] at hrow
          dsimp only [x0, y0]
          change (if a < b then [a, b] else [b, a]) = [x, y] at hrow
          by_cases hab : a < b
          · simp only [hab, ↓reduceIte] at hrow ⊢
            injection hrow with h1 h2; injection h2 with h3 _
            exact ⟨h1.symm, h3.symm⟩
          · simp only [hab, ↓reduceIte] at hrow ⊢
            injection hrow with h1 h2; injection h2 with h3 _
            exact ⟨h1.symm, h3.symm⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨hxy0, hd0.symm, hm0.symm⟩
      have hinner : ∀ x, x < 27 →
          sumFin 27 (fun y => if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0) =
          if x = x0 then f (rowSubF33 (d + 1) m) else 0 := by
        intro x hx
        by_cases hxx : x = x0
        · subst hxx
          have h1 : ∀ y, y < 27 →
              (if x0 < y ∧ d = dirIdxOfF33 (subF33 y x0) ∧ m = f3Third 3 x0 y then f (rowSubF33 (d + 1) m) else 0) =
              (if y = y0 then f (rowSubF33 (d + 1) m) else 0) := by
            intro y hy
            have hu := huniq x0 y hx27 hy
            by_cases hyy : y = y0
            · subst hyy
              have hcond : x0 < y0 ∧ d = dirIdxOfF33 (subF33 y0 x0) ∧ m = f3Third 3 x0 y0 := hu.mpr ⟨rfl, rfl⟩
              simp [hcond]
            · have hcond : ¬ (x0 < y ∧ d = dirIdxOfF33 (subF33 y x0) ∧ m = f3Third 3 x0 y) := fun h => hyy (hu.mp h).2
              simp [hyy, hcond]
          rw [sumFin_congr 27 _ _ h1, sumFin_pick 27 y0 hy27 _]; simp
        · have h1 : ∀ y, y < 27 →
              (if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0) = 0 := by
            intro y hy
            have : ¬ (x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y) := fun h => hxx ((huniq x y hx hy).mp h).1
            simp [this]
          rw [sumFin_congr 27 _ _ h1, sumFin_zero]; simp [hxx]
      rw [sumFin_congr 27 _ _ hinner, sumFin_pick 27 x0 hx27 _]
    rw [hL, hR]
    -- Swap sums: (x, y, d, m) -> (d, m, x, y)
    have hsw1 : ∀ x, sumFin 27 (fun y => sumFin 13 (fun d => sumFin 27 (fun m =>
        if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0))) =
        sumFin 13 (fun d => sumFin 27 (fun m => sumFin 27 (fun y =>
        if x < y ∧ d = dirIdxOfF33 (subF33 y x) ∧ m = f3Third 3 x y then f (rowSubF33 (d + 1) m) else 0))) := by
      intro x; rw [sumFin_swap 27 13]; apply sumFin_congr; intro d _; exact sumFin_swap 27 27 _
    rw [sumFin_congr 27 _ _ (fun x _ => hsw1 x), sumFin_swap 27 13]
    apply sumFin_congr; intro d _; rw [sumFin_swap 27 27]
  rw [h1, h2]; omega

/-- Literal Order-2 moment quadratic form summed directly over all 379 canonical subsets of F_3^3! -/
def quadFormL2F33_literal (v : List Nat → Int) : Int :=
  (allSubsets2F33.map (fun I => (allSubsets2F33.map (fun J => v I * v J * muL2F33 (I ++ J))).sum)).sum

/-- Parameterized Order-2 moment quadratic form over (empty) and (t : Fin 14, m : Fin 27). -/
def quadFormL2F33_param (v : List Nat → Int) : Int :=
  v [] * v [] * muL2F33 [] +
  2 * v [] * sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) +
  sumFin 14 (fun t1 => sumFin 14 (fun t2 =>
    sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
      v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2)))))

private theorem quadForm_literal_eq_param (v : List Nat → Int) :
    quadFormL2F33_literal v = quadFormL2F33_param v := by
  unfold quadFormL2F33_literal
  rw [sum_allSubsets2_eq_param]
  have hinner : ∀ I, (allSubsets2F33.map (fun J => v I * v J * muL2F33 (I ++ J))).sum =
      v I * v [] * muL2F33 (I ++ []) + sumFin 14 (fun t => sumFin 27 (fun m => v I * v (rowSubF33 t m) * muL2F33 (I ++ rowSubF33 t m))) :=
    fun I => sum_allSubsets2_eq_param (fun J => v I * v J * muL2F33 (I ++ J))
  simp only [hinner]
  simp only [List.nil_append, List.append_nil]
  have hcross1 : sumFin 14 (fun t => sumFin 27 (fun m => v [] * v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) =
      v [] * sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) := by
    rw [← sumFin_mul_left]; apply sumFin_congr; intro t _
    rw [← sumFin_mul_left]; apply sumFin_congr; intro m _; rw [Int.mul_assoc]
  have hcross2 : sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * v [] * muL2F33 (rowSubF33 t m))) =
      v [] * sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) := by
    rw [← sumFin_mul_left]; apply sumFin_congr; intro t _
    rw [← sumFin_mul_left]; apply sumFin_congr; intro m _
    rw [Int.mul_comm (v (rowSubF33 t m)) (v []), Int.mul_assoc]
  have hsplit : sumFin 14 (fun t1 => sumFin 27 (fun m1 =>
      v (rowSubF33 t1 m1) * v [] * muL2F33 (rowSubF33 t1 m1) +
      sumFin 14 (fun t2 => sumFin 27 (fun m2 =>
        v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2))))) =
      v [] * sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) +
      sumFin 14 (fun t1 => sumFin 14 (fun t2 => sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
        v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2))))) := by
    have h1 : ∀ t1, sumFin 27 (fun m1 =>
        v (rowSubF33 t1 m1) * v [] * muL2F33 (rowSubF33 t1 m1) +
        sumFin 14 (fun t2 => sumFin 27 (fun m2 =>
          v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2)))) =
        sumFin 27 (fun m1 => v (rowSubF33 t1 m1) * v [] * muL2F33 (rowSubF33 t1 m1)) +
        sumFin 14 (fun t2 => sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
          v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2)))) := by
      intro t1; rw [sumFin_add, sumFin_swap 27 14]
    simp only [h1]; rw [sumFin_add, hcross2]
  rw [hcross1, hsplit]
  unfold quadFormL2F33_param; grind

-- Translation invariance & evenness of muL2F33 on pairs of rows!
def muDiffF33 (t1 t2 u : Nat) : Int :=
  muL2F33 (rowSubF33 t1 u ++ rowSubF33 t2 0)

-- Fast 2-variable F_3^3 arithmetic checks (729 pairs max) + direct coordinatewise 3-variable proofs!
private theorem f33_arith_2var :
    (((List.range 27).all (fun x =>
      addF33 0 x == x && negF33 x < 27 &&
      (List.range 27).all (fun y =>
        addF33 x y < 27 && subF33 x y < 27 &&
        addF33 (subF33 x y) y == x &&
        f3Third 3 x y < 27 && dotF33 x y < 3 &&
        f3Third 3 x y == ((6 - x % 3 - y % 3) % 3 + 3 * ((6 - (x / 3) % 3 - (y / 3) % 3) % 3) + 9 * ((6 - (x / 9) % 3 - (y / 9) % 3) % 3))))) &&
    ((List.range 3).all (fun r1 =>
      (List.range 3).all (fun r2 =>
        c2F3 r1 * c2F3 r2 + 3 * siF3 r1 * siF3 r2 == 2 * c2F3 ((r1 + 3 - r2) % 3))))) = true := by decide

private theorem addF33_zero (x : Nat) (hx : x < 27) : addF33 0 x = x := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1

private theorem negF33_lt (x : Nat) (hx : x < 27) : negF33 x < 27 := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2

private theorem addF33_lt (x y : Nat) (hx : x < 27) (hy : y < 27) : addF33 x y < 27 := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1.1.1.1

private theorem subF33_lt (x y : Nat) (hx : x < 27) (hy : y < 27) : subF33 x y < 27 := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1.1.1.2

private theorem addF33_subF33_id (x y : Nat) (hx : x < 27) (hy : y < 27) : addF33 (subF33 x y) y = x := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1.1.1.2

private theorem f3Third_lt27 (x y : Nat) (hx : x < 27) (hy : y < 27) : f3Third 3 x y < 27 := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.1.2

private theorem dotF33_lt3 (x y : Nat) (hx : x < 27) (hy : y < 27) : dotF33 x y < 3 := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1.2

private theorem f3Third_formula (x y : Nat) (hx : x < 27) (hy : y < 27) :
    f3Third 3 x y = (6 - x % 3 - y % 3) % 3 + 3 * ((6 - (x / 3) % 3 - (y / 3) % 3) % 3) +
      9 * ((6 - (x / 9) % 3 - (y / 9) % 3) % 3) := by
  have h := (all_range_iff 27 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).1 x hx
  simp only [Bool.and_eq_true] at h
  have h2 := (all_range_iff 27 _).mp h.2 y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact h2.2

private theorem base3_coords (c0 c1 c2 : Nat) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) :
    (c0 + 3 * c1 + 9 * c2) % 3 = c0 ∧
    ((c0 + 3 * c1 + 9 * c2) / 3) % 3 = c1 ∧
    ((c0 + 3 * c1 + 9 * c2) / 9) % 3 = c2 := by
  have h1a : c0 + 3 * c1 + 9 * c2 = c0 + 3 * (c1 + 3 * c2) := by omega
  have h1b : (c0 + 3 * c1 + 9 * c2) % 3 = c0 := by
    rw [h1a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have h2a : (c0 + 3 * c1 + 9 * c2) / 3 = c1 + 3 * c2 := by
    rw [h1a, Nat.add_mul_div_left _ _ (by omega : 0 < 3), Nat.div_eq_of_lt h0, Nat.zero_add]
  have h2b : ((c0 + 3 * c1 + 9 * c2) / 3) % 3 = c1 := by
    rw [h2a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have h3a : (c0 + 3 * c1 + 9 * c2) / 9 = c2 := by
    have h9 : c0 + 3 * c1 + 9 * c2 = (c0 + 3 * c1) + 9 * c2 := rfl
    rw [h9, Nat.add_mul_div_left _ _ (by omega : 0 < 9), Nat.div_eq_of_lt (by omega : c0 + 3 * c1 < 9), Nat.zero_add]
  have h3b : ((c0 + 3 * c1 + 9 * c2) / 9) % 3 = c2 := by
    rw [h3a, Nat.mod_eq_of_lt h2]
  exact ⟨h1b, h2b, h3b⟩

private theorem addF33_coords (x y : Nat) :
    addF33 x y % 3 = (x % 3 + y % 3) % 3 ∧
    (addF33 x y / 3) % 3 = ((x / 3) % 3 + (y / 3) % 3) % 3 ∧
    (addF33 x y / 9) % 3 = ((x / 9) % 3 + (y / 9) % 3) % 3 :=
  base3_coords _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

private theorem subF33_coords (x y : Nat) :
    subF33 x y % 3 = (x % 3 + 3 - y % 3) % 3 ∧
    (subF33 x y / 3) % 3 = ((x / 3) % 3 + 3 - (y / 3) % 3) % 3 ∧
    (subF33 x y / 9) % 3 = ((x / 9) % 3 + 3 - (y / 9) % 3) % 3 :=
  base3_coords _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

private theorem negF33_coords (x : Nat) :
    negF33 x % 3 = (3 - x % 3) % 3 ∧
    (negF33 x / 3) % 3 = (3 - (x / 3) % 3) % 3 ∧
    (negF33 x / 9) % 3 = (3 - (x / 9) % 3) % 3 := by
  have h := subF33_coords 0 x
  simpa [negF33] using h

private theorem lt3_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ n, n < 3 → P n
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | _ + 3, h => absurd h (by omega)

private theorem pos3 : (0 : Nat) < 3 := by decide

private theorem mod3_3var_check :
    ((List.range 3).all (fun a =>
      (List.range 3).all (fun b =>
        (List.range 3).all (fun c =>
          (((a + c) % 3 + 3 - (b + c) % 3) % 3 == (a + 3 - b) % 3) &&
          (((6 - (a + c) % 3 - (b + c) % 3) % 3) == ((6 - a - b) % 3 + c) % 3) &&
          (((a + b) % 3 + 3 - c) % 3 == ((a + 3 - c) % 3 + b) % 3) &&
          (((a + b) % 3 + c) % 3 == ((a + c) % 3 + b) % 3) &&
          ((c * ((a + 3 - b) % 3) + c * b) % 3 == (c * a) % 3) &&
          (((6 - a - b) % 3 * c + a * c + b * c) % 3 == 0) &&
          (((a + 3 - (3 - b) % 3) % 3) == (a + b) % 3) &&
          (((a + (3 - b) % 3) % 3) == (a + 3 - b) % 3) &&
          (((((a + 3 - b) % 3 : Nat) : Int) + (((b + 3 - a) % 3 : Nat) : Int)) % 3 == 0) &&
          (((((c + 3 - b) % 3 : Nat) : Int) - ((((c + 3 - a) % 3 : Nat) : Int) - (((b + 3 - a) % 3 : Nat) : Int))) % 3 == 0) &&
          ((a + c) % 3 != (b + c) % 3 || a == b))))) = true := by decide

private theorem addF33_subF33_cancel (x y u : Nat) (_hx : x < 27) (_hy : y < 27) (_hu : u < 27) :
    subF33 (addF33 x u) (addF33 y u) = subF33 x y := by
  have hx := addF33_coords x u; have hy := addF33_coords y u
  unfold subF33; dsimp only []
  rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have h1 : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → ((a + c) % 3 + 3 - (b + c) % 3) % 3 = (a + 3 - b) % 3 := by
    intro a b c ha hb hc
    have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.1
  rw [h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]

private theorem base3_reconstruct_check :
    (List.range 27).all (fun z => z == z % 3 + 3 * ((z / 3) % 3) + 9 * ((z / 9) % 3)) = true := by decide

private theorem base3_reconstruct (z : Nat) (hz : z < 27) :
    z = z % 3 + 3 * ((z / 3) % 3) + 9 * ((z / 9) % 3) := by
  have h := (all_range_iff 27 _).mp base3_reconstruct_check z hz
  simpa using h

private theorem add3_mod3 (p q r : Nat) : (p + q + r) % 3 = (p % 3 + q % 3 + r % 3) % 3 := by omega

private theorem sub_mod3_of_add_eq (S X Y : Nat) (hsum : (S + Y) % 3 = X % 3) :
    S % 3 = (X % 3 + 3 - Y % 3) % 3 := by omega

private theorem third_mod3_of_add_zero (S X Y : Nat) (hsum : (S + X + Y) % 3 = 0) :
    (6 - X % 3 - Y % 3) % 3 = S % 3 := by omega

private theorem addF33_injective (u x y : Nat) (_hu : u < 27) (hx : x < 27) (hy : y < 27)
    (heq : addF33 x u = addF33 y u) : x = y := by
  have hx' := addF33_coords x u; have hy' := addF33_coords y u
  have h0 : (x % 3 + u % 3) % 3 = (y % 3 + u % 3) % 3 := by rw [← hx'.1, ← hy'.1, heq]
  have h1 : ((x / 3) % 3 + (u / 3) % 3) % 3 = ((y / 3) % 3 + (u / 3) % 3) % 3 := by rw [← hx'.2.1, ← hy'.2.1, heq]
  have h2 : ((x / 9) % 3 + (u / 9) % 3) % 3 = ((y / 9) % 3 + (u / 9) % 3) % 3 := by rw [← hx'.2.2, ← hy'.2.2, heq]
  have hc : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → (a + c) % 3 = (b + c) % 3 → a = b := by
    intro a b c ha hb hc heq'
    have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h.2 with hne | he
    · exact absurd heq' hne
    · exact he
  have e0 := hc _ _ _ (Nat.mod_lt x pos3) (Nat.mod_lt y pos3) (Nat.mod_lt u pos3) h0
  have e1 := hc _ _ _ (Nat.mod_lt (x/3) pos3) (Nat.mod_lt (y/3) pos3) (Nat.mod_lt (u/3) pos3) h1
  have e2 := hc _ _ _ (Nat.mod_lt (x/9) pos3) (Nat.mod_lt (y/9) pos3) (Nat.mod_lt (u/9) pos3) h2
  rw [base3_reconstruct x hx, base3_reconstruct y hy, e0, e1, e2]

private theorem addF33_third (x y u : Nat) (hx : x < 27) (hy : y < 27) (hu : u < 27) :
    f3Third 3 (addF33 x u) (addF33 y u) = addF33 (f3Third 3 x y) u := by
  rw [f3Third_formula _ _ (addF33_lt x u hx hu) (addF33_lt y u hy hu), f3Third_formula x y hx hy]
  have hx' := addF33_coords x u; have hy' := addF33_coords y u
  have ht' := base3_coords ((6 - x % 3 - y % 3) % 3) ((6 - (x / 3) % 3 - (y / 3) % 3) % 3)
    ((6 - (x / 9) % 3 - (y / 9) % 3) % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)
  rw [hx'.1, hx'.2.1, hx'.2.2, hy'.1, hy'.2.1, hy'.2.2]
  unfold addF33; dsimp only []
  rw [ht'.1, ht'.2.1, ht'.2.2]
  have h1 : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → (6 - (a + c) % 3 - (b + c) % 3) % 3 = ((6 - a - b) % 3 + c) % 3 := by
    intro a b c ha hb hc
    have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.1.2
  rw [h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]

private theorem dotF33_sub (a m1 m2 : Nat) (_ha : a < 27) (_h1 : m1 < 27) (_h2 : m2 < 27) :
    dotF33 a (subF33 m1 m2) = (dotF33 a m1 + 3 - dotF33 a m2) % 3 := by
  have hs := subF33_coords m1 m2
  unfold dotF33; dsimp only []
  rw [hs.1, hs.2.1, hs.2.2]
  have haux : ∀ (a0 a1 a2 x0 x1 x2 y0 y1 y2 : Nat),
      a0 < 3 → a1 < 3 → a2 < 3 → x0 < 3 → x1 < 3 → x2 < 3 → y0 < 3 → y1 < 3 → y2 < 3 →
      (a0 * ((x0 + 3 - y0) % 3) + a1 * ((x1 + 3 - y1) % 3) + a2 * ((x2 + 3 - y2) % 3)) % 3 =
      ((a0 * x0 + a1 * x1 + a2 * x2) % 3 + 3 - (a0 * y0 + a1 * y1 + a2 * y2) % 3) % 3 := by
    intro a0 a1 a2 x0 x1 x2 y0 y1 y2 ha0 ha1 ha2 hx0 hx1 hx2 hy0 hy1 hy2
    have hmul : ∀ c x y, c < 3 → x < 3 → y < 3 → (c * ((x + 3 - y) % 3) + c * y) % 3 = (c * x) % 3 := by
      intro c x y hc hx hy
      have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check x hx) y hy) c hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.2
    have h0 := hmul a0 x0 y0 ha0 hx0 hy0
    have h1 := hmul a1 x1 y1 ha1 hx1 hy1
    have h2 := hmul a2 x2 y2 ha2 hx2 hy2
    have hsum : ((a0 * ((x0 + 3 - y0) % 3) + a1 * ((x1 + 3 - y1) % 3) + a2 * ((x2 + 3 - y2) % 3)) +
        (a0 * y0 + a1 * y1 + a2 * y2)) % 3 = (a0 * x0 + a1 * x1 + a2 * x2) % 3 := by
      have hr : (a0 * ((x0 + 3 - y0) % 3) + a1 * ((x1 + 3 - y1) % 3) + a2 * ((x2 + 3 - y2) % 3)) +
          (a0 * y0 + a1 * y1 + a2 * y2) =
          (a0 * ((x0 + 3 - y0) % 3) + a0 * y0) + (a1 * ((x1 + 3 - y1) % 3) + a1 * y1) +
          (a2 * ((x2 + 3 - y2) % 3) + a2 * y2) := by
        clear hs h0 h1 h2; omega
      rw [hr, add3_mod3, h0, h1, h2, ← add3_mod3]
    exact sub_mod3_of_add_eq _ _ _ hsum
  exact haux (a % 3) ((a / 3) % 3) ((a / 9) % 3) (m1 % 3) ((m1 / 3) % 3) ((m1 / 9) % 3)
    (m2 % 3) ((m2 / 3) % 3) ((m2 / 9) % 3)
    (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)
    (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)
    (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)

private theorem fourier_trig_id (r1 r2 : Nat) (h1 : r1 < 3) (h2 : r2 < 3) :
    c2F3 r1 * c2F3 r2 + 3 * siF3 r1 * siF3 r2 = 2 * c2F3 ((r1 + 3 - r2) % 3) := by
  have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp (Bool.and_eq_true _ _ |>.mp f33_arith_2var).2 r1 h1) r2 h2
  simpa using h

private theorem mem_map_addF33 (u : Nat) (hu : u < 27) (S : List Nat) (hS : ∀ x ∈ S, x < 27)
    (z : Nat) (hz : z < 27) :
    addF33 z u ∈ S.map (fun x => addF33 x u) ↔ z ∈ S := by
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨x, hx, heq⟩
    have := addF33_injective u x z hu (hS x hx) hz heq
    subst this; exact hx
  · intro hm; exact List.mem_map.mpr ⟨z, hm, rfl⟩

private theorem dedupNat_map_addF33 (u : Nat) (hu : u < 27) (S : List Nat) (hS : ∀ x ∈ S, x < 27) :
    dedupNat (S.map (fun x => addF33 x u)) = (dedupNat S).map (fun x => addF33 x u) := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    have ha : a < 27 := hS a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x < 27 := fun x hx => hS x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, dedupNat]
    have hcont : (t.map (fun x => addF33 x u)).contains (addF33 a u) = t.contains a := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem]
      exact mem_map_addF33 u hu t ht a ha
    rw [hcont]
    split
    · exact ih ht
    · simp only [List.map_cons]; rw [ih ht]

private theorem dedupNat_lt (S : List Nat) (hS : ∀ x ∈ S, x < 27) :
    ∀ x ∈ dedupNat S, x < 27 := by
  induction S with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have ha : a < 27 := hS a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x < 27 := fun x hx => hS x (List.mem_cons_of_mem a hx)
    simp only [dedupNat]
    split
    · exact ih ht
    · intro x hx; cases hx with
      | head => exact ha
      | tail _ hxt => exact ih ht x hxt

private theorem hasAffineLine_map_addF33 (u : Nat) (hu : u < 27) (S : List Nat) (hS : ∀ x ∈ S, x < 27) :
    HasAffineLine 3 (S.map (fun x => addF33 x u)) = HasAffineLine 3 S := by
  unfold HasAffineLine
  have hiff : ((S.map (fun x => addF33 x u)).any fun x =>
      (S.map (fun x => addF33 x u)).any fun y =>
        x != y && (S.map (fun x => addF33 x u)).contains (f3Third 3 x y)) = true ↔
      (S.any fun x => S.any fun y => x != y && S.contains (f3Third 3 x y)) = true := by
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem]
    constructor
    · rintro ⟨x', hx', y', hy', hne, hth⟩
      rcases List.mem_map.mp hx' with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hy' with ⟨y, hy, rfl⟩
      have hne' : x ≠ y := fun h => hne (by rw [h])
      have h3lt : f3Third 3 x y < 27 := f3Third_lt27 x y (hS x hx) (hS y hy)
      rw [addF33_third x y u (hS x hx) (hS y hy) hu, mem_map_addF33 u hu S hS _ h3lt] at hth
      exact ⟨x, hx, y, hy, hne', hth⟩
    · rintro ⟨x, hx, y, hy, hne, hth⟩
      refine ⟨addF33 x u, List.mem_map.mpr ⟨x, hx, rfl⟩, addF33 y u, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
      · intro heq; exact hne (addF33_injective u x y hu (hS x hx) (hS y hy) heq)
      · have h3lt : f3Third 3 x y < 27 := f3Third_lt27 x y (hS x hx) (hS y hy)
        rw [addF33_third x y u (hS x hx) (hS y hy) hu]
        exact (mem_map_addF33 u hu S hS _ h3lt).mpr hth
  exact Bool.eq_iff_iff.mpr hiff

private theorem muL2F33_map_addF33 (u : Nat) (hu : u < 27) (S : List Nat) (hS : ∀ x ∈ S, x < 27) :
    muL2F33 (S.map (fun x => addF33 x u)) = muL2F33 S := by
  unfold muL2F33; dsimp only []
  rw [dedupNat_map_addF33 u hu S hS]
  have hU := dedupNat_lt S hS
  rw [hasAffineLine_map_addF33 u hu (dedupNat S) hU]
  cases hhas : HasAffineLine 3 (dedupNat S)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hUeq : dedupNat S with
    | nil => rfl
    | cons a l1 => cases l1 with
      | nil => rfl
      | cons b l2 => cases l2 with
        | nil => rfl
        | cons c l3 => cases l3 with
          | nil => rfl
          | cons d l4 => cases l4 with
            | nil =>
              simp only [List.map_cons, List.map_nil]
              have ha : a < 27 := hU a (by rw [hUeq]; simp)
              have hb : b < 27 := hU b (by rw [hUeq]; simp)
              have hc : c < 27 := hU c (by rw [hUeq]; simp)
              have hd : d < 27 := hU d (by rw [hUeq]; simp)
              have hdet : det3Mod3 (addF33 a u) (addF33 b u) (addF33 c u) (addF33 d u) = det3Mod3 a b c d := by
                unfold det3Mod3
                rw [addF33_subF33_cancel b a u hb ha hu,
                    addF33_subF33_cancel c a u hc ha hu,
                    addF33_subF33_cancel d a u hd ha hu]
              rw [hdet]
            | cons e l5 => rfl
  · simp only [↓reduceIte]

private theorem rowSub_translate_mem (t m u : Nat) (_ht : t < 14) (_hm : m < 27) (_hu : u < 27) :
    ∀ x, x ∈ rowSubF33 t (addF33 m u) ↔ x ∈ (rowSubF33 t m).map (fun z => addF33 z u) := by
  intro x; unfold rowSubF33
  by_cases ht0 : t = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceIte]
    let d := dirs13F33.getD (t - 1) 1
    have hsub : subF33 (addF33 m u) d = addF33 (subF33 m d) u := by
      have h1 := addF33_coords m u; have h2 := subF33_coords m d
      conv => lhs; unfold subF33; dsimp only []
      conv => rhs; unfold addF33; dsimp only []
      rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      have hc : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → ((a + b) % 3 + 3 - c) % 3 = ((a + 3 - c) % 3 + b) % 3 := by
        intro a b c ha hb hc
        have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.1.2
      rw [hc (m % 3) (u % 3) (d % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
          hc ((m / 3) % 3) ((u / 3) % 3) ((d / 3) % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
          hc ((m / 9) % 3) ((u / 9) % 3) ((d / 9) % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]
    have hadd : addF33 (addF33 m u) d = addF33 (addF33 m d) u := by
      have h1 := addF33_coords m u; have h2 := addF33_coords m d
      change ((addF33 m u % 3 + d % 3) % 3 + 3 * (((addF33 m u / 3) % 3 + (d / 3) % 3) % 3) + 9 * (((addF33 m u / 9) % 3 + (d / 9) % 3) % 3)) =
             ((addF33 m d % 3 + u % 3) % 3 + 3 * (((addF33 m d / 3) % 3 + (u / 3) % 3) % 3) + 9 * (((addF33 m d / 9) % 3 + (u / 9) % 3) % 3))
      rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
      have hc : ∀ a b c : Nat, a < 3 → b < 3 → c < 3 → ((a + b) % 3 + c) % 3 = ((a + c) % 3 + b) % 3 := by
        intro a b c ha hb hc
        have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
        simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.1.1.2
      rw [hc (m % 3) (u % 3) (d % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
          hc ((m / 3) % 3) ((u / 3) % 3) ((d / 3) % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
          hc ((m / 9) % 3) ((u / 9) % 3) ((d / 9) % 3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]
    have hmem2 : ∀ a b : Nat, (x ∈ if a < b then [a, b] else [b, a]) ↔ (x = a ∨ x = b) := by
      intro a b; split <;> simp [or_comm]
    have hmem2m : ∀ a b : Nat, (x ∈ (if a < b then [a, b] else [b, a]).map (fun z => addF33 z u)) ↔
        (x = addF33 a u ∨ x = addF33 b u) := by
      intro a b; split <;> simp [or_comm]
    rw [hmem2, hmem2m, hsub, hadd]


private theorem dedupNat_mem (S : List Nat) (x : Nat) : x ∈ dedupNat S ↔ x ∈ S := by
  induction S with
  | nil => simp [dedupNat]
  | cons a t ih =>
    simp only [dedupNat]
    split
    · rename_i hc
      have hat : a ∈ t := List.contains_iff_mem.mp hc
      rw [ih]; constructor
      · intro h; exact List.mem_cons_of_mem a h
      · intro h; cases h with | head => exact hat | tail _ ht => exact ht
    · simp [ih]

private theorem dedupNat_nodup (S : List Nat) : (dedupNat S).Nodup := by
  induction S with
  | nil => simp [dedupNat]
  | cons a t ih =>
    simp only [dedupNat]
    split
    · exact ih
    · rename_i hnc
      refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      have hat : a ∈ t := (dedupNat_mem t a).mp hm
      exact hnc (List.contains_iff_mem.mpr hat)

private theorem hasAffineLine_perm {L1 L2 : List Nat} (hp : L1.Perm L2) :
    HasAffineLine 3 L1 = HasAffineLine 3 L2 := by
  unfold HasAffineLine
  have hiff : (L1.any fun x => L1.any fun y => x != y && L1.contains (f3Third 3 x y)) = true ↔
              (L2.any fun x => L2.any fun y => x != y && L2.contains (f3Third 3 x y)) = true := by
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem]
    constructor <;> (rintro ⟨x, hx, y, hy, hne, hth⟩; refine ⟨x, ?_, y, ?_, hne, ?_⟩)
    · exact hp.mem_iff.mp hx
    · exact hp.mem_iff.mp hy
    · exact hp.mem_iff.mp hth
    · exact hp.mem_iff.mpr hx
    · exact hp.mem_iff.mpr hy
    · exact hp.mem_iff.mpr hth
  exact Bool.eq_iff_iff.mpr hiff

-- Coplanarity in F_3^3 is invariant under all S_4 permutations of 4 points!
private theorem det3_swap_bc (a b c d : Nat) : det3Mod3 a c b d = 0 ↔ det3Mod3 a b c d = 0 := by
  unfold det3Mod3; dsimp only []
  generalize ((subF33 b a % 3 : Nat) : Int) = a0; generalize (((subF33 b a / 3) % 3 : Nat) : Int) = a1; generalize (((subF33 b a / 9) % 3 : Nat) : Int) = a2
  generalize ((subF33 c a % 3 : Nat) : Int) = b0; generalize (((subF33 c a / 3) % 3 : Nat) : Int) = b1; generalize (((subF33 c a / 9) % 3 : Nat) : Int) = b2
  generalize ((subF33 d a % 3 : Nat) : Int) = c0; generalize (((subF33 d a / 3) % 3 : Nat) : Int) = c1; generalize (((subF33 d a / 9) % 3 : Nat) : Int) = c2
  have hneg : b0 * (a1 * c2 - a2 * c1) - b1 * (a0 * c2 - a2 * c0) + b2 * (a0 * c1 - a1 * c0) =
      -(a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) := by grind
  rw [hneg]; omega

private theorem det3_swap_cd (a b c d : Nat) : det3Mod3 a b d c = 0 ↔ det3Mod3 a b c d = 0 := by
  unfold det3Mod3; dsimp only []
  generalize ((subF33 b a % 3 : Nat) : Int) = a0; generalize (((subF33 b a / 3) % 3 : Nat) : Int) = a1; generalize (((subF33 b a / 9) % 3 : Nat) : Int) = a2
  generalize ((subF33 c a % 3 : Nat) : Int) = b0; generalize (((subF33 c a / 3) % 3 : Nat) : Int) = b1; generalize (((subF33 c a / 9) % 3 : Nat) : Int) = b2
  generalize ((subF33 d a % 3 : Nat) : Int) = c0; generalize (((subF33 d a / 3) % 3 : Nat) : Int) = c1; generalize (((subF33 d a / 9) % 3 : Nat) : Int) = c2
  have hneg : a0 * (c1 * b2 - c2 * b1) - a1 * (c0 * b2 - c2 * b0) + a2 * (c0 * b1 - c1 * b0) =
      -(a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)) := by grind
  rw [hneg]; omega

private theorem subF33_neg_coord (a b : Nat) :
    ((((subF33 a b % 3 : Nat) : Int) + ((subF33 b a % 3 : Nat) : Int)) % 3 = 0) ∧
    (((((subF33 a b / 3) % 3 : Nat) : Int) + (((subF33 b a / 3) % 3 : Nat) : Int)) % 3 = 0) ∧
    (((((subF33 a b / 9) % 3 : Nat) : Int) + (((subF33 b a / 9) % 3 : Nat) : Int)) % 3 = 0) := by
  have h1 := subF33_coords a b; have h2 := subF33_coords b a
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  have hc : ∀ x y : Nat, x < 3 → y < 3 → ((((x + 3 - y) % 3 : Nat) : Int) + (((y + 3 - x) % 3 : Nat) : Int)) % 3 = 0 := by
    intro x y hx hy
    have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check x hx) y hy) 0 pos3
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.2
  exact ⟨hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
         hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
         hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)⟩

private theorem subF33_tri_coord (a b c : Nat) :
    ((((subF33 c b % 3 : Nat) : Int) - (((subF33 c a % 3 : Nat) : Int) - ((subF33 b a % 3 : Nat) : Int))) % 3 = 0) ∧
    (((((subF33 c b / 3) % 3 : Nat) : Int) - ((((subF33 c a / 3) % 3 : Nat) : Int) - (((subF33 b a / 3) % 3 : Nat) : Int))) % 3 = 0) ∧
    (((((subF33 c b / 9) % 3 : Nat) : Int) - ((((subF33 c a / 9) % 3 : Nat) : Int) - (((subF33 b a / 9) % 3 : Nat) : Int))) % 3 = 0) := by
  have h1 := subF33_coords c b; have h2 := subF33_coords c a; have h3 := subF33_coords b a
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  have hc : ∀ x y z : Nat, x < 3 → y < 3 → z < 3 →
      ((((z + 3 - y) % 3 : Nat) : Int) - ((((z + 3 - x) % 3 : Nat) : Int) - (((y + 3 - x) % 3 : Nat) : Int))) % 3 = 0 := by
    intro x y z hx hy hz
    have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check x hx) y hy) z hz
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.2
  exact ⟨hc _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
         hc _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
         hc _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)⟩

private theorem det3_swap_ab (a b c d : Nat) (_ha : a < 27) (_hb : b < 27) (_hc : c < 27) (_hd : d < 27) :
    det3Mod3 b a c d = 0 ↔ det3Mod3 a b c d = 0 := by
  have hrel : ∀ (p0 p1 p2 q0 q1 q2 r0 r1 r2 : Int),
      (-p0) * ((q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1))
      - (-p1) * ((q0 - p0) * (r2 - p2) - (q2 - p2) * (r0 - p0))
      + (-p2) * ((q0 - p0) * (r1 - p1) - (q1 - p1) * (r0 - p0)) =
      -(p0 * (q1 * r2 - q2 * r1) - p1 * (q0 * r2 - q2 * r0) + p2 * (q0 * r1 - q1 * r0)) := by
    intro p0 p1 p2 q0 q1 q2 r0 r1 r2; grind
  have hcong : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 →
      (x * u - y * v) % 3 = 0 := by
    intro x y hxy u v huv
    have h1 : x * u - y * v = (x - y) * u + y * (u - v) := by grind
    rw [h1, Int.add_emod, Int.mul_emod, hxy, Int.mul_emod y, huv]; omega
  have hsub_cong : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 →
      ((x - u) - (y - v)) % 3 = 0 := by intro x y hxy u v huv; omega
  have hadd_cong : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 →
      ((x + u) - (y + v)) % 3 = 0 := by intro x y hxy u v huv; omega
  rcases subF33_neg_coord a b with ⟨hP0', hP1', hP2'⟩
  rcases subF33_tri_coord a b c with ⟨hQ0', hQ1', hQ2'⟩
  rcases subF33_tri_coord a b d with ⟨hR0', hR1', hR2'⟩
  unfold det3Mod3; dsimp only []
  generalize ((subF33 b a % 3 : Nat) : Int) = p0 at hP0' hQ0' hR0' ⊢
  generalize (((subF33 b a / 3) % 3 : Nat) : Int) = p1 at hP1' hQ1' hR1' ⊢
  generalize (((subF33 b a / 9) % 3 : Nat) : Int) = p2 at hP2' hQ2' hR2' ⊢
  generalize ((subF33 c a % 3 : Nat) : Int) = q0 at hQ0' ⊢
  generalize (((subF33 c a / 3) % 3 : Nat) : Int) = q1 at hQ1' ⊢
  generalize (((subF33 c a / 9) % 3 : Nat) : Int) = q2 at hQ2' ⊢
  generalize ((subF33 d a % 3 : Nat) : Int) = r0 at hR0' ⊢
  generalize (((subF33 d a / 3) % 3 : Nat) : Int) = r1 at hR1' ⊢
  generalize (((subF33 d a / 9) % 3 : Nat) : Int) = r2 at hR2' ⊢
  generalize ((subF33 a b % 3 : Nat) : Int) = P0 at hP0' ⊢
  generalize (((subF33 a b / 3) % 3 : Nat) : Int) = P1 at hP1' ⊢
  generalize (((subF33 a b / 9) % 3 : Nat) : Int) = P2 at hP2' ⊢
  generalize ((subF33 c b % 3 : Nat) : Int) = Q0 at hQ0' ⊢
  generalize (((subF33 c b / 3) % 3 : Nat) : Int) = Q1 at hQ1' ⊢
  generalize (((subF33 c b / 9) % 3 : Nat) : Int) = Q2 at hQ2' ⊢
  generalize ((subF33 d b % 3 : Nat) : Int) = R0 at hR0' ⊢
  generalize (((subF33 d b / 3) % 3 : Nat) : Int) = R1 at hR1' ⊢
  generalize (((subF33 d b / 9) % 3 : Nat) : Int) = R2 at hR2' ⊢
  have hP0 : (P0 - (-p0)) % 3 = 0 := by omega
  have hP1 : (P1 - (-p1)) % 3 = 0 := by omega
  have hP2 : (P2 - (-p2)) % 3 = 0 := by omega
  have hD : ((P0 * (Q1 * R2 - Q2 * R1) - P1 * (Q0 * R2 - Q2 * R0) + P2 * (Q0 * R1 - Q1 * R0)) -
             ((-p0) * ((q1 - p1) * (r2 - p2) - (q2 - p2) * (r1 - p1))
            - (-p1) * ((q0 - p0) * (r2 - p2) - (q2 - p2) * (r0 - p0))
            + (-p2) * ((q0 - p0) * (r1 - p1) - (q1 - p1) * (r0 - p0)))) % 3 = 0 :=
    hadd_cong _ _ (hsub_cong _ _
      (hcong _ _ hP0 _ _ (hsub_cong _ _ (hcong _ _ hQ1' _ _ hR2') _ _ (hcong _ _ hQ2' _ _ hR1')))
      _ _ (hcong _ _ hP1 _ _ (hsub_cong _ _ (hcong _ _ hQ0' _ _ hR2') _ _ (hcong _ _ hQ2' _ _ hR0'))))
      _ _ (hcong _ _ hP2 _ _ (hsub_cong _ _ (hcong _ _ hQ0' _ _ hR1') _ _ (hcong _ _ hQ1' _ _ hR0')))
  rw [hrel p0 p1 p2 q0 q1 q2 r0 r1 r2] at hD
  omega

private theorem det3_perm4 (a b c d a' b' c' d' : Nat)
    (h1 : ∀ x ∈ [a, b, c, d], x < 27)
    (hp : [a, b, c, d].Perm [a', b', c', d']) :
    det3Mod3 a b c d = 0 ↔ det3Mod3 a' b' c' d' = 0 := by
  have ha : a < 27 := h1 a (by simp)
  have hb : b < 27 := h1 b (by simp)
  have hc : c < 27 := h1 c (by simp)
  have hd : d < 27 := h1 d (by simp)
  have h3 : ∀ p x y z x' y' z', [x, y, z].Perm [x', y', z'] →
      (det3Mod3 p x y z = 0 ↔ det3Mod3 p x' y' z' = 0) := by
    intro p x y z x' y' z' hp3
    have h2 : ∀ q u v u' v', [u, v].Perm [u', v'] → (det3Mod3 p q u v = 0 ↔ det3Mod3 p q u' v' = 0) := by
      intro q u v u' v' hp2
      have hmem : u' ∈ [u, v] := hp2.mem_iff.mpr (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h
      · rw [h] at hp2 ⊢
        have hv : v = v' := by simpa using List.perm_singleton.mp hp2.cons_inv
        rw [hv]
      · rw [h] at hp2 ⊢
        have hsw : [u, v].Perm [v, u] := List.Perm.swap v u []
        have hv : u = v' := by simpa using List.perm_singleton.mp (hsw.symm.trans hp2).cons_inv
        rw [← hv]; exact (det3_swap_cd p q u v).symm
    have hmem : x' ∈ [x, y, z] := hp3.mem_iff.mpr (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · rw [h] at hp3 ⊢; exact h2 x y z y' z' hp3.cons_inv
    · rw [h] at hp3 ⊢
      have hsw : [x, y, z].Perm [y, x, z] := List.Perm.swap y x [z]
      exact (det3_swap_bc p x y z).symm.trans (h2 y x z y' z' (hsw.symm.trans hp3).cons_inv)
    · rw [h] at hp3 ⊢
      have hsw1 : [x, y, z].Perm [x, z, y] := List.Perm.cons x (List.Perm.swap z y [])
      have hsw2 : [x, z, y].Perm [z, x, y] := List.Perm.swap z x [y]
      exact ((det3_swap_cd p x y z).symm.trans (det3_swap_bc p x z y).symm).trans
        (h2 z x y y' z' ((hsw1.trans hsw2).symm.trans hp3).cons_inv)
  have hmem : a' ∈ [a, b, c, d] := hp.mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h
  · rw [h] at hp ⊢; exact h3 a b c d b' c' d' hp.cons_inv
  · rw [h] at hp ⊢
    have hsw : [a, b, c, d].Perm [b, a, c, d] := List.Perm.swap b a [c, d]
    exact (det3_swap_ab a b c d ha hb hc hd).symm.trans (h3 b a c d b' c' d' (hsw.symm.trans hp).cons_inv)
  · rw [h] at hp ⊢
    have hsw1 : [a, b, c, d].Perm [a, c, b, d] := List.Perm.cons a (List.Perm.swap c b [d])
    have hsw2 : [a, c, b, d].Perm [c, a, b, d] := List.Perm.swap c a [b, d]
    exact ((det3_swap_bc a b c d).symm.trans (det3_swap_ab a c b d ha hc hb hd).symm).trans
      (h3 c a b d b' c' d' ((hsw1.trans hsw2).symm.trans hp).cons_inv)
  · rw [h] at hp ⊢
    have hsw1 : [a, b, c, d].Perm [a, b, d, c] := List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c []))
    have hsw2 : [a, b, d, c].Perm [a, d, b, c] := List.Perm.cons a (List.Perm.swap d b [c])
    have hsw3 : [a, d, b, c].Perm [d, a, b, c] := List.Perm.swap d a [b, c]
    exact (((det3_swap_cd a b c d).symm.trans (det3_swap_bc a b d c).symm).trans
      (det3_swap_ab a d b c ha hd hb hc).symm).trans
      (h3 d a b c b' c' d' (((hsw1.trans hsw2).trans hsw3).symm.trans hp).cons_inv)

private theorem muL2F33_of_set_eq (S1 S2 : List Nat) (h12 : ∀ x, x ∈ S1 ↔ x ∈ S2)
    (h1 : ∀ x ∈ S1, x < 27) :
    muL2F33 S1 = muL2F33 S2 := by
  have hp : (dedupNat S1).Perm (dedupNat S2) :=
    (List.perm_ext_iff_of_nodup (dedupNat_nodup S1) (dedupNat_nodup S2)).mpr
      (fun x => (dedupNat_mem S1 x).trans ((h12 x).trans (dedupNat_mem S2 x).symm))
  unfold muL2F33; dsimp only []
  rw [hasAffineLine_perm hp]
  cases HasAffineLine 3 (dedupNat S2)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlen : (dedupNat S1).length = (dedupNat S2).length := hp.length_eq
    have hU1 := dedupNat_lt S1 h1
    cases hA : dedupNat S1 with
    | nil => cases hB : dedupNat S2 with | nil => rfl | cons _ _ => simp [hA, hB] at hlen
    | cons a1 t1 => cases t1 with
      | nil => cases hB : dedupNat S2 with | nil => simp [hA, hB] at hlen | cons _ u1 => cases u1 with | nil => rfl | cons _ _ => simp [hA, hB] at hlen
      | cons b1 t2 => cases t2 with
        | nil => cases hB : dedupNat S2 with | nil => simp [hA, hB] at hlen | cons _ u1 => cases u1 with | nil => simp [hA, hB] at hlen | cons _ u2 => cases u2 with | nil => rfl | cons _ _ => simp [hA, hB] at hlen
        | cons c1 t3 => cases t3 with
          | nil => cases hB : dedupNat S2 with | nil => simp [hA, hB] at hlen | cons _ u1 => cases u1 with | nil => simp [hA, hB] at hlen | cons _ u2 => cases u2 with | nil => simp [hA, hB] at hlen | cons _ u3 => cases u3 with | nil => rfl | cons _ _ => simp [hA, hB] at hlen
          | cons d1 t4 => cases t4 with
            | nil =>
              cases hB : dedupNat S2 with
              | nil => simp [hA, hB] at hlen
              | cons a2 u1 => cases u1 with
                | nil => simp [hA, hB] at hlen
                | cons b2 u2 => cases u2 with
                  | nil => simp [hA, hB] at hlen
                  | cons c2 u3 => cases u3 with
                    | nil => simp [hA, hB] at hlen
                    | cons d2 u4 => cases u4 with
                      | nil =>
                        rw [hA, hB] at hp
                        have hdet := det3_perm4 a1 b1 c1 d1 a2 b2 c2 d2 (fun x hx => hU1 x (by rw [hA]; exact hx)) hp
                        by_cases hz : det3Mod3 a1 b1 c1 d1 = 0
                        · simp [hz, hdet.mp hz]
                        · have hz2 : det3Mod3 a2 b2 c2 d2 ≠ 0 := fun h => hz (hdet.mpr h)
                          simp [hz, hz2]
                      | cons _ _ => simp [hA, hB] at hlen
            | cons _ _ =>
              cases hB : dedupNat S2 with
              | nil => simp [hA, hB] at hlen
              | cons _ u1 => cases u1 with
                | nil => simp [hA, hB] at hlen
                | cons _ u2 => cases u2 with
                  | nil => simp [hA, hB] at hlen
                  | cons _ u3 => cases u3 with
                    | nil => simp [hA, hB] at hlen
                    | cons _ u4 => cases u4 with
                      | nil => simp [hA, hB] at hlen
                      | cons _ _ => rfl
  · simp only [↓reduceIte]

private theorem rowSub_lt (t m : Nat) (ht : t < 14) (hm : m < 27) :
    ∀ x ∈ rowSubF33 t m, x < 27 := by
  unfold rowSubF33
  by_cases ht0 : t = 0
  · simp only [ht0, ↓reduceIte]; intro x hx; simp at hx; omega
  · simp only [ht0, ↓reduceIte]
    have hdlt : dirs13F33.getD (t - 1) 1 < 27 := by
      have h : (List.range 13).all (fun d => dirs13F33.getD d 1 < 27) = true := by decide
      have := (all_range_iff 13 _).mp h (t - 1) (by omega); simpa using this
    have h1 := subF33_lt m (dirs13F33.getD (t - 1) 1) hm hdlt
    have h2 := addF33_lt m (dirs13F33.getD (t - 1) 1) hm hdlt
    split <;> (intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption)

private theorem muL2F33_row_diff (t1 t2 m1 m2 : Nat) (ht1 : t1 < 14) (ht2 : t2 < 14)
    (hm1 : m1 < 27) (hm2 : m2 < 27) :
    muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2) = muDiffF33 t1 t2 (subF33 m1 m2) := by
  unfold muDiffF33
  have hm1_eq : m1 = addF33 (subF33 m1 m2) m2 := (addF33_subF33_id m1 m2 hm1 hm2).symm
  have hm2_eq : m2 = addF33 0 m2 := (addF33_zero m2 hm2).symm
  have hsub_lt : subF33 m1 m2 < 27 := subF33_lt m1 m2 hm1 hm2
  have hset : ∀ x, x ∈ rowSubF33 t1 m1 ++ rowSubF33 t2 m2 ↔
      x ∈ (rowSubF33 t1 (subF33 m1 m2) ++ rowSubF33 t2 0).map (fun z => addF33 z m2) := by
    intro x
    rw [List.map_append, List.mem_append, List.mem_append]
    have h1 : x ∈ rowSubF33 t1 m1 ↔ x ∈ (rowSubF33 t1 (subF33 m1 m2)).map (fun z => addF33 z m2) := by
      conv => lhs; rw [hm1_eq]
      exact rowSub_translate_mem t1 (subF33 m1 m2) m2 ht1 hsub_lt hm2 x
    have h2 : x ∈ rowSubF33 t2 m2 ↔ x ∈ (rowSubF33 t2 0).map (fun z => addF33 z m2) := by
      conv => lhs; rw [hm2_eq]
      exact rowSub_translate_mem t2 0 m2 ht2 (by omega) hm2 x
    exact ⟨fun h => h.elim (Or.inl ∘ h1.mp) (Or.inr ∘ h2.mp),
           fun h => h.elim (Or.inl ∘ h1.mpr) (Or.inr ∘ h2.mpr)⟩
  have hlt1 : ∀ x ∈ rowSubF33 t1 m1 ++ rowSubF33 t2 m2, x < 27 := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact rowSub_lt t1 m1 ht1 hm1 x h
    · exact rowSub_lt t2 m2 ht2 hm2 x h
  have hlt2 : ∀ x ∈ rowSubF33 t1 (subF33 m1 m2) ++ rowSubF33 t2 0, x < 27 := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact rowSub_lt t1 (subF33 m1 m2) ht1 hsub_lt x h
    · exact rowSub_lt t2 0 ht2 (by omega) x h
  rw [muL2F33_of_set_eq _ _ hset hlt1, muL2F33_map_addF33 m2 hm2 _ hlt2]

private theorem muL2F33_row_const (t m : Nat) (ht : t < 14) (hm : m < 27) :
    muL2F33 (rowSubF33 t m) = muL2F33 (rowSubF33 t 0) := by
  have hm_eq : m = addF33 0 m := (addF33_zero m hm).symm
  have hset : ∀ x, x ∈ rowSubF33 t m ↔ x ∈ (rowSubF33 t 0).map (fun z => addF33 z m) := by
    intro x; conv => lhs; rw [hm_eq]
    exact rowSub_translate_mem t 0 m ht (by omega) hm x
  rw [muL2F33_of_set_eq _ _ hset (rowSub_lt t m ht hm),
      muL2F33_map_addF33 m hm _ (rowSub_lt t 0 ht (by omega))]

-- Exact finite Fourier kernel identity on F_3^3 (verified by decide on 27 x 27 = 729 pairs!):
private theorem fourier_kernel_F33_check :
    (List.range 27).all (fun w =>
      (List.range 27).all (fun u =>
        let K := 8 + sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) w) * c2F3 (dotF33 (a' + 1) u))
        K == (if u == w then 108 else 0) + (if u == negF33 w then 108 else 0))) = true := by decide

private theorem fourier_kernel_F33 (w u : Nat) (hw : w < 27) (hu : u < 27) :
    8 + sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) w) * c2F3 (dotF33 (a' + 1) u)) =
    (if u = w then 108 else 0) + (if u = negF33 w then 108 else 0) := by
  have h := (all_range_iff 27 _).mp ((all_range_iff 27 _).mp fourier_kernel_F33_check w hw) u hu
  simpa using h

/-- EXACT FINITE PARSEVAL IDENTITY ON F_3^3 for any even kernel f(u) = f(-u) and any g1, g2! -/
private theorem parseval_F33_even (f g1 g2 : Nat → Int)
    (heven : ∀ u, u < 27 → f (negF33 u) = f u) :
    216 * sumFin 27 (fun m1 => sumFin 27 (fun m2 => g1 m1 * g2 m2 * f (subF33 m1 m2))) =
    8 * (sumFin 27 g1) * (sumFin 27 g2) * (sumFin 27 f) +
    sumFin 26 (fun a' =>
      let a := a' + 1
      ((sumFin 27 (fun m => c2F3 (dotF33 a m) * g1 m)) *
       (sumFin 27 (fun m => c2F3 (dotF33 a m) * g2 m)) +
       3 * (sumFin 27 (fun m => siF3 (dotF33 a m) * g1 m)) *
       (sumFin 27 (fun m => siF3 (dotF33 a m) * g2 m))) *
      sumFin 27 (fun u => c2F3 (dotF33 a u) * f u)) := by
  have hexp0 : 8 * (sumFin 27 g1) * (sumFin 27 g2) * (sumFin 27 f) =
      sumFin 27 (fun m1 => sumFin 27 (fun m2 => g1 m1 * g2 m2 * sumFin 27 (fun u => 8 * f u))) := by
    have h1 : ∀ m1, sumFin 27 (fun m2 => g1 m1 * g2 m2 * sumFin 27 (fun u => 8 * f u)) =
        g1 m1 * (sumFin 27 g2 * (8 * sumFin 27 f)) := by
      intro m1
      rw [sumFin_mul_left 27 8 f]
      have h2 : ∀ m2, g1 m1 * g2 m2 * (8 * sumFin 27 f) = g1 m1 * (g2 m2 * (8 * sumFin 27 f)) :=
        fun m2 => Int.mul_assoc _ _ _
      simp only [h2]; rw [sumFin_mul_left, sumFin_mul_right]
    simp only [h1]; rw [sumFin_mul_right]
    generalize sumFin 27 g1 = G1; generalize sumFin 27 g2 = G2; generalize sumFin 27 f = F0
    rw [Int.mul_assoc 8 G1, Int.mul_comm 8 (G1 * G2), Int.mul_assoc (G1 * G2) 8, Int.mul_assoc G1 G2,
        Int.mul_left_comm G2 8]
  have hexpa : ∀ a', a' < 26 →
      let a := a' + 1
      ((sumFin 27 (fun m => c2F3 (dotF33 a m) * g1 m)) *
       (sumFin 27 (fun m => c2F3 (dotF33 a m) * g2 m)) +
       3 * (sumFin 27 (fun m => siF3 (dotF33 a m) * g1 m)) *
       (sumFin 27 (fun m => siF3 (dotF33 a m) * g2 m))) *
      sumFin 27 (fun u => c2F3 (dotF33 a u) * f u) =
      sumFin 27 (fun m1 => sumFin 27 (fun m2 => g1 m1 * g2 m2 *
        sumFin 27 (fun u => (2 * c2F3 (dotF33 a (subF33 m1 m2)) * c2F3 (dotF33 a u)) * f u))) := by
    intro a' ha'
    let a := a' + 1
    have ha : a < 27 := by omega
    have hprod : ∀ (h : Nat → Int),
        (sumFin 27 (fun m => h m * g1 m)) * (sumFin 27 (fun m => h m * g2 m)) =
        sumFin 27 (fun m1 => sumFin 27 (fun m2 => g1 m1 * g2 m2 * (h m1 * h m2))) := by
      intro h
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro m1 _
      rw [← sumFin_mul_left]
      apply sumFin_congr; intro m2 _
      rw [Int.mul_assoc (h m1), Int.mul_left_comm (g1 m1) (h m2), ← Int.mul_assoc (h m1),
          Int.mul_comm (h m1 * h m2)]
    dsimp only []
    change ((sumFin 27 (fun m => c2F3 (dotF33 a m) * g1 m)) *
            (sumFin 27 (fun m => c2F3 (dotF33 a m) * g2 m)) +
            3 * (sumFin 27 (fun m => siF3 (dotF33 a m) * g1 m)) *
            (sumFin 27 (fun m => siF3 (dotF33 a m) * g2 m))) *
           sumFin 27 (fun u => c2F3 (dotF33 a u) * f u) = _
    rw [hprod (fun m => c2F3 (dotF33 a m)), Int.mul_assoc 3, hprod (fun m => siF3 (dotF33 a m))]
    rw [← sumFin_mul_left 27 3]
    have h3in : ∀ m1, 3 * sumFin 27 (fun m2 => g1 m1 * g2 m2 * (siF3 (dotF33 a m1) * siF3 (dotF33 a m2))) =
        sumFin 27 (fun m2 => g1 m1 * g2 m2 * (3 * siF3 (dotF33 a m1) * siF3 (dotF33 a m2))) := by
      intro m1; rw [← sumFin_mul_left]; apply sumFin_congr; intro m2 _
      rw [Int.mul_left_comm 3 (g1 m1 * g2 m2), Int.mul_assoc 3]
    simp only [h3in]; rw [← sumFin_add]
    have hadd_in : ∀ m1, m1 < 27 →
        sumFin 27 (fun m2 => g1 m1 * g2 m2 * (c2F3 (dotF33 a m1) * c2F3 (dotF33 a m2))) +
        sumFin 27 (fun m2 => g1 m1 * g2 m2 * (3 * siF3 (dotF33 a m1) * siF3 (dotF33 a m2))) =
        sumFin 27 (fun m2 => g1 m1 * g2 m2 * (2 * c2F3 (dotF33 a (subF33 m1 m2)))) := by
      intro m1 hm1; rw [← sumFin_add]; apply sumFin_congr; intro m2 hm2
      rw [← Int.mul_add, dotF33_sub a m1 m2 ha hm1 hm2,
          fourier_trig_id (dotF33 a m1) (dotF33 a m2) (dotF33_lt3 a m1 ha hm1) (dotF33_lt3 a m2 ha hm2)]
    rw [sumFin_congr 27 _ _ hadd_in, ← sumFin_mul_right]
    apply sumFin_congr; intro m1 _
    rw [← sumFin_mul_right]
    apply sumFin_congr; intro m2 _
    rw [Int.mul_assoc (g1 m1 * g2 m2), ← sumFin_mul_left]
    congr 1; apply sumFin_congr; intro u _
    rw [← Int.mul_assoc]
  rw [hexp0, sumFin_congr 26 _ _ hexpa, sumFin_swap 26 27]
  have hsw1 : ∀ m1, sumFin 26 (fun a' => sumFin 27 (fun m2 => g1 m1 * g2 m2 *
      sumFin 27 (fun u => (2 * c2F3 (dotF33 (a' + 1) (subF33 m1 m2)) * c2F3 (dotF33 (a' + 1) u)) * f u))) =
      sumFin 27 (fun m2 => g1 m1 * g2 m2 * sumFin 27 (fun u =>
        (sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) (subF33 m1 m2)) * c2F3 (dotF33 (a' + 1) u))) * f u)) := by
    intro m1; rw [sumFin_swap 26 27]; apply sumFin_congr; intro m2 _
    rw [sumFin_mul_left, sumFin_swap 26 27]
    congr 1; apply sumFin_congr; intro u _; exact sumFin_mul_right 26 _ (f u)
  simp only [hsw1]
  rw [← sumFin_add]
  have hcomb : ∀ m1, m1 < 27 →
      sumFin 27 (fun m2 => g1 m1 * g2 m2 * sumFin 27 (fun u => 8 * f u)) +
      sumFin 27 (fun m2 => g1 m1 * g2 m2 * sumFin 27 (fun u =>
        (sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) (subF33 m1 m2)) * c2F3 (dotF33 (a' + 1) u))) * f u)) =
      sumFin 27 (fun m2 => 216 * (g1 m1 * g2 m2 * f (subF33 m1 m2))) := by
    intro m1 hm1; rw [← sumFin_add]; apply sumFin_congr; intro m2 hm2
    rw [← Int.mul_add, ← sumFin_add]
    have hw : subF33 m1 m2 < 27 := subF33_lt m1 m2 hm1 hm2
    have hnw : negF33 (subF33 m1 m2) < 27 := negF33_lt _ hw
    have hsum_u : sumFin 27 (fun u => 8 * f u +
        (sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) (subF33 m1 m2)) * c2F3 (dotF33 (a' + 1) u))) * f u) =
        216 * f (subF33 m1 m2) := by
      have hk : ∀ u, u < 27 →
          8 * f u + (sumFin 26 (fun a' => 2 * c2F3 (dotF33 (a' + 1) (subF33 m1 m2)) * c2F3 (dotF33 (a' + 1) u))) * f u =
          (if u = subF33 m1 m2 then 108 * f (subF33 m1 m2) else 0) +
          (if u = negF33 (subF33 m1 m2) then 108 * f (negF33 (subF33 m1 m2)) else 0) := by
        intro u hu
        rw [← Int.add_mul, fourier_kernel_F33 (subF33 m1 m2) u hw hu, Int.add_mul]
        by_cases h1 : u = subF33 m1 m2 <;> by_cases h2 : u = negF33 (subF33 m1 m2) <;> simp_all
      rw [sumFin_congr 27 _ _ hk, sumFin_add, sumFin_pick 27 _ hw _, sumFin_pick 27 _ hnw _, heven _ hw]; omega
    rw [hsum_u, Int.mul_left_comm]
  rw [sumFin_congr 27 _ _ hcomb, ← sumFin_mul_left]
  apply sumFin_congr; intro m1 _; exact (sumFin_mul_left 27 216 _).symm

-- ============================================================================
-- SECTION 3B: SL(3,3) CHARACTER ALIGNMENT (26 MATRICES -> a_0 = 1) + 14 FAST ROW TABLES
-- ============================================================================

def sl33Cols : Array (Array Nat) := #[
  #[1, 3, 9],
  #[2, 3, 18],
  #[3, 1, 18],
  #[1, 5, 9],
  #[2, 4, 18],
  #[6, 1, 9],
  #[1, 4, 9],
  #[2, 5, 18],
  #[9, 1, 3],
  #[1, 3, 11],
  #[2, 3, 20],
  #[3, 1, 21],
  #[1, 5, 11],
  #[2, 4, 20],
  #[6, 1, 12],
  #[1, 4, 11],
  #[2, 5, 20],
  #[18, 1, 6],
  #[1, 3, 10],
  #[2, 3, 19],
  #[3, 1, 24],
  #[1, 5, 10],
  #[2, 4, 19],
  #[6, 1, 15],
  #[1, 4, 10],
  #[2, 5, 19]
]
def sl33InvCols : Array (Array Nat) := #[
  #[1, 3, 9],
  #[2, 3, 18],
  #[3, 1, 18],
  #[1, 4, 9],
  #[2, 4, 18],
  #[3, 2, 9],
  #[1, 5, 9],
  #[2, 5, 18],
  #[3, 9, 1],
  #[1, 3, 10],
  #[2, 3, 19],
  #[3, 1, 19],
  #[1, 4, 10],
  #[2, 4, 19],
  #[3, 2, 10],
  #[1, 5, 10],
  #[2, 5, 19],
  #[3, 18, 2],
  #[1, 3, 11],
  #[2, 3, 20],
  #[3, 1, 20],
  #[1, 4, 11],
  #[2, 4, 20],
  #[3, 2, 11],
  #[1, 5, 11],
  #[2, 5, 20]
]
def sl33DirInv : Array (Array Nat) := #[
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
  #[0, 1, 3, 2, 4, 5, 6, 10, 11, 12, 7, 8, 9],
  #[1, 0, 2, 3, 4, 10, 7, 6, 12, 9, 5, 11, 8],
  #[0, 2, 3, 1, 4, 5, 6, 8, 9, 7, 12, 10, 11],
  #[0, 2, 1, 3, 4, 5, 6, 12, 10, 11, 8, 9, 7],
  #[1, 0, 3, 2, 4, 7, 10, 6, 9, 12, 5, 8, 11],
  #[0, 3, 1, 2, 4, 5, 6, 9, 7, 8, 11, 12, 10],
  #[0, 3, 2, 1, 4, 5, 6, 11, 12, 10, 9, 7, 8],
  #[1, 4, 7, 10, 0, 2, 3, 5, 8, 11, 6, 12, 9],
  #[0, 1, 2, 3, 5, 6, 4, 8, 9, 7, 11, 12, 10],
  #[0, 1, 3, 2, 6, 4, 5, 12, 10, 11, 9, 7, 8],
  #[1, 0, 2, 3, 6, 12, 9, 5, 11, 8, 4, 10, 7],
  #[0, 2, 3, 1, 5, 6, 4, 9, 7, 8, 10, 11, 12],
  #[0, 2, 1, 3, 6, 4, 5, 11, 12, 10, 7, 8, 9],
  #[1, 0, 3, 2, 5, 8, 11, 4, 7, 10, 6, 9, 12],
  #[0, 3, 1, 2, 5, 6, 4, 7, 8, 9, 12, 10, 11],
  #[0, 3, 2, 1, 6, 4, 5, 10, 11, 12, 8, 9, 7],
  #[1, 4, 10, 7, 0, 3, 2, 5, 11, 8, 6, 9, 12],
  #[0, 1, 2, 3, 6, 4, 5, 9, 7, 8, 12, 10, 11],
  #[0, 1, 3, 2, 5, 6, 4, 11, 12, 10, 8, 9, 7],
  #[1, 0, 2, 3, 5, 11, 8, 4, 10, 7, 6, 12, 9],
  #[0, 2, 3, 1, 6, 4, 5, 7, 8, 9, 11, 12, 10],
  #[0, 2, 1, 3, 5, 6, 4, 10, 11, 12, 9, 7, 8],
  #[1, 0, 3, 2, 6, 9, 12, 5, 8, 11, 4, 7, 10],
  #[0, 3, 1, 2, 6, 4, 5, 8, 9, 7, 10, 11, 12],
  #[0, 3, 2, 1, 5, 6, 4, 12, 10, 11, 7, 8, 9]
]

def applyLinF33 (cols : Array Nat) (x : Nat) : Nat :=
  let x0 := x % 3; let x1 := (x / 3) % 3; let x2 := (x / 9) % 3
  let b0 := cols.getD 0 1; let b1 := cols.getD 1 3; let b2 := cols.getD 2 9
  let c0 := (x0 * (b0 % 3) + x1 * (b1 % 3) + x2 * (b2 % 3)) % 3
  let c1 := (x0 * ((b0 / 3) % 3) + x1 * ((b1 / 3) % 3) + x2 * ((b2 / 3) % 3)) % 3
  let c2 := (x0 * ((b0 / 9) % 3) + x1 * ((b1 / 9) % 3) + x2 * ((b2 / 9) % 3)) % 3
  c0 + 3 * c1 + 9 * c2

def sl33Map (a' x : Nat) : Nat := applyLinF33 (sl33Cols.getD a' #[1, 3, 9]) x
def sl33Inv (a' x : Nat) : Nat := applyLinF33 (sl33InvCols.getD a' #[1, 3, 9]) x
def rowInvA (a' t : Nat) : Nat :=
  if t = 0 then 0 else ((sl33DirInv.getD a' #[]).getD (t - 1) 0) + 1

private theorem sl33_basic_check :
    ((List.range 26).all (fun a' =>
      let cols := sl33Cols.getD a' #[1, 3, 9]
      let b0 := cols.getD 0 1; let b1 := cols.getD 1 3; let b2 := cols.getD 2 9
      let det := det3Mod3 0 b0 b1 b2
      (det == 1) && (sl33Map a' 0 == 0) &&
      ((List.range 27).all (fun x =>
        sl33Map a' x < 27 && sl33Inv a' x < 27 &&
        sl33Inv a' (sl33Map a' x) == x &&
        sl33Map a' (sl33Inv a' x) == x &&
        dotF33 (a' + 1) (sl33Map a' x) == dotF33 1 x)) &&
      ((List.range 13).all (fun d =>
        let di := (sl33DirInv.getD a' #[]).getD d 0
        let img := sl33Map a' (dirs13F33.getD di 1)
        let tgt := dirs13F33.getD d 1
        di < 13 && (img == tgt || img == negF33 tgt) &&
        ((dotF33 1 (dirs13F33.getD di 1) == 0) == (dotF33 (a' + 1) tgt == 0)))))) = true := by decide

private theorem applyLin_linear_add (cols : Array Nat) (x y : Nat) :
    applyLinF33 cols (addF33 x y) = addF33 (applyLinF33 cols x) (applyLinF33 cols y) := by
  have hxy := addF33_coords x y
  have hx := base3_coords
    ((x % 3 * (cols.getD 0 1 % 3) + (x / 3) % 3 * (cols.getD 1 3 % 3) + (x / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 3) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 9) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hy := base3_coords
    ((y % 3 * (cols.getD 0 1 % 3) + (y / 3) % 3 * (cols.getD 1 3 % 3) + (y / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 3) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 9) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have h1 : ∀ (x0 x1 x2 y0 y1 y2 b0 b1 b2 : Nat),
      ((x0 + y0) % 3 * b0 + (x1 + y1) % 3 * b1 + (x2 + y2) % 3 * b2) % 3 =
      ((x0 * b0 + x1 * b1 + x2 * b2) % 3 + (y0 * b0 + y1 * b1 + y2 * b2) % 3) % 3 := by
    intro x0 x1 x2 y0 y1 y2 b0 b1 b2
    have hm : ∀ (a b c : Nat), ((a + b) % 3 * c) % 3 = (a * c + b * c) % 3 := by
      intro a b c; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
    rw [Nat.add_mod, Nat.add_mod ((x0 + y0) % 3 * b0), hm x0 y0 b0, hm x1 y1 b1, hm x2 y2 b2]
    clear hxy hx hy; omega
  conv => lhs; unfold applyLinF33; dsimp only []
  rw [hxy.1, hxy.2.1, hxy.2.2]
  conv => rhs; unfold addF33; dsimp only []; unfold applyLinF33; dsimp only []
  rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  rw [h1, h1, h1]

private theorem applyLin_linear_sub (cols : Array Nat) (x y : Nat) :
    applyLinF33 cols (subF33 x y) = subF33 (applyLinF33 cols x) (applyLinF33 cols y) := by
  have hxy := subF33_coords x y
  have hx := base3_coords
    ((x % 3 * (cols.getD 0 1 % 3) + (x / 3) % 3 * (cols.getD 1 3 % 3) + (x / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 3) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 9) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hy := base3_coords
    ((y % 3 * (cols.getD 0 1 % 3) + (y / 3) % 3 * (cols.getD 1 3 % 3) + (y / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 3) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 9) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have h1 : ∀ (x0 x1 x2 y0 y1 y2 b0 b1 b2 : Nat),
      x0 < 3 → x1 < 3 → x2 < 3 → y0 < 3 → y1 < 3 → y2 < 3 → b0 < 3 → b1 < 3 → b2 < 3 →
      ((x0 + 3 - y0) % 3 * b0 + (x1 + 3 - y1) % 3 * b1 + (x2 + 3 - y2) % 3 * b2) % 3 =
      ((x0 * b0 + x1 * b1 + x2 * b2) % 3 + 3 - (y0 * b0 + y1 * b1 + y2 * b2) % 3) % 3 := by
    intro x0 x1 x2 y0 y1 y2 b0 b1 b2 hx0 hx1 hx2 hy0 hy1 hy2 hb0 hb1 hb2
    have hm : ∀ (a b c : Nat), a < 3 → b < 3 → c < 3 → ((a + 3 - b) % 3 * c + b * c) % 3 = (a * c) % 3 := by
      intro a b c ha hb hc
      have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have := h.1.1.1.1.1.1.2
      rw [Nat.mul_comm c ((a + 3 - b) % 3), Nat.mul_comm c b, Nat.mul_comm c a] at this; exact this
    have m0 := hm x0 y0 b0 hx0 hy0 hb0
    have m1 := hm x1 y1 b1 hx1 hy1 hb1
    have m2 := hm x2 y2 b2 hx2 hy2 hb2
    have hsum : (((x0 + 3 - y0) % 3 * b0 + (x1 + 3 - y1) % 3 * b1 + (x2 + 3 - y2) % 3 * b2) +
        (y0 * b0 + y1 * b1 + y2 * b2)) % 3 = (x0 * b0 + x1 * b1 + x2 * b2) % 3 := by
      have hr : ((x0 + 3 - y0) % 3 * b0 + (x1 + 3 - y1) % 3 * b1 + (x2 + 3 - y2) % 3 * b2) +
          (y0 * b0 + y1 * b1 + y2 * b2) =
          ((x0 + 3 - y0) % 3 * b0 + y0 * b0) + ((x1 + 3 - y1) % 3 * b1 + y1 * b1) +
          ((x2 + 3 - y2) % 3 * b2 + y2 * b2) := by
        clear hxy hx hy m0 m1 m2; omega
      rw [hr, add3_mod3, m0, m1, m2, ← add3_mod3]
    exact sub_mod3_of_add_eq _ _ _ hsum
  conv => lhs; unfold applyLinF33; dsimp only []
  rw [hxy.1, hxy.2.1, hxy.2.2]
  conv => rhs; unfold subF33; dsimp only []; unfold applyLinF33; dsimp only []
  rw [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  rw [h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]

private theorem applyLin_lt27 (cols : Array Nat) (x : Nat) : applyLinF33 cols x < 27 := by
  unfold applyLinF33; dsimp only []
  have hlt : ∀ c0 c1 c2 : Nat, c0 < 3 → c1 < 3 → c2 < 3 → c0 + 3 * c1 + 9 * c2 < 27 := by
    intro c0 c1 c2 h0 h1 h2; omega
  exact hlt _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)

private theorem applyLin_third (cols : Array Nat) (x y : Nat) (hx : x < 27) (hy : y < 27) :
    f3Third 3 (applyLinF33 cols x) (applyLinF33 cols y) = applyLinF33 cols (f3Third 3 x y) := by
  have hlt1 : applyLinF33 cols x < 27 := applyLin_lt27 cols x
  have hlt2 : applyLinF33 cols y < 27 := applyLin_lt27 cols y
  rw [f3Third_formula _ _ hlt1 hlt2, f3Third_formula x y hx hy]
  have hx' := base3_coords
    ((x % 3 * (cols.getD 0 1 % 3) + (x / 3) % 3 * (cols.getD 1 3 % 3) + (x / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 3) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((x % 3 * ((cols.getD 0 1 / 9) % 3) + (x / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (x / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hy' := base3_coords
    ((y % 3 * (cols.getD 0 1 % 3) + (y / 3) % 3 * (cols.getD 1 3 % 3) + (y / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 3) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
    ((y % 3 * ((cols.getD 0 1 / 9) % 3) + (y / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (y / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have ht' := base3_coords ((6 - x % 3 - y % 3) % 3) ((6 - (x / 3) % 3 - (y / 3) % 3) % 3)
    ((6 - (x / 9) % 3 - (y / 9) % 3) % 3) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have h1 : ∀ (x0 x1 x2 y0 y1 y2 b0 b1 b2 : Nat),
      x0 < 3 → x1 < 3 → x2 < 3 → y0 < 3 → y1 < 3 → y2 < 3 → b0 < 3 → b1 < 3 → b2 < 3 →
      (6 - (x0 * b0 + x1 * b1 + x2 * b2) % 3 - (y0 * b0 + y1 * b1 + y2 * b2) % 3) % 3 =
      ((6 - x0 - y0) % 3 * b0 + (6 - x1 - y1) % 3 * b1 + (6 - x2 - y2) % 3 * b2) % 3 := by
    intro x0 x1 x2 y0 y1 y2 b0 b1 b2 hx0 hx1 hx2 hy0 hy1 hy2 hb0 hb1 hb2
    have hm : ∀ (a b c : Nat), a < 3 → b < 3 → c < 3 → ((6 - a - b) % 3 * c + a * c + b * c) % 3 = 0 := by
      intro a b c ha hb hc
      have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) c hc
      simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.1.2
    have m0 := hm x0 y0 b0 hx0 hy0 hb0
    have m1 := hm x1 y1 b1 hx1 hy1 hb1
    have m2 := hm x2 y2 b2 hx2 hy2 hb2
    have hsum : (((6 - x0 - y0) % 3 * b0 + (6 - x1 - y1) % 3 * b1 + (6 - x2 - y2) % 3 * b2) +
        (x0 * b0 + x1 * b1 + x2 * b2) + (y0 * b0 + y1 * b1 + y2 * b2)) % 3 = 0 := by
      have hr : ((6 - x0 - y0) % 3 * b0 + (6 - x1 - y1) % 3 * b1 + (6 - x2 - y2) % 3 * b2) +
          (x0 * b0 + x1 * b1 + x2 * b2) + (y0 * b0 + y1 * b1 + y2 * b2) =
          ((6 - x0 - y0) % 3 * b0 + x0 * b0 + y0 * b0) +
          ((6 - x1 - y1) % 3 * b1 + x1 * b1 + y1 * b1) +
          ((6 - x2 - y2) % 3 * b2 + x2 * b2 + y2 * b2) := by
        clear hx' hy' ht' m0 m1 m2; omega
      rw [hr, add3_mod3, m0, m1, m2]
    exact third_mod3_of_add_zero _ _ _ hsum
  unfold applyLinF33; dsimp only []
  rw [hx'.1, hx'.2.1, hx'.2.2, hy'.1, hy'.2.1, hy'.2.2, ht'.1, ht'.2.1, ht'.2.2]
  rw [h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
      h1 _ _ _ _ _ _ _ _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]

-- Multiplicativity of 3x3 determinant mod 3: det(M * V) = det(M) * det(V) (mod 3)!
private theorem det3_applyLin_eq (a' : Nat) (ha' : a' < 26) (x0 x1 x2 x3 : Nat) :
    det3Mod3 (sl33Map a' x0) (sl33Map a' x1) (sl33Map a' x2) (sl33Map a' x3) = det3Mod3 x0 x1 x2 x3 := by
  have hchk := (all_range_iff 26 _).mp sl33_basic_check a' ha'
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hdet1 : det3Mod3 0 ((sl33Cols.getD a' #[1, 3, 9]).getD 0 1)
      ((sl33Cols.getD a' #[1, 3, 9]).getD 1 3) ((sl33Cols.getD a' #[1, 3, 9]).getD 2 9) = 1 := hchk.1.1.1
  unfold sl33Map det3Mod3
  rw [← applyLin_linear_sub, ← applyLin_linear_sub, ← applyLin_linear_sub]
  let cols := sl33Cols.getD a' #[1, 3, 9]
  have hdetM : let b0 := cols.getD 0 1; let b1 := cols.getD 1 3; let b2 := cols.getD 2 9
      let m00 := ((b0 % 3 : Nat) : Int); let m10 := (((b0 / 3) % 3 : Nat) : Int); let m20 := (((b0 / 9) % 3 : Nat) : Int)
      let m01 := ((b1 % 3 : Nat) : Int); let m11 := (((b1 / 3) % 3 : Nat) : Int); let m21 := (((b1 / 9) % 3 : Nat) : Int)
      let m02 := ((b2 % 3 : Nat) : Int); let m12 := (((b2 / 3) % 3 : Nat) : Int); let m22 := (((b2 / 9) % 3 : Nat) : Int)
      (m00 * (m11 * m22 - m21 * m12) - m10 * (m01 * m22 - m21 * m02) + m20 * (m01 * m12 - m11 * m02)) % 3 = 1 := by
    unfold det3Mod3 subF33 at hdet1
    dsimp only [cols] at hdet1 ⊢
    generalize cols.getD 0 1 = b0 at hdet1 ⊢
    generalize cols.getD 1 3 = b1 at hdet1 ⊢
    generalize cols.getD 2 9 = b2 at hdet1 ⊢
    have hs : ∀ b : Nat, ((b % 3 + 3 - 0) % 3 + 3 * (((b / 3) % 3 + 3 - 0) % 3) + 9 * (((b / 9) % 3 + 3 - 0) % 3)) % 3 = b % 3 ∧
        (((b % 3 + 3 - 0) % 3 + 3 * (((b / 3) % 3 + 3 - 0) % 3) + 9 * (((b / 9) % 3 + 3 - 0) % 3)) / 3) % 3 = (b / 3) % 3 ∧
        (((b % 3 + 3 - 0) % 3 + 3 * (((b / 3) % 3 + 3 - 0) % 3) + 9 * (((b / 9) % 3 + 3 - 0) % 3)) / 9) % 3 = (b / 9) % 3 := by
      intro b
      have hm : ∀ k : Nat, (k % 3 + 3 - 0) % 3 = k % 3 := fun k => by omega
      rw [hm b, hm (b / 3), hm (b / 9)]
      exact base3_coords (b % 3) ((b / 3) % 3) ((b / 9) % 3)
        (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)
    have s0 := hs b0; have s1 := hs b1; have s2 := hs b2
    simp only [Nat.zero_mod, Nat.zero_div] at hdet1
    rw [s0.1, s0.2.1, s0.2.2, s1.1, s1.2.1, s1.2.2, s2.1, s2.2.1, s2.2.2] at hdet1
    generalize (((b0 % 3 : Nat) : Int) * ((((b1 / 3) % 3 : Nat) : Int) * (((b2 / 9) % 3 : Nat) : Int) -
        (((b1 / 9) % 3 : Nat) : Int) * (((b2 / 3) % 3 : Nat) : Int)) -
        (((b0 / 3) % 3 : Nat) : Int) * (((b1 % 3 : Nat) : Int) * (((b2 / 9) % 3 : Nat) : Int) -
        (((b1 / 9) % 3 : Nat) : Int) * ((b2 % 3 : Nat) : Int)) +
        (((b0 / 9) % 3 : Nat) : Int) * (((b1 % 3 : Nat) : Int) * (((b2 / 3) % 3 : Nat) : Int) -
        (((b1 / 3) % 3 : Nat) : Int) * ((b2 % 3 : Nat) : Int))) = D at hdet1 ⊢
    clear s0 s1 s2 hs hchk; omega
  -- Pure polynomial identity: det(M * V) = det(M) * det(V) over Z via trilinearity + alternation (0.02s!)
  have hmul_det : ∀ (m00 m01 m02 m10 m11 m12 m20 m21 m22 a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int),
      let detI (u0 u1 u2 v0 v1 v2 w0 w1 w2 : Int) : Int :=
        u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)
      detI (m00 * a0 + m01 * a1 + m02 * a2) (m10 * a0 + m11 * a1 + m12 * a2) (m20 * a0 + m21 * a1 + m22 * a2)
           (m00 * b0 + m01 * b1 + m02 * b2) (m10 * b0 + m11 * b1 + m12 * b2) (m20 * b0 + m21 * b1 + m22 * b2)
           (m00 * c0 + m01 * c1 + m02 * c2) (m10 * c0 + m11 * c1 + m12 * c2) (m20 * c0 + m21 * c1 + m22 * c2) =
      detI m00 m10 m20 m01 m11 m21 m02 m12 m22 * detI a0 a1 a2 b0 b1 b2 c0 c1 c2 := by
    intro m00 m01 m02 m10 m11 m12 m20 m21 m22 a0 a1 a2 b0 b1 b2 c0 c1 c2
    let detI (u0 u1 u2 v0 v1 v2 w0 w1 w2 : Int) : Int :=
      u0 * (v1 * w2 - v2 * w1) - u1 * (v0 * w2 - v2 * w0) + u2 * (v0 * w1 - v1 * w0)
    have hlin1 : ∀ (s0 s1 s2 u0 u1 u2 x0 x1 x2 y0 y1 y2 z0 z1 z2 v0 v1 v2 w0 w1 w2 : Int),
        detI (s0*x0 + s1*y0 + s2*z0) (s0*x1 + s1*y1 + s2*z1) (s0*x2 + s1*y2 + s2*z2) v0 v1 v2 w0 w1 w2 =
        s0 * detI x0 x1 x2 v0 v1 v2 w0 w1 w2 + s1 * detI y0 y1 y2 v0 v1 v2 w0 w1 w2 + s2 * detI z0 z1 z2 v0 v1 v2 w0 w1 w2 := by
      intro s0 s1 s2 _ _ _ x0 x1 x2 y0 y1 y2 z0 z1 z2 v0 v1 v2 w0 w1 w2
      dsimp only [detI]
      generalize v1 * w2 - v2 * w1 = d0; generalize v0 * w2 - v2 * w0 = d1; generalize v0 * w1 - v1 * w0 = d2
      grind
    have hlin2 : ∀ (s0 s1 s2 x0 x1 x2 y0 y1 y2 z0 z1 z2 u0 u1 u2 w0 w1 w2 : Int),
        detI u0 u1 u2 (s0*x0 + s1*y0 + s2*z0) (s0*x1 + s1*y1 + s2*z1) (s0*x2 + s1*y2 + s2*z2) w0 w1 w2 =
        s0 * detI u0 u1 u2 x0 x1 x2 w0 w1 w2 + s1 * detI u0 u1 u2 y0 y1 y2 w0 w1 w2 + s2 * detI u0 u1 u2 z0 z1 z2 w0 w1 w2 := by
      intro s0 s1 s2 x0 x1 x2 y0 y1 y2 z0 z1 z2 u0 u1 u2 w0 w1 w2
      dsimp only [detI]
      have h : ∀ p0 p1 p2, u0 * (p1 * w2 - p2 * w1) - u1 * (p0 * w2 - p2 * w0) + u2 * (p0 * w1 - p1 * w0) =
          p0 * (u2 * w1 - u1 * w2) + p1 * (u0 * w2 - u2 * w0) + p2 * (u1 * w0 - u0 * w1) := fun p0 p1 p2 => by grind
      rw [h, h x0 x1 x2, h y0 y1 y2, h z0 z1 z2]
      generalize u2 * w1 - u1 * w2 = d0; generalize u0 * w2 - u2 * w0 = d1; generalize u1 * w0 - u0 * w1 = d2
      grind
    have hlin3 : ∀ (s0 s1 s2 x0 x1 x2 y0 y1 y2 z0 z1 z2 u0 u1 u2 v0 v1 v2 : Int),
        detI u0 u1 u2 v0 v1 v2 (s0*x0 + s1*y0 + s2*z0) (s0*x1 + s1*y1 + s2*z1) (s0*x2 + s1*y2 + s2*z2) =
        s0 * detI u0 u1 u2 v0 v1 v2 x0 x1 x2 + s1 * detI u0 u1 u2 v0 v1 v2 y0 y1 y2 + s2 * detI u0 u1 u2 v0 v1 v2 z0 z1 z2 := by
      intro s0 s1 s2 x0 x1 x2 y0 y1 y2 z0 z1 z2 u0 u1 u2 v0 v1 v2
      dsimp only [detI]
      have h : ∀ p0 p1 p2, u0 * (v1 * p2 - v2 * p1) - u1 * (v0 * p2 - v2 * p0) + u2 * (v0 * p1 - v1 * p0) =
          p0 * (u1 * v2 - u2 * v1) + p1 * (u2 * v0 - u0 * v2) + p2 * (u0 * v1 - u1 * v0) := fun p0 p1 p2 => by grind
      rw [h, h x0 x1 x2, h y0 y1 y2, h z0 z1 z2]
      generalize u1 * v2 - u2 * v1 = d0; generalize u2 * v0 - u0 * v2 = d1; generalize u0 * v1 - u1 * v0 = d2
      grind
    have hdiag12 : ∀ x0 x1 x2 w0 w1 w2, detI x0 x1 x2 x0 x1 x2 w0 w1 w2 = 0 := by intro x0 x1 x2 w0 w1 w2; dsimp only [detI]; grind
    have hdiag13 : ∀ x0 x1 x2 v0 v1 v2, detI x0 x1 x2 v0 v1 v2 x0 x1 x2 = 0 := by intro x0 x1 x2 v0 v1 v2; dsimp only [detI]; grind
    have hdiag23 : ∀ u0 u1 u2 x0 x1 x2, detI u0 u1 u2 x0 x1 x2 x0 x1 x2 = 0 := by intro u0 u1 u2 x0 x1 x2; dsimp only [detI]; grind
    have hsw12 : ∀ u0 u1 u2 v0 v1 v2 w0 w1 w2, detI v0 v1 v2 u0 u1 u2 w0 w1 w2 = -detI u0 u1 u2 v0 v1 v2 w0 w1 w2 := by
      intro u0 u1 u2 v0 v1 v2 w0 w1 w2; dsimp only [detI]; grind
    have hsw23 : ∀ u0 u1 u2 v0 v1 v2 w0 w1 w2, detI u0 u1 u2 w0 w1 w2 v0 v1 v2 = -detI u0 u1 u2 v0 v1 v2 w0 w1 w2 := by
      intro u0 u1 u2 v0 v1 v2 w0 w1 w2; dsimp only [detI]; grind
    have hcomm : ∀ (p q : Int), p * q = q * p := Int.mul_comm
    -- Commute m*a to a*m so hlin1/2/3 apply directly!
    have hma : ∀ x y z : Int,
        (m00 * x + m01 * y + m02 * z = x * m00 + y * m01 + z * m02) ∧
        (m10 * x + m11 * y + m12 * z = x * m10 + y * m11 + z * m12) ∧
        (m20 * x + m21 * y + m22 * z = x * m20 + y * m21 + z * m22) := fun x y z =>
      ⟨by rw [hcomm m00, hcomm m01, hcomm m02], by rw [hcomm m10, hcomm m11, hcomm m12], by rw [hcomm m20, hcomm m21, hcomm m22]⟩
    have ha := hma a0 a1 a2; have hb := hma b0 b1 b2; have hc := hma c0 c1 c2
    dsimp only []
    change detI (m00 * a0 + m01 * a1 + m02 * a2) (m10 * a0 + m11 * a1 + m12 * a2) (m20 * a0 + m21 * a1 + m22 * a2)
                (m00 * b0 + m01 * b1 + m02 * b2) (m10 * b0 + m11 * b1 + m12 * b2) (m20 * b0 + m21 * b1 + m22 * b2)
                (m00 * c0 + m01 * c1 + m02 * c2) (m10 * c0 + m11 * c1 + m12 * c2) (m20 * c0 + m21 * c1 + m22 * c2) =
           detI m00 m10 m20 m01 m11 m21 m02 m12 m22 * detI a0 a1 a2 b0 b1 b2 c0 c1 c2
    rw [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, hc.1, hc.2.1, hc.2.2]
    rw [hlin1 a0 a1 a2 0 0 0, hlin2 b0 b1 b2, hlin2 b0 b1 b2, hlin2 b0 b1 b2]
    simp only [hlin3 c0 c1 c2, hdiag12, hdiag13, hdiag23, Int.mul_zero, Int.add_zero, Int.zero_add]
    have e0 : detI m00 m10 m20 m02 m12 m22 m01 m11 m21 = -detI m00 m10 m20 m01 m11 m21 m02 m12 m22 := hsw23 ..
    have e1 : detI m01 m11 m21 m00 m10 m20 m02 m12 m22 = -detI m00 m10 m20 m01 m11 m21 m02 m12 m22 := hsw12 ..
    have e2 : detI m01 m11 m21 m02 m12 m22 m00 m10 m20 = detI m00 m10 m20 m01 m11 m21 m02 m12 m22 := by rw [hsw23, hsw12, Int.neg_neg]
    have e3 : detI m02 m12 m22 m00 m10 m20 m01 m11 m21 = detI m00 m10 m20 m01 m11 m21 m02 m12 m22 := by rw [hsw12, hsw23, Int.neg_neg]
    have e4 : detI m02 m12 m22 m01 m11 m21 m00 m10 m20 = -detI m00 m10 m20 m01 m11 m21 m02 m12 m22 := by rw [hsw12, hsw23, hsw12, Int.neg_neg]
    rw [e0, e1, e2, e3, e4]
    generalize detI m00 m10 m20 m01 m11 m21 m02 m12 m22 = D
    dsimp only [detI]
    grind
  have hcoords : ∀ v : Nat,
      (((applyLinF33 cols v % 3 : Nat) : Int) - ((((cols.getD 0 1 % 3 : Nat) : Int) * ((v % 3 : Nat) : Int) + ((cols.getD 1 3 % 3 : Nat) : Int) * (((v / 3) % 3 : Nat) : Int) + ((cols.getD 2 9 % 3 : Nat) : Int) * (((v / 9) % 3 : Nat) : Int)))) % 3 = 0 ∧
      (((((applyLinF33 cols v / 3) % 3 : Nat) : Int) - (((((cols.getD 0 1 / 3) % 3 : Nat) : Int) * ((v % 3 : Nat) : Int) + (((cols.getD 1 3 / 3) % 3 : Nat) : Int) * (((v / 3) % 3 : Nat) : Int) + (((cols.getD 2 9 / 3) % 3 : Nat) : Int) * (((v / 9) % 3 : Nat) : Int)))) % 3 = 0) ∧
      (((((applyLinF33 cols v / 9) % 3 : Nat) : Int) - (((((cols.getD 0 1 / 9) % 3 : Nat) : Int) * ((v % 3 : Nat) : Int) + (((cols.getD 1 3 / 9) % 3 : Nat) : Int) * (((v / 3) % 3 : Nat) : Int) + (((cols.getD 2 9 / 9) % 3 : Nat) : Int) * (((v / 9) % 3 : Nat) : Int)))) % 3 = 0) := by
    intro v; unfold applyLinF33; dsimp only []
    have hmc : ∀ a0 b0 a1 b1 a2 b2 : Nat,
        ((((a0 * b0 + a1 * b1 + a2 * b2) % 3 : Nat) : Int) -
         ((b0 : Int) * (a0 : Int) + (b1 : Int) * (a1 : Int) + (b2 : Int) * (a2 : Int))) % 3 = 0 := by
      intro a0 b0 a1 b1 a2 b2
      have h0 : ((((a0 * b0 + a1 * b1 + a2 * b2) % 3 : Nat) : Int) - ((a0 * b0 + a1 * b1 + a2 * b2 : Nat) : Int)) % 3 = 0 := by omega
      simp only [Int.natCast_add, Int.natCast_mul] at h0
      rw [Int.mul_comm (a0 : Int) (b0 : Int), Int.mul_comm (a1 : Int) (b1 : Int), Int.mul_comm (a2 : Int) (b2 : Int)] at h0
      exact h0
    have hd := base3_coords
      ((v % 3 * (cols.getD 0 1 % 3) + (v / 3) % 3 * (cols.getD 1 3 % 3) + (v / 9) % 3 * (cols.getD 2 9 % 3)) % 3)
      ((v % 3 * ((cols.getD 0 1 / 3) % 3) + (v / 3) % 3 * ((cols.getD 1 3 / 3) % 3) + (v / 9) % 3 * ((cols.getD 2 9 / 3) % 3)) % 3)
      ((v % 3 * ((cols.getD 0 1 / 9) % 3) + (v / 3) % 3 * ((cols.getD 1 3 / 9) % 3) + (v / 9) % 3 * ((cols.getD 2 9 / 9) % 3)) % 3)
      (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)
    rw [hd.1, hd.2.1, hd.2.2]
    exact ⟨hmc _ _ _ _ _ _, hmc _ _ _ _ _ _, hmc _ _ _ _ _ _⟩
  have hcong : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 → (x * u - y * v) % 3 = 0 := by
    intro x y hxy u v huv
    have h1 : x * u - y * v = (x - y) * u + y * (u - v) := by grind
    rw [h1, Int.add_emod, Int.mul_emod, hxy, Int.mul_emod y, huv]; omega
  have hsubc : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 → ((x - u) - (y - v)) % 3 = 0 := by omega
  have haddc : ∀ (x y : Int), (x - y) % 3 = 0 → ∀ (u v : Int), (u - v) % 3 = 0 → ((x + u) - (y + v)) % 3 = 0 := by omega
  have c1 := hcoords (subF33 x1 x0)
  have c2 := hcoords (subF33 x2 x0)
  have c3 := hcoords (subF33 x3 x0)
  dsimp only []
  have hdet_cong := haddc _ _ (hsubc _ _
    (hcong _ _ c1.1 _ _ (hsubc _ _ (hcong _ _ c2.2.1 _ _ c3.2.2) _ _ (hcong _ _ c2.2.2 _ _ c3.2.1)))
    _ _ (hcong _ _ c1.2.1 _ _ (hsubc _ _ (hcong _ _ c2.1 _ _ c3.2.2) _ _ (hcong _ _ c2.2.2 _ _ c3.1))))
    _ _ (hcong _ _ c1.2.2 _ _ (hsubc _ _ (hcong _ _ c2.1 _ _ c3.2.1) _ _ (hcong _ _ c2.2.1 _ _ c3.1)))
  dsimp only [] at hmul_det hdetM
  rw [hmul_det] at hdet_cong
  generalize (((cols.getD 0 1 % 3 : Nat) : Int) * ((((cols.getD 1 3 / 3) % 3 : Nat) : Int) * (((cols.getD 2 9 / 9) % 3 : Nat) : Int) -
      (((cols.getD 1 3 / 9) % 3 : Nat) : Int) * (((cols.getD 2 9 / 3) % 3 : Nat) : Int)) -
      (((cols.getD 0 1 / 3) % 3 : Nat) : Int) * (((cols.getD 1 3 % 3 : Nat) : Int) * (((cols.getD 2 9 / 9) % 3 : Nat) : Int) -
      (((cols.getD 1 3 / 9) % 3 : Nat) : Int) * ((cols.getD 2 9 % 3 : Nat) : Int)) +
      (((cols.getD 0 1 / 9) % 3 : Nat) : Int) * (((cols.getD 1 3 % 3 : Nat) : Int) * (((cols.getD 2 9 / 3) % 3 : Nat) : Int) -
      (((cols.getD 1 3 / 3) % 3 : Nat) : Int) * ((cols.getD 2 9 % 3 : Nat) : Int))) = detM at hdetM hdet_cong
  generalize ((((subF33 x1 x0 % 3 : Nat) : Int) * ((((subF33 x2 x0 / 3) % 3 : Nat) : Int) * (((subF33 x3 x0 / 9) % 3 : Nat) : Int) -
      (((subF33 x2 x0 / 9) % 3 : Nat) : Int) * (((subF33 x3 x0 / 3) % 3 : Nat) : Int)) -
      (((subF33 x1 x0 / 3) % 3 : Nat) : Int) * (((subF33 x2 x0 % 3 : Nat) : Int) * (((subF33 x3 x0 / 9) % 3 : Nat) : Int) -
      (((subF33 x2 x0 / 9) % 3 : Nat) : Int) * ((subF33 x3 x0 % 3 : Nat) : Int)) +
      (((subF33 x1 x0 / 9) % 3 : Nat) : Int) * (((subF33 x2 x0 % 3 : Nat) : Int) * (((subF33 x3 x0 / 3) % 3 : Nat) : Int) -
      (((subF33 x2 x0 / 3) % 3 : Nat) : Int) * ((subF33 x3 x0 % 3 : Nat) : Int)))) = detV at hdet_cong ⊢
  generalize (((applyLinF33 cols (subF33 x1 x0) % 3 : Nat) : Int) * ((((applyLinF33 cols (subF33 x2 x0) / 3) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x3 x0) / 9) % 3 : Nat) : Int) -
      (((applyLinF33 cols (subF33 x2 x0) / 9) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x3 x0) / 3) % 3 : Nat) : Int)) -
      (((applyLinF33 cols (subF33 x1 x0) / 3) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x2 x0) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x3 x0) / 9) % 3 : Nat) : Int) -
      (((applyLinF33 cols (subF33 x2 x0) / 9) % 3 : Nat) : Int) * ((applyLinF33 cols (subF33 x3 x0) % 3 : Nat) : Int)) +
      (((applyLinF33 cols (subF33 x1 x0) / 9) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x2 x0) % 3 : Nat) : Int) * (((applyLinF33 cols (subF33 x3 x0) / 3) % 3 : Nat) : Int) -
      (((applyLinF33 cols (subF33 x2 x0) / 3) % 3 : Nat) : Int) * ((applyLinF33 cols (subF33 x3 x0) % 3 : Nat) : Int))) = detL at hdet_cong ⊢
  have hdm1 : (detM * detV - detV) % 3 = 0 := by
    have h : detM * detV - detV = (detM - 1) * detV := by grind
    clear c1 c2 c3 hcoords hchk hdet1
    have h0 : (detM - 1) % 3 = 0 := by omega
    rw [h, Int.mul_emod, h0, Int.zero_mul]; decide
  have hmod : detL % 3 = detV % 3 := by
    clear c1 c2 c3 hcoords hchk hdet1
    omega
  rw [hmod]

private theorem sl33Map_injective (a' : Nat) (ha' : a' < 26) (x y : Nat) (hx : x < 27) (hy : y < 27)
    (h : sl33Map a' x = sl33Map a' y) : x = y := by
  have hchk := (all_range_iff 26 _).mp sl33_basic_check a' ha'
  simp only [Bool.and_eq_true] at hchk
  have hx1 := (all_range_iff 27 _).mp hchk.1.2 x hx
  have hy1 := (all_range_iff 27 _).mp hchk.1.2 y hy
  simp only [Bool.and_eq_true, beq_iff_eq] at hx1 hy1
  rw [← hx1.1.1.2, ← hy1.1.1.2, h]

private theorem muL2F33_map_sl33 (a' : Nat) (ha' : a' < 26) (S : List Nat) (hS : ∀ x ∈ S, x < 27) :
    muL2F33 (S.map (sl33Map a')) = muL2F33 S := by
  have hmem : ∀ (T : List Nat), (∀ x ∈ T, x < 27) → ∀ z, z < 27 → (sl33Map a' z ∈ T.map (sl33Map a') ↔ z ∈ T) := by
    intro T hT z hz
    constructor
    · intro hm; rcases List.mem_map.mp hm with ⟨x, hx, heq⟩
      rw [← sl33Map_injective a' ha' x z (hT x hx) hz heq]; exact hx
    · intro hm; exact List.mem_map.mpr ⟨z, hm, rfl⟩
  have hdedup : ∀ (T : List Nat), (∀ x ∈ T, x < 27) → dedupNat (T.map (sl33Map a')) = (dedupNat T).map (sl33Map a') := by
    intro T hT; induction T with
    | nil => rfl
    | cons x xs ih =>
      have hx : x < 27 := hT x (List.mem_cons_self ..)
      have hxs : ∀ z ∈ xs, z < 27 := fun z hz => hT z (List.mem_cons_of_mem x hz)
      simp only [List.map_cons, dedupNat]
      have hc : (xs.map (sl33Map a')).contains (sl33Map a' x) = xs.contains x := by
        apply Bool.eq_iff_iff.mpr; simp only [List.contains_iff_mem]; exact hmem xs hxs x hx
      rw [hc]; cases xs.contains x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]; rw [ih hxs]
      · simp only [↓reduceIte]; exact ih hxs
  have hline : ∀ (T : List Nat), (∀ x ∈ T, x < 27) → HasAffineLine 3 (T.map (sl33Map a')) = HasAffineLine 3 T := by
    intro T hT; unfold HasAffineLine; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem]
    constructor
    · rintro ⟨x', hx', y', hy', hne, hth⟩
      rcases List.mem_map.mp hx' with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp hy' with ⟨y, hy, rfl⟩
      have hne' : x ≠ y := fun h => hne (by rw [h])
      have hth_eq : f3Third 3 (sl33Map a' x) (sl33Map a' y) = sl33Map a' (f3Third 3 x y) :=
        applyLin_third _ x y (hT x hx) (hT y hy)
      rw [hth_eq, hmem T hT _ (f3Third_lt27 x y (hT x hx) (hT y hy))] at hth
      exact ⟨x, hx, y, hy, hne', hth⟩
    · rintro ⟨x, hx, y, hy, hne, hth⟩
      refine ⟨sl33Map a' x, List.mem_map.mpr ⟨x, hx, rfl⟩, sl33Map a' y, List.mem_map.mpr ⟨y, hy, rfl⟩, ?_, ?_⟩
      · intro heq; exact hne (sl33Map_injective a' ha' x y (hT x hx) (hT y hy) heq)
      · have hth_eq : f3Third 3 (sl33Map a' x) (sl33Map a' y) = sl33Map a' (f3Third 3 x y) :=
          applyLin_third _ x y (hT x hx) (hT y hy)
        rw [hth_eq]
        exact (hmem T hT _ (f3Third_lt27 x y (hT x hx) (hT y hy))).mpr hth
  unfold muL2F33; dsimp only []
  rw [hdedup S hS, hline (dedupNat S) (dedupNat_lt S hS)]
  cases HasAffineLine 3 (dedupNat S)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases dedupNat S with
    | nil => rfl
    | cons x0 l1 => cases l1 with
      | nil => rfl
      | cons x1 l2 => cases l2 with
        | nil => rfl
        | cons x2 l3 => cases l3 with
          | nil => rfl
          | cons x3 l4 => cases l4 with
            | nil => simp only [List.map_cons, List.map_nil, det3_applyLin_eq a' ha' x0 x1 x2 x3]
            | cons _ _ => rfl
  · simp only [↓reduceIte]

private theorem muDiff_sl33_eq (a' t1 t2 u' : Nat) (ha' : a' < 26) (ht1 : t1 < 14) (ht2 : t2 < 14) (hu' : u' < 27) :
    muDiffF33 t1 t2 (sl33Map a' u') = muDiffF33 (rowInvA a' t1) (rowInvA a' t2) u' := by
  have hchk := (all_range_iff 26 _).mp sl33_basic_check a' ha'
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have h00 : sl33Map a' 0 = 0 := hchk.1.1.2
  have hrow_map : ∀ t m, t < 14 → m < 27 →
      ∀ x, x ∈ rowSubF33 t (sl33Map a' m) ↔ x ∈ (rowSubF33 (rowInvA a' t) m).map (sl33Map a') := by
    intro t m ht hm x
    by_cases ht0 : t = 0
    · subst ht0; simp [rowInvA, rowSubF33]
    · have hdlt : t - 1 < 13 := by omega
      have hdchk := (all_range_iff 13 _).mp hchk.2 (t - 1) hdlt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hdchk
      rcases hdchk with ⟨⟨hdilt, himg⟩, _⟩
      have hri_nz : rowInvA a' t ≠ 0 := by unfold rowInvA; simp [ht0]
      have hri_sub : rowInvA a' t - 1 = (sl33DirInv.getD a' #[]).getD (t - 1) 0 := by unfold rowInvA; simp [ht0]
      have hsub_m : sl33Map a' (subF33 m (dirs13F33.getD (rowInvA a' t - 1) 1)) =
          subF33 (sl33Map a' m) (sl33Map a' (dirs13F33.getD (rowInvA a' t - 1) 1)) := applyLin_linear_sub _ _ _
      have hadd_m : sl33Map a' (addF33 m (dirs13F33.getD (rowInvA a' t - 1) 1)) =
          addF33 (sl33Map a' m) (sl33Map a' (dirs13F33.getD (rowInvA a' t - 1) 1)) := applyLin_linear_add _ _ _
      have hmem2 : ∀ a b : Nat, (x ∈ (if a < b then [a, b] else [b, a])) ↔ (x = a ∨ x = b) := by
        intro a b; split <;> simp [or_comm]
      have hmem2m : ∀ a b : Nat, (x ∈ (if a < b then [a, b] else [b, a]).map (sl33Map a')) ↔
          (x = sl33Map a' a ∨ x = sl33Map a' b) := by
        intro a b; split <;> simp [or_comm]
      unfold rowSubF33
      simp only [ht0, hri_nz, ↓reduceIte]
      rw [hmem2, hmem2m, hsub_m, hadd_m, hri_sub]
      rcases himg with hpos | hneg
      · rw [hpos]
      · rw [hneg]
        have hlt_m : sl33Map a' m < 27 := by
          have := (all_range_iff 27 _).mp hchk.1.2 m hm; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1
        have hlt_d : dirs13F33.getD (t - 1) 1 < 27 := by
          have h : (List.range 13).all (fun d => dirs13F33.getD d 1 < 27) = true := by decide
          have := (all_range_iff 13 _).mp h (t - 1) hdlt; simpa using this
        have hswap1 : subF33 (sl33Map a' m) (negF33 (dirs13F33.getD (t - 1) 1)) = addF33 (sl33Map a' m) (dirs13F33.getD (t - 1) 1) := by
          have hn := negF33_coords (dirs13F33.getD (t - 1) 1)
          unfold subF33 addF33; dsimp only []
          rw [hn.1, hn.2.1, hn.2.2]
          have hc : ∀ a b : Nat, a < 3 → b < 3 → (a + 3 - (3 - b) % 3) % 3 = (a + b) % 3 := by
            intro a b ha hb
            have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) 0 pos3
            simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.1.2
          rw [hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
              hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
              hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]
        have hswap2 : addF33 (sl33Map a' m) (negF33 (dirs13F33.getD (t - 1) 1)) = subF33 (sl33Map a' m) (dirs13F33.getD (t - 1) 1) := by
          have hn := negF33_coords (dirs13F33.getD (t - 1) 1)
          unfold subF33 addF33; dsimp only []
          rw [hn.1, hn.2.1, hn.2.2]
          have hc : ∀ a b : Nat, a < 3 → b < 3 → (a + (3 - b) % 3) % 3 = (a + 3 - b) % 3 := by
            intro a b ha hb
            have h := (all_range_iff 3 _).mp ((all_range_iff 3 _).mp ((all_range_iff 3 _).mp mod3_3var_check a ha) b hb) 0 pos3
            simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h.1.1.1.2
          rw [hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
              hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3),
              hc _ _ (Nat.mod_lt _ pos3) (Nat.mod_lt _ pos3)]
        rw [hswap1, hswap2]; exact or_comm
  have hri1 : rowInvA a' t1 < 14 := by
    unfold rowInvA; by_cases h : t1 = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hdchk := (all_range_iff 13 _).mp hchk.2 (t1 - 1) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdchk; have := hdchk.1.1; omega
  have hri2 : rowInvA a' t2 < 14 := by
    unfold rowInvA; by_cases h : t2 = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hdchk := (all_range_iff 13 _).mp hchk.2 (t2 - 1) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdchk; have := hdchk.1.1; omega
  have hu_lt : sl33Map a' u' < 27 := by
    have := (all_range_iff 27 _).mp hchk.1.2 u' hu'; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1.1.1
  unfold muDiffF33
  have hset : ∀ x, x ∈ rowSubF33 t1 (sl33Map a' u') ++ rowSubF33 t2 0 ↔
      x ∈ (rowSubF33 (rowInvA a' t1) u' ++ rowSubF33 (rowInvA a' t2) 0).map (sl33Map a') := by
    intro x
    rw [List.map_append, List.mem_append, List.mem_append]
    have h1 := hrow_map t1 u' ht1 hu' x
    have h2 : x ∈ rowSubF33 t2 0 ↔ x ∈ (rowSubF33 (rowInvA a' t2) 0).map (sl33Map a') := by
      conv => lhs; rw [← h00]
      exact hrow_map t2 0 ht2 (by omega) x
    exact ⟨fun h => h.elim (Or.inl ∘ h1.mp) (Or.inr ∘ h2.mp),
           fun h => h.elim (Or.inl ∘ h1.mpr) (Or.inr ∘ h2.mpr)⟩
  have hlt1 : ∀ x ∈ rowSubF33 t1 (sl33Map a' u') ++ rowSubF33 t2 0, x < 27 := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact rowSub_lt t1 _ ht1 hu_lt x h
    · exact rowSub_lt t2 0 ht2 (by omega) x h
  have hlt2 : ∀ x ∈ rowSubF33 (rowInvA a' t1) u' ++ rowSubF33 (rowInvA a' t2) 0, x < 27 := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact rowSub_lt _ u' hri1 hu' x h
    · exact rowSub_lt _ 0 hri2 (by omega) x h
  rw [muL2F33_of_set_eq _ _ hset hlt1, muL2F33_map_sl33 a' ha' _ hlt2]

-- Re-index any sum over Fin 27 via the SL(3,3) bijection sl33Map a' / sl33Inv a'!
private theorem sumFin27_sl33 (a' : Nat) (ha' : a' < 26) (g : Nat → Int) :
    sumFin 27 g = sumFin 27 (fun u' => g (sl33Map a' u')) := by
  have hchk := (all_range_iff 26 _).mp sl33_basic_check a' ha'
  simp only [Bool.and_eq_true] at hchk
  have hall := (all_range_iff 27 _).mp hchk.1.2
  have hL : sumFin 27 g = sumFin 27 (fun u => sumFin 27 (fun u' => if u' = sl33Inv a' u then g (sl33Map a' u') else 0)) := by
    apply sumFin_congr; intro u hu
    have hu1 := hall u hu; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu1
    have h1 : ∀ u', u' < 27 → (if u' = sl33Inv a' u then g (sl33Map a' u') else 0) =
        (if u' = sl33Inv a' u then g u else 0) := by
      intro u' _; by_cases h : u' = sl33Inv a' u
      · subst h; simp [hu1.1.2]
      · simp [h]
    rw [sumFin_congr 27 _ _ h1, sumFin_pick 27 _ hu1.1.1.1.2 (g u)]
  have hR : sumFin 27 (fun u' => g (sl33Map a' u')) =
      sumFin 27 (fun u' => sumFin 27 (fun u => if u' = sl33Inv a' u then g (sl33Map a' u') else 0)) := by
    apply sumFin_congr; intro u' hu'
    have hu1 := hall u' hu'; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu1
    have h1 : ∀ u, u < 27 → (if u' = sl33Inv a' u then g (sl33Map a' u') else 0) =
        (if u = sl33Map a' u' then g (sl33Map a' u') else 0) := by
      intro u hu
      have hu2 := hall u hu; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu2
      have hiff : u' = sl33Inv a' u ↔ u = sl33Map a' u' := by
        constructor
        · intro h; rw [h, hu2.1.2]
        · intro h; rw [h, hu1.1.1.2]
      by_cases h : u = sl33Map a' u'
      · have h' : u' = sl33Inv a' u := hiff.mpr h
        rw [ite_eq_left_of_eq_true _ _ (eq_true h'), ite_eq_left_of_eq_true _ _ (eq_true h)]
      · have h' : u' ≠ sl33Inv a' u := fun he => h (hiff.mp he)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    rw [sumFin_congr 27 _ _ h1, sumFin_pick 27 _ hu1.1.1.1.1 _]
  rw [hL, sumFin_swap 27 27, ← hR]

-- 14 tiny O(1) row checks (ONLY at a = 1, 378 cells per row => < 0.1s each in ALL 6 kernels!)
def expM0Entry (t1 t2 : Nat) : Int :=
  if t1 = 0 && t2 = 0 then M0_11
  else if t1 = 0 || t2 = 0 then M0_12
  else if t1 = t2 then M0_22 else M0_23

def isPerp1 (d : Nat) : Bool := dotF33 1 (dirs13F33.getD d 1) == 0

def expMa1Entry (t1 t2 : Nat) : Int :=
  if t1 = 0 && t2 = 0 then Ma_00
  else if t1 = 0 then (if isPerp1 (t2 - 1) then Ma_0p else Ma_0q)
  else if t2 = 0 then (if isPerp1 (t1 - 1) then Ma_0p else Ma_0q)
  else
    let p1 := isPerp1 (t1 - 1); let p2 := isPerp1 (t2 - 1)
    if p1 && p2 then (if t1 = t2 then Ma_pp else Ma_po)
    else if !p1 && !p2 then (if t1 = t2 then Ma_qq else Ma_qo)
    else Ma_pq

def checkRowM0Ma1 (t1 : Nat) : Bool :=
  (List.range 14).all fun t2 =>
    let row := (List.range 27).map (fun u => muDiffF33 t1 t2 u)
    let okEven := (List.range 27).all (fun u => row.getD (negF33 u) 0 == row.getD u 0)
    let s0 := row.sum
    let s1 := ((List.range 27).map (fun u => c2F3 (dotF33 1 u) * row.getD u 0)).sum
    okEven && (s0 == expM0Entry t1 t2) && (s1 == expMa1Entry t1 t2)

private theorem checkRowM0Ma1_0 : checkRowM0Ma1 0 = true := by decide
private theorem checkRowM0Ma1_1 : checkRowM0Ma1 1 = true := by decide
private theorem checkRowM0Ma1_2 : checkRowM0Ma1 2 = true := by decide
private theorem checkRowM0Ma1_3 : checkRowM0Ma1 3 = true := by decide
private theorem checkRowM0Ma1_4 : checkRowM0Ma1 4 = true := by decide
private theorem checkRowM0Ma1_5 : checkRowM0Ma1 5 = true := by decide
private theorem checkRowM0Ma1_6 : checkRowM0Ma1 6 = true := by decide
private theorem checkRowM0Ma1_7 : checkRowM0Ma1 7 = true := by decide
private theorem checkRowM0Ma1_8 : checkRowM0Ma1 8 = true := by decide
private theorem checkRowM0Ma1_9 : checkRowM0Ma1 9 = true := by decide
private theorem checkRowM0Ma1_10 : checkRowM0Ma1 10 = true := by decide
private theorem checkRowM0Ma1_11 : checkRowM0Ma1 11 = true := by decide
private theorem checkRowM0Ma1_12 : checkRowM0Ma1 12 = true := by decide
private theorem checkRowM0Ma1_13 : checkRowM0Ma1 13 = true := by decide

private theorem checkRowM0Ma1_all (t1 : Nat) (ht1 : t1 < 14) : checkRowM0Ma1 t1 = true := by
  match t1 with
  | 0 => exact checkRowM0Ma1_0 | 1 => exact checkRowM0Ma1_1 | 2 => exact checkRowM0Ma1_2
  | 3 => exact checkRowM0Ma1_3 | 4 => exact checkRowM0Ma1_4 | 5 => exact checkRowM0Ma1_5
  | 6 => exact checkRowM0Ma1_6 | 7 => exact checkRowM0Ma1_7 | 8 => exact checkRowM0Ma1_8
  | 9 => exact checkRowM0Ma1_9 | 10 => exact checkRowM0Ma1_10 | 11 => exact checkRowM0Ma1_11
  | 12 => exact checkRowM0Ma1_12 | 13 => exact checkRowM0Ma1_13 | _ + 14 => omega

private theorem list_map_range_getD (n : Nat) (f : Nat → Int) (k : Nat) (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp only [List.getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some]

private theorem muDiff_props (t1 t2 : Nat) (ht1 : t1 < 14) (ht2 : t2 < 14) :
    (∀ u, u < 27 → muDiffF33 t1 t2 (negF33 u) = muDiffF33 t1 t2 u) ∧
    (sumFin 27 (fun u => muDiffF33 t1 t2 u) = expM0Entry t1 t2) ∧
    (sumFin 27 (fun u => c2F3 (dotF33 1 u) * muDiffF33 t1 t2 u) = expMa1Entry t1 t2) := by
  have h := (all_range_iff 14 _).mp (checkRowM0Ma1_all t1 ht1) t2 ht2
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨heven, hs0⟩, hs1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    have h1 := (all_range_iff 27 _).mp heven u hu
    simp only [beq_iff_eq] at h1
    rw [list_map_range_getD 27 _ (negF33 u) (negF33_lt u hu), list_map_range_getD 27 _ u hu] at h1
    exact h1
  · rw [← sum_range_eq_sumFin]; exact hs0
  · rw [← sum_range_eq_sumFin]
    have heq : ((List.range 27).map (fun u => c2F3 (dotF33 1 u) * muDiffF33 t1 t2 u)).sum =
        ((List.range 27).map (fun u => c2F3 (dotF33 1 u) * ((List.range 27).map (fun u => muDiffF33 t1 t2 u)).getD u 0)).sum := by
      rw [sum_range_eq_sumFin, sum_range_eq_sumFin]
      apply sumFin_congr; intro u hu
      rw [list_map_range_getD 27 _ u hu]
    rw [heq]; exact hs1

private theorem muM0_border_check :
    ((27 * muL2F33 [] == M0_00) &&
     (27 * muL2F33 (rowSubF33 0 0) == M0_01) &&
     ((List.range 13).all (fun d => 27 * muL2F33 (rowSubF33 (d + 1) 0) == M0_02)) &&
     (((List.range 13).filter isPerp1).length == 4)) = true := by decide

-- Sylvester 3-square positivity for any 3x3 symmetric integer matrix with positive leading minors!
private theorem quad3_sylvester_nonneg (a b c d e f x y z : Int)
    (ha : 0 < a) (hm2 : 0 < a * d - b * b)
    (hm3 : 0 < a * (d * f - e * e) - b * (b * f - e * c) + c * (b * e - d * c)) :
    0 ≤ a * (x * x) + 2 * b * (x * y) + 2 * c * (x * z) + d * (y * y) + 2 * e * (y * z) + f * (z * z) := by
  let m2 := a * d - b * b
  let m3 := a * (d * f - e * e) - b * (b * f - e * c) + c * (b * e - d * c)
  let Q := a * (x * x) + 2 * b * (x * y) + 2 * c * (x * z) + d * (y * y) + 2 * e * (y * z) + f * (z * z)
  have h1 : 0 ≤ m2 * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) :=
    Int.mul_nonneg (Int.le_of_lt hm2) (sq_nonneg_int _)
  have h2 : 0 ≤ (m2 * y + (a * e - b * c) * z) * (m2 * y + (a * e - b * c) * z) := sq_nonneg_int _
  have h3 : 0 ≤ a * m3 * (z * z) := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos ha hm3)) (sq_nonneg_int _)
  have hident : (m2 * a) * Q =
      m2 * ((a * x + b * y + c * z) * (a * x + b * y + c * z)) +
      (m2 * y + (a * e - b * c) * z) * (m2 * y + (a * e - b * c) * z) +
      a * m3 * (z * z) := by grind
  exact le_of_pos_mul_nonneg (Int.mul_pos hm2 ha) (by rw [hident]; omega)

-- Cauchy-Schwarz in Int: k * sum_{x in L} x^2 >= (sum_{x in L} x)^2 for any list L of length k!
private theorem cauchy_schwarz_list (L : List Int) :
    (L.length : Int) * (L.map (fun x => x * x)).sum ≥ L.sum * L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one]
    have hdiff : ∀ (xs : List Int),
        (xs.length : Int) * (a * a) + (xs.map (fun x => x * x)).sum - 2 * a * xs.sum ≥ 0 := by
      intro xs
      induction xs with
      | nil => simp
      | cons b bs ihb =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add, Int.natCast_one]
        have hsq : 0 ≤ (a - b) * (a - b) := sq_nonneg_int (a - b)
        grind
    have hd := hdiff t
    grind

private theorem sum_range_sq_ge (n : Nat) (f : Nat → Int) :
    (n : Int) * sumFin n (fun i => f i * f i) ≥ (sumFin n f) * (sumFin n f) := by
  have h := cauchy_schwarz_list ((List.range n).map f)
  rw [List.length_map, List.length_range, List.map_map] at h
  have h1 : ((List.range n).map f).sum = sumFin n f := sum_range_eq_sumFin n f
  have h2 : ((List.range n).map ((fun x => x * x) ∘ f)).sum = sumFin n (fun i => f i * f i) :=
    sum_range_eq_sumFin n (fun i => f i * f i)
  rw [h1, h2] at h; exact h

-- Positivity of the alpha = 0 block M0 (15x15) via c0 >= 0 + Cauchy-Schwarz + Sylvester Q0!
private theorem quadM0_nonneg (v0 v1 : Int) (vp : Nat → Int) :
    0 ≤ M0_00 * (v0 * v0) + 2 * M0_01 * (v0 * v1) +
        2 * M0_02 * (v0 * sumFin 13 vp) + M0_11 * (v1 * v1) +
        2 * M0_12 * (v1 * sumFin 13 vp) +
        sumFin 13 (fun d1 => sumFin 13 (fun d2 => vp d1 * vp d2 * (if d1 = d2 then M0_22 else M0_23))) := by
  let S := sumFin 13 vp
  let S2 := sumFin 13 (fun d => vp d * vp d)
  have hpair : sumFin 13 (fun d1 => sumFin 13 (fun d2 => vp d1 * vp d2 * (if d1 = d2 then M0_22 else M0_23))) =
      c0_L2 * S2 + M0_23 * (S * S) := by
    have hsplit : ∀ d1, d1 < 13 →
        sumFin 13 (fun d2 => vp d1 * vp d2 * (if d1 = d2 then M0_22 else M0_23)) =
        c0_L2 * (vp d1 * vp d1) + M0_23 * (vp d1 * S) := by
      intro d1 hd1
      have h1 : ∀ d2, vp d1 * vp d2 * (if d1 = d2 then M0_22 else M0_23) =
          (if d2 = d1 then c0_L2 * (vp d1 * vp d1) else 0) + M0_23 * (vp d1 * vp d2) := by
        intro d2
        by_cases he : d1 = d2
        · subst he; simp only [↓reduceIte]
          have hc0 : M0_22 = c0_L2 + M0_23 := by decide
          rw [hc0]; grind
        · have he' : d2 ≠ d1 := fun h => he h.symm
          simp only [he, he', ↓reduceIte, Int.zero_add]; grind
      simp only [h1]; rw [sumFin_add, sumFin_pick 13 d1 hd1 _, sumFin_mul_left, sumFin_mul_left]
    rw [sumFin_congr 13 _ _ hsplit, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_right]
  rw [hpair]
  have hcs : 13 * S2 ≥ S * S := sum_range_sq_ge 13 vp
  have hQ0 : 0 ≤ Q0_00 * (v0 * v0) + 2 * Q0_01 * (v0 * v1) + 2 * Q0_02 * (v0 * S) +
                 Q0_11 * (v1 * v1) + 2 * Q0_12 * (v1 * S) + Q0_22 * (S * S) :=
    quad3_sylvester_nonneg Q0_00 Q0_01 Q0_02 Q0_11 Q0_12 Q0_22 v0 v1 S
      (by decide) (by decide) (by decide)
  have hc0pos : 0 ≤ c0_L2 := by decide
  have hc0cs : 0 ≤ c0_L2 * (13 * S2 - S * S) := Int.mul_nonneg hc0pos (by omega)
  have e0 : 13 * M0_00 = Q0_00 := by decide
  have e1 : 13 * (2 * M0_01) = 2 * Q0_01 := by decide
  have e2 : 13 * (2 * M0_02) = 2 * Q0_02 := by decide
  have e3 : 13 * M0_11 = Q0_11 := by decide
  have e4 : 13 * (2 * M0_12) = 2 * Q0_12 := by decide
  have e5 : c0_L2 + 13 * M0_23 = Q0_22 := by decide
  have h13 : 13 * (M0_00 * (v0 * v0) + 2 * M0_01 * (v0 * v1) + 2 * M0_02 * (v0 * S) +
      M0_11 * (v1 * v1) + 2 * M0_12 * (v1 * S) + (c0_L2 * S2 + M0_23 * (S * S))) =
      c0_L2 * (13 * S2 - S * S) +
      (Q0_00 * (v0 * v0) + 2 * Q0_01 * (v0 * v1) + 2 * Q0_02 * (v0 * S) +
       Q0_11 * (v1 * v1) + 2 * Q0_12 * (v1 * S) + Q0_22 * (S * S)) := by grind
  exact le_of_pos_mul_nonneg (by decide : (0 : Int) < 13) (by rw [h13]; omega)
private theorem quadMa_nonneg (isPerp : Nat → Bool)
    (hcnt : ((List.range 13).filter isPerp).length = 4)
    (w0 : Int) (wp : Nat → Int) :
    0 ≤ Ma_00 * (w0 * w0) +
        2 * w0 * sumFin 13 (fun d => wp d * (if isPerp d then Ma_0p else Ma_0q)) +
        sumFin 13 (fun d1 => sumFin 13 (fun d2 => wp d1 * wp d2 *
          (if isPerp d1 && isPerp d2 then (if d1 = d2 then Ma_pp else Ma_po)
           else if !(isPerp d1) && !(isPerp d2) then (if d1 = d2 then Ma_qq else Ma_qo)
           else Ma_pq))) := by
  let Lp := ((List.range 13).filter isPerp).map wp
  let Lq := ((List.range 13).filter (fun d => !(isPerp d))).map wp
  let Sp := sumFin 13 (fun d => if isPerp d then wp d else 0)
  let Sq := sumFin 13 (fun d => if isPerp d then 0 else wp d)
  let S2p := sumFin 13 (fun d => if isPerp d then wp d * wp d else 0)
  let S2q := sumFin 13 (fun d => if isPerp d then 0 else wp d * wp d)
  have hlen_p : Lp.length = 4 := by dsimp only [Lp]; rw [List.length_map]; exact hcnt
  have hlen_q : Lq.length = 9 := by
    dsimp only [Lq]; rw [List.length_map]
    have hpart : ∀ (l : List Nat), (l.filter isPerp).length + (l.filter (fun d => !(isPerp d))).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.filter_cons]; cases isPerp x <;> simp <;> omega
    have hp := hpart (List.range 13); rw [List.length_range, hcnt] at hp; omega
  have hfilt_sum : ∀ (p : Nat → Bool) (f : Nat → Int),
      (((List.range 13).filter p).map f).sum = sumFin 13 (fun d => if p d then f d else 0) := by
    intro p f
    rw [← sum_range_eq_sumFin]
    have hgen : ∀ (l : List Nat), ((l.filter p).map f).sum = (l.map (fun d => if p d then f d else 0)).sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases p x <;> simp [ih]
    exact hgen (List.range 13)
  have hcs_p : 4 * S2p ≥ Sp * Sp := by
    have h := cauchy_schwarz_list Lp
    rw [hlen_p] at h
    have h1 : Lp.sum = Sp := hfilt_sum isPerp wp
    have h2 : (Lp.map (fun x => x * x)).sum = S2p := by
      dsimp only [Lp]; rw [List.map_map]; exact hfilt_sum isPerp (fun d => wp d * wp d)
    rw [h1, h2] at h; exact h
  have hcs_q : 9 * S2q ≥ Sq * Sq := by
    have h := cauchy_schwarz_list Lq
    rw [hlen_q] at h
    have h1 : Lq.sum = Sq := by
      rw [hfilt_sum (fun d => !(isPerp d)) wp]; apply sumFin_congr; intro d _; cases isPerp d <;> rfl
    have h2 : (Lq.map (fun x => x * x)).sum = S2q := by
      dsimp only [Lq]; rw [List.map_map]
      have h3 := hfilt_sum (fun d => !(isPerp d)) (fun d => wp d * wp d)
      have h4 : (fun x => x * x) ∘ wp = fun d => wp d * wp d := rfl
      rw [h4, h3]; apply sumFin_congr; intro d _; cases isPerp d <;> rfl
    rw [h1, h2] at h; exact h
  have hlin : sumFin 13 (fun d => wp d * (if isPerp d then Ma_0p else Ma_0q)) = Ma_0p * Sp + Ma_0q * Sq := by
    have h1 : ∀ d, wp d * (if isPerp d then Ma_0p else Ma_0q) =
        Ma_0p * (if isPerp d then wp d else 0) + Ma_0q * (if isPerp d then 0 else wp d) := by
      intro d; cases isPerp d <;> simp [Int.mul_comm]
    simp only [h1]; rw [sumFin_add, sumFin_mul_left, sumFin_mul_left]
  have hquad : sumFin 13 (fun d1 => sumFin 13 (fun d2 => wp d1 * wp d2 *
      (if isPerp d1 && isPerp d2 then (if d1 = d2 then Ma_pp else Ma_po)
       else if !(isPerp d1) && !(isPerp d2) then (if d1 = d2 then Ma_qq else Ma_qo)
       else Ma_pq))) =
      cp_L2 * S2p + Ma_po * (Sp * Sp) + cq_L2 * S2q + Ma_qo * (Sq * Sq) + 2 * Ma_pq * (Sp * Sq) := by
    have hcp : Ma_pp = cp_L2 + Ma_po := by decide
    have hcq : Ma_qq = cq_L2 + Ma_qo := by decide
    have hrow : ∀ d1, d1 < 13 →
        sumFin 13 (fun d2 => wp d1 * wp d2 *
          (if isPerp d1 && isPerp d2 then (if d1 = d2 then Ma_pp else Ma_po)
           else if !(isPerp d1) && !(isPerp d2) then (if d1 = d2 then Ma_qq else Ma_qo)
           else Ma_pq)) =
        (if isPerp d1 then cp_L2 * (wp d1 * wp d1) + Ma_po * (wp d1 * Sp) + Ma_pq * (wp d1 * Sq)
         else cq_L2 * (wp d1 * wp d1) + Ma_qo * (wp d1 * Sq) + Ma_pq * (wp d1 * Sp)) := by
      intro d1 hd1
      cases hp1 : isPerp d1
      · simp only [Bool.false_and, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
        have h1 : ∀ d2, d2 < 13 →
            wp d1 * wp d2 * (if (!isPerp d2) = true then (if d1 = d2 then Ma_qq else Ma_qo) else Ma_pq) =
            (if d2 = d1 then cq_L2 * (wp d1 * wp d1) else 0) +
            Ma_qo * (wp d1 * (if isPerp d2 then 0 else wp d2)) +
            Ma_pq * (wp d1 * (if isPerp d2 then wp d2 else 0)) := by
          intro d2 _
          cases hp2 : isPerp d2
          · by_cases he : d1 = d2
            · subst he; simp only [↓reduceIte, Bool.false_eq_true]; rw [hcq]; grind
            · have he' : d2 ≠ d1 := fun h => he h.symm
              simp only [he, he', ↓reduceIte, Bool.false_eq_true]; grind
          · have he : d1 ≠ d2 := fun h => by rw [h, hp2] at hp1; cases hp1
            have he' : d2 ≠ d1 := fun h => he h.symm
            simp only [he', ↓reduceIte]; grind
        rw [sumFin_congr 13 _ _ h1, sumFin_add, sumFin_add, sumFin_pick 13 d1 hd1 _]
        rw [sumFin_mul_left 13 Ma_qo, sumFin_mul_left 13 (wp d1), sumFin_mul_left 13 Ma_pq, sumFin_mul_left 13 (wp d1)]
      · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have h1 : ∀ d2, d2 < 13 →
            wp d1 * wp d2 * (if isPerp d2 = true then (if d1 = d2 then Ma_pp else Ma_po) else Ma_pq) =
            (if d2 = d1 then cp_L2 * (wp d1 * wp d1) else 0) +
            Ma_po * (wp d1 * (if isPerp d2 then wp d2 else 0)) +
            Ma_pq * (wp d1 * (if isPerp d2 then 0 else wp d2)) := by
          intro d2 _
          cases hp2 : isPerp d2
          · have he : d1 ≠ d2 := fun h => by rw [h, hp2] at hp1; cases hp1
            have he' : d2 ≠ d1 := fun h => he h.symm
            simp only [he', ↓reduceIte, Bool.false_eq_true]; grind
          · by_cases he : d1 = d2
            · subst he; simp only [↓reduceIte]; rw [hcp]; grind
            · have he' : d2 ≠ d1 := fun h => he h.symm
              simp only [he, he', ↓reduceIte]; grind
        rw [sumFin_congr 13 _ _ h1, sumFin_add, sumFin_add, sumFin_pick 13 d1 hd1 _]
        rw [sumFin_mul_left 13 Ma_po, sumFin_mul_left 13 (wp d1), sumFin_mul_left 13 Ma_pq, sumFin_mul_left 13 (wp d1)]
    rw [sumFin_congr 13 _ _ hrow]
    have hsplit2 : ∀ d1,
        (if isPerp d1 then cp_L2 * (wp d1 * wp d1) + Ma_po * (wp d1 * Sp) + Ma_pq * (wp d1 * Sq)
         else cq_L2 * (wp d1 * wp d1) + Ma_qo * (wp d1 * Sq) + Ma_pq * (wp d1 * Sp)) =
        (cp_L2 * (if isPerp d1 then wp d1 * wp d1 else 0) + Ma_po * ((if isPerp d1 then wp d1 else 0) * Sp)) +
        (cq_L2 * (if isPerp d1 then 0 else wp d1 * wp d1) + Ma_qo * ((if isPerp d1 then 0 else wp d1) * Sq)) +
        (Ma_pq * ((if isPerp d1 then wp d1 else 0) * Sq) + Ma_pq * ((if isPerp d1 then 0 else wp d1) * Sp)) := by
      intro d1; cases isPerp d1 <;> simp <;> omega
    simp only [hsplit2]
    rw [sumFin_add, sumFin_add, sumFin_add, sumFin_add, sumFin_add]
    have hpull : ∀ (c : Int) (f : Nat → Int) (K : Int),
        sumFin 13 (fun d => c * (f d * K)) = c * (sumFin 13 f * K) := by
      intro c f K; rw [sumFin_mul_left, sumFin_mul_right]
    rw [sumFin_mul_left 13 cp_L2, hpull Ma_po, sumFin_mul_left 13 cq_L2, hpull Ma_qo, hpull Ma_pq, hpull Ma_pq]
    grind
  rw [hlin, hquad]
  have hQa : 0 ≤ Qa_00 * (w0 * w0) + 2 * Qa_01 * (w0 * Sp) + 2 * Qa_02 * (w0 * Sq) +
                 Qa_11 * (Sp * Sp) + 2 * Qa_12 * (Sp * Sq) + Qa_22 * (Sq * Sq) :=
    quad3_sylvester_nonneg Qa_00 Qa_01 Qa_02 Qa_11 Qa_12 Qa_22 w0 Sp Sq
      (by decide) (by decide) (by decide)
  have hcp_nn : 0 ≤ 9 * cp_L2 * (4 * S2p - Sp * Sp) := Int.mul_nonneg (by decide) (by omega)
  have hcq_nn : 0 ≤ 4 * cq_L2 * (9 * S2q - Sq * Sq) := Int.mul_nonneg (by decide) (by omega)
  have e0 : 36 * Ma_00 = Qa_00 := by decide
  have e1 : 36 * (2 * Ma_0p) = 2 * Qa_01 := by decide
  have e2 : 36 * (2 * Ma_0q) = 2 * Qa_02 := by decide
  have e3 : 9 * cp_L2 + 36 * Ma_po = Qa_11 := by decide
  have e4 : 4 * cq_L2 + 36 * Ma_qo = Qa_22 := by decide
  have e5 : 36 * (2 * Ma_pq) = 2 * Qa_12 := by decide
  have h36 : 36 * (Ma_00 * (w0 * w0) + 2 * w0 * (Ma_0p * Sp + Ma_0q * Sq) +
      (cp_L2 * S2p + Ma_po * (Sp * Sp) + cq_L2 * S2q + Ma_qo * (Sq * Sq) + 2 * Ma_pq * (Sp * Sq))) =
      9 * cp_L2 * (4 * S2p - Sp * Sp) + 4 * cq_L2 * (9 * S2q - Sq * Sq) +
      (Qa_00 * (w0 * w0) + 2 * Qa_01 * (w0 * Sp) + 2 * Qa_02 * (w0 * Sq) +
       Qa_11 * (Sp * Sp) + 2 * Qa_12 * (Sp * Sq) + Qa_22 * (Sq * Sq)) := by grind
  exact le_of_pos_mul_nonneg (by decide : (0 : Int) < 36) (by rw [h36]; omega)

-- Every nonzero character a = a' + 1 has the EXACT same Ma block entries (up to isPerp a) via SL(3,3)!
private theorem ma_entry_of_sl33 (a' t1 t2 : Nat) (ha' : a' < 26) (ht1 : t1 < 14) (ht2 : t2 < 14) :
    sumFin 27 (fun u => c2F3 (dotF33 (a' + 1) u) * muDiffF33 t1 t2 u) =
    expMa1Entry (rowInvA a' t1) (rowInvA a' t2) := by
  have hchk := (all_range_iff 26 _).mp sl33_basic_check a' ha'
  simp only [Bool.and_eq_true] at hchk
  have hri : ∀ t, t < 14 → rowInvA a' t < 14 := by
    intro t ht; unfold rowInvA; by_cases h : t = 0
    · simp [h]
    · simp only [h, ↓reduceIte]
      have hd := (all_range_iff 13 _).mp hchk.2 (t - 1) (by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; have := hd.1.1; omega
  rw [sumFin27_sl33 a' ha']
  have hterm : ∀ u', u' < 27 →
      c2F3 (dotF33 (a' + 1) (sl33Map a' u')) * muDiffF33 t1 t2 (sl33Map a' u') =
      c2F3 (dotF33 1 u') * muDiffF33 (rowInvA a' t1) (rowInvA a' t2) u' := by
    intro u' hu'
    have hu := (all_range_iff 27 _).mp hchk.1.2 u' hu'
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    rw [hu.2, muDiff_sl33_eq a' t1 t2 u' ha' ht1 ht2 hu']
  rw [sumFin_congr 27 _ _ hterm]
  exact (muDiff_props (rowInvA a' t1) (rowInvA a' t2) (hri t1 ht1) (hri t2 ht2)).2.2

/-- MAIN LINK 3B THEOREM: Literal, unconditional, zero-symmetry-assumption Order-2 Lasserre
    PSD feasibility of muL2F33 on ALL 379 subsets of F_3^3 of size <= 2, achieving 52/5 = 10.4 > 10! -/
theorem lasserre2_F3_3_feasible_52_5 :
    (0 < D_L2F33) ∧
    (muL2F33 [] = D_L2F33) ∧
    (∀ S, 0 ≤ muL2F33 S) ∧
    (∀ S, HasAffineLine 3 S = true → muL2F33 S = 0) ∧
    (5 * sumFin 27 (fun x => muL2F33 [x]) = 52 * D_L2F33) ∧
    (∀ v : List Nat → Int, 0 ≤ quadFormL2F33_literal v) := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, ?_⟩
  · intro S; unfold muL2F33; dsimp only []
    cases HasAffineLine 3 (dedupNat S)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases dedupNat S with
      | nil => exact (by decide : (0 : Int) ≤ yi_L2F33.getD 0 0)
      | cons a0 l1 => cases l1 with
        | nil => exact (by decide : (0 : Int) ≤ yi_L2F33.getD 1 0)
        | cons a1 l2 => cases l2 with
          | nil => exact (by decide : (0 : Int) ≤ yi_L2F33.getD 2 0)
          | cons a2 l3 => cases l3 with
            | nil => exact (by decide : (0 : Int) ≤ yi_L2F33.getD 3 0)
            | cons a3 l4 => cases l4 with
              | nil =>
                by_cases hdet : det3Mod3 a0 a1 a2 a3 = 0
                · simp only [hdet, ↓reduceIte]; exact (by decide : (0 : Int) ≤ yi_L2F33.getD 4 0)
                · simp only [hdet, ↓reduceIte]; exact (by decide : (0 : Int) ≤ yi_L2F33.getD 5 0)
              | cons _ _ => exact Int.le_refl 0
    · simp only [↓reduceIte]; exact Int.le_refl 0
  · intro S hL
    have hL' : HasAffineLine 3 (dedupNat S) = true := by
      unfold HasAffineLine at hL ⊢
      simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at hL ⊢
      rcases hL with ⟨x, hx, y, hy, hne, hth⟩
      exact ⟨x, (dedupNat_mem S x).mpr hx, y, (dedupNat_mem S y).mpr hy, hne, (dedupNat_mem S _).mpr hth⟩
    unfold muL2F33; simp [hL']
  · intro v
    rw [quadForm_literal_eq_param]
    unfold quadFormL2F33_param
    have hdiff_eq : sumFin 14 (fun t1 => sumFin 14 (fun t2 =>
        sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
          v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muL2F33 (rowSubF33 t1 m1 ++ rowSubF33 t2 m2))))) =
        sumFin 14 (fun t1 => sumFin 14 (fun t2 =>
          sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
            v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muDiffF33 t1 t2 (subF33 m1 m2))))) := by
      apply sumFin_congr; intro t1 ht1; apply sumFin_congr; intro t2 ht2
      apply sumFin_congr; intro m1 hm1; apply sumFin_congr; intro m2 hm2
      rw [muL2F33_row_diff t1 t2 m1 m2 ht1 ht2 hm1 hm2]
    have hconst_eq : sumFin 14 (fun t => sumFin 27 (fun m => v (rowSubF33 t m) * muL2F33 (rowSubF33 t m))) =
        sumFin 14 (fun t => (sumFin 27 (fun m => v (rowSubF33 t m))) * muL2F33 (rowSubF33 t 0)) := by
      apply sumFin_congr; intro t ht
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro m hm
      rw [muL2F33_row_const t m ht hm]
    rw [hdiff_eq, hconst_eq]
    let V0 (t : Nat) : Int := sumFin 27 (fun m => v (rowSubF33 t m))
    let Ca (a t : Nat) : Int := sumFin 27 (fun m => c2F3 (dotF33 a m) * v (rowSubF33 t m))
    let Sa (a t : Nat) : Int := sumFin 27 (fun m => siF3 (dotF33 a m) * v (rowSubF33 t m))
    have hparseval : 216 * sumFin 14 (fun t1 => sumFin 14 (fun t2 =>
        sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
          v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muDiffF33 t1 t2 (subF33 m1 m2))))) =
        8 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u))) +
        sumFin 26 (fun a' =>
          let a := a' + 1
          sumFin 14 (fun t1 => sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) +
          3 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u)))) := by
      rw [← sumFin_mul_left]
      have hrow : ∀ t1, t1 < 14 →
          216 * sumFin 14 (fun t2 => sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
            v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muDiffF33 t1 t2 (subF33 m1 m2)))) =
          8 * sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u)) +
          sumFin 26 (fun a' =>
            let a := a' + 1
            sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u)) +
            3 * sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) := by
        intro t1 ht1
        rw [← sumFin_mul_left]
        have hcell : ∀ t2, t2 < 14 →
            216 * sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
              v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muDiffF33 t1 t2 (subF33 m1 m2))) =
            8 * (V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u)) +
            sumFin 26 (fun a' =>
              let a := a' + 1
              Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u) +
              3 * (Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) := by
          intro t2 ht2
          have hev := (muDiff_props t1 t2 ht1 ht2).1
          have hp := parseval_F33_even (muDiffF33 t1 t2) (fun m => v (rowSubF33 t1 m)) (fun m => v (rowSubF33 t2 m)) hev
          rw [hp]
          have hadd2 : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
          refine hadd2 ?_ ?_
          · dsimp only [V0]; rw [Int.mul_assoc 8, Int.mul_assoc 8]
          · apply sumFin_congr; intro a' _
            dsimp only [Ca, Sa]
            rw [Int.add_mul, Int.mul_assoc 3, Int.mul_assoc 3]
        rw [sumFin_congr 14 _ _ hcell, sumFin_add, sumFin_mul_left, sumFin_swap 14 26]
        have hadd2 : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
        refine hadd2 rfl (sumFin_congr 26 _ _ fun a' _ => ?_)
        rw [sumFin_add, sumFin_mul_left]
      rw [sumFin_congr 14 _ _ hrow, sumFin_add, sumFin_mul_left, sumFin_swap 14 26]
      have hadd2 : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
      refine hadd2 rfl (sumFin_congr 26 _ _ fun a' _ => ?_)
      rw [sumFin_add, sumFin_mul_left]
    have hmb := muM0_border_check
    simp only [Bool.and_eq_true, beq_iff_eq] at hmb
    rcases hmb with ⟨⟨⟨h00, h01⟩, h02'⟩, hcnt1⟩
    have h02 := (all_range_iff 13 _).mp h02'
    have hM0_part : 0 ≤ M0_00 * (v [] * v []) + 2 * M0_01 * (v [] * V0 0) +
        2 * M0_02 * (v [] * sumFin 13 (fun d => V0 (d + 1))) + M0_11 * (V0 0 * V0 0) +
        2 * M0_12 * (V0 0 * sumFin 13 (fun d => V0 (d + 1))) +
        sumFin 13 (fun d1 => sumFin 13 (fun d2 => V0 (d1 + 1) * V0 (d2 + 1) * (if d1 = d2 then M0_22 else M0_23))) :=
      quadM0_nonneg (v []) (V0 0) (fun d => V0 (d + 1))
    have hsplit14 : ∀ f : Nat → Int, sumFin 14 f = f 0 + sumFin 13 (fun d => f (d + 1)) := by
      intro f
      have hgen : ∀ n, sumFin (n + 1) f = f 0 + sumFin n (fun d => f (d + 1)) := by
        intro n; induction n with
        | zero => simp [sumFin]
        | succ k ih => unfold sumFin; rw [ih]; omega
      exact hgen 13
    have hM0_eq : 216 * (v [] * v [] * muL2F33 [] +
        2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0))) +
        8 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u))) =
        8 * (M0_00 * (v [] * v []) + 2 * M0_01 * (v [] * V0 0) +
             2 * M0_02 * (v [] * sumFin 13 (fun d => V0 (d + 1))) + M0_11 * (V0 0 * V0 0) +
             2 * M0_12 * (V0 0 * sumFin 13 (fun d => V0 (d + 1))) +
             sumFin 13 (fun d1 => sumFin 13 (fun d2 => V0 (d1 + 1) * V0 (d2 + 1) * (if d1 = d2 then M0_22 else M0_23)))) := by
      have hlin_eval : 27 * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0)) =
          M0_01 * V0 0 + M0_02 * sumFin 13 (fun d => V0 (d + 1)) := by
        rw [hsplit14, Int.mul_add, ← Int.mul_assoc, Int.mul_comm 27 (V0 0), Int.mul_assoc, h01, Int.mul_comm (V0 0)]
        have hadd2 : ∀ {a b c d : Int}, a = b → c = d → a + c = b + d := fun h1 h2 => by rw [h1, h2]
        refine hadd2 rfl ?_
        rw [← sumFin_mul_left, ← sumFin_mul_left]
        apply sumFin_congr; intro d hd
        have hd02 : 27 * muL2F33 (rowSubF33 (d + 1) 0) = M0_02 := by simpa using h02 d hd
        rw [← Int.mul_assoc, Int.mul_comm 27, Int.mul_assoc, hd02, Int.mul_comm]
      have hquad_eval : sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u))) =
          M0_11 * (V0 0 * V0 0) + 2 * M0_12 * (V0 0 * sumFin 13 (fun d => V0 (d + 1))) +
          sumFin 13 (fun d1 => sumFin 13 (fun d2 => V0 (d1 + 1) * V0 (d2 + 1) * (if d1 = d2 then M0_22 else M0_23))) := by
        have hsub : sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u))) =
            sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * expM0Entry t1 t2)) := by
          apply sumFin_congr; intro t1 ht1; apply sumFin_congr; intro t2 ht2
          rw [(muDiff_props t1 t2 ht1 ht2).2.1]
        rw [hsub, hsplit14]
        simp only [hsplit14 (fun t2 => V0 _ * V0 t2 * expM0Entry _ t2)]
        rw [sumFin_add]
        have h1 : sumFin 13 (fun d => V0 0 * V0 (d + 1) * expM0Entry 0 (d + 1)) =
            M0_12 * (V0 0 * sumFin 13 (fun d => V0 (d + 1))) := by
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro d _
          simp only [expM0Entry]; grind
        have h2 : sumFin 13 (fun d => V0 (d + 1) * V0 0 * expM0Entry (d + 1) 0) =
            M0_12 * (V0 0 * sumFin 13 (fun d => V0 (d + 1))) := by
          rw [← sumFin_mul_left, ← sumFin_mul_left]
          apply sumFin_congr; intro d _
          simp only [expM0Entry]; grind
        have h3 : sumFin 13 (fun d1 => sumFin 13 (fun d2 => V0 (d1 + 1) * V0 (d2 + 1) * expM0Entry (d1 + 1) (d2 + 1))) =
            sumFin 13 (fun d1 => sumFin 13 (fun d2 => V0 (d1 + 1) * V0 (d2 + 1) * (if d1 = d2 then M0_22 else M0_23))) := by
          apply sumFin_congr; intro d1 _; apply sumFin_congr; intro d2 _
          simp only [expM0Entry]; by_cases he : d1 = d2 <;> simp [he]
        have h00' : expM0Entry 0 0 = M0_11 := rfl
        rw [h00', h1, h2, h3]; grind
      rw [hquad_eval]
      have hterm0 : 216 * (v [] * v [] * muL2F33 []) = 8 * (M0_00 * (v [] * v [])) := by rw [← h00]; grind
      have hterm1 : 216 * (2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0))) =
          8 * (2 * M0_01 * (v [] * V0 0) + 2 * M0_02 * (v [] * sumFin 13 (fun d => V0 (d + 1)))) := by
        have hstep : 216 * (2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0))) =
            8 * (2 * v [] * (27 * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0)))) := by grind
        rw [hstep, hlin_eval]; grind
      rw [Int.mul_add, hterm0, hterm1]
      simp only [Int.mul_add]; omega
    have hMa_part : ∀ a', a' < 26 →
        let a := a' + 1
        0 ≤ sumFin 14 (fun t1 => sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) +
            3 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) := by
      intro a' ha'
      let a := a' + 1
      let isPerpA (d : Nat) : Bool := dotF33 a (dirs13F33.getD d 1) == 0
      have hcntA : ((List.range 13).filter isPerpA).length = 4 := by
        have hcnt_all : (List.range 26).all (fun k => ((List.range 13).filter (fun d => dotF33 (k + 1) (dirs13F33.getD d 1) == 0)).length == 4) = true := by decide
        have := (all_range_iff 26 _).mp hcnt_all a' ha'; simpa [isPerpA, a] using this
      have hchkA := (all_range_iff 26 _).mp sl33_basic_check a' ha'
      simp only [Bool.and_eq_true] at hchkA
      have hall_inj : (List.range 26).all (fun k =>
        (List.range 13).all (fun d1 =>
          (List.range 13).all (fun d2 =>
            (((sl33DirInv.getD k #[]).getD d1 0 == (sl33DirInv.getD k #[]).getD d2 0) == (d1 == d2))))) = true := by decide
      have hdir_inj : ∀ d1 d2, d1 < 13 → d2 < 13 →
          (((sl33DirInv.getD a' #[]).getD d1 0 = (sl33DirInv.getD a' #[]).getD d2 0) ↔ d1 = d2) := by
        intro d1 d2 hd1 hd2
        have h := (all_range_iff 13 _).mp ((all_range_iff 13 _).mp ((all_range_iff 26 _).mp hall_inj a' ha') d1 hd1) d2 hd2
        simp only [beq_iff_eq] at h
        constructor
        · intro heq; exact beq_iff_eq.mp (h ▸ beq_iff_eq.mpr heq)
        · intro heq; exact beq_iff_eq.mp (h.symm ▸ beq_iff_eq.mpr heq)
      have hperp_eq : ∀ d, d < 13 → isPerp1 ((sl33DirInv.getD a' #[]).getD d 0) = isPerpA d := by
        intro d hd
        have h := (all_range_iff 13 _).mp hchkA.2 d hd
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact h.2
      have hquadW : ∀ W : Nat → Int,
          0 ≤ sumFin 14 (fun t1 => sumFin 14 (fun t2 => W t1 * W t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) := by
        intro W
        have hsub : sumFin 14 (fun t1 => sumFin 14 (fun t2 => W t1 * W t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) =
            sumFin 14 (fun t1 => sumFin 14 (fun t2 => W t1 * W t2 * expMa1Entry (rowInvA a' t1) (rowInvA a' t2))) := by
          apply sumFin_congr; intro t1 ht1; apply sumFin_congr; intro t2 ht2
          rw [ma_entry_of_sl33 a' t1 t2 ha' ht1 ht2]
        rw [hsub, hsplit14]
        simp only [hsplit14 (fun t2 => W _ * W t2 * expMa1Entry (rowInvA a' _) (rowInvA a' t2))]
        rw [sumFin_add]
        have h00' : expMa1Entry (rowInvA a' 0) (rowInvA a' 0) = Ma_00 := rfl
        have hrow_succ : ∀ d : Nat, rowInvA a' (d + 1) = (sl33DirInv.getD a' #[]).getD d 0 + 1 := by
          intro d; unfold rowInvA; simp
        have h1 : sumFin 13 (fun d => W 0 * W (d + 1) * expMa1Entry (rowInvA a' 0) (rowInvA a' (d + 1))) =
            W 0 * sumFin 13 (fun d => W (d + 1) * (if isPerpA d then Ma_0p else Ma_0q)) := by
          rw [← sumFin_mul_left]; apply sumFin_congr; intro d hd
          have hr : expMa1Entry (rowInvA a' 0) (rowInvA a' (d + 1)) = if isPerpA d then Ma_0p else Ma_0q := by
            rw [hrow_succ d]; change expMa1Entry 0 ((sl33DirInv.getD a' #[]).getD d 0 + 1) = _
            unfold expMa1Entry; simp only [Nat.succ_ne_zero, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hperp_eq d hd]
          rw [hr, Int.mul_assoc]
        have h2 : sumFin 13 (fun d => W (d + 1) * W 0 * expMa1Entry (rowInvA a' (d + 1)) (rowInvA a' 0)) =
            W 0 * sumFin 13 (fun d => W (d + 1) * (if isPerpA d then Ma_0p else Ma_0q)) := by
          rw [← sumFin_mul_left]; apply sumFin_congr; intro d hd
          have hr : expMa1Entry (rowInvA a' (d + 1)) (rowInvA a' 0) = if isPerpA d then Ma_0p else Ma_0q := by
            rw [hrow_succ d]; change expMa1Entry ((sl33DirInv.getD a' #[]).getD d 0 + 1) 0 = _
            unfold expMa1Entry; simp only [Nat.succ_ne_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hperp_eq d hd]
          rw [hr, Int.mul_comm (W (d + 1)) (W 0), Int.mul_assoc]
        have h3 : sumFin 13 (fun d1 => sumFin 13 (fun d2 => W (d1 + 1) * W (d2 + 1) * expMa1Entry (rowInvA a' (d1 + 1)) (rowInvA a' (d2 + 1)))) =
            sumFin 13 (fun d1 => sumFin 13 (fun d2 => W (d1 + 1) * W (d2 + 1) *
              (if isPerpA d1 && isPerpA d2 then (if d1 = d2 then Ma_pp else Ma_po)
               else if !(isPerpA d1) && !(isPerpA d2) then (if d1 = d2 then Ma_qq else Ma_qo)
               else Ma_pq))) := by
          apply sumFin_congr; intro d1 hd1; apply sumFin_congr; intro d2 hd2
          have hr : expMa1Entry (rowInvA a' (d1 + 1)) (rowInvA a' (d2 + 1)) =
              if isPerpA d1 && isPerpA d2 then (if d1 = d2 then Ma_pp else Ma_po)
              else if !(isPerpA d1) && !(isPerpA d2) then (if d1 = d2 then Ma_qq else Ma_qo)
              else Ma_pq := by
            rw [hrow_succ d1, hrow_succ d2]; unfold expMa1Entry
            simp only [Nat.succ_ne_zero, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hperp_eq d1 hd1, hperp_eq d2 hd2]
            by_cases he : d1 = d2
            · subst he; simp
            · have he2 : (sl33DirInv.getD a' #[]).getD d1 0 + 1 ≠ (sl33DirInv.getD a' #[]).getD d2 0 + 1 := by
                intro h; exact he ((hdir_inj d1 d2 hd1 hd2).mp (by omega))
              simp only [he, he2, ↓reduceIte]
          rw [hr]
        rw [h00', h1, h2, h3]
        have hq := quadMa_nonneg isPerpA hcntA (W 0) (fun d => W (d + 1))
        grind
      have hC := hquadW (Ca a)
      have hS := hquadW (Sa a)
      dsimp only []
      exact Int.add_nonneg hC (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) hS)
    have hMa_sum : 0 ≤ sumFin 26 (fun a' =>
        let a := a' + 1
        sumFin 14 (fun t1 => sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) +
        3 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u)))) :=
      sumFin_nonneg 26 _ hMa_part
    have h216 : 0 ≤ 216 * (v [] * v [] * muL2F33 [] +
        2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0)) +
        sumFin 14 (fun t1 => sumFin 14 (fun t2 =>
          sumFin 27 (fun m1 => sumFin 27 (fun m2 =>
            v (rowSubF33 t1 m1) * v (rowSubF33 t2 m2) * muDiffF33 t1 t2 (subF33 m1 m2)))))) := by
      rw [Int.mul_add, hparseval]
      have hre : 216 * (v [] * v [] * muL2F33 [] + 2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0))) +
          (8 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u))) +
           sumFin 26 (fun a' =>
             let a := a' + 1
             sumFin 14 (fun t1 => sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) +
             3 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))))) =
          (216 * (v [] * v [] * muL2F33 [] + 2 * v [] * sumFin 14 (fun t => V0 t * muL2F33 (rowSubF33 t 0))) +
           8 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => V0 t1 * V0 t2 * sumFin 27 (fun u => muDiffF33 t1 t2 u)))) +
          sumFin 26 (fun a' =>
            let a := a' + 1
            sumFin 14 (fun t1 => sumFin 14 (fun t2 => Ca a t1 * Ca a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u))) +
            3 * sumFin 14 (fun t1 => sumFin 14 (fun t2 => Sa a t1 * Sa a t2 * sumFin 27 (fun u => c2F3 (dotF33 a u) * muDiffF33 t1 t2 u)))) := by omega
      rw [hre, hM0_eq]
      exact Int.add_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 8) hM0_part) hMa_sum
    exact le_of_pos_mul_nonneg (by decide : (0 : Int) < 216) h216

-- ============================================================================
-- SECTION 4: COMBINED FULL-INTEGER FLOOR SEPARATION ON F_3^3
-- ============================================================================

/-- HEADLINE LINK 3 THEOREM: Full-Integer Floor Separation on F_3^3.
    Lean proves: an explicit 9-cap in F_3^3, `27 * y 1 / D <= 91/10 < 10`, and `52/5 <= L_2^+`.
      9-cap <= L_3^{SF}(H_3(F_3^3)) <= 91/10 < 10 < 52/5 <= L_2^+(H_3(F_3^3))
    The step "9-cap = alpha_3(F_3^3)" is Pellegrino 1970 (G. Pellegrino, Le Matematiche 25 (1970),
    149-157), not formalized here; and the whole statement is conditional on the hypothesis
    `UnconstrainedF33SF D y`.
    Simultaneously certifying:
      (1) explicit 9-cap in F_3^3 (and 20-cap in F_3^4),
      (2) pure unconstrained Degree-6 upper bound 27*y_1 / D <= 91/10 < 10,
      (3) literal zero-symmetry Order-2 Lasserre lower bound 52/5 = 10.4 > 10 (floor >= 10!). -/
theorem f33_full_integer_floor_separation {D : Int} {y : Nat → Int}
    (hf : UnconstrainedF33SF D y) :
    (cap9_F33.length = 9 ∧ HasAffineLine 3 cap9_F33 = false) ∧
    (10 * (27 * y 1) ≤ 91 * D) ∧
    (27 * y 1 < 10 * D) ∧
    (10 * D_L2F33 < sumFin 27 (fun x => muL2F33 [x])) ∧
    (5 * sumFin 27 (fun x => muL2F33 [x]) = 52 * D_L2F33) ∧
    (∀ v : List Nat → Int, 0 ≤ quadFormL2F33_literal v) := by
  have hcap := cap9_F33_valid
  have hup := lasserre3_F3_3_unconstrained_upper_91_10 hf
  have hlo := lasserre2_F3_3_feasible_52_5
  have hD : 0 < D := hf.hD
  refine ⟨⟨hcap.1, hcap.2.2.2⟩, hup, by omega, ?_, hlo.2.2.2.2.1, hlo.2.2.2.2.2⟩
  have h1 := hlo.1
  have h2 := hlo.2.2.2.2.1
  omega

end Lasserre3CapSetF33Exact

